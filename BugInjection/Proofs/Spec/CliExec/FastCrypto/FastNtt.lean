/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastPolyOps
import ProofLib.Solvers

/-!
# Closure-Free `PTree` NTT, Inverse NTT, Base Multiplication, and Vector Dot Product (`FastNtt`)

Provides closure-free recursive Cooley-Tukey `fastPolyNtt`, fused-scaling Gentleman-Sande
`fastPolyInvNtt`, degree-2 base-case `fastPolyBaseMul`, and `fastVecDotNtt` (`fastVecDotNtt3`,
`fastVecDotNtt4`) over depth-8 `PTree`s using literal constant `zetaTree` / `gammaTree` twiddle
trees (O(1) pattern-match twiddle access, zero array indexing, zero closure allocation in
`rfl_kernel`), together with exact `0 sorry` equivalence proofs matching `CryptoGames.MLKEM`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastNtt

open CryptoGames.MLKEM (
  Poly bitRev7 fipsZetas invNttStage mlkemQ nttStage polyAdd polyInvNtt polyNtt polyNttMul
  vecDotNtt zeroPoly
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Twiddle Formulas (`fastZeta`, `fastGamma`) and Literal Trees -/

private def powModQ (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => (powModQ base e * base) % mlkemQ

private theorem powModQ_eq (base : Nat) : ∀ e : Nat, powModQ base e = (base ^ e) % mlkemQ
  | 0 => rfl
  | e + 1 => by simp only [powModQ, powModQ_eq base e, Nat.pow_succ, Nat.mul_mod, Nat.mod_mod]

private def fastZeta (k : Nat) : Nat :=
  powModQ 17 (bitRev7 k)

private theorem fastZeta_eq {k : Nat} (hk : k < 128) : fastZeta k = fipsZetas.getD k 0 := by
  unfold fastZeta fipsZetas; rw [powModQ_eq]; simp [Array.getD, hk]

private def fastGamma (p : Nat) : Nat :=
  let z := fastZeta (64 + p / 2)
  if p % 2 == 0 then z else (mlkemQ - z) % mlkemQ

private theorem fastGamma_eq {p : Nat} (hp : p < 128) :
    fastGamma p =
      let baseZeta := fipsZetas.getD (64 + p / 2) 0
      if p % 2 == 0 then baseZeta else (mlkemQ - baseZeta) % mlkemQ := by
  unfold fastGamma; dsimp only; rw [fastZeta_eq (by omega)]

/-- Depth-7 binary tree carrying all 127 NTT/INTT twiddle factors `fastZeta 1 .. fastZeta 127` in
heap order (`root = k`, `left = 2 * k`, `right = 2 * k + 1`) for O(1) constructor-projection lookup
in `rfl_kernel`. -/
inductive ZetaTree where
  | leaf
  | node (z : Nat) (l r : ZetaTree)
  deriving DecidableEq

/-- Literal constant `ZetaTree` for FIPS 203 NTT / INTT. -/
@[expose] def zetaTree : ZetaTree :=
  (.node 1729
    (.node 2580
      (.node 2642
        (.node 1062
          (.node 296 (.node 289 (.node 17 .leaf .leaf) (.node 2761 .leaf .leaf)) (.node 331 (.node 583 .leaf .leaf) (.node 2649 .leaf .leaf)))
          (.node 2447 (.node 3253 (.node 1637 .leaf .leaf) (.node 723 .leaf .leaf)) (.node 1756 (.node 2288 .leaf .leaf) (.node 1100 .leaf .leaf))))
        (.node 1919
          (.node 1339 (.node 1197 (.node 1409 .leaf .leaf) (.node 2662 .leaf .leaf)) (.node 2304 (.node 3281 .leaf .leaf) (.node 233 .leaf .leaf)))
          (.node 1476 (.node 2277 (.node 756 .leaf .leaf) (.node 2156 .leaf .leaf)) (.node 2055 (.node 3015 .leaf .leaf) (.node 3050 .leaf .leaf)))))
      (.node 630
        (.node 193
          (.node 3046 (.node 650 (.node 1703 .leaf .leaf) (.node 1651 .leaf .leaf)) (.node 1977 (.node 2789 .leaf .leaf) (.node 1789 .leaf .leaf)))
          (.node 56 (.node 2513 (.node 1847 .leaf .leaf) (.node 952 .leaf .leaf)) (.node 632 (.node 1461 .leaf .leaf) (.node 2687 .leaf .leaf))))
        (.node 797
          (.node 2240 (.node 2865 (.node 939 .leaf .leaf) (.node 2308 .leaf .leaf)) (.node 33 (.node 2437 .leaf .leaf) (.node 2388 .leaf .leaf)))
          (.node 1333 (.node 1320 (.node 733 .leaf .leaf) (.node 2337 .leaf .leaf)) (.node 1915 (.node 268 .leaf .leaf) (.node 641 .leaf .leaf))))))
    (.node 3289
      (.node 1897
        (.node 2786
          (.node 1426 (.node 2319 (.node 1584 .leaf .leaf) (.node 2298 .leaf .leaf)) (.node 1435 (.node 2037 .leaf .leaf) (.node 3220 .leaf .leaf)))
          (.node 2094 (.node 807 (.node 375 .leaf .leaf) (.node 2549 .leaf .leaf)) (.node 452 (.node 2090 .leaf .leaf) (.node 1645 .leaf .leaf))))
        (.node 3260
          (.node 535 (.node 1438 (.node 1063 .leaf .leaf) (.node 319 .leaf .leaf)) (.node 2868 (.node 2773 .leaf .leaf) (.node 757 .leaf .leaf)))
          (.node 2882 (.node 1534 (.node 2099 .leaf .leaf) (.node 561 .leaf .leaf)) (.node 2402 (.node 2466 .leaf .leaf) (.node 2594 .leaf .leaf)))))
      (.node 848
        (.node 569
          (.node 2393 (.node 2647 (.node 2804 .leaf .leaf) (.node 1092 .leaf .leaf)) (.node 2617 (.node 403 .leaf .leaf) (.node 1026 .leaf .leaf)))
          (.node 2879 (.node 1481 (.node 1143 .leaf .leaf) (.node 2150 .leaf .leaf)) (.node 648 (.node 2775 .leaf .leaf) (.node 886 .leaf .leaf))))
        (.node 1746
          (.node 1974 (.node 2474 (.node 1722 .leaf .leaf) (.node 1212 .leaf .leaf)) (.node 3110 (.node 1874 .leaf .leaf) (.node 1029 .leaf .leaf)))
          (.node 821 (.node 1227 (.node 2110 .leaf .leaf) (.node 2935 .leaf .leaf)) (.node 910 (.node 885 .leaf .leaf) (.node 2154 .leaf .leaf)))))))

/-- Depth-7 binary tree carrying all 128 base-multiplication twiddles `fastGamma 0 .. fastGamma 127`
at its leaves for O(1) lockstep traversal in `fastPolyBaseMul`. -/
inductive GammaTree where
  | leaf (g : Nat)
  | node (l r : GammaTree)
  deriving DecidableEq

/-- Literal constant `GammaTree` for FIPS 203 `MultiplyNTTs`. -/
@[expose] def gammaTree : GammaTree :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 17) (.leaf 3312)) (.node (.leaf 2761) (.leaf 568))) (.node (.node (.leaf 583) (.leaf 2746)) (.node (.leaf 2649) (.leaf 680))))
          (.node (.node (.node (.leaf 1637) (.leaf 1692)) (.node (.leaf 723) (.leaf 2606))) (.node (.node (.leaf 2288) (.leaf 1041)) (.node (.leaf 1100) (.leaf 2229)))))
        (.node
          (.node (.node (.node (.leaf 1409) (.leaf 1920)) (.node (.leaf 2662) (.leaf 667))) (.node (.node (.leaf 3281) (.leaf 48)) (.node (.leaf 233) (.leaf 3096))))
          (.node (.node (.node (.leaf 756) (.leaf 2573)) (.node (.leaf 2156) (.leaf 1173))) (.node (.node (.leaf 3015) (.leaf 314)) (.node (.leaf 3050) (.leaf 279))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 1703) (.leaf 1626)) (.node (.leaf 1651) (.leaf 1678))) (.node (.node (.leaf 2789) (.leaf 540)) (.node (.leaf 1789) (.leaf 1540))))
          (.node (.node (.node (.leaf 1847) (.leaf 1482)) (.node (.leaf 952) (.leaf 2377))) (.node (.node (.leaf 1461) (.leaf 1868)) (.node (.leaf 2687) (.leaf 642)))))
        (.node
          (.node (.node (.node (.leaf 939) (.leaf 2390)) (.node (.leaf 2308) (.leaf 1021))) (.node (.node (.leaf 2437) (.leaf 892)) (.node (.leaf 2388) (.leaf 941))))
          (.node (.node (.node (.leaf 733) (.leaf 2596)) (.node (.leaf 2337) (.leaf 992))) (.node (.node (.leaf 268) (.leaf 3061)) (.node (.leaf 641) (.leaf 2688)))))))
    (.node
      (.node
        (.node
          (.node (.node (.node (.leaf 1584) (.leaf 1745)) (.node (.leaf 2298) (.leaf 1031))) (.node (.node (.leaf 2037) (.leaf 1292)) (.node (.leaf 3220) (.leaf 109))))
          (.node (.node (.node (.leaf 375) (.leaf 2954)) (.node (.leaf 2549) (.leaf 780))) (.node (.node (.leaf 2090) (.leaf 1239)) (.node (.leaf 1645) (.leaf 1684)))))
        (.node
          (.node (.node (.node (.leaf 1063) (.leaf 2266)) (.node (.leaf 319) (.leaf 3010))) (.node (.node (.leaf 2773) (.leaf 556)) (.node (.leaf 757) (.leaf 2572))))
          (.node (.node (.node (.leaf 2099) (.leaf 1230)) (.node (.leaf 561) (.leaf 2768))) (.node (.node (.leaf 2466) (.leaf 863)) (.node (.leaf 2594) (.leaf 735))))))
      (.node
        (.node
          (.node (.node (.node (.leaf 2804) (.leaf 525)) (.node (.leaf 1092) (.leaf 2237))) (.node (.node (.leaf 403) (.leaf 2926)) (.node (.leaf 1026) (.leaf 2303))))
          (.node (.node (.node (.leaf 1143) (.leaf 2186)) (.node (.leaf 2150) (.leaf 1179))) (.node (.node (.leaf 2775) (.leaf 554)) (.node (.leaf 886) (.leaf 2443)))))
        (.node
          (.node (.node (.node (.leaf 1722) (.leaf 1607)) (.node (.leaf 1212) (.leaf 2117))) (.node (.node (.leaf 1874) (.leaf 1455)) (.node (.leaf 1029) (.leaf 2300))))
          (.node (.node (.node (.leaf 2110) (.leaf 1219)) (.node (.leaf 2935) (.leaf 394))) (.node (.node (.leaf 885) (.leaf 2444)) (.node (.leaf 2154) (.leaf 1175))))))))

private def mkZetaTree : Nat → Nat → ZetaTree
  | 0, _ => .leaf
  | d + 1, k => .node (fastZeta k) (mkZetaTree d (2 * k)) (mkZetaTree d (2 * k + 1))

private theorem zetaTree_eq : zetaTree = mkZetaTree 7 1 := by
  decide +kernel

private def mkGammaTree : Nat → Nat → GammaTree
  | 0, p => .leaf (fastGamma p)
  | d + 1, p => .node (mkGammaTree d (2 * p)) (mkGammaTree d (2 * p + 1))

private theorem gammaTree_eq : gammaTree = mkGammaTree 7 0 := by
  decide +kernel

/-! ## 2. Closure-Free `fastPolyNtt`, `fastPolyInvNtt`, `fastPolyBaseMul`, `fastVecDotNtt` -/

/-- Forward Cooley-Tukey butterfly on two equal-shape `PTree`s at twiddle factor `z`. -/
@[expose] def butterfly (z : Nat) : PTree → PTree → PTree × PTree
  | .leaf a, .leaf b =>
    forceNat ((z * b) % 3329) fun t =>
    forceNat ((a + t) % 3329) fun a' =>
    forceNat ((a + 3329 - t) % 3329) fun b' =>
    (.leaf a', .leaf b')
  | .node l1 l2, .node r1 r2 =>
    match butterfly z l1 r1, butterfly z l2 r2 with
    | (a1, b1), (a2, b2) => (.node a1 a2, .node b1 b2)
  | l, r => (l, r)

/-- Recursive Cooley-Tukey NTT driven by a `ZetaTree`. -/
@[expose] def fastNttWithTree : ZetaTree → PTree → PTree
  | .leaf, t => t
  | .node z zl zr, .node l r =>
    match butterfly z l r with
    | (l', r') => .node (fastNttWithTree zl l') (fastNttWithTree zr r')
  | _, t => t

/-- Closure-free FIPS 203 Algorithm 9 forward NTT on a depth-8 `PTree`. -/
@[expose] def fastPolyNtt (t : PTree) : PTree :=
  fastNttWithTree zetaTree t

/-- Inverse Gentleman-Sande butterfly on two equal-shape `PTree`s at twiddle factor `z`. -/
@[expose] def invButterfly (z : Nat) : PTree → PTree → PTree × PTree
  | .leaf t, .leaf fjl =>
    forceNat ((t + fjl) % 3329) fun a' =>
    forceNat ((z * (fjl + 3329 - t)) % 3329) fun b' =>
    (.leaf a', .leaf b')
  | .node l1 l2, .node r1 r2 =>
    match invButterfly z l1 r1, invButterfly z l2 r2 with
    | (a1, b1), (a2, b2) => (.node a1 a2, .node b1 b2)
  | l, r => (l, r)

/-- Top-level inverse butterfly (`z = 1729`) fused with final `* 3303 % 3329` scaling
(`(1729 * 3303) % 3329 = 1652`), eliminating the extra scaling tree pass and halving `% 3329`. -/
@[expose] def invButterflyScaleTop : PTree → PTree → PTree × PTree
  | .leaf t, .leaf fjl =>
    forceNat (((t + fjl) * 3303) % 3329) fun a' =>
    forceNat ((1652 * (fjl + 3329 - t)) % 3329) fun b' =>
    (.leaf a', .leaf b')
  | .node l1 l2, .node r1 r2 =>
    match invButterflyScaleTop l1 r1, invButterflyScaleTop l2 r2 with
    | (a1, b1), (a2, b2) => (.node a1 a2, .node b1 b2)
  | l, r => (l, r)

/-- Bottom-up recursive Gentleman-Sande inverse NTT (unscaled) driven by `ZetaTree` (swapping
`zr` for left and `zl` for right matches FIPS 203's decrementing `k` order `127..1`). -/
@[expose] def fastInvNttWithTree : ZetaTree → PTree → PTree
  | .leaf, t => t
  | .node z zl zr, .node l r =>
    match invButterfly z (fastInvNttWithTree zr l) (fastInvNttWithTree zl r) with
    | (l', r') => .node l' r'
  | _, t => t

/-- Top-level fused-scaling inverse NTT driven by `zetaTree`. -/
@[expose] def fastInvNttTop : ZetaTree → PTree → PTree
  | .node _ zl zr, .node l r =>
    match invButterflyScaleTop (fastInvNttWithTree zr l) (fastInvNttWithTree zl r) with
    | (l', r') => .node l' r'
  | _, t => t

/-- Closure-free FIPS 203 Algorithm 10 inverse NTT (`NTT⁻¹`) on a depth-8 `PTree`. -/
@[expose] def fastPolyInvNtt (t : PTree) : PTree :=
  fastInvNttTop zetaTree t

/-- Lockstep degree-2 base multiplication driven by `GammaTree`. -/
@[expose] def fastBaseMulWithTree : GammaTree → PTree → PTree → PTree
  | .leaf g, .node (.leaf a0) (.leaf a1), .node (.leaf b0) (.leaf b1) =>
    forceNat ((a0 * b0 + ((a1 * b1) % 3329) * g) % 3329) fun c0 =>
    forceNat ((a0 * b1 + a1 * b0) % 3329) fun c1 =>
    .node (.leaf c0) (.leaf c1)
  | .node gl gr, .node l1 r1, .node l2 r2 =>
    .node (fastBaseMulWithTree gl l1 l2) (fastBaseMulWithTree gr r1 r2)
  | _, t, _ => t

/-- Closure-free FIPS 203 Algorithm 11 (`MultiplyNTTs`) on two depth-8 `PTree`s. -/
@[expose] def fastPolyBaseMul (f g : PTree) : PTree :=
  fastBaseMulWithTree gammaTree f g

/-- Specialized zero-overhead `k = 3` NTT dot product for ML-KEM-768. -/
@[expose] def fastVecDotNtt3 (a0 a1 a2 b0 b1 b2 : PTree) : PTree :=
  fastPolyAdd (fastPolyAdd (fastPolyBaseMul a0 b0) (fastPolyBaseMul a1 b1)) (fastPolyBaseMul a2 b2)

/-- Specialized zero-overhead `k = 4` NTT dot product for Kyber-1024. -/
@[expose] def fastVecDotNtt4 (a0 a1 a2 a3 b0 b1 b2 b3 : PTree) : PTree :=
  fastPolyAdd (fastPolyAdd (fastPolyBaseMul a0 b0) (fastPolyBaseMul a1 b1))
              (fastPolyAdd (fastPolyBaseMul a2 b2) (fastPolyBaseMul a3 b3))

/-- Unconditional `Poly`-level drop-in wrapper for `CryptoGames.MLKEM.polyNtt`. -/
@[expose] def fastPolyNttPoly (f : Poly) : Poly :=
  if f.toList.length == 256 then (fastPolyNtt (PTree.ofPoly f)).toPoly else polyNtt f

/-- Unconditional `Poly`-level drop-in wrapper for `CryptoGames.MLKEM.polyInvNtt`. -/
@[expose] def fastPolyInvNttPoly (f : Poly) : Poly :=
  if f.toList.length == 256 then (fastPolyInvNtt (PTree.ofPoly f)).toPoly else polyInvNtt f

/-! ## 3. Generic Stage-by-Stage Bridge Between `PTree` and Stock `nttStage` / `invNttStage` -/

private def nttBfScalar (z a b : Nat) : Nat × Nat :=
  let t := (z * b) % mlkemQ
  ((a + t) % mlkemQ, (a + mlkemQ - t) % mlkemQ)

private def invNttBfScalar (z t fjl : Nat) : Nat × Nat :=
  ((t + fjl) % mlkemQ, (z * (fjl + mlkemQ - t)) % mlkemQ)

private theorem bf_spec_gen (bf : PTree → PTree → PTree × PTree) (sc : Nat → Nat → Nat × Nat)
    (hleaf : ∀ a b, bf (.leaf a) (.leaf b) = (.leaf (sc a b).1, .leaf (sc a b).2))
    (hnode : ∀ l1 l2 r1 r2, bf (.node l1 l2) (.node r1 r2) =
      match bf l1 r1, bf l2 r2 with | (a1, b1), (a2, b2) => (.node a1 a2, .node b1 b2)) :
    ∀ {h : Nat} {l r : PTree}, l.IsDepth h → r.IsDepth h →
      (bf l r).1.IsDepth h ∧ (bf l r).2.IsDepth h ∧
      (bf l r).1.toList = List.zipWith (fun a b => (sc a b).1) l.toList r.toList ∧
      (bf l r).2.toList = List.zipWith (fun a b => (sc a b).2) l.toList r.toList
  | 0, .leaf a, .leaf b, .leaf _, .leaf _ => by
    rw [hleaf]; exact ⟨.leaf _, .leaf _, rfl, rfl⟩
  | h + 1, .node l1 l2, .node r1 r2, .node hl1 hl2, .node hr1 hr2 => by
    rw [hnode]
    have ih1 := bf_spec_gen bf sc hleaf hnode hl1 hr1
    have ih2 := bf_spec_gen bf sc hleaf hnode hl2 hr2
    rcases h1 : bf l1 r1 with ⟨a1, b1⟩; rcases h2 : bf l2 r2 with ⟨a2, b2⟩
    rw [h1] at ih1; rw [h2] at ih2; dsimp only at ih1 ih2 ⊢
    rcases ih1 with ⟨ha1, hb1, hla1, hlb1⟩; rcases ih2 with ⟨ha2, hb2, hla2, hlb2⟩
    have hlen : l1.toList.length = r1.toList.length := by
      rw [PTree.toList_length hl1, PTree.toList_length hr1]
    exact ⟨.node ha1 ha2, .node hb1 hb2,
      by rw [PTree.toList_node, hla1, hla2, PTree.toList_node, PTree.toList_node,
        List.zipWith_append (h := hlen)],
      by rw [PTree.toList_node, hlb1, hlb2, PTree.toList_node, PTree.toList_node,
        List.zipWith_append (h := hlen)]⟩

private theorem butterfly_spec (z : Nat) {h : Nat} {l r : PTree} (hl : l.IsDepth h) (hr : r.IsDepth h) :
    (butterfly z l r).1.IsDepth h ∧ (butterfly z l r).2.IsDepth h ∧
    (butterfly z l r).1.toList = List.zipWith (fun a b => (nttBfScalar z a b).1) l.toList r.toList ∧
    (butterfly z l r).2.toList = List.zipWith (fun a b => (nttBfScalar z a b).2) l.toList r.toList :=
  bf_spec_gen (butterfly z) (nttBfScalar z)
    (fun _ _ => by simp [butterfly, forceNat_eq, nttBfScalar, mlkemQ]) (fun _ _ _ _ => rfl) hl hr

private theorem invButterfly_spec (z : Nat) {h : Nat} {l r : PTree} (hl : l.IsDepth h) (hr : r.IsDepth h) :
    (invButterfly z l r).1.IsDepth h ∧ (invButterfly z l r).2.IsDepth h ∧
    (invButterfly z l r).1.toList = List.zipWith (fun a b => (invNttBfScalar z a b).1) l.toList r.toList ∧
    (invButterfly z l r).2.toList = List.zipWith (fun a b => (invNttBfScalar z a b).2) l.toList r.toList :=
  bf_spec_gen (invButterfly z) (invNttBfScalar z)
    (fun _ _ => by simp [invButterfly, forceNat_eq, invNttBfScalar, mlkemQ]) (fun _ _ _ _ => rfl) hl hr

private theorem scale_add_mod (t fjl : Nat) :
    ((t + fjl) * 3303) % mlkemQ = (((t + fjl) % mlkemQ) * 3303) % mlkemQ := by
  rw [Nat.mul_mod ((t + fjl) % mlkemQ), Nat.mod_mod, ← Nat.mul_mod]

private theorem scale_sub_mod (x : Nat) :
    (1652 * x) % mlkemQ = (((1729 * x) % mlkemQ) * 3303) % mlkemQ := by
  rw [Nat.mul_mod (1729 * x % mlkemQ), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_right_comm,
    Nat.mul_mod (1729 * 3303), show (1729 * 3303) % mlkemQ = 1652 by decide,
    Nat.mul_mod 1652 x, Nat.mod_eq_of_lt (by decide : 1652 < mlkemQ)]

private theorem invButterflyScaleTop_spec :
    ∀ {h : Nat} {l r : PTree}, l.IsDepth h → r.IsDepth h →
      (invButterflyScaleTop l r).1.IsDepth h ∧ (invButterflyScaleTop l r).2.IsDepth h ∧
      (invButterflyScaleTop l r).1.toList =
        (invButterfly 1729 l r).1.toList.map (fun c => (c * 3303) % mlkemQ) ∧
      (invButterflyScaleTop l r).2.toList =
        (invButterfly 1729 l r).2.toList.map (fun c => (c * 3303) % mlkemQ)
  | 0, .leaf t, .leaf fjl, .leaf _, .leaf _ => by
    simp only [invButterflyScaleTop, invButterfly, forceNat_eq, PTree.toList_leaf, List.map_cons,
      List.map_nil, List.cons.injEq, and_true]
    exact ⟨.leaf _, .leaf _, scale_add_mod t fjl, scale_sub_mod (fjl + 3329 - t)⟩
  | _ + 1, .node l1 l2, .node r1 r2, .node hl1 hl2, .node hr1 hr2 => by
    unfold invButterflyScaleTop invButterfly
    have ih1 := invButterflyScaleTop_spec hl1 hr1
    have ih2 := invButterflyScaleTop_spec hl2 hr2
    rcases hs1 : invButterflyScaleTop l1 r1 with ⟨a1, b1⟩
    rcases hs2 : invButterflyScaleTop l2 r2 with ⟨a2, b2⟩
    rcases hu1 : invButterfly 1729 l1 r1 with ⟨u1, v1⟩
    rcases hu2 : invButterfly 1729 l2 r2 with ⟨u2, v2⟩
    rw [hs1, hu1] at ih1; rw [hs2, hu2] at ih2; dsimp only at ih1 ih2 ⊢
    exact ⟨.node ih1.1 ih2.1, .node ih1.2.1 ih2.2.1,
      by rw [PTree.toList_node, PTree.toList_node, List.map_append, ih1.2.2.1, ih2.2.2.1],
      by rw [PTree.toList_node, PTree.toList_node, List.map_append, ih1.2.2.2, ih2.2.2.2]⟩

private def nttStageTree (bf : Nat → PTree → PTree → PTree × PTree)
    (zeta leftK rightK : Nat → Nat) : Nat → Nat → PTree → PTree
  | 0, k, .node l r => match bf (zeta k) l r with | (l', r') => .node l' r'
  | lvl + 1, k, .node l r =>
    .node (nttStageTree bf zeta leftK rightK lvl (leftK k) l)
          (nttStageTree bf zeta leftK rightK lvl (rightK k) r)
  | _, _, t => t

private theorem nttStageTree_isDepth (bf : Nat → PTree → PTree → PTree × PTree)
    (zeta leftK rightK : Nat → Nat)
    (hbf : ∀ z {h : Nat} {l r : PTree}, l.IsDepth h → r.IsDepth h →
      (bf z l r).1.IsDepth h ∧ (bf z l r).2.IsDepth h) :
    ∀ (lvl k h : Nat) {t : PTree}, t.IsDepth ((h + 1) + lvl) →
      (nttStageTree bf zeta leftK rightK lvl k t).IsDepth ((h + 1) + lvl)
  | 0, k, _, .node l r, .node hl hr => by
    unfold nttStageTree; have hres := hbf (zeta k) hl hr
    rcases heq : bf (zeta k) l r with ⟨l', r'⟩; rw [heq] at hres; exact .node hres.1 hres.2
  | lvl + 1, k, h, .node _ _, .node hl hr =>
    .node (nttStageTree_isDepth bf zeta leftK rightK hbf lvl (leftK k) h hl)
          (nttStageTree_isDepth bf zeta leftK rightK hbf lvl (rightK k) h hr)

private def applyStages (fwd : Bool) (bf : Nat → PTree → PTree → PTree × PTree)
    (zeta leftK rightK : Nat → Nat) : Nat → Nat → Nat → PTree → PTree
  | 0, _, _, t => t
  | n + 1, base, k, t =>
    if fwd then
      applyStages true bf zeta leftK rightK n (base + 1) k (nttStageTree bf zeta leftK rightK base k t)
    else
      nttStageTree bf zeta leftK rightK base k (applyStages false bf zeta leftK rightK n (base + 1) k t)

private theorem applyStages_succ_node (fwd : Bool) (bf : Nat → PTree → PTree → PTree × PTree)
    (zeta leftK rightK : Nat → Nat) :
    ∀ (n base k : Nat) (l r : PTree),
      applyStages fwd bf zeta leftK rightK n (base + 1) k (.node l r) =
        .node (applyStages fwd bf zeta leftK rightK n base (leftK k) l)
              (applyStages fwd bf zeta leftK rightK n base (rightK k) r)
  | 0, _, _, _, _ => rfl
  | n + 1, base, k, l, r => by
    cases fwd
    · unfold applyStages; rw [applyStages_succ_node false bf zeta leftK rightK n (base + 1) k l r]; rfl
    · exact applyStages_succ_node true bf zeta leftK rightK n (base + 1) k _ _

private theorem fastNttWithTree_eq_stages :
    ∀ (d k : Nat) {h : Nat} {t : PTree}, t.IsDepth (h + d) →
      fastNttWithTree (mkZetaTree d k) t =
        applyStages true butterfly fastZeta (2 * ·) (2 * · + 1) d 0 k t
  | 0, _, _, _, _ => rfl
  | d + 1, k, _, .node l r, .node hl hr => by
    unfold fastNttWithTree mkZetaTree applyStages nttStageTree; dsimp only
    have hbf := butterfly_spec (fastZeta k) hl hr
    rcases heq : butterfly (fastZeta k) l r with ⟨l', r'⟩; rw [heq] at hbf; simp only [↓reduceIte] at hbf ⊢
    rw [applyStages_succ_node true, fastNttWithTree_eq_stages d (2 * k) hbf.1,
      fastNttWithTree_eq_stages d (2 * k + 1) hbf.2.1]

private theorem fastInvNttWithTree_eq_stages :
    ∀ (d k : Nat) {h : Nat} {t : PTree}, t.IsDepth (h + d) →
      fastInvNttWithTree (mkZetaTree d k) t =
        applyStages false invButterfly fastZeta (2 * · + 1) (2 * ·) d 0 k t
  | 0, _, _, _, _ => rfl
  | d + 1, k, _, .node _ _, .node hl hr => by
    unfold fastInvNttWithTree mkZetaTree applyStages; dsimp only
    rw [applyStages_succ_node false, fastInvNttWithTree_eq_stages d (2 * k + 1) hl,
      fastInvNttWithTree_eq_stages d (2 * k) hr]; rfl

/-! ### Inner/Outer `List.foldl` Butterfly Stage Semantics -/

private def applyBlock (bf1 : Nat → Nat → Nat × Nat) (start m len : Nat) (cur : List Nat) :
    List Nat :=
  (List.range m).foldl
    (fun xs off =>
      let j := start + off
      let p := bf1 (xs.getD j 0) (xs.getD (j + len) 0)
      (xs.set j p.1).set (j + len) p.2)
    cur

private theorem applyBlock_length (bf1 : Nat → Nat → Nat × Nat) (start m len : Nat)
    (cur : List Nat) : (applyBlock bf1 start m len cur).length = cur.length := by
  unfold applyBlock
  induction (List.range m) generalizing cur with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (by simp)

private theorem list_getElem_of_eq {α : Type} {l1 l2 : List α} (heq : l1 = l2)
    {i : Nat} {h1 : i < l1.length} {h2 : i < l2.length} :
    l1[i]'h1 = l2[i]'h2 := by
  subst heq; rfl

private theorem list_getElem_idx_eq {α : Type} (l : List α) {a b : Nat}
    {ha : a < l.length} {hb : b < l.length} (h : a = b) :
    l[a]'ha = l[b]'hb := by
  subst h; rfl

private theorem applyBlock_spec (bf1 : Nat → Nat → Nat × Nat) (start len : Nat)
    (cur : List Nat) (hbound : start + 2 * len ≤ cur.length) :
    ∀ (m : Nat) (_hm : m ≤ len) (idx : Nat) (hidx : idx < cur.length),
      (applyBlock bf1 start m len cur)[idx]'(by rw [applyBlock_length]; exact hidx) =
        if _c1 : start ≤ idx ∧ idx < start + m then
          (bf1 (cur[idx]'hidx) (cur[idx + len]'(by omega))).1
        else if _c2 : start + len ≤ idx ∧ idx < start + len + m then
          (bf1 (cur[idx - len]'(by omega)) (cur[idx]'hidx)).2
        else cur[idx]'hidx
  | 0, _, _, _ => by unfold applyBlock; split_ifs <;> first | omega | rfl
  | m + 1, hm, idx, hidx => by
    have hget_m := applyBlock_spec bf1 start len cur hbound m (by omega)
    have hlen_m := applyBlock_length bf1 start m len cur
    set xs := applyBlock bf1 start m len cur
    have hj_lt : start + m < cur.length := by omega
    have hjl_lt : start + m + len < cur.length := by omega
    have hxs_j : xs.getD (start + m) 0 = cur[start + m]'hj_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        hget_m (start + m) hj_lt]; split_ifs <;> omega
    have hxs_jl : xs.getD (start + m + len) 0 = cur[start + m + len]'hjl_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        hget_m (start + m + len) hjl_lt]; split_ifs <;> omega
    have hstep : applyBlock bf1 start (m + 1) len cur =
        (xs.set (start + m) (bf1 (cur[start + m]'hj_lt) (cur[start + m + len]'hjl_lt)).1).set
          (start + m + len) (bf1 (cur[start + m]'hj_lt) (cur[start + m + len]'hjl_lt)).2 := by
      unfold applyBlock
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (xs.set (start + m) (bf1 (xs.getD (start + m) 0) (xs.getD (start + m + len) 0)).1).set
        (start + m + len) (bf1 (xs.getD (start + m) 0) (xs.getD (start + m + len) 0)).2 = _
      rw [hxs_j, hxs_jl]
    rw [list_getElem_of_eq hstep (h2 := by simp [hlen_m, hidx])]; simp only [List.getElem_set]
    by_cases hhi : start + m + len = idx
    · simp only [hhi, ↓reduceIte]; split_ifs <;> try omega
      rw [list_getElem_idx_eq cur (a := start + m) (b := idx - len) (by omega)]
    · simp only [hhi, ↓reduceIte]
      by_cases hlo : start + m = idx
      · simp only [hlo, ↓reduceIte]; split_ifs <;> first | rfl | omega
      · simp only [hlo, ↓reduceIte]
        rw [show xs[idx]'(by rw [hlen_m]; exact hidx) = _ from hget_m idx hidx]
        split_ifs <;> first | rfl | omega

private theorem applyBlock_split (bf1 : Nat → Nat → Nat × Nat) (len : Nat)
    (pre lo hi post : List Nat) (hlo : lo.length = len) (hhi : hi.length = len) :
    applyBlock bf1 pre.length len len (pre ++ (lo ++ hi) ++ post) =
      pre ++ (List.zipWith (fun a b => (bf1 a b).1) lo hi ++
              List.zipWith (fun a b => (bf1 a b).2) lo hi) ++ post := by
  set cur := pre ++ (lo ++ hi) ++ post
  have hcur_len : cur.length = pre.length + 2 * len + post.length := by
    simp only [cur, List.length_append, hlo, hhi]; omega
  have hlen_res := applyBlock_length bf1 pre.length len len cur
  have hget_res := applyBlock_spec bf1 pre.length len cur (by omega) len (Nat.le_refl len)
  set outLo := List.zipWith (fun a b => (bf1 a b).1) lo hi
  set outHi := List.zipWith (fun a b => (bf1 a b).2) lo hi
  have houtLo : outLo.length = len := by simp [outLo, hlo, hhi]
  have houtHi : outHi.length = len := by simp [outHi, hlo, hhi]
  have hcur_lo : ∀ j (hj : j < len), cur[pre.length + j]'(by omega) = lo[j]'(by omega) := fun j hj => by
    rw [List.getElem_append_left (by list_solve), List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]; congr 1; omega
  have hcur_hi : ∀ j (hj : j < len), cur[pre.length + len + j]'(by omega) = hi[j]'(by omega) := fun j hj => by
    rw [List.getElem_append_left (by list_solve), List.getElem_append_right (by omega),
      List.getElem_append_right (by omega)]; congr 1; omega
  apply List.ext_getElem (hlen_res.trans (by simp [hcur_len, houtLo, houtHi]; omega))
  intro idx h1 _; rw [hget_res idx (hlen_res ▸ h1)]; split_ifs with c1 c2
  · have h1' := hcur_lo (idx - pre.length) (by omega)
    have h2' := hcur_hi (idx - pre.length) (by omega)
    simp only [show pre.length + (idx - pre.length) = idx by omega,
      show pre.length + len + (idx - pre.length) = idx + len by omega] at h1' h2'
    rw [h1', h2', List.getElem_append_left (by list_solve), List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]; simp only [outLo, List.getElem_zipWith]
  · have h1' := hcur_lo (idx - pre.length - len) (by omega)
    have h2' := hcur_hi (idx - pre.length - len) (by omega)
    simp only [show pre.length + (idx - pre.length - len) = idx - len by omega,
      show pre.length + len + (idx - pre.length - len) = idx by omega] at h1' h2'
    rw [h1', h2', List.getElem_append_left (by list_solve), List.getElem_append_right (by omega),
      List.getElem_append_right (by omega)]; simp only [outHi, houtLo, List.getElem_zipWith]
  · by_cases hp : idx < pre.length
    · rw [List.getElem_append_left (by list_solve), List.getElem_append_left hp,
        List.getElem_append_left (by list_solve), List.getElem_append_left hp]
    · rw [List.getElem_append_right (by list_solve), List.getElem_append_right (by list_solve)]
      congr 1; simp [hlo, hhi, houtLo, houtHi]

private theorem list_range_add (m n : Nat) :
    List.range (m + n) = List.range m ++ (List.range n).map (· + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc]
    simp [Nat.add_comm]

private theorem nttStageTree_foldl_gen (bf : Nat → PTree → PTree → PTree × PTree)
    (sc : Nat → Nat → Nat → Nat × Nat) (leftK rightK kStep : Nat → Nat)
    (kInit kEnd : Nat → Nat → Nat) (Inv : Nat → Nat → Prop)
    (hbf : ∀ z {h : Nat} {l r : PTree}, l.IsDepth h → r.IsDepth h →
      (bf z l r).1.IsDepth h ∧ (bf z l r).2.IsDepth h ∧
      (bf z l r).1.toList = List.zipWith (fun a b => (sc z a b).1) l.toList r.toList ∧
      (bf z l r).2.toList = List.zipWith (fun a b => (sc z a b).2) l.toList r.toList)
    (h0_init : ∀ k, Inv 0 k → kInit 0 k = k)
    (h0_lt : ∀ k, Inv 0 k → k < 128)
    (h0_end : ∀ k, Inv 0 k → kStep k = kEnd 0 k)
    (hs_l : ∀ lvl k, Inv (lvl + 1) k → Inv lvl (leftK k))
    (hs_r : ∀ lvl k, Inv (lvl + 1) k → Inv lvl (rightK k))
    (hs_init : ∀ lvl k, Inv (lvl + 1) k → kInit (lvl + 1) k = kInit lvl (leftK k))
    (hs_mid : ∀ lvl k, Inv (lvl + 1) k → kEnd lvl (leftK k) = kInit lvl (rightK k))
    (hs_end : ∀ lvl k, Inv (lvl + 1) k → kEnd lvl (rightK k) = kEnd (lvl + 1) k)
    (h : Nat) :
    ∀ (lvl preBlocks k : Nat) (pre post : List Nat) (t : PTree),
      t.IsDepth ((h + 1) + lvl) → pre.length = preBlocks * (2 * 2 ^ h) → Inv lvl k →
      ((List.range (2 ^ lvl)).map (· + preBlocks)).foldl
        (fun (acc : List Nat × Nat) blk =>
          (applyBlock (sc (fipsZetas.getD acc.2 0)) (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) acc.1,
           kStep acc.2))
        (pre ++ t.toList ++ post, kInit lvl k) =
      (pre ++ (nttStageTree bf fastZeta leftK rightK lvl k t).toList ++ post, kEnd lvl k)
  | 0, preBlocks, k, pre, post, .node l r, .node hl hr, hpre, hinv => by
    simp only [Nat.pow_zero, List.range_one, List.map_cons, List.map_nil,
      Nat.zero_add, List.foldl_cons, List.foldl_nil, nttStageTree, h0_init k hinv, h0_end k hinv]
    have hres := hbf (fastZeta k) hl hr
    rcases heq : bf (fastZeta k) l r with ⟨l', r'⟩; rw [heq] at hres; dsimp only at hres ⊢
    rw [show preBlocks * 2 * 2 ^ h = pre.length by rw [hpre, Nat.mul_assoc],
      (fastZeta_eq (h0_lt k hinv)).symm, PTree.toList_node, PTree.toList_node,
      applyBlock_split _ (2 ^ h) pre l.toList r.toList post (PTree.toList_length hl)
        (PTree.toList_length hr), ← hres.2.2.1, ← hres.2.2.2]
  | lvl + 1, preBlocks, k, pre, post, .node l r, .node hl hr, hpre, hinv => by
    have hpow : 2 ^ (lvl + 1) = 2 ^ lvl + 2 ^ lvl := by rw [Nat.pow_succ]; omega
    rw [hpow, list_range_add, List.map_append, List.foldl_append, List.map_map,
      show ((· + preBlocks) ∘ (· + 2 ^ lvl)) = (· + (preBlocks + 2 ^ lvl)) by funext x; dsimp; omega,
      show pre ++ (PTree.node l r).toList ++ post = pre ++ l.toList ++ (r.toList ++ post) by
        rw [PTree.toList_node]; simp [List.append_assoc],
      hs_init lvl k hinv]
    rw [nttStageTree_foldl_gen bf sc leftK rightK kStep kInit kEnd Inv hbf
      h0_init h0_lt h0_end hs_l hs_r hs_init hs_mid hs_end h
      lvl preBlocks (leftK k) pre (r.toList ++ post) l hl hpre (hs_l lvl k hinv)]
    set l' := nttStageTree bf fastZeta leftK rightK lvl (leftK k) l
    have hl'_depth : l'.IsDepth ((h + 1) + lvl) :=
      nttStageTree_isDepth bf fastZeta leftK rightK
        (fun z {_} {_ _} hl hr => ⟨(hbf z hl hr).1, (hbf z hl hr).2.1⟩) lvl (leftK k) h hl
    have hpre2 : (pre ++ l'.toList).length = (preBlocks + 2 ^ lvl) * (2 * 2 ^ h) := by
      rw [List.length_append, hpre, PTree.toList_length hl'_depth, Nat.pow_add, Nat.pow_succ,
        Nat.add_mul, Nat.mul_comm (2 ^ h) 2, Nat.mul_comm (2 * 2 ^ h) (2 ^ lvl)]
    rw [show pre ++ l'.toList ++ (r.toList ++ post) = (pre ++ l'.toList) ++ r.toList ++ post by
        simp [List.append_assoc], hs_mid lvl k hinv]
    rw [nttStageTree_foldl_gen bf sc leftK rightK kStep kInit kEnd Inv hbf
      h0_init h0_lt h0_end hs_l hs_r hs_init hs_mid hs_end h
      lvl (preBlocks + 2 ^ lvl) (rightK k) (pre ++ l'.toList) post r hr hpre2 (hs_r lvl k hinv)]
    simp only [nttStageTree, PTree.toList_node, List.append_assoc, hs_end lvl k hinv, l']

private theorem nttStageTree_fwd_foldl (h lvl preBlocks k : Nat) (pre post : List Nat) (t : PTree)
    (ht : t.IsDepth ((h + 1) + lvl)) (hpre : pre.length = preBlocks * (2 * 2 ^ h))
    (hkbound : 2 ^ lvl * k + 2 ^ lvl ≤ 128) :
    ((List.range (2 ^ lvl)).map (· + preBlocks)).foldl
      (fun (acc : List Nat × Nat) blk =>
        (applyBlock (nttBfScalar (fipsZetas.getD acc.2 0)) (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) acc.1,
         acc.2 + 1))
      (pre ++ t.toList ++ post, 2 ^ lvl * k) =
    (pre ++ (nttStageTree butterfly fastZeta (2 * ·) (2 * · + 1) lvl k t).toList ++ post,
     2 ^ lvl * k + 2 ^ lvl) :=
  nttStageTree_foldl_gen butterfly nttBfScalar (2 * ·) (2 * · + 1) (· + 1)
    (fun l k => 2 ^ l * k) (fun l k => 2 ^ l * k + 2 ^ l) (fun l k => 2 ^ l * k + 2 ^ l ≤ 128)
    (fun z => butterfly_spec z)
    (fun _ _ => Nat.one_mul _) (fun _ hk => by simp at hk; omega) (fun _ _ => by simp)
    (fun l k hk => by
      have h1 : 2 ^ (l + 1) * k = 2 ^ l * (2 * k) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 k]
      rw [h1, Nat.pow_succ] at hk; omega)
    (fun l k hk => by
      have h1 : 2 ^ (l + 1) * k = 2 ^ l * (2 * k) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 k]
      rw [h1, Nat.pow_succ] at hk; rw [Nat.mul_add, Nat.mul_one]; omega)
    (fun l k _ => by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 k])
    (fun l k _ => by rw [Nat.mul_add, Nat.mul_one])
    (fun l k _ => by rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm 2 k]; omega)
    h lvl preBlocks k pre post t ht hpre hkbound

private theorem nttStageTree_inv_foldl (h lvl preBlocks k : Nat) (pre post : List Nat) (t : PTree)
    (ht : t.IsDepth ((h + 1) + lvl)) (hpre : pre.length = preBlocks * (2 * 2 ^ h))
    (hkpos : 1 ≤ k) (hkbound : 2 ^ lvl * (k + 1) ≤ 128) :
    ((List.range (2 ^ lvl)).map (· + preBlocks)).foldl
      (fun (acc : List Nat × Nat) blk =>
        (applyBlock (invNttBfScalar (fipsZetas.getD acc.2 0)) (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) acc.1,
         acc.2 - 1))
      (pre ++ t.toList ++ post, 2 ^ lvl * (k + 1) - 1) =
    (pre ++ (nttStageTree invButterfly fastZeta (2 * · + 1) (2 * ·) lvl k t).toList ++ post,
     2 ^ lvl * k - 1) :=
  nttStageTree_foldl_gen invButterfly invNttBfScalar (2 * · + 1) (2 * ·) (· - 1)
    (fun l k => 2 ^ l * (k + 1) - 1) (fun l k => 2 ^ l * k - 1)
    (fun l k => 1 ≤ k ∧ 2 ^ l * (k + 1) ≤ 128)
    (fun z => invButterfly_spec z)
    (fun _ _ => by simp) (fun _ hk => by simp at hk; omega) (fun _ _ => by simp)
    (fun l k hk => ⟨by omega, by
      have h1 : 2 ^ (l + 1) * (k + 1) = 2 ^ l * (2 * k + 1 + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]; congr 1
      rw [← h1]; exact hk.2⟩)
    (fun l k hk => ⟨by omega, by
      have h1 : 2 ^ l * (2 * k + 1) ≤ 2 ^ (l + 1) * (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      omega⟩)
    (fun l k _ => by
      congr 1; rw [Nat.pow_succ, Nat.mul_assoc]; congr 1)
    (fun _ _ _ => rfl)
    (fun l k _ => by congr 1; rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 k])
    h lvl preBlocks k pre post t ht hpre ⟨hkpos, hkbound⟩

private theorem foldl_arrayMk {α : Type} (l : List α) (g : List Nat → α → List Nat) (xs : List Nat) :
    l.foldl (fun (a : Poly) x => Array.mk (g a.toList x)) (Array.mk xs) =
      Array.mk (l.foldl g xs) := by
  induction l generalizing xs with
  | nil => rfl
  | cons x xs' ih => exact ih (g xs x)

private theorem foldl_arrayMk_pair {α : Type} (l : List α)
    (g1 : List Nat → Nat → α → List Nat) (g2 : Nat → α → Nat)
    (xs : List Nat) (k : Nat) :
    l.foldl (fun (ak : Poly × Nat) x =>
      (Array.mk (g1 ak.1.toList ak.2 x), g2 ak.2 x)) (Array.mk xs, k) =
      let r := l.foldl (fun (acc : List Nat × Nat) x => (g1 acc.1 acc.2 x, g2 acc.2 x)) (xs, k)
      (Array.mk r.1, r.2) := by
  induction l generalizing xs k with
  | nil => rfl
  | cons x xs' ih => exact ih (g1 xs k x) (g2 k x)

private theorem array_getD_eq_list_getD (xs : List Nat) (i : Nat) :
    (Array.mk xs).getD i 0 = xs.getD i 0 := by
  by_cases h : i < xs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]

private theorem array_getD_eq_toList_getD (arr : Poly) (i : Nat) :
    arr.getD i 0 = arr.toList.getD i 0 := by
  rcases arr with ⟨xs⟩
  exact array_getD_eq_list_getD xs i

private theorem array_set!_eq_list_set (xs : List Nat) (i v : Nat) :
    (Array.mk xs).set! i v = Array.mk (xs.set i v) := by
  by_cases h : i < xs.length
  · simp [Array.set!, Array.setIfInBounds, h]
  · simp [Array.set!, Array.setIfInBounds, h, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

private theorem array_set!_eq_mk_set (arr : Poly) (i v : Nat) :
    arr.set! i v = Array.mk (arr.toList.set i v) := by
  rcases arr with ⟨xs⟩
  exact array_set!_eq_list_set xs i v

private theorem nblocks_eq {lvl h : Nat} (hsum : (h + 1) + lvl = 8) :
    256 / (2 * 2 ^ h) = 2 ^ lvl := by
  have h256 : 256 = 2 ^ ((h + 1) + lvl) := by rw [hsum]
  rw [h256, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ h) 2]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (Nat.two_pow_pos h))

private theorem stage_inner_eq (sc : Nat → Nat → Nat × Nat) (h blk : Nat) (ys : List Nat) :
    (List.range (2 ^ h)).foldl (fun (arr : Poly) off =>
      let j := blk * 2 * 2 ^ h + off
      let p := sc (arr.getD j 0) (arr.getD (j + 2 ^ h) 0)
      (arr.set! j p.1).set! (j + 2 ^ h) p.2) (Array.mk ys) =
    Array.mk (applyBlock sc (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) ys) := by
  have hfn :
      (fun (arr : Poly) (off : Nat) =>
        let j := blk * 2 * 2 ^ h + off
        let p := sc (arr.getD j 0) (arr.getD (j + 2 ^ h) 0)
        (arr.set! j p.1).set! (j + 2 ^ h) p.2) =
      (fun (arr : Poly) (off : Nat) =>
        let j := blk * 2 * 2 ^ h + off
        let p := sc (arr.toList.getD j 0) (arr.toList.getD (j + 2 ^ h) 0)
        Array.mk ((arr.toList.set j p.1).set (j + 2 ^ h) p.2)) := by
    funext arr off; simp only [array_getD_eq_toList_getD, array_set!_eq_mk_set]
  rw [hfn]
  exact foldl_arrayMk (List.range (2 ^ h))
    (fun arr off =>
      let j := blk * 2 * 2 ^ h + off
      let p := sc (arr.getD j 0) (arr.getD (j + 2 ^ h) 0)
      (arr.set j p.1).set (j + 2 ^ h) p.2) ys

private theorem nttStage_eq_tree (lvl h : Nat) (hsum : (h + 1) + lvl = 8)
    {t : PTree} (ht : t.IsDepth 8) (hle : lvl ≤ 6 := by decide) :
    nttStage (2 ^ h) (2 ^ lvl) t.toPoly =
      ((nttStageTree butterfly fastZeta (2 * ·) (2 * · + 1) lvl 1 t).toPoly, 2 ^ (lvl + 1)) := by
  have hkbound : 2 ^ lvl * 1 + 2 ^ lvl ≤ 128 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hle; omega
  have hfold := nttStageTree_fwd_foldl h lvl 0 1 [] [] t (hsum.symm ▸ ht) (by simp) hkbound
  simp only [Nat.mul_one, List.nil_append, List.append_nil,
    show List.map (· + 0) (List.range (2 ^ lvl)) = List.range (2 ^ lvl) by simp] at hfold
  unfold nttStage PTree.toPoly; dsimp only; rw [nblocks_eq hsum]
  have dinner :
      (fun ((cur, k) : Poly × Nat) (blk : Nat) =>
        let start := blk * 2 * 2 ^ h; let zeta := fipsZetas.getD k 0
        ((List.range (2 ^ h)).foldl (fun arr off =>
          let j := start + off; let fj := arr.getD j 0; let fjl := arr.getD (j + 2 ^ h) 0
          let t := (zeta * fjl) % mlkemQ
          (arr.set! j ((fj + t) % mlkemQ)).set! (j + 2 ^ h) ((fj + mlkemQ - t) % mlkemQ)) cur,
         k + 1)) =
      (fun (ak : Poly × Nat) (blk : Nat) =>
        (Array.mk (applyBlock (nttBfScalar (fipsZetas.getD ak.2 0)) (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) ak.1.toList),
         ak.2 + 1)) := by
    funext ⟨⟨ys⟩, k⟩ blk; exact Prod.ext (stage_inner_eq (nttBfScalar (fipsZetas.getD k 0)) h blk ys) rfl
  rw [dinner, foldl_arrayMk_pair (List.range (2 ^ lvl))
    (fun ys k blk => applyBlock (nttBfScalar (fipsZetas.getD k 0)) (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) ys)
    (fun k _ => k + 1)]
  dsimp only; rw [hfold]
  congr 1; rw [Nat.pow_succ]; omega

private theorem invNttStage_eq_tree (lvl h : Nat) (hsum : (h + 1) + lvl = 8)
    {t : PTree} (ht : t.IsDepth 8) (hle : lvl ≤ 6 := by decide) :
    invNttStage (2 ^ h) (2 ^ (lvl + 1) - 1) t.toPoly =
      ((nttStageTree invButterfly fastZeta (2 * · + 1) (2 * ·) lvl 1 t).toPoly, 2 ^ lvl - 1) := by
  have hkbound : 2 ^ lvl * (1 + 1) ≤ 128 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hle; omega
  have hfold := nttStageTree_inv_foldl h lvl 0 1 [] [] t (hsum.symm ▸ ht) (by simp) (Nat.le_refl 1) hkbound
  simp only [Nat.mul_one, List.nil_append, List.append_nil,
    show List.map (· + 0) (List.range (2 ^ lvl)) = List.range (2 ^ lvl) by simp] at hfold
  unfold invNttStage PTree.toPoly; dsimp only; rw [nblocks_eq hsum, Nat.pow_succ]
  have dinner :
      (fun ((cur, k) : Poly × Nat) (blk : Nat) =>
        let start := blk * 2 * 2 ^ h; let zeta := fipsZetas.getD k 0
        ((List.range (2 ^ h)).foldl (fun arr off =>
          let j := start + off; let t := arr.getD j 0; let fjl := arr.getD (j + 2 ^ h) 0
          (arr.set! j ((t + fjl) % mlkemQ)).set! (j + 2 ^ h) ((zeta * (fjl + mlkemQ - t)) % mlkemQ)) cur,
         k - 1)) =
      (fun (ak : Poly × Nat) (blk : Nat) =>
        (Array.mk (applyBlock (invNttBfScalar (fipsZetas.getD ak.2 0)) (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) ak.1.toList),
         ak.2 - 1)) := by
    funext ⟨⟨ys⟩, k⟩ blk; exact Prod.ext (stage_inner_eq (invNttBfScalar (fipsZetas.getD k 0)) h blk ys) rfl
  rw [dinner, foldl_arrayMk_pair (List.range (2 ^ lvl))
    (fun ys k blk => applyBlock (invNttBfScalar (fipsZetas.getD k 0)) (blk * 2 * 2 ^ h) (2 ^ h) (2 ^ h) ys)
    (fun k _ => k - 1)]
  dsimp only; rw [hfold]

/-! ## 4. Exact Equivalence Proofs: `fastPolyNtt_eq`, `fastPolyInvNtt_eq`, `fastPolyBaseMul_eq`, `fastVecDotNtt_eq` -/

private theorem fastNttWithTree_isDepth :
    ∀ (d k h : Nat) {t : PTree}, t.IsDepth (h + d) →
      (fastNttWithTree (mkZetaTree d k) t).IsDepth (h + d)
  | 0, _, _, _, ht => ht
  | d + 1, k, h, .node l r, .node hl hr => by
    unfold fastNttWithTree mkZetaTree
    dsimp only
    have hbf := butterfly_spec (fastZeta k) hl hr
    rcases heq : butterfly (fastZeta k) l r with ⟨l', r'⟩
    rw [heq] at hbf
    dsimp only at hbf ⊢
    exact .node (fastNttWithTree_isDepth d (2 * k) h hbf.1)
                (fastNttWithTree_isDepth d (2 * k + 1) h hbf.2.1)

theorem fastPolyNtt_isDepth {t : PTree} (ht : t.IsDepth 8) :
    (fastPolyNtt t).IsDepth 8 := by
  unfold fastPolyNtt
  rw [zetaTree_eq]
  exact fastNttWithTree_isDepth 7 1 1 ht

theorem fastPolyNtt_eq {t : PTree} (ht : t.IsDepth 8) :
    (fastPolyNtt t).toPoly = polyNtt t.toPoly := by
  unfold fastPolyNtt polyNtt
  rw [zetaTree_eq, fastNttWithTree_eq_stages 7 1 (h := 1) ht]
  have hd : ∀ (lvl h : Nat) (hsum : (h + 1) + lvl = 8) {u : PTree}, u.IsDepth 8 →
      (nttStageTree butterfly fastZeta (2 * ·) (2 * · + 1) lvl 1 u).IsDepth 8 :=
    fun lvl h hsum u hu => hsum ▸ nttStageTree_isDepth butterfly fastZeta _ _
      (fun z {_} {_ _} hl hr => ⟨(butterfly_spec z hl hr).1, (butterfly_spec z hl hr).2.1⟩)
      lvl 1 h (hsum.symm ▸ hu)
  have ht1 := hd 0 7 rfl ht; have ht2 := hd 1 6 rfl ht1; have ht3 := hd 2 5 rfl ht2
  have ht4 := hd 3 4 rfl ht3; have ht5 := hd 4 3 rfl ht4; have ht6 := hd 5 2 rfl ht5
  dsimp only [applyStages]
  rw [nttStage_eq_tree 0 7 rfl ht]; dsimp only
  rw [nttStage_eq_tree 1 6 rfl ht1]; dsimp only
  rw [nttStage_eq_tree 2 5 rfl ht2]; dsimp only
  rw [nttStage_eq_tree 3 4 rfl ht3]; dsimp only
  rw [nttStage_eq_tree 4 3 rfl ht4]; dsimp only
  rw [nttStage_eq_tree 5 2 rfl ht5]; dsimp only
  rw [nttStage_eq_tree 6 1 rfl ht6]; rfl

private theorem poly_wrap_eq (fastF : PTree → PTree) (specF : Poly → Poly)
    (heq : ∀ {t : PTree}, t.IsDepth 8 → (fastF t).toPoly = specF t.toPoly) (f : Poly) :
    (if f.toList.length == 256 then (fastF (PTree.ofPoly f)).toPoly else specF f) = specF f := by
  cases hf : f.toList.length == 256
  · rfl
  · simp only [↓reduceIte, heq (PTree.ofPoly_isDepth f), PTree.toPoly_ofPoly (beq_iff_eq.mp hf)]

theorem fastPolyNttPoly_eq (f : Poly) : fastPolyNttPoly f = polyNtt f :=
  poly_wrap_eq fastPolyNtt polyNtt fastPolyNtt_eq f

private theorem fastInvNttWithTree_isDepth :
    ∀ (d k h : Nat) {t : PTree}, t.IsDepth (h + d) →
      (fastInvNttWithTree (mkZetaTree d k) t).IsDepth (h + d)
  | 0, _, _, _, ht => ht
  | d + 1, k, h, .node l r, .node hl hr => by
    unfold fastInvNttWithTree mkZetaTree
    dsimp only
    have ihl := fastInvNttWithTree_isDepth d (2 * k + 1) h hl
    have ihr := fastInvNttWithTree_isDepth d (2 * k) h hr
    have hbf := invButterfly_spec (fastZeta k) ihl ihr
    rcases heq : invButterfly (fastZeta k) _ _ with ⟨l', r'⟩
    rw [heq] at hbf
    dsimp only at hbf ⊢
    exact .node hbf.1 hbf.2.1

private theorem mkZetaTree_7_1 :
    mkZetaTree 7 1 = .node 1729 (mkZetaTree 6 2) (mkZetaTree 6 3) := rfl

theorem fastPolyInvNtt_isDepth {t : PTree} (ht : t.IsDepth 8) :
    (fastPolyInvNtt t).IsDepth 8 := by
  cases ht with
  | node hl hr =>
    unfold fastPolyInvNtt
    rw [zetaTree_eq, mkZetaTree_7_1]
    unfold fastInvNttTop
    dsimp only
    have ihl := fastInvNttWithTree_isDepth 6 3 1 hl
    have ihr := fastInvNttWithTree_isDepth 6 2 1 hr
    have hbf := invButterflyScaleTop_spec ihl ihr
    rcases heq : invButterflyScaleTop _ _ with ⟨l', r'⟩
    rw [heq] at hbf
    dsimp only at hbf ⊢
    exact .node hbf.1 hbf.2.1

private theorem array_map_mk_ntt {α β : Type} (f : α → β) (xs : List α) :
    Array.mk (xs.map f) = (Array.mk xs).map f := by
  apply Array.ext
  · simp
  · intro i _ _; simp

theorem fastPolyInvNtt_eq {t : PTree} (ht : t.IsDepth 8) :
    (fastPolyInvNtt t).toPoly = polyInvNtt t.toPoly := by
  have htop : (fastPolyInvNtt t).toPoly =
      (fastInvNttWithTree (mkZetaTree 7 1) t).toPoly.map (fun c => (c * 3303) % mlkemQ) := by
    cases ht with
    | @node _ l r hl hr =>
      unfold fastPolyInvNtt; rw [zetaTree_eq, mkZetaTree_7_1]
      dsimp only [fastInvNttTop, fastInvNttWithTree]
      have hbf := invButterflyScaleTop_spec (fastInvNttWithTree_isDepth 6 3 1 hl)
        (fastInvNttWithTree_isDepth 6 2 1 hr)
      rcases hs : invButterflyScaleTop _ _ with ⟨a, b⟩; rcases hu : invButterfly 1729 _ _ with ⟨u, v⟩
      rw [hs, hu] at hbf; dsimp only at hbf ⊢; unfold PTree.toPoly
      rw [PTree.toList_node, PTree.toList_node, hbf.2.2.1, hbf.2.2.2, ← List.map_append,
        array_map_mk_ntt]
  rw [htop, fastInvNttWithTree_eq_stages 7 1 (h := 1) ht]
  have hd : ∀ (lvl h : Nat) (hsum : (h + 1) + lvl = 8) {u : PTree}, u.IsDepth 8 →
      (nttStageTree invButterfly fastZeta (2 * · + 1) (2 * ·) lvl 1 u).IsDepth 8 :=
    fun lvl h hsum u hu => hsum ▸ nttStageTree_isDepth invButterfly fastZeta _ _
      (fun z {_} {_ _} hl hr => ⟨(invButterfly_spec z hl hr).1, (invButterfly_spec z hl hr).2.1⟩)
      lvl 1 h (hsum.symm ▸ hu)
  have ht1 := hd 6 1 rfl ht; have ht2 := hd 5 2 rfl ht1; have ht3 := hd 4 3 rfl ht2
  have ht4 := hd 3 4 rfl ht3; have ht5 := hd 2 5 rfl ht4; have ht6 := hd 1 6 rfl ht5
  unfold polyInvNtt; dsimp only [applyStages]
  rw [invNttStage_eq_tree 6 1 rfl ht]; dsimp only
  rw [invNttStage_eq_tree 5 2 rfl ht1]; dsimp only
  rw [invNttStage_eq_tree 4 3 rfl ht2]; dsimp only
  rw [invNttStage_eq_tree 3 4 rfl ht3]; dsimp only
  rw [invNttStage_eq_tree 2 5 rfl ht4]; dsimp only
  rw [invNttStage_eq_tree 1 6 rfl ht5]; dsimp only
  rw [invNttStage_eq_tree 0 7 rfl ht6]; rfl

theorem fastPolyInvNttPoly_eq (f : Poly) : fastPolyInvNttPoly f = polyInvNtt f :=
  poly_wrap_eq fastPolyInvNtt polyInvNtt fastPolyInvNtt_eq f

/-! ### `fastPolyBaseMul` Equivalence (`MultiplyNTTs`) -/

private theorem fastBaseMulWithTree_isDepth :
    ∀ (d p : Nat) {f g : PTree}, f.IsDepth (d + 1) → g.IsDepth (d + 1) →
      (fastBaseMulWithTree (mkGammaTree d p) f g).IsDepth (d + 1)
  | 0, p, .node (.leaf a0) (.leaf a1), .node (.leaf b0) (.leaf b1),
      .node (.leaf _) (.leaf _), .node (.leaf _) (.leaf _) => by
    unfold fastBaseMulWithTree mkGammaTree
    dsimp only
    rw [forceNat_eq, forceNat_eq]
    exact .node (.leaf _) (.leaf _)
  | d + 1, p, .node l1 r1, .node l2 r2, .node hl1 hr1, .node hl2 hr2 =>
    .node (fastBaseMulWithTree_isDepth d (2 * p) hl1 hl2)
          (fastBaseMulWithTree_isDepth d (2 * p + 1) hr1 hr2)

theorem fastPolyBaseMul_isDepth {f g : PTree} (hf : f.IsDepth 8) (hg : g.IsDepth 8) :
    (fastPolyBaseMul f g).IsDepth 8 := by
  unfold fastPolyBaseMul
  rw [gammaTree_eq]
  exact fastBaseMulWithTree_isDepth 7 0 hf hg

private theorem fastBaseMulWithTree_getElem :
    ∀ (d p : Nat) {f g : PTree} (hf : f.IsDepth (d + 1)) (hg : g.IsDepth (d + 1))
      {idx : Nat} (hidx : idx < 2 ^ (d + 1)),
      p * 2 ^ d + idx / 2 < 128 →
      (fastBaseMulWithTree (mkGammaTree d p) f g).toList[idx]'(by
        rw [PTree.toList_length (fastBaseMulWithTree_isDepth d p hf hg)]; exact hidx) =
      let q := p * 2 ^ d + idx / 2
      let a0 := f.toList.getD (2 * (idx / 2)) 0
      let a1 := f.toList.getD (2 * (idx / 2) + 1) 0
      let b0 := g.toList.getD (2 * (idx / 2)) 0
      let b1 := g.toList.getD (2 * (idx / 2) + 1) 0
      let baseZeta := fipsZetas.getD (64 + q / 2) 0
      let gamma := if q % 2 == 0 then baseZeta else (mlkemQ - baseZeta) % mlkemQ
      if idx % 2 == 0 then
        (a0 * b0 + ((a1 * b1) % mlkemQ) * gamma) % mlkemQ
      else
        (a0 * b1 + a1 * b0) % mlkemQ
  | 0, p, .node (.leaf a0) (.leaf a1), .node (.leaf b0) (.leaf b1),
      .node (.leaf _) (.leaf _), .node (.leaf _) (.leaf _), idx, hidx, hp => by
    simp only [Nat.pow_zero, Nat.mul_one] at hp ⊢
    rcases idx with _ | _ | idx
    · simp only [fastBaseMulWithTree, mkGammaTree, forceNat_eq, PTree.toList_node, PTree.toList_leaf,
        List.singleton_append, List.getElem_cons_zero, Nat.zero_div, Nat.add_zero, Nat.mul_zero,
        List.getD_cons_zero, List.getD_cons_succ, Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
      rw [fastGamma_eq (by omega)]
    · simp only [fastBaseMulWithTree, mkGammaTree, forceNat_eq, PTree.toList_node, PTree.toList_leaf,
        List.singleton_append, List.getElem_cons_succ, List.getElem_cons_zero, Nat.zero_add,
        Nat.reduceDiv, Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ,
        Nat.reduceMod, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, mlkemQ]
    · exfalso; simp at hidx; omega
  | d + 1, p, .node l1 r1, .node l2 r2, .node hl1 hr1, .node hl2 hr2, idx, hidx, hp => by
    unfold fastBaseMulWithTree mkGammaTree
    simp only [PTree.toList_node]
    have hllen := PTree.toList_length (fastBaseMulWithTree_isDepth d (2 * p) hl1 hl2)
    have hfl1 := PTree.toList_length hl1
    have hgl2 := PTree.toList_length hl2
    have hpow : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by
      rw [Nat.add_right_comm, Nat.pow_succ]; omega
    have hpow1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlt : idx < 2 ^ (d + 1)
    · rw [List.getElem_append_left (by omega)]
      have hq : 2 * p * 2 ^ d + idx / 2 = p * 2 ^ (d + 1) + idx / 2 := by
        rw [hpow1, ← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
      rw [fastBaseMulWithTree_getElem d (2 * p) hl1 hl2 hlt (by omega)]
      have hgetL : ∀ {a b : List Nat} {j : Nat}, j < a.length → (a ++ b).getD j 0 = a.getD j 0 := by
        intro a b j hj
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hj]
      simp only [hq, hgetL (by omega : 2 * (idx / 2) < l1.toList.length),
        hgetL (by omega : 2 * (idx / 2) + 1 < l1.toList.length),
        hgetL (by omega : 2 * (idx / 2) < l2.toList.length),
        hgetL (by omega : 2 * (idx / 2) + 1 < l2.toList.length)]
    · have hge : (fastBaseMulWithTree (mkGammaTree d (2 * p)) l1 l2).toList.length ≤ idx := by
        omega
      have hsub : idx - 2 ^ (d + 1) < 2 ^ (d + 1) := by omega
      rw [List.getElem_append_right hge]
      simp only [hllen]
      have hdiv_sub : (idx - 2 * 2 ^ d) / 2 = idx / 2 - 2 ^ d := by
        have hle2 : 2 * 2 ^ d ≤ idx := by omega
        omega
      have hq : (2 * p + 1) * 2 ^ d + (idx - 2 ^ (d + 1)) / 2 = p * 2 ^ (d + 1) + idx / 2 := by
        have h2p : 2 * p * 2 ^ d = p * 2 ^ (d + 1) := by
          rw [hpow1, ← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
        rw [Nat.add_mul, Nat.one_mul, h2p, hpow1, hdiv_sub]
        have hge_d : 2 ^ d ≤ idx / 2 := by omega
        omega
      rw [fastBaseMulWithTree_getElem d (2 * p + 1) hr1 hr2 hsub (by omega)]
      have hgetR : ∀ {a b : List Nat} {j : Nat}, a.length ≤ j →
          (a ++ b).getD j 0 = b.getD (j - a.length) 0 := by
        intro a b j hj
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right hj]
      have hsub0 : 2 * (idx / 2) - 2 ^ (d + 1) = 2 * ((idx - 2 ^ (d + 1)) / 2) := by
        rw [hpow1] at hlt ⊢; omega
      have hsub1 : 2 * (idx / 2) + 1 - 2 ^ (d + 1) = 2 * ((idx - 2 ^ (d + 1)) / 2) + 1 := by
        rw [hpow1] at hlt ⊢; omega
      have hmod : (idx - 2 ^ (d + 1)) % 2 = idx % 2 := by
        rw [hpow1] at hlt ⊢; omega
      have hge0 : 2 ^ (d + 1) ≤ 2 * (idx / 2) := by rw [hpow1] at hlt ⊢; omega
      have hge1 : 2 ^ (d + 1) ≤ 2 * (idx / 2) + 1 := by omega
      simp only [hgetR (by rw [hfl1]; exact hge0), hgetR (by rw [hfl1]; exact hge1),
        hgetR (by rw [hgl2]; exact hge0), hgetR (by rw [hgl2]; exact hge1),
        hfl1, hgl2, hsub0, hsub1, hq, hmod]

theorem fastPolyBaseMul_eq {f g : PTree} (hf : f.IsDepth 8) (hg : g.IsDepth 8) :
    (fastPolyBaseMul f g).toPoly = polyNttMul f.toPoly g.toPoly := by
  unfold fastPolyBaseMul PTree.toPoly polyNttMul
  rw [gammaTree_eq]
  apply Array.ext
  · simp [PTree.toList_length (fastBaseMulWithTree_isDepth 7 0 hf hg)]
  · intro idx h1 h2
    have hidx : idx < 256 := by simpa using h2
    simp only [Array.getElem_ofFn, List.getElem_toArray]
    rw [fastBaseMulWithTree_getElem 7 0 hf hg hidx (by omega)]
    simp only [Nat.zero_mul, Nat.zero_add, array_getD_eq_list_getD]

theorem fastPolyBaseMulPoly_eq (f g : Poly) :
    (fastPolyBaseMul (PTree.ofPoly f) (PTree.ofPoly g)).toPoly = polyNttMul f g := by
  rw [fastPolyBaseMul_eq (PTree.ofPoly_isDepth f) (PTree.ofPoly_isDepth g)]
  have hget : ∀ (p : Poly) (j : Nat), j < 256 → (PTree.ofPoly p).toPoly.getD j 0 = p.getD j 0 := by
    intro p j hj
    rw [PTree.toPoly_getD (PTree.ofPoly_isDepth p) hj]
    unfold PTree.ofPoly
    rw [PTree.toList_ofList_getElem p.toList hj]
    rcases p with ⟨xs⟩
    exact (array_getD_eq_list_getD xs j).symm
  unfold polyNttMul
  apply Array.ext
  · simp
  · intro idx _ h2
    have hidx : idx < 256 := by simpa using h2
    have hj0 : 2 * (idx / 2) < 256 := by omega
    have hj1 : 2 * (idx / 2) + 1 < 256 := by omega
    simp only [Array.getElem_ofFn, hget f _ hj0, hget f _ hj1, hget g _ hj0, hget g _ hj1]

/-! ### `fastVecDotNtt3`, `fastVecDotNtt4` Equivalence -/

private theorem polyAdd_zeroPoly_left (p : Poly) (hsz : p.size = 256)
    (hlt : ∀ i (hi : i < p.size), p[i]'hi < mlkemQ) :
    polyAdd zeroPoly p = p := by
  unfold polyAdd zeroPoly; apply Array.ext
  · simp [hsz]
  · intro i _ h2
    have h0 : (Array.replicate 256 0).getD i 0 = 0 := by simp [Array.getD, show i < 256 by omega]
    have hp : p.getD i 0 = p[i]'h2 := by simp [Array.getD, h2]
    simp only [Array.getElem_ofFn, h0, hp, Nat.zero_add]
    exact Nat.mod_eq_of_lt (hlt i h2)

private theorem fastBaseMulWithTree_lt_q :
    ∀ (d p : Nat) {f g : PTree}, f.IsDepth (d + 1) → g.IsDepth (d + 1) →
      ∀ c ∈ (fastBaseMulWithTree (mkGammaTree d p) f g).toList, c < mlkemQ
  | 0, _, .node (.leaf _) (.leaf _), .node (.leaf _) (.leaf _),
      .node (.leaf _) (.leaf _), .node (.leaf _) (.leaf _), c, hc => by
    simp only [fastBaseMulWithTree, mkGammaTree, forceNat_eq, PTree.toList_node, PTree.toList_leaf,
      List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact Nat.mod_lt _ (by decide)
  | d + 1, p, .node _ _, .node _ _, .node hl1 hr1, .node hl2 hr2, c, hc => by
    simp only [fastBaseMulWithTree, mkGammaTree, PTree.toList_node, List.mem_append] at hc
    exact hc.elim (fastBaseMulWithTree_lt_q d (2 * p) hl1 hl2 c)
      (fastBaseMulWithTree_lt_q d (2 * p + 1) hr1 hr2 c)

private theorem polyAdd_zeroPoly_fastBaseMul {f g : PTree} (hf : f.IsDepth 8) (hg : g.IsDepth 8) :
    polyAdd zeroPoly (fastPolyBaseMul f g).toPoly = (fastPolyBaseMul f g).toPoly :=
  polyAdd_zeroPoly_left _ (PTree.toPoly_size (fastPolyBaseMul_isDepth hf hg)) fun i hi => by
    set x := (fastPolyBaseMul f g).toPoly[i]'hi
    have hmem : x ∈ (fastPolyBaseMul f g).toList := Array.mem_def.mp (Array.getElem_mem hi)
    unfold fastPolyBaseMul at hmem; rw [gammaTree_eq] at hmem
    exact fastBaseMulWithTree_lt_q 7 0 hf hg x hmem

private theorem polyAdd_assoc (a b c : Poly) :
    polyAdd (polyAdd a b) c = polyAdd a (polyAdd b c) := by
  unfold polyAdd; apply Array.ext; · simp
  · intro i _ h2; have hi : i < 256 := by simpa using h2
    have hget : ∀ (x y : Poly),
        (Array.ofFn (n := 256) fun ⟨j, _⟩ => (x.getD j 0 + y.getD j 0) % mlkemQ).getD i 0 =
          (x.getD i 0 + y.getD i 0) % mlkemQ := fun x y => by simp [Array.getD, hi]
    simp only [Array.getElem_ofFn, hget]
    rw [Nat.add_mod ((a.getD i 0 + b.getD i 0) % mlkemQ), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_assoc, Nat.add_mod (a.getD i 0) ((b.getD i 0 + c.getD i 0) % mlkemQ),
      Nat.mod_mod, ← Nat.add_mod]

theorem fastVecDotNtt3_isDepth {a0 a1 a2 b0 b1 b2 : PTree}
    (ha0 : a0.IsDepth 8) (ha1 : a1.IsDepth 8) (ha2 : a2.IsDepth 8)
    (hb0 : b0.IsDepth 8) (hb1 : b1.IsDepth 8) (hb2 : b2.IsDepth 8) :
    (fastVecDotNtt3 a0 a1 a2 b0 b1 b2).IsDepth 8 :=
  fastPolyAdd_isDepth
    (fastPolyAdd_isDepth (fastPolyBaseMul_isDepth ha0 hb0) (fastPolyBaseMul_isDepth ha1 hb1))
    (fastPolyBaseMul_isDepth ha2 hb2)

theorem fastVecDotNtt3_eq {a0 a1 a2 b0 b1 b2 : PTree}
    (ha0 : a0.IsDepth 8) (ha1 : a1.IsDepth 8) (ha2 : a2.IsDepth 8)
    (hb0 : b0.IsDepth 8) (hb1 : b1.IsDepth 8) (hb2 : b2.IsDepth 8) :
    (fastVecDotNtt3 a0 a1 a2 b0 b1 b2).toPoly =
      vecDotNtt 3 #[a0.toPoly, a1.toPoly, a2.toPoly] #[b0.toPoly, b1.toPoly, b2.toPoly] := by
  unfold fastVecDotNtt3 vecDotNtt
  have hp0 := fastPolyBaseMul_isDepth ha0 hb0; have hp1 := fastPolyBaseMul_isDepth ha1 hb1
  have hp2 := fastPolyBaseMul_isDepth ha2 hb2
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]
  change (fastPolyAdd (fastPolyAdd _ _) _).toPoly =
    polyAdd (polyAdd (polyAdd zeroPoly (polyNttMul a0.toPoly b0.toPoly))
      (polyNttMul a1.toPoly b1.toPoly)) (polyNttMul a2.toPoly b2.toPoly)
  rw [← fastPolyBaseMul_eq ha0 hb0, polyAdd_zeroPoly_fastBaseMul ha0 hb0,
    fastPolyAdd_eq (fastPolyAdd_isDepth hp0 hp1) hp2, fastPolyAdd_eq hp0 hp1,
    fastPolyBaseMul_eq ha1 hb1, fastPolyBaseMul_eq ha2 hb2]

theorem fastVecDotNtt4_isDepth {a0 a1 a2 a3 b0 b1 b2 b3 : PTree}
    (ha0 : a0.IsDepth 8) (ha1 : a1.IsDepth 8) (ha2 : a2.IsDepth 8) (ha3 : a3.IsDepth 8)
    (hb0 : b0.IsDepth 8) (hb1 : b1.IsDepth 8) (hb2 : b2.IsDepth 8) (hb3 : b3.IsDepth 8) :
    (fastVecDotNtt4 a0 a1 a2 a3 b0 b1 b2 b3).IsDepth 8 :=
  fastPolyAdd_isDepth
    (fastPolyAdd_isDepth (fastPolyBaseMul_isDepth ha0 hb0) (fastPolyBaseMul_isDepth ha1 hb1))
    (fastPolyAdd_isDepth (fastPolyBaseMul_isDepth ha2 hb2) (fastPolyBaseMul_isDepth ha3 hb3))

theorem fastVecDotNtt4_eq {a0 a1 a2 a3 b0 b1 b2 b3 : PTree}
    (ha0 : a0.IsDepth 8) (ha1 : a1.IsDepth 8) (ha2 : a2.IsDepth 8) (ha3 : a3.IsDepth 8)
    (hb0 : b0.IsDepth 8) (hb1 : b1.IsDepth 8) (hb2 : b2.IsDepth 8) (hb3 : b3.IsDepth 8) :
    (fastVecDotNtt4 a0 a1 a2 a3 b0 b1 b2 b3).toPoly =
      vecDotNtt 4 #[a0.toPoly, a1.toPoly, a2.toPoly, a3.toPoly]
                  #[b0.toPoly, b1.toPoly, b2.toPoly, b3.toPoly] := by
  unfold fastVecDotNtt4 vecDotNtt
  have hp0 := fastPolyBaseMul_isDepth ha0 hb0; have hp1 := fastPolyBaseMul_isDepth ha1 hb1
  have hp2 := fastPolyBaseMul_isDepth ha2 hb2; have hp3 := fastPolyBaseMul_isDepth ha3 hb3
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
  change (fastPolyAdd (fastPolyAdd _ _) (fastPolyAdd _ _)).toPoly =
    polyAdd (polyAdd (polyAdd (polyAdd zeroPoly (polyNttMul a0.toPoly b0.toPoly))
      (polyNttMul a1.toPoly b1.toPoly)) (polyNttMul a2.toPoly b2.toPoly))
      (polyNttMul a3.toPoly b3.toPoly)
  rw [← fastPolyBaseMul_eq ha0 hb0, polyAdd_zeroPoly_fastBaseMul ha0 hb0,
    fastPolyAdd_eq (fastPolyAdd_isDepth hp0 hp1) (fastPolyAdd_isDepth hp2 hp3),
    fastPolyAdd_eq hp0 hp1, fastPolyAdd_eq hp2 hp3,
    fastPolyBaseMul_eq ha1 hb1, fastPolyBaseMul_eq ha2 hb2, fastPolyBaseMul_eq ha3 hb3,
    ← polyAdd_assoc]

end

end Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastNtt
