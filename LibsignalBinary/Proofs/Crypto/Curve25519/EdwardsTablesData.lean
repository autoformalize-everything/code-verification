/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Precomputed `.rodata` Basepoint Table Certification (`EdwardsTablesData`)

Certifies `ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN` (`30,720` bytes, `32 × 8` `AffineNiels51`
entries), `ED25519_BASEPOINT_TABLE` (`8`-byte `.abs64` relocation pointer), and `lanon_..._36`
(`7,680` bytes, `64` odd multiples of `edBasepoint` for width-8 NAF) with zero `fpInv` evaluations
(`0` `bv_decide`, `0` `native_decide`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesData

open AtomSep (ptsToU64)
open AtomSep.Process (withNat withNat_eq)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_extract_sym_abs64)
open VerifiedLibraries.Common (
  fpAdd fpSub fpMul edD2 EdPoint EdExtPoint edBasepoint edOnCurve edAdd edSmul
  edExtOfAffine edExtToAffine edExtAdd
)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (fpAdd_lt fpSub_lt fpMul_lt)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp EdExtValid edOnCurve_edBasepoint edExtToAffine_edExtOfAffine edExtValid_edExtOfAffine
  edExtToAffine_fp_x edExtToAffine_fp_y edExtAdd_toAffine edExtValid_edExtAdd
  edNatSmul edNatSmul_one edNatSmul_two edNatSmul_add edNatSmul_mul edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51ToFp fe51ToFp_lt Fe51Tight
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  affineNielsTableBytes basepointRadix16TableBytes fe51AffineNielsZero
  AffineNielsTable8 AffineNielsNafTable64 BasepointRadix16Table32 ed25519BasepointTableInnerSym
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (roDataAtomLoaded_ptsTo_bounds)

/-! ## 1. Eager `withNat` `AffineNiels51` Byte Parser & Round-Trip Soundness -/

@[expose] def packU64Nat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Nat :=
  b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
    256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val))))))

private theorem leBytes64_packU64Nat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (BitVec.ofNat 64 (packU64Nat b0 b1 b2 b3 b4 b5 b6 b7)) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  let v := packU64Nat b0 b1 b2 b3 b4 b5 b6 b7
  have hv_def : v = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
      256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))) := rfl
  have hv : (BitVec.ofNat 64 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hextr (s : Nat) (b : BitVec 8) (heq : (v / 2 ^ s) % 256 = b.toNat) :
      (BitVec.ofNat 64 v).extractLsb' s 8 = b := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 8 ((BitVec.ofNat 64 v).toNat >>> s)).toNat = b.toNat
    rw [BitVec.toNat_ofNat, hv, Nat.shiftRight_eq_div_pow]; exact heq
  unfold Arm64.leBytes64
  rw [hextr 0 b0 (by omega), hextr 8 b1 (by omega), hextr 16 b2 (by omega), hextr 24 b3 (by omega),
      hextr 32 b4 (by omega), hextr 40 b5 (by omega), hextr 48 b6 (by omega), hextr 56 b7 (by omega)]

@[expose] def parseU64LE : List (BitVec 8) → Option (BitVec 64 × List (BitVec 8))
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      withNat (packU64Nat b0 b1 b2 b3 b4 b5 b6 b7) fun v => some (BitVec.ofNat 64 v, rest)
  | _ => none

private theorem parseU64LE_bytes {bs rest : List (BitVec 8)} {w : BitVec 64}
    (h : parseU64LE bs = some (w, rest)) : bs = Arm64.leBytes64 w ++ rest := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =>
    dsimp only [parseU64LE] at h; rw [withNat_eq] at h
    cases h; rw [leBytes64_packU64Nat]; rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => contradiction

@[expose] def parseFe51 (bs : List (BitVec 8)) : Option (Fe51 × List (BitVec 8)) :=
  match parseU64LE bs with
  | none => none
  | some (l0, bs1) =>
    match parseU64LE bs1 with
    | none => none
    | some (l1, bs2) =>
      match parseU64LE bs2 with
      | none => none
      | some (l2, bs3) =>
        match parseU64LE bs3 with
        | none => none
        | some (l3, bs4) =>
          match parseU64LE bs4 with
          | none => none
          | some (l4, bs5) => some (⟨l0, l1, l2, l3, l4⟩, bs5)

private theorem parseFe51_bytes {bs rest : List (BitVec 8)} {fe : Fe51}
    (h : parseFe51 bs = some (fe, rest)) : bs = fe51Bytes fe ++ rest := by
  unfold parseFe51 at h
  repeat (split at h; · contradiction)
  cases h; rename_i _ _ _ h0 _ _ _ h1 _ _ _ h2 _ _ _ h3 _ _ h4
  rw [parseU64LE_bytes h0, parseU64LE_bytes h1, parseU64LE_bytes h2,
      parseU64LE_bytes h3, parseU64LE_bytes h4]
  simp only [fe51Bytes, List.append_assoc]

@[expose] def parseAffineNiels1 (bs : List (BitVec 8)) : Option (AffineNiels51 × List (BitVec 8)) :=
  match parseFe51 bs with
  | none => none
  | some (ypx, bs1) =>
    match parseFe51 bs1 with
    | none => none
    | some (ymx, bs2) =>
      match parseFe51 bs2 with
      | none => none
      | some (xy2d, bs3) => some (⟨ypx, ymx, xy2d⟩, bs3)

private theorem parseAffineNiels1_bytes {bs rest : List (BitVec 8)} {n : AffineNiels51}
    (h : parseAffineNiels1 bs = some (n, rest)) : bs = affineNiels51Bytes n ++ rest := by
  unfold parseAffineNiels1 at h
  repeat (split at h; · contradiction)
  cases h; rename_i _ _ _ h0 _ _ _ h1 _ _ h2
  rw [parseFe51_bytes h0, parseFe51_bytes h1, parseFe51_bytes h2]
  simp only [affineNiels51Bytes, List.append_assoc]

@[expose] def parseListLoop {α : Type}
    (elem : List (BitVec 8) → Option (α × List (BitVec 8))) :
    Nat → List (BitVec 8) → List α → Option (List α × List (BitVec 8))
  | 0, bs, acc => some (acc.reverse, bs)
  | k + 1, bs, acc =>
      match elem bs with
      | none => none
      | some (x, rest) => parseListLoop elem k rest (x :: acc)

private theorem parseListLoop_spec {α : Type}
    (elem : List (BitVec 8) → Option (α × List (BitVec 8)))
    (enc : α → List (BitVec 8))
    (helem : ∀ {bs rest x}, elem bs = some (x, rest) → bs = enc x ++ rest) (k : Nat) :
    ∀ (bs rest : List (BitVec 8)) (acc xs : List α),
      parseListLoop elem k bs acc = some (xs, rest) →
      acc.reverse.flatMap enc ++ bs = xs.flatMap enc ++ rest ∧ xs.length = acc.length + k := by
  induction k with
  | zero =>
    intro bs rest acc xs h; dsimp only [parseListLoop] at h; cases h; exact ⟨rfl, by simp⟩
  | succ k ih =>
    intro bs rest acc xs h; dsimp only [parseListLoop] at h
    split at h; · contradiction
    rename_i x bs1 h1
    obtain ⟨hb, hlen⟩ := ih bs1 rest (x :: acc) xs h
    refine ⟨?_, by simp only [List.length_cons] at hlen; omega⟩
    rw [helem h1, ← List.append_assoc]
    simpa [List.flatMap_append] using hb

private theorem parseRow8_bytes {bs rest : List (BitVec 8)} {row : List AffineNiels51}
    (h : parseListLoop parseAffineNiels1 8 bs [] = some (row, rest)) :
    bs = affineNielsTableBytes row ++ rest := by
  have ⟨hb, _⟩ := parseListLoop_spec parseAffineNiels1 affineNiels51Bytes parseAffineNiels1_bytes
    8 bs rest [] row h
  simpa [affineNielsTableBytes] using hb

/-! ## 2. Eager Extended-Coordinate Recurrences & `Nat.blt`/`Nat.beq` `bif` Checker -/

private theorem cond_true_iff {c t : Bool} :
    (bif c then t else false) = true ↔ c = true ∧ t = true := by
  cases c <;> cases t <;> decide

@[expose] def forceExt (Q : EdExtPoint) : EdExtPoint :=
  withNat Q.X fun x => withNat Q.Y fun y => withNat Q.Z fun z => withNat Q.T fun t => ⟨x, y, z, t⟩

private theorem forceExt_eq (Q : EdExtPoint) : forceExt Q = Q := by
  unfold forceExt; rw [withNat_eq, withNat_eq, withNat_eq, withNat_eq]

@[expose] def edExtAddFast (P Q : EdExtPoint) : EdExtPoint := forceExt (edExtAdd P Q)
private theorem edExtAddFast_eq (P Q : EdExtPoint) : edExtAddFast P Q = edExtAdd P Q :=
  forceExt_eq _

@[expose] def fe51ToFpFast (fe : Fe51) : Nat := withNat (fe51ToFp fe) fun v => v
private theorem fe51ToFpFast_eq (fe : Fe51) : fe51ToFpFast fe = fe51ToFp fe := by
  unfold fe51ToFpFast; rw [withNat_eq]

@[expose] def checkFe51Tight (fe : Fe51) : Bool :=
  bif Nat.blt fe.l0.toFin.val 4503599627370496 then
  bif Nat.blt fe.l1.toFin.val 4503599627370496 then
  bif Nat.blt fe.l2.toFin.val 4503599627370496 then
  bif Nat.blt fe.l3.toFin.val 4503599627370496 then
    Nat.blt fe.l4.toFin.val 4503599627370496
  else false else false else false else false

@[expose] def checkAffineNielsVsExt (n : AffineNiels51) (Q : EdExtPoint) : Bool :=
  bif checkFe51Tight n.y_plus_x then
  bif checkFe51Tight n.y_minus_x then
  bif checkFe51Tight n.xy2d then
  bif Nat.beq (fpMul (fe51ToFpFast n.y_plus_x) Q.Z) (fpAdd Q.Y Q.X) then
  bif Nat.beq (fpMul (fe51ToFpFast n.y_minus_x) Q.Z) (fpSub Q.Y Q.X) then
    Nat.beq (fpMul (fe51ToFpFast n.xy2d) Q.Z) (fpMul edD2 Q.T)
  else false else false else false else false else false

private theorem checkFe51Tight_sound {fe : Fe51} (h : checkFe51Tight fe = true) : Fe51Tight fe := by
  unfold checkFe51Tight at h; simp only [cond_true_iff, Nat.blt_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  have h52 : (4503599627370496 : Nat) = 2 ^ 52 := by decide
  change fe.l0.toNat < _ at h0; change fe.l1.toNat < _ at h1
  change fe.l2.toNat < _ at h2; change fe.l3.toNat < _ at h3; change fe.l4.toNat < _ at h4
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem niels_ext_ring (v1 v2 v3 X Y Z T ax ay d2 : Fp)
    (hZ : Z ≠ 0) (htz : T * Z = X * Y) (hax : ax = X * Z⁻¹) (hay : ay = Y * Z⁻¹)
    (e1 : v1 * Z = Y + X) (e2 : v2 * Z = Y - X) (e3 : v3 * Z = d2 * T) :
    v1 = ay + ax ∧ v2 = ay - ax ∧ v3 = d2 * (ax * ay) := by
  grind

private theorem checkAffineNielsVsExt_sound {n : AffineNiels51} {Q : EdExtPoint}
    (hQ : EdExtValid Q) (hchk : checkAffineNielsVsExt n Q = true) :
    AffineNiels51Valid n (edExtToAffine Q) := by
  unfold checkAffineNielsVsExt at hchk; simp only [cond_true_iff, Nat.beq_eq, fe51ToFpFast_eq] at hchk
  rcases hchk with ⟨ht1, ht2, ht3, e1, e2, e3⟩
  have e1' : Fp.ofNat (fe51ToFp n.y_plus_x) * Fp.ofNat Q.Z = Fp.ofNat Q.Y + Fp.ofNat Q.X := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpAdd] using congrArg Fp.ofNat e1
  have e2' : Fp.ofNat (fe51ToFp n.y_minus_x) * Fp.ofNat Q.Z = Fp.ofNat Q.Y - Fp.ofNat Q.X := by
    simpa [Fp.ofNat_fpMul, Fp.ofNat_fpSub] using congrArg Fp.ofNat e2
  have e3' : Fp.ofNat (fe51ToFp n.xy2d) * Fp.ofNat Q.Z = Fp.ofNat edD2 * Fp.ofNat Q.T := by
    simpa [Fp.ofNat_fpMul] using congrArg Fp.ofNat e3
  have hr := niels_ext_ring _ _ _ (Fp.ofNat Q.X) (Fp.ofNat Q.Y) (Fp.ofNat Q.Z) (Fp.ofNat Q.T)
    (Fp.ofNat (edExtToAffine Q).x) (Fp.ofNat (edExtToAffine Q).y) (Fp.ofNat edD2)
    hQ.z_ne_zero hQ.tz_eq_xy (edExtToAffine_fp_x Q) (edExtToAffine_fp_y Q) e1' e2' e3'
  refine ⟨⟨checkFe51Tight_sound ht1, checkFe51Tight_sound ht2, checkFe51Tight_sound ht3⟩,
    hQ.on_curve, ?_, ?_, ?_⟩
  · exact Fp.eq_of_ofNat_eq (fe51ToFp_lt _) (fpAdd_lt _ _) (by rw [Fp.ofNat_fpAdd]; exact hr.1)
  · exact Fp.eq_of_ofNat_eq (fe51ToFp_lt _) (fpSub_lt _ _) (by rw [Fp.ofNat_fpSub]; exact hr.2.1)
  · exact Fp.eq_of_ofNat_eq (fe51ToFp_lt _) (fpMul_lt _ _)
      (by rw [Fp.ofNat_fpMul, Fp.ofNat_fpMul]; exact hr.2.2)

@[expose] def iterEdExtDouble (Q : EdExtPoint) : Nat → EdExtPoint
  | 0 => forceExt Q
  | k + 1 => edExtAddFast (iterEdExtDouble Q k) (iterEdExtDouble Q k)

@[expose] def baseRowExt : Nat → EdExtPoint
  | 0 => forceExt (edExtOfAffine edBasepoint)
  | i + 1 => iterEdExtDouble (baseRowExt i) 8

@[expose] def checkStepEntries : List AffineNiels51 → EdExtPoint → EdExtPoint → Bool
  | [], _, _ => true
  | n :: ns, cur, step =>
      bif checkAffineNielsVsExt n cur then checkStepEntries ns (edExtAddFast cur step) step else false

@[expose] def checkBasepointRows : List (List AffineNiels51) → EdExtPoint → Bool
  | [], _ => true
  | row :: rows, base =>
      bif Nat.beq row.length 8 then
      bif checkStepEntries row base base then
        checkBasepointRows rows (iterEdExtDouble base 8)
      else false else false

section SymbolicSoundness

attribute [local irreducible] edExtToAffine edSmul edBasepoint edExtAdd edExtOfAffine

private theorem iterEdExtDouble_spec {Q : EdExtPoint} (hQ : EdExtValid Q) (k : Nat) :
    EdExtValid (iterEdExtDouble Q k) ∧
    edExtToAffine (iterEdExtDouble Q k) = edNatSmul (2 ^ k) (edExtToAffine Q) := by
  induction k with
  | zero =>
    dsimp only [iterEdExtDouble]; rw [forceExt_eq]; exact ⟨hQ, (edNatSmul_one hQ.on_curve).symm⟩
  | succ k ih =>
    dsimp only [iterEdExtDouble]; rw [edExtAddFast_eq]
    refine ⟨edExtValid_edExtAdd ih.1 ih.1, ?_⟩
    rw [edExtAdd_toAffine ih.1 ih.1, ih.2, ← edNatSmul_add _ _ hQ.on_curve,
        show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]

private theorem baseRowExt_spec (i : Nat) (hi : i < 32) :
    EdExtValid (baseRowExt i) ∧ edExtToAffine (baseRowExt i) = edSmul (256 ^ i) edBasepoint := by
  have hnat : ∀ m, EdExtValid (baseRowExt m) ∧
      edExtToAffine (baseRowExt m) = edNatSmul (256 ^ m) edBasepoint := by
    intro m; induction m with
    | zero =>
      dsimp only [baseRowExt]; rw [forceExt_eq]
      exact ⟨edExtValid_edExtOfAffine edOnCurve_edBasepoint,
        (edExtToAffine_edExtOfAffine edOnCurve_edBasepoint).trans
          (edNatSmul_one edOnCurve_edBasepoint).symm⟩
    | succ m ihm =>
      obtain ⟨hv, heq⟩ := iterEdExtDouble_spec ihm.1 8
      dsimp only [baseRowExt]
      refine ⟨hv, ?_⟩
      rw [heq, ihm.2, ← edNatSmul_mul _ _ edOnCurve_edBasepoint,
          show 2 ^ 8 * 256 ^ m = 256 ^ (m + 1) by
            rw [show (2 ^ 8 : Nat) = 256 from rfl, Nat.pow_succ, Nat.mul_comm]]
  obtain ⟨hv, heq⟩ := hnat i
  have hlt : 256 ^ i < 2 ^ 256 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact ⟨hv, heq.trans (edSmul_eq_edNatSmul hlt edOnCurve_edBasepoint).symm⟩

private theorem checkStepEntries_sound (ns : List AffineNiels51) (step : EdExtPoint) (P : EdPoint)
    (s : Nat) (hP : edOnCurve P = true) (hstep : EdExtValid step)
    (hstep_eq : edExtToAffine step = edNatSmul s P) :
    ∀ (a : Nat) (cur : EdExtPoint), EdExtValid cur → edExtToAffine cur = edNatSmul a P →
      checkStepEntries ns cur step = true →
      ∀ j, j < ns.length → AffineNiels51Valid (ns.getD j fe51AffineNielsZero) (edNatSmul (a + s * j) P) := by
  induction ns with
  | nil => intro _ _ _ _ _ j hj; simp at hj
  | cons n ns ih =>
    intro a cur hcur hcur_eq hchk j hj
    dsimp only [checkStepEntries] at hchk; rw [cond_true_iff] at hchk
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, ← hcur_eq]
      exact checkAffineNielsVsExt_sound hcur hchk.1
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj; simp only [List.getD_cons_succ]
      rw [edExtAddFast_eq] at hchk
      have hnext_eq : edExtToAffine (edExtAdd cur step) = edNatSmul (a + s) P := by
        rw [edExtAdd_toAffine hcur hstep, hcur_eq, hstep_eq, ← edNatSmul_add a s hP]
      have hih := ih (a + s) (edExtAdd cur step) (edExtValid_edExtAdd hcur hstep) hnext_eq hchk.2 j hj
      rwa [show a + s + s * j = a + s * (j + 1) by rw [Nat.mul_succ]; omega] at hih

private theorem checkBasepointRows_sound (rows : List (List AffineNiels51)) :
    ∀ (idx : Nat), checkBasepointRows rows (baseRowExt idx) = true →
      ∀ d, d < rows.length → idx + d < 32 →
        AffineNielsTable8 (rows.getD d []) (edSmul (256 ^ (idx + d)) edBasepoint) := by
  induction rows with
  | nil => intro _ _ d hd _; simp at hd
  | cons row rows ih =>
    intro idx hchk d hd hlt32
    dsimp only [checkBasepointRows] at hchk; simp only [cond_true_iff, Nat.beq_eq] at hchk
    rcases hchk with ⟨hlen8, hrow, hrest⟩
    cases d with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      obtain ⟨hv0, heq0⟩ := baseRowExt_spec idx (by omega)
      refine ⟨hlen8, fun j hj => ?_⟩
      have h1 := (edNatSmul_one hv0.on_curve).symm
      have hv := checkStepEntries_sound row (baseRowExt idx) (edExtToAffine (baseRowExt idx)) 1
        hv0.on_curve hv0 h1 1 (baseRowExt idx) hv0 h1 hrow j (by omega)
      have hcur : edOnCurve (edSmul (256 ^ idx) edBasepoint) = true := by
        rw [← heq0]; exact hv0.on_curve
      rwa [show 1 + 1 * j = j + 1 by omega, heq0, ← edSmul_eq_edNatSmul (by omega) hcur] at hv
    | succ d =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hd; simp only [List.getD_cons_succ]
      have hih := ih (idx + 1) hrest d hd (by omega)
      rwa [show idx + 1 + d = idx + (d + 1) by omega] at hih

@[expose] def decodeRadix16Tables32 (bs : List (BitVec 8)) : List (List AffineNiels51) :=
  match parseListLoop (fun b => parseListLoop parseAffineNiels1 8 b []) 32 bs [] with
  | some (tabs, _) => tabs | none => []

@[expose] def parseAndCheckBasepoint32 (bs : List (BitVec 8)) : Bool :=
  match parseListLoop (fun b => parseListLoop parseAffineNiels1 8 b []) 32 bs [] with
  | some (tabs, []) => checkBasepointRows tabs (baseRowExt 0) | _ => false

theorem parseAndCheckBasepoint32_sound {bs : List (BitVec 8)}
    (hok : parseAndCheckBasepoint32 bs = true) :
    basepointRadix16TableBytes (decodeRadix16Tables32 bs) = bs ∧
    BasepointRadix16Table32 (decodeRadix16Tables32 bs) := by
  unfold parseAndCheckBasepoint32 at hok; unfold decodeRadix16Tables32
  cases hp : parseListLoop (fun b => parseListLoop parseAffineNiels1 8 b []) 32 bs [] with
  | none => rw [hp] at hok; contradiction
  | some p =>
    rcases p with ⟨tabs, rest⟩; rw [hp] at hok
    cases rest with
    | cons _ _ => contradiction
    | nil =>
      dsimp only at hok ⊢
      obtain ⟨hb, hlen⟩ := parseListLoop_spec _ affineNielsTableBytes parseRow8_bytes 32 bs [] [] tabs hp
      simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, List.append_nil,
        List.length_nil, Nat.zero_add] at hb hlen
      refine ⟨hb.symm, hlen, fun i hi => ?_⟩
      simpa using checkBasepointRows_sound tabs 0 hok i (by omega) (by omega)

@[expose] def decodeOddTable64 (bs : List (BitVec 8)) : List AffineNiels51 :=
  match parseListLoop parseAffineNiels1 64 bs [] with
  | some (ns, _) => ns | none => []

@[expose] def parseAndCheckOdd64 (bs : List (BitVec 8)) (P : EdPoint) : Bool :=
  match parseListLoop parseAffineNiels1 64 bs [] with
  | some (ns, []) =>
      let B := forceExt (edExtOfAffine P)
      checkStepEntries ns B (edExtAddFast B B)
  | _ => false

theorem parseAndCheckOdd64_sound {bs : List (BitVec 8)} {P : EdPoint}
    (hP : edOnCurve P = true) (hok : parseAndCheckOdd64 bs P = true) :
    affineNielsTableBytes (decodeOddTable64 bs) = bs ∧
    AffineNielsNafTable64 (decodeOddTable64 bs) P := by
  unfold parseAndCheckOdd64 at hok; unfold decodeOddTable64
  cases hp : parseListLoop parseAffineNiels1 64 bs [] with
  | none => rw [hp] at hok; contradiction
  | some p =>
    rcases p with ⟨ns, rest⟩; rw [hp] at hok
    cases rest with
    | cons _ _ => contradiction
    | nil =>
      dsimp only at hok ⊢; rw [edExtAddFast_eq, forceExt_eq] at hok
      obtain ⟨hb, hlen⟩ := parseListLoop_spec _ affineNiels51Bytes parseAffineNiels1_bytes 64 bs [] [] ns hp
      simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, List.append_nil,
        List.length_nil, Nat.zero_add] at hb hlen
      have hBv := edExtValid_edExtOfAffine hP
      have hBeq := edExtToAffine_edExtOfAffine hP
      have hB1 : edExtToAffine (edExtOfAffine P) = edNatSmul 1 P := hBeq.trans (edNatSmul_one hP).symm
      have hB2eq : edExtToAffine (edExtAdd (edExtOfAffine P) (edExtOfAffine P)) = edNatSmul 2 P := by
        rw [edExtAdd_toAffine hBv hBv, hBeq, ← edNatSmul_two hP]
      refine ⟨hb.symm, hlen, fun j hj => ?_⟩
      have hv := checkStepEntries_sound ns _ P 2 hP (edExtValid_edExtAdd hBv hBv) hB2eq
        1 (edExtOfAffine P) hBv hB1 hok j (by omega)
      rw [edSmul_eq_edNatSmul (by omega) hP, show 2 * j + 1 = 1 + 2 * j by omega]
      exact hv

end SymbolicSoundness

/-! ## 3. Certified `.rodata` Basepoint Tables & Pointer Relocation -/

/-- Decoded `32 × 8` `EdwardsBasepointTable` (`ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN`). -/
@[expose] def ed25519BasepointTableVal : List (List AffineNiels51) :=
  decodeRadix16Tables32
    rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes

private theorem checkEd25519BasepointTableAll_ok :
    parseAndCheckBasepoint32
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes =
      true := by
  exact_refl_true

theorem ed25519BasepointTable_bytes :
    basepointRadix16TableBytes ed25519BasepointTableVal =
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes :=
  (parseAndCheckBasepoint32_sound checkEd25519BasepointTableAll_ok).1

theorem ed25519BasepointTable_valid : BasepointRadix16Table32 ed25519BasepointTableVal :=
  (parseAndCheckBasepoint32_sound checkEd25519BasepointTableAll_ok).2

/-- Decoded `64`-entry odd-multiples table (`lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom`). -/
@[expose] def ed25519OddBasepointTableVal : List AffineNiels51 :=
  decodeOddTable64 lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes

private theorem checkEd25519OddBasepointTableAll_ok :
    parseAndCheckOdd64 lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes edBasepoint = true := by
  exact_refl_true

theorem ed25519OddBasepointTable_bytes :
    affineNielsTableBytes ed25519OddBasepointTableVal =
      lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes :=
  (parseAndCheckOdd64_sound edOnCurve_edBasepoint checkEd25519OddBasepointTableAll_ok).1

theorem ed25519OddBasepointTable_valid :
    AffineNielsNafTable64 ed25519OddBasepointTableVal edBasepoint :=
  (parseAndCheckOdd64_sound edOnCurve_edBasepoint checkEd25519OddBasepointTableAll_ok).2

/-- Extract the relocated 8-byte pointer from `ED25519_BASEPOINT_TABLEAtom` to
    `pl.symAddr ed25519BasepointTableInnerSym`. -/
theorem ed25519_basepoint_table_ptr_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
      pl ⊢
      ptsToU64
        (pl.atomAddr
          rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom.id)
        .discarded
        (pl.symAddr ed25519BasepointTableInnerSym) := by
  have hex := roDataAtomLoaded_extract_sym_abs64
    rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
    pl 0 ed25519BasepointTableInnerSym false (by decide) (by decide)
  simpa [BitVec.add_zero] using hex

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesData
