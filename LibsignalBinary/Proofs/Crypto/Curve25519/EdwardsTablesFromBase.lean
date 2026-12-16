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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Contracts -- proof-setup: allow-public-import
public import ProofLib.VDec.IR.WP
public import ProofLib.VDec.IR.Focus
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

/-!
# Shared Algebra, Memory, & VDec Call Helpers (`EdwardsTablesFromBase`)

Provides `.rodata` `edD2` materialization, Twisted Edwards scalar-multiple table soundness lemmas,
`ptsTo` / `ptsToUninit` layout combinators, and shared VDec `LowIR` call wrappers
(`wpOps_call_fe51Mul`, `wpOps_call_edAddProjNiels`, `wpOps_call_projDouble`,
`wpOps_call_memcpy1280`, `wpOps_completed_to_ed51`) for `EdwardsTablesFromLookup`,
`EdwardsTablesFromNaf`, `EdwardsMulScalar`, and `EdwardsMulVartime`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToUninit ptsToU64 ptsToU128
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  ptsTo_append ptsToUninit_add bupd_sepConj bupd_intro
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edAdd edSmul fpMul)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Generated.Crypto (lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edNatSmul_one edNatSmul_two edNatSmul_add edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes length_fe51Bytes ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide fe51Add fe51Sub
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes length_projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projNielsTableBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51ToFp_edD2 edAsProjNiels_valid completedAsExtended_valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (fe51Add_comm)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  roDataAtomLoaded_ptsTo_bounds ed51Valid_to_proj51Valid slot_bnd_of_userVa bupd_uninit
  ptsTo_4x40 ptsTo_ed51_fields ptsTo_completed51_fields ptsTo_proj51_fields
  bv128_extract_lo bv128_extract_hi fe51Bytes_ptsToU128_eq
)

/-! ## 1. `.rodata` `edD2` & Pure Curve-Model Lemmas -/

theorem roData_edD2_ent (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded
        (fe51Bytes fe51EdD2) := by
  have hb := roDataAtomLoaded_ptsTo_bounds
    (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom) (pl := pl) rfl (by decide)
  rw [show lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.bytes = fe51Bytes fe51EdD2 by decide] at hb
  refine Entails.trans hb (AtomSep.pure_sepConj_elim_left fun ⟨_, h48⟩ => ?_)
  have hsz : lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.size = 40 := rfl
  have h64 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
  exact AtomSep.pure_sepConj_intro_left (by omega) Entails.rfl

theorem ed51Valid_onCurve {pt : Ed51Point} {P : EdPoint} (h : Ed51Valid pt P) :
    edOnCurve P = true := h.2.1

theorem ed51Valid_T_wide {pt : Ed51Point} {P : EdPoint} (h : Ed51Valid pt P) :
    Fe51Wide pt.T := h.1.2.2.2.toWide

theorem completed51Valid_wide {c : Completed51Point} {Q : EdPoint} (h : Completed51Valid c Q) :
    Fe51Wide c.X ∧ Fe51Wide c.Y ∧ Fe51Wide c.Z ∧ Fe51Wide c.T :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩

theorem edAsProjNiels_addXY_valid {pt : Ed51Point} {P : EdPoint}
    (hpt : Ed51Valid pt P) {T2d : Fe51} (hT2d : Fe51Tight T2d)
    (hT2d_fp : fe51ToFp T2d = fpMul (fe51ToFp pt.T) (fe51ToFp fe51EdD2)) :
    ProjNiels51Valid ⟨fe51Add pt.X pt.Y, fe51Sub pt.Y pt.X, pt.Z, T2d⟩ P := by
  rw [fe51Add_comm pt.X pt.Y]
  exact edAsProjNiels_valid hpt hT2d (by rwa [fe51ToFp_edD2] at hT2d_fp)

theorem edSmul_one_eq {P : EdPoint} (hP : edOnCurve P = true) : edSmul 1 P = P := by
  rw [edSmul_eq_edNatSmul (by decide) hP, edNatSmul_one hP]

theorem edAdd_edSmul_succ {P : EdPoint} (hP : edOnCurve P = true) (k : Nat) (hk : k < 7) :
    edAdd P (edSmul (k + 1) P) = edSmul (k + 2) P := by
  rw [edSmul_eq_edNatSmul (by omega) hP, edSmul_eq_edNatSmul (by omega) hP,
      show k + 2 = 1 + (k + 1) by omega, edNatSmul_add 1 (k + 1) hP, edNatSmul_one hP]

theorem edAdd_two_edSmul_naf {P : EdPoint} (hP : edOnCurve P = true) (k : Nat) (hk : k < 7) :
    edAdd (edAdd P P) (edSmul (2 * k + 1) P) = edSmul (2 * (k + 1) + 1) P := by
  rw [edSmul_eq_edNatSmul (by omega) hP, edSmul_eq_edNatSmul (by omega) hP,
      show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega,
      edNatSmul_add 2 (2 * k + 1) hP, edNatSmul_two hP]

theorem ab_slot_bnd {base : BitVec 64} {total off sz : Nat}
    (hb : base.toNat + total ≤ 2 ^ 48) (ho : off + sz ≤ total) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  slot_bnd_of_userVa hb ho

theorem bv64_mul160_succ (k : Nat) :
    BitVec.ofNat 64 (160 * k) + 160#64 = BitVec.ofNat 64 (160 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_mod]

private theorem mul160_ne_1120_iff {k : Nat} (hk : k ≤ 6) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * k) + 160#64) 1120#64) =
      decide (k < 6) :=
  (by decide : ∀ j : Fin 7,
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * j.val) + 160#64) 1120#64) =
      decide (j.val < 6)) ⟨k, by omega⟩

theorem mul160_ne_1120_true {k : Nat} (hk : k ≤ 6)
    (h : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * k) + 160#64) 1120#64) = true) :
    k < 6 := by rw [mul160_ne_1120_iff hk] at h; exact of_decide_eq_true h

theorem mul160_ne_1120_false {k : Nat} (hk : k ≤ 6)
    (h : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (160 * k) + 160#64) 1120#64) = false) :
    k = 6 := by rw [mul160_ne_1120_iff hk] at h; have := of_decide_eq_false h; omega

theorem bias16_0_lit_eq :
    ((18446744073709551312#64 &&& 281474976710655#64 ||| 35747322042253312#64) : BitVec 64) =
      Field51Base.bias16_0 := rfl

theorem mod64_51_eq : 51 % 64 = 51 := rfl
theorem zext64_19_eq : BitVec.zeroExtend 64 (19#32 : BitVec 32) = 19#64 := by decide

/-! ## 2. `ptsTo` / `ptsToUninit` Layout Helpers -/

private theorem ptsToU128_eq_pair64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64, bv128_extract_lo, bv128_extract_hi]

theorem ptsTo_fe51_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗ ptsToU64 (p + 8#64) dq fe.l1 ∗
       ptsToU64 (p + 16#64) dq fe.l2 ∗ ptsToU64 (p + 24#64) dq fe.l3 ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq]; rfl

theorem ptsTo_projNiels51_10u128 (p : BitVec 64) (dq : Dfrac) (n : ProjNiels51) :
    ptsTo p dq (projNiels51Bytes n) =
      (ptsToU128 p dq (n.Y_plus_X.l1 ++ n.Y_plus_X.l0) ∗
       ptsToU128 (p + 16#64) dq (n.Y_plus_X.l3 ++ n.Y_plus_X.l2) ∗
       ptsToU128 (p + 32#64) dq (n.Y_minus_X.l0 ++ n.Y_plus_X.l4) ∗
       ptsToU128 (p + 48#64) dq (n.Y_minus_X.l2 ++ n.Y_minus_X.l1) ∗
       ptsToU128 (p + 64#64) dq (n.Y_minus_X.l4 ++ n.Y_minus_X.l3) ∗
       ptsToU128 (p + 80#64) dq (n.Z.l1 ++ n.Z.l0) ∗
       ptsToU128 (p + 96#64) dq (n.Z.l3 ++ n.Z.l2) ∗
       ptsToU128 (p + 112#64) dq (n.T2d.l0 ++ n.Z.l4) ∗
       ptsToU128 (p + 128#64) dq (n.T2d.l2 ++ n.T2d.l1) ∗
       ptsToU128 (p + 144#64) dq (n.T2d.l4 ++ n.T2d.l3)) := by
  rw [show projNiels51Bytes n =
        fe51Bytes n.Y_plus_X ++ fe51Bytes n.Y_minus_X ++ fe51Bytes n.Z ++ fe51Bytes n.T2d from rfl,
      ptsTo_4x40, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5]
  simp only [ptsToU128_eq_pair64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsTo_z4_fe51_3le128 (p : BitVec 64) (z4 : BitVec 64) (t : Fe51) :
    (ptsToU64 p .full z4 ∗ ptsTo (p + 8#64) .full (fe51Bytes t)) =
      (ptsTo p .full (Arm64.leBytes128 (t.l0 ++ z4)) ∗
       ptsTo (p + 16#64) .full (Arm64.leBytes128 (t.l2 ++ t.l1)) ∗
       ptsTo (p + 32#64) .full (Arm64.leBytes128 (t.l4 ++ t.l3))) := by
  rw [ptsTo_fe51_u64x5 (p + 8#64) .full t]
  change _ = (ptsToU128 p .full _ ∗ ptsToU128 (p + 16#64) .full _ ∗ ptsToU128 (p + 32#64) .full _)
  simp only [ptsToU128_eq_pair64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsTo_2u64_le128 (p : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) = ptsTo p dq (Arm64.leBytes128 (hi ++ lo)) :=
  (ptsToU128_eq_pair64 p dq hi lo).symm

theorem ptsTo_ed51_init_view (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsToU64 p dq pt.X.l0 ∗ ptsToU64 (p + 8#64) dq pt.X.l1 ∗
       ptsToU64 (p + 16#64) dq pt.X.l2 ∗ ptsToU64 (p + 24#64) dq pt.X.l3 ∗
       ptsToU64 (p + 32#64) dq pt.X.l4 ∗
       ptsToU64 (p + 40#64) dq pt.Y.l0 ∗ ptsToU64 (p + 48#64) dq pt.Y.l1 ∗
       ptsToU64 (p + 56#64) dq pt.Y.l2 ∗ ptsToU64 (p + 64#64) dq pt.Y.l3 ∗
       ptsToU64 (p + 72#64) dq pt.Y.l4 ∗
       ptsToU128 (p + 80#64) dq (pt.Z.l1 ++ pt.Z.l0) ∗
       ptsToU128 (p + 96#64) dq (pt.Z.l3 ++ pt.Z.l2) ∗
       ptsToU64 (p + 112#64) dq pt.Z.l4 ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51_fields, ptsTo_fe51_u64x5, ptsTo_fe51_u64x5, fe51Bytes_ptsToU128_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsTo_ed51_u128_view (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsToU128 p dq (pt.X.l1 ++ pt.X.l0) ∗ ptsToU128 (p + 16#64) dq (pt.X.l3 ++ pt.X.l2) ∗
       ptsToU64 (p + 32#64) dq pt.X.l4 ∗
       ptsToU128 (p + 40#64) dq (pt.Y.l1 ++ pt.Y.l0) ∗ ptsToU128 (p + 56#64) dq (pt.Y.l3 ++ pt.Y.l2) ∗
       ptsToU64 (p + 72#64) dq pt.Y.l4 ∗
       ptsToU128 (p + 80#64) dq (pt.Z.l1 ++ pt.Z.l0) ∗ ptsToU128 (p + 96#64) dq (pt.Z.l3 ++ pt.Z.l2) ∗
       ptsToU64 (p + 112#64) dq pt.Z.l4 ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51_fields, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem length_projNielsTableBytes (xs : List ProjNiels51) :
    (projNielsTableBytes xs).length = 160 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [projNielsTableBytes, List.flatMap_cons, List.length_append, length_projNiels51Bytes,
      List.length_cons] at ih ⊢; omega

theorem projNielsTableBytes_singleton (n : ProjNiels51) :
    projNielsTableBytes [n] = projNiels51Bytes n := by unfold projNielsTableBytes; simp

private theorem ptsTo_projNielsTable_append (p : BitVec 64) (dq : Dfrac)
    (xs ys : List ProjNiels51) (hlen : 160 * xs.length + 160 * ys.length ≤ 2 ^ 64) :
    ptsTo p dq (projNielsTableBytes (xs ++ ys)) =
      (ptsTo p dq (projNielsTableBytes xs) ∗
       ptsTo (p + BitVec.ofNat 64 (160 * xs.length)) dq (projNielsTableBytes ys)) := by
  rw [show projNielsTableBytes (xs ++ ys) = projNielsTableBytes xs ++ projNielsTableBytes ys by
        unfold projNielsTableBytes; simp [List.flatMap_append],
      ptsTo_append (by rw [length_projNielsTableBytes, length_projNielsTableBytes]; exact hlen),
      length_projNielsTableBytes]

theorem projNielsTable_split_last {p : BitVec 64} {ns : List ProjNiels51}
    (h1 : 1 ≤ ns.length) (h7 : ns.length ≤ 7) :
    let k := ns.length - 1
    let prev := ns[k]'(by omega)
    ptsTo p .full (projNielsTableBytes ns) =
      (ptsTo p .full (projNielsTableBytes ns.dropLast) ∗
       ptsTo (p + BitVec.ofNat 64 (160 * k)) .full (projNiels51Bytes prev)) := by
  intro k prev
  have hsplit : ns = ns.dropLast ++ [prev] := by
    rw [List.dropLast_eq_take]
    have htake := List.take_add_one (l := ns) (i := k)
    rw [List.take_of_length_le (by omega), List.getElem?_eq_getElem (by omega)] at htake
    simpa [k, prev] using htake
  have hdl : ns.dropLast.length = k := by simp [List.length_dropLast, k]
  conv => lhs; rw [hsplit]
  rw [ptsTo_projNielsTable_append p .full ns.dropLast [prev] (by simp [hdl]; omega),
      hdl, projNielsTableBytes_singleton]

theorem projNielsTable_rem_split {p : BitVec 64} {ns : List ProjNiels51}
    (h1 : 1 ≤ ns.length) (h7 : ns.length ≤ 7) :
    let k := ns.length - 1
    ptsToUninit (p + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) =
      (ptsToUninit (p + BitVec.ofNat 64 (160 * k) + 160#64) 160 ∗
       ptsToUninit (p + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1)))) := by
  intro k
  have hk : ns.length = k + 1 := by omega
  have ha : p + BitVec.ofNat 64 (160 * ns.length) = p + BitVec.ofNat 64 (160 * k) + 160#64 := by
    rw [hk, BitVec.add_assoc, bv64_mul160_succ]
  rw [show 160 * (8 - ns.length) = 160 + 160 * (8 - (ns.length + 1)) by omega,
      ptsToUninit_add (by omega), ha, BitVec.add_assoc, BitVec.add_assoc,
      bv64_mul160_succ, bv64_mul160_succ, ← hk]

theorem projNielsTable_join_10u128 {p : BitVec 64} {ns : List ProjNiels51}
    (h1 : 1 ≤ ns.length) (h7 : ns.length ≤ 7) (nNext : ProjNiels51) :
    let k := ns.length - 1
    let prev := ns[k]'(by omega)
    (ptsTo p .full (projNielsTableBytes ns.dropLast) ∗
     ptsTo (p + BitVec.ofNat 64 (160 * k)) .full (projNiels51Bytes prev) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 160#64) .full (nNext.Y_plus_X.l1 ++ nNext.Y_plus_X.l0) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 176#64) .full (nNext.Y_plus_X.l3 ++ nNext.Y_plus_X.l2) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 192#64) .full (nNext.Y_minus_X.l0 ++ nNext.Y_plus_X.l4) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 208#64) .full (nNext.Y_minus_X.l2 ++ nNext.Y_minus_X.l1) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 224#64) .full (nNext.Y_minus_X.l4 ++ nNext.Y_minus_X.l3) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 240#64) .full (nNext.Z.l1 ++ nNext.Z.l0) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 256#64) .full (nNext.Z.l3 ++ nNext.Z.l2) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 272#64) .full (nNext.T2d.l0 ++ nNext.Z.l4) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 288#64) .full (nNext.T2d.l2 ++ nNext.T2d.l1) ∗
     ptsToU128 (p + BitVec.ofNat 64 (160 * k) + 304#64) .full (nNext.T2d.l4 ++ nNext.T2d.l3)) =
    ptsTo p .full (projNielsTableBytes (ns ++ [nNext])) := by
  intro k prev
  have h10 := ptsTo_projNiels51_10u128 (p + BitVec.ofNat 64 (160 * k) + 160#64) .full nNext
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h10
  rw [ptsTo_projNielsTable_append p .full ns [nNext] (by simp; omega),
      projNielsTable_split_last h1 h7, projNielsTableBytes_singleton,
      show p + BitVec.ofNat 64 (160 * ns.length) = p + BitVec.ofNat 64 (160 * k) + 160#64 by
        rw [show ns.length = k + 1 by omega, BitVec.add_assoc, bv64_mul160_succ]]
  simp only [BitVec.add_assoc]; rw [h10]; simp only [sepConj_assoc]; rfl

theorem ptsToUninit_160_4x40 (p : BitVec 64) :
    ptsToUninit p 160 = (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗
      ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40) := by
  rw [show (160 : Nat) = 40 + (40 + (40 + 40)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsToUninit_120_3x40 (p : BitVec 64) :
    ptsToUninit p 120 = (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40) := by
  rw [show (120 : Nat) = 40 + (40 + 40) from rfl]
  iterate 2 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 3. Shared VDec `LowIR` Call & Control-Flow Combinators -/

theorem irFnOk_abiSret1 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv}
    {s : AtomSep.AbiSpec} {retCount : Nat}
    (h : ∀ ab sret a0,
      VDec.IR.IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗
          VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0]
        (s.pre { x8 := sret, x0 := a0 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗
              VDec.IR.allocasUninit ab [] 0
          | _ => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0] retCount)) :
    VDec.IR.IRFnOk fn callees (VDec.Lift.abiCallSpecSret 1 retCount s) := by
  intro ab args
  match args with
  | [.i64 sret, .i64 a0] => exact h ab sret a0
  | [] | .i32 _ :: _ | .v128 _ :: _ | .flags _ :: _
  | [.i64 _] | [.i64 _, .i32 _] | [.i64 _, .v128 _] | [.i64 _, .flags _] =>
    exact VDec.IR.IRReaches.pure_left False.elim
  | .i64 _ :: v1 :: _ :: _ => cases v1 <;> exact VDec.IR.IRReaches.pure_left False.elim

theorem irReaches_nat_loop_tail {α : Type} (measure : α → Nat)
    {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp} {bid : VDec.IR.BlockId}
    (argsOf : α → List VDec.IR.Val) (invOf : α → SepProp)
    (hstep : ∀ s : α,
      (∀ s' : α, measure s' < measure s →
        VDec.IR.IRReaches fn callees ab post bid (argsOf s') (invOf s') tailPost) →
      VDec.IR.IRReaches fn callees ab post bid (argsOf s) (invOf s) tailPost)
    (s0 : α) :
    VDec.IR.IRReaches fn callees ab post bid (argsOf s0) (invOf s0) tailPost :=
  (InvImage.wf measure Nat.lt_wfRel.wf).induction s0 hstep

theorem irReaches_condBr_bupd {P Q : SepProp} {b : Bool} {fn cal ab post tailPost blk1 args1 blk2 args2}
    (hb : P ⊢ |==> Q)
    (h1 : b = true → VDec.IR.IRReaches fn cal ab post blk1 args1 Q tailPost)
    (h2 : b = false → VDec.IR.IRReaches fn cal ab post blk2 args2 Q tailPost) :
    (b = true → VDec.IR.IRReaches fn cal ab post blk1 args1 P tailPost) ∧
    (b = false → VDec.IR.IRReaches fn cal ab post blk2 args2 P tailPost) :=
  ⟨fun h => VDec.IR.IRReaches.bupd hb (h1 h), fun h => VDec.IR.IRReaches.bupd hb (h2 h)⟩

private theorem wpOps_call_sret_ex {α : Type} {Qpred : α → Prop}
    {callees ab symId argIdxs rest env P R kCont}
    {arity : Nat} {spec : AtomSep.AbiSpec} {argVals : List VDec.IR.Val}
    {PreSep OutSep : SepProp} {OutBody : α → SepProp}
    (hsym : callees.hasCall symId (VDec.Lift.abiCallSpecSret arity 0 spec))
    (hargs : VDec.IR.envGetList env argIdxs = argVals)
    (hpre_spec : PreSep ⊢ (VDec.Lift.abiCallSpecSret arity 0 spec).pre argVals)
    (hpost_spec : (VDec.Lift.abiCallSpecSret arity 0 spec).post argVals [] ⊢
      (AtomSep.sepExists fun x : α => ⌜Qpred x⌝ ∗ OutBody x) ∗ OutSep)
    (hent : P ⊢ PreSep ∗ R)
    (hnext : ∀ x : α, Qpred x →
      VDec.IR.wpOps callees ab rest env (OutBody x ∗ OutSep ∗ R) kCont) :
    VDec.IR.wpOps callees ab (.call symId argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret arity 0 spec) (R := R) hsym ?_ ?_
  · rw [hargs]; exact Entails.trans hent (sepConj_mono_left R hpre_spec)
  · rw [hargs]
    refine VDec.IR.wpOps.conseq (Entails.trans (sepConj_mono_left R hpost_spec) (by sep_perm)) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro x
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hx
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext x hx)

theorem wpOps_call_fe51Mul {callees ab symId argIdxs rest env P R dst pA pB dqA dqB a b kCont}
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hsym : callees.hasCall symId (VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dqA dqB a b)) := by
      exact ⟨_, _, _, _, _, _, _, rfl⟩)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 pA, .i64 pB] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = fpMul (fe51ToFp a) (fe51ToFp b) →
      VDec.IR.wpOps callees ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R) kCont) :
    VDec.IR.wpOps callees ab (.call symId argIdxs 0 :: rest) env P kCont :=
  wpOps_call_sret_ex (α := Fe51) (R := R)
    (Qpred := fun t => Fe51Tight t ∧ fe51ToFp t = fpMul (fe51ToFp a) (fe51ToFp b))
    (PreSep := ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b))
    (OutBody := fun t => ptsTo dst .full (fe51Bytes t))
    (OutSep := ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b))
    hsym hargs
    (by ir_abi_simp; dsimp only [fe51MulSpec]
        exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, ha, hb, hdst, hpA, hpB⟩ Entails.rfl)
    (by ir_abi_simp; dsimp only [fe51MulSpec]; exact Entails.rfl)
    (Entails.trans hent (by sep_perm))
    (fun t ⟨ht, hfp⟩ => VDec.IR.wpOps.conseq (by sep_perm) (hnext t ht hfp))

theorem wpOps_call_edAddProjNiels {callees ab symId argIdxs rest env P R dst sPtr oPtr dqS dqO p n Q Rpt kCont}
    (hp : Ed51Valid p Q) (hn : ProjNiels51Valid n Rpt)
    (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hs : sPtr.toNat + 160 ≤ 2 ^ 64) (ho : oPtr.toNat + 160 ≤ 2 ^ 64)
    (hsym : callees.hasCall symId (VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dqS dqO p n Q Rpt)) := by
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 sPtr, .i64 oPtr] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 160 ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO (projNiels51Bytes n) ∗ R)
    (hnext : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Rpt) →
      VDec.IR.wpOps callees ab rest env
        (ptsTo dst .full (completed51Bytes c) ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO (projNiels51Bytes n) ∗ R) kCont) :
    VDec.IR.wpOps callees ab (.call symId argIdxs 0 :: rest) env P kCont :=
  wpOps_call_sret_ex (α := Completed51Point) (R := R)
    (Qpred := fun c => Completed51Valid c (edAdd Q Rpt))
    (PreSep := ptsToUninit dst 160 ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO (projNiels51Bytes n))
    (OutBody := fun c => ptsTo dst .full (completed51Bytes c))
    (OutSep := ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO (projNiels51Bytes n))
    hsym hargs
    (by ir_abi_simp; dsimp only [edAddProjNielsSpec]
        exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, hp, hn, hdst, hs, ho⟩ Entails.rfl)
    (by ir_abi_simp; dsimp only [edAddProjNielsSpec]; exact Entails.rfl)
    (Entails.trans hent (by sep_perm))
    (fun c hc => VDec.IR.wpOps.conseq (by sep_perm) (hnext c hc))

theorem wpOps_call_projDouble {callees ab symId argIdxs rest env P R dst src dqIn p Q kCont}
    (hp : Proj51Valid p Q) (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hsrc : src.toNat + 120 ≤ 2 ^ 64)
    (hsym : callees.hasCall symId (VDec.Lift.abiCallSpecSret 1 0 (projDoubleSpec dst src dqIn p Q)) := by
      exact ⟨_, _, _, _, _, rfl⟩)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 src] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 160 ∗ ptsTo src dqIn (proj51Bytes p) ∗ R)
    (hnext : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Q) →
      VDec.IR.wpOps callees ab rest env
        (ptsTo dst .full (completed51Bytes c) ∗ ptsTo src dqIn (proj51Bytes p) ∗ R) kCont) :
    VDec.IR.wpOps callees ab (.call symId argIdxs 0 :: rest) env P kCont :=
  wpOps_call_sret_ex (α := Completed51Point) (R := R)
    (Qpred := fun c => Completed51Valid c (edAdd Q Q))
    (PreSep := ptsToUninit dst 160 ∗ ptsTo src dqIn (proj51Bytes p))
    (OutBody := fun c => ptsTo dst .full (completed51Bytes c))
    (OutSep := ptsTo src dqIn (proj51Bytes p))
    hsym hargs
    (by ir_abi_simp; dsimp only [projDoubleSpec]
        exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hp, hdst, hsrc⟩ Entails.rfl)
    (by ir_abi_simp; dsimp only [projDoubleSpec]; exact Entails.rfl)
    (Entails.trans hent (by sep_perm))
    (fun c hc => VDec.IR.wpOps.conseq (by sep_perm) (hnext c hc))

theorem wpOps_call_memcpy1280 {callees ab symId argIdxs rest env P R dst src ns8 kCont}
    (h8 : ns8.length = 8) (hdst : dst.toNat + 1280 ≤ 2 ^ 64) (hsrc : src.toNat + 1280 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs =
      [.i64 dst, .i64 src, .i64 (BitVec.zeroExtend 64 (0x500#32 : BitVec 32))])
    (hsym : callees.hasCall symId
      (VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec .full (projNielsTableBytes ns8))) := by
      exact ⟨_, _, rfl⟩)
    (hent : P ⊢ ptsToUninit dst 1280 ∗ ptsTo src .full (projNielsTableBytes ns8) ∗ R)
    (hnext : ∀ r0 : BitVec 64, VDec.IR.wpOps callees ab rest (.i64 r0 :: env)
      (ptsTo dst .full (projNielsTableBytes ns8) ∗ ptsTo src .full (projNielsTableBytes ns8) ∗ R) kCont) :
    VDec.IR.wpOps callees ab (.call symId argIdxs 1 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec .full (projNielsTableBytes ns8)))
    (R := R) hsym ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [memcpyUninitSpec]
    rw [show (BitVec.zeroExtend 64 (0x500#32 : BitVec 32)).toNat = 1280 by decide]
    have hpre : (projNielsTableBytes ns8).length = 1280 ∧ dst.toNat + 1280 ≤ 2 ^ 64 ∧ src.toNat + 1280 ≤ 2 ^ 64 :=
      ⟨by rw [length_projNielsTableBytes, h8], hdst, hsrc⟩
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hpre hent) (by sep_perm)
  · intro r0; rw [hargs]; ir_abi_simp; dsimp only [memcpyUninitSpec]
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext r0)

/-- Shared 4×`fe51Mul` step converting `Completed51Point` at `ab 0 + compOff` to `Ed51Point` at `ab 0 + dstOff`. -/
theorem wpOps_completed_to_ed51 {callees ab mulSym rest env P R c Q kCont}
    {total dstOff compOff : Nat}
    (hab : (ab 0).toNat + total ≤ 2 ^ 48) (hdst : dstOff + 160 ≤ total) (hcomp : compOff + 160 ≤ total)
    (hc : Completed51Valid c Q)
    (hsym : ∀ dst pA pB dqA dqB a b,
      callees.hasCall mulSym (VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dqA dqB a b)))
    (hent : P ⊢ ptsTo (ab 0 + BitVec.ofNat 64 compOff) .full (completed51Bytes c) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 dstOff) 160 ∗ R)
    (hnext : ∀ ed : Ed51Point, Ed51Valid ed Q →
      VDec.IR.wpOps callees ab rest
        (.i64 (ab 0 + BitVec.ofInt 64 (compOff + 40 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (compOff : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (dstOff + 120 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (compOff + 120 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (compOff + 80 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (dstOff + 80 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (compOff + 80 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (compOff + 40 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (dstOff + 40 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (compOff + 120 : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (compOff : Nat)) ::
         .i64 (ab 0 + BitVec.ofInt 64 (dstOff : Nat)) :: env)
        (ptsToUninit (ab 0 + BitVec.ofNat 64 compOff) 160 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full (ed51Bytes ed) ∗ R) kCont) :
    VDec.IR.wpOps callees ab
      (.call mulSym [2, 1, 0] 0 ::
       .pure (.allocaAddr 0 (dstOff + 40 : Nat)) [] :: .pure (.allocaAddr 0 (compOff + 40 : Nat)) [] ::
       .pure (.allocaAddr 0 (compOff + 80 : Nat)) [] :: .call mulSym [2, 1, 0] 0 ::
       .pure (.allocaAddr 0 (dstOff + 80 : Nat)) [] :: .pure (.allocaAddr 0 (compOff + 80 : Nat)) [] ::
       .pure (.allocaAddr 0 (compOff + 120 : Nat)) [] :: .call mulSym [2, 1, 0] 0 ::
       .pure (.allocaAddr 0 (dstOff + 120 : Nat)) [] :: .pure (.allocaAddr 0 (compOff : Nat)) [] ::
       .pure (.allocaAddr 0 (compOff + 40 : Nat)) [] :: .call mulSym [2, 1, 0] 0 :: rest)
      (.i64 (ab 0 + BitVec.ofInt 64 (compOff + 120 : Nat)) ::
       .i64 (ab 0 + BitVec.ofInt 64 (compOff : Nat)) ::
       .i64 (ab 0 + BitVec.ofInt 64 (dstOff : Nat)) :: env) P kCont := by
  obtain ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hc
  have hof0 : ∀ a : Nat, BitVec.ofInt 64 (a : Int) = BitVec.ofNat 64 a := fun _ => rfl
  have hadd : ∀ a b : Nat, ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ab 0 + BitVec.ofNat 64 (a + b) := by
    intro a b; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
  refine VDec.IR.wpOps.conseq (Entails.trans hent (by
    rw [ptsTo_completed51_fields (ab 0 + BitVec.ofNat 64 compOff) .full c,
        ptsToUninit_160_4x40 (ab 0 + BitVec.ofNat 64 dstOff)]
    simp only [hadd]; sep_perm)) ?_
  apply wpOps_call_fe51Mul hcX hcT (ab_slot_bnd hab (off := dstOff) (by omega))
    (ab_slot_bnd hab (off := compOff) (by omega)) (ab_slot_bnd hab (off := compOff + 120) (by omega))
    (hsym _ _ _ _ _ _ _) (by simp only [VDec.IR.envGetList, VDec.IR.envGet, hof0]) (by sep_frame; exact Entails.rfl)
  intro X' hXt hXfp; iterate 3 (apply VDec.IR.wpOps_pure_intro)
  apply wpOps_call_fe51Mul hcY hcZ (ab_slot_bnd hab (off := dstOff + 40) (by omega))
    (ab_slot_bnd hab (off := compOff + 40) (by omega)) (ab_slot_bnd hab (off := compOff + 80) (by omega))
    (hsym _ _ _ _ _ _ _) (by simp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.evalPureOp, hof0])
    (by sep_frame; exact Entails.rfl)
  intro Y' hYt hYfp; iterate 3 (apply VDec.IR.wpOps_pure_intro)
  apply wpOps_call_fe51Mul hcZ hcT (ab_slot_bnd hab (off := dstOff + 80) (by omega))
    (ab_slot_bnd hab (off := compOff + 80) (by omega)) (ab_slot_bnd hab (off := compOff + 120) (by omega))
    (hsym _ _ _ _ _ _ _) (by simp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.evalPureOp, hof0])
    (by sep_frame; exact Entails.rfl)
  intro Z' hZt hZfp; iterate 3 (apply VDec.IR.wpOps_pure_intro)
  apply wpOps_call_fe51Mul hcX hcY (ab_slot_bnd hab (off := dstOff + 120) (by omega))
    (ab_slot_bnd hab (off := compOff) (by omega)) (ab_slot_bnd hab (off := compOff + 40) (by omega))
    (hsym _ _ _ _ _ _ _) (by simp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.evalPureOp, hof0])
    (by sep_frame; exact Entails.rfl)
  intro T' hTt hTfp
  let ed : Ed51Point := ⟨X', Y', Z', T'⟩
  have hed : Ed51Valid ed Q := completedAsExtended_valid hc hXt hYt hZt hTt hXfp hYfp hZfp hTfp
  refine VDec.IR.wpOps_bupd (Q :=
    ptsToUninit (ab 0 + BitVec.ofNat 64 compOff) 160 ∗
    ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full (ed51Bytes ed) ∗ R)
    (by rw [ptsTo_ed51_fields (ab 0 + BitVec.ofNat 64 dstOff) .full ed,
            ptsToUninit_160_4x40 (ab 0 + BitVec.ofNat 64 compOff)]
        simp only [hadd, ed]; sep_frame <;> simp [length_fe51Bytes]) ?_
  simpa only [VDec.IR.evalPureOp] using hnext ed hed

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
