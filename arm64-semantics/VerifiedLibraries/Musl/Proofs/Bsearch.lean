/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Bsearch
public import VerifiedLibraries.Musl.Proofs.BsearchAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Generated.BsearchV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# ProofLib V4 Shallow `bsearch` Proof (`VerifiedLibraries.Musl.Proofs.Bsearch`)

Canonical zero-relocation `ProofLib.V4.Shallow` proof for stock Zig/musl `bsearch`
(`stackNeed = 96 + cmpStack`, `0` relocations, indirect comparator call via `BLR`) backed by
the out-of-source generated `NoTpidr` V4 certificate (`Generated/BsearchV4`):
- `bsearchCmpSpec`: higher-order comparator ABI specification (`compar(key, base + idx * size)`)
- `bsearchSpec`: full `bsearch(key, base, nmemb, size, compar)` ABI specification
- `bsearch_codeAtom_ok`, `bsearch_atom_ok`, `bsearch_codeAtom_sym_ok`, `bsearch_sym_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.BsearchV4

public section

/-- Higher-order comparator ABI specification for `compar(key, base + idx * size)`. -/
@[expose] def bsearchCmpSpec (key base : BitVec 64) (size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) (idx : Nat) : AbiSpec where
  stackNeed := cmpStack
  pre := fun rb => ⌜rb.x0 = key ∧ rb.x1 = base + BitVec.ofNat 64 (idx * size)⌝ ∗ Inv
  post := fun _ rb' =>
    ⌜(rb'.x0.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
      (rb'.x0.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝ ∗ Inv

/-- ABI specification for `bsearch(key, base, nmemb, size, compar)`. -/
@[expose] def bsearchSpec (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) : AbiSpec where
  stackNeed := 96 + cmpStack
  pre := fun rb =>
    ⌜rb.x0 = key ∧ rb.x1 = base ∧ rb.x2.toNat = nmemb ∧ rb.x3.toNat = size ∧
      rb.x4 = compar⌝ ∗ Inv
  post := fun _ rb' =>
    ⌜rb'.x0 = bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb)⌝ ∗ Inv

#derive_abi_frames bsearchCmpSpec
#derive_abi_frames bsearchSpec

end

/-! ## 1. Local Stepping Macros, Bitvector Identities & Shallow State -/

local macro "v4_br" : tactic =>
  `(tactic| (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_br_erased ?_;
             rw [arm64_logic_entails];
             simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.reverse, List.reverseAux,
               List.map, List.getD_cons_zero, List.getD_cons_succ]))

local macro "v4_step_all" : tactic =>
  `(tactic| repeat (first
    | wp_erased_steps
    | v4_br
    | (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_ret_erased ?_;
       rw [arm64_logic_entails];
       simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.reverse, List.reverseAux,
         List.map, List.getD_cons_zero, List.getD_cons_succ])))

private def invShallowState (Inv : SepProp) : ShallowState Unit SepProp where
  interpState := fun _ => Inv

private def emptyWorld : WorldState Unit := ⟨⟨[], fun _ => []⟩, ()⟩

private theorem interpWorld_invShallowState (Inv : SepProp) :
    interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) (invShallowState Inv) emptyWorld = Inv := by
  simp only [interpWorld, invShallowState, emptyWorld, interp, interpFrom,
    ipm_atomsep_sepConj, ipm_atomsep_emp, emp_sepConj]

private theorem interpWorld_invShallowState_arch (Inv : SepProp) :
    interpWorld (L := arm64V4Arch.logic) (invShallowState Inv) emptyWorld = Inv :=
  interpWorld_invShallowState Inv

private def cmpV4Spec (key base : BitVec 64) (size : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) (idx : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜args = [.int .w64 key, .int .w64 (base + BitVec.ofNat 64 (idx * size))]⌝ ∗ Inv
  post := fun _ rets =>
    ∃ₛ ret : BitVec 64,
      ⌜rets = [.int .w64 ret] ∧
        (ret.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
        (ret.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝ ∗ Inv

private def bsearchV4Spec (key base compar : BitVec 64) (nmemb size : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜∃ x2 x3 : BitVec 64, x2.toNat = nmemb ∧ x3.toNat = size ∧
      args = [.int .w64 key, .int .w64 base, .int .w64 x2, .int .w64 x3, .int .w64 compar]⌝ ∗ Inv
  post := fun _ rets =>
    ⌜rets = [.int .w64 (bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb))]⌝ ∗ Inv

private theorem bv64_sub_ofNat {lo hi : Nat} (hle : lo ≤ hi) :
    BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = BitVec.ofNat 64 (hi - lo) := by
  have h : hi = (hi - lo) + lo := by omega
  conv => lhs; lhs; rw [h, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

private theorem bv64_ushiftRight_one_ofNat {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n / 2 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem bv64_mid_eq {lo hi : Nat} (hle : lo ≤ hi) (hhi : hi < 2 ^ 64) :
    BitVec.ofNat 64 lo + ((BitVec.ofNat 64 hi - BitVec.ofNat 64 lo) >>> 1) =
      BitVec.ofNat 64 (lo + (hi - lo) / 2) := by
  rw [bv64_sub_ofNat hle, bv64_ushiftRight_one_ofNat (by omega), ← BitVec.ofNat_add]

private theorem bv64_mul_size_eq (mid : Nat) {x3 : BitVec 64} {size : Nat} (hx3 : x3.toNat = size) :
    BitVec.ofNat 64 mid * x3 = BitVec.ofNat 64 (mid * size) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, hx3]

private theorem bv64_ule_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = decide (b ≤ a) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv32_zext64_trunc32 (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem matches_bsearchAtomOf (id : AtomId) :
    matchesNoRelocAtom bsearchCanonAtom (bsearchAtomOf id) = true := by
  simp [matchesNoRelocAtom, bsearchCanonAtom, bsearchAtomOf]

/-! ## 2. V4 Shallow `RegionLiftTerm` Proof of `bsearch_l1` -/

private theorem bsearch_regionLift
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {key base compar : BitVec 64} {nmemb size : Nat}
    {Inv : SepProp} {cmpOrd : Nat → Ordering}
    (hInd : ∀ idx < nmemb,
      envCtx.callsInd compar 1 (cmpV4Spec key base size Inv cmpOrd idx)) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg bsearch_l1 ab
      ((bsearchV4Spec key base compar nmemb size Inv cmpOrd).post [])
      ((bsearchV4Spec key base compar nmemb size Inv cmpOrd).post [])
      onExit (invShallowState Inv)
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8], exits := [] }
      (fun args w => w = emptyWorld ∧ ∃ x2 x3 : BitVec 64,
        x2.toNat = nmemb ∧ x3.toNat = size ∧
        args = [.int .w64 key, .int .w64 base, .int .w64 x2, .int .w64 x3, .int .w64 compar])
      (fun _ _ _ => False) := by
  let post := (bsearchV4Spec key base compar nmemb size Inv cmpOrd).post []
  let stSpec := invShallowState Inv
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w = emptyWorld ∧ nmemb < 2 ^ 64 ∧ ∃ (x3 : BitVec 64) (lo hi : Nat),
      x3.toNat = size ∧ lo < hi ∧ hi ≤ nmemb ∧
      pureBsearchOrd cmpOrd lo hi = pureBsearchOrd cmpOrd 0 nmemb ∧
      largs = [.int .w64 compar, .int .w64 x3, .int .w64 base, .int .w64 key,
               .int .w64 (BitVec.ofNat 64 hi), .int .w64 (BitVec.ofNat 64 lo),
               .int .w64 2#64]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with
    | [_, _, _, _, .int .w64 hiv, .int .w64 lov, _] => hiv.toNat - lov.toNat
    | _ => 0
  have hRetZero : ∀ (w : WorldState Unit) (F : SepProp),
      w = emptyWorld → pureBsearchOrd cmpOrd 0 nmemb = none →
      (interpWorld (L := arm64V4Arch.logic) stSpec w ∗ F) ⊢ post [.int .w64 0#64] := by
    intro w F hw hnone
    subst hw
    refine Entails.trans (sepConj_elim_left _ F) ?_
    rw [interpWorld_invShallowState_arch]
    exact pure_sepConj_intro_left (by simp [bsearchResPtr, hnone]) (Entails.refl _)
  have hRetSome : ∀ (w : WorldState Unit) (F : SepProp) (mid : Nat),
      w = emptyWorld → pureBsearchOrd cmpOrd 0 nmemb = some mid →
      (interpWorld (L := arm64V4Arch.logic) stSpec w ∗ F) ⊢
        post [.int .w64 (base + BitVec.ofNat 64 (mid * size))] := by
    intro w F mid hw hsome
    subst hw
    refine Entails.trans (sepConj_elim_left _ F) ?_
    rw [interpWorld_invShallowState_arch]
    exact pure_sepConj_intro_left (by simp [bsearchResPtr, hsome]) (Entails.refl _)
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg bsearch_l1 ab post post onExit
      stSpec { entry := 4, bodyBlocks := [4, 2, 5, 3, 6, 7, 8], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hw, hnm_lt, x3, lo, hi, hx3, hlt, hhi, hResEq, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hw; subst hargs
    have hmEq : hi - lo = m := by
      simp only [loopMeas, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64)] at hmeas
      exact hmeas
    let mid := lo + (hi - lo) / 2
    have hmid_lt : mid < nmemb := by omega
    have hmid_bv : BitVec.ofNat 64 lo +
        ((BitVec.ofNat 64 hi - BitVec.ofNat 64 lo) >>> 1) =
        BitVec.ofNat 64 mid := bv64_mid_eq (by omega) (by omega)
    have helem_bv : base + BitVec.ofNat 64 mid * x3 = base + BitVec.ofNat 64 (mid * size) := by
      rw [bv64_mul_size_eq mid hx3]
    wp_erased_enter
    wp_erased_steps
    rw [← arm64_logic_entails]
    refine ProofLib.V4.Tactics.wpOps_callInd_erased_rule_args (A := arm64V4Arch)
      (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
      (tgt := compar)
      (argVals := [.int .w64 key, .int .w64 (base + BitVec.ofNat 64 (mid * size))])
      (spec := cmpV4Spec key base size Inv cmpOrd mid) (F := F)
      rfl
      (by simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_or, hmid_bv, helem_bv])
      (hInd mid hmid_lt)
      (by rw [arm64_logic_entails, arm64_logic_sepConj, interpWorld_invShallowState_arch]
          exact sepConj_mono_left F (pure_sepConj_intro_left rfl (Entails.refl _)))
      fun rets => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj, cmpV4Spec]
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun ret => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hRets, hEq, hLt⟩ => ?_
    subst hRets
    rw [← interpWorld_invShallowState_arch Inv]
    wp_erased_steps
    have hShift := bv32_ushiftRight31_eq_slt (ret.truncate 32)
    have hMod31 : (31#32 : BitVec 32).toNat % 32 = 31 := by decide
    rcases hOrd : cmpOrd mid with _ | _ | _
    · -- Case `.lt`: recurse on `[lo, mid)` via block 5 → block 3 → (block 7 | block 4)
      rw [hOrd] at hEq hLt
      have hEqF : (ret.truncate 32 == 0#32) = false := by simpa using hEq
      have hLtT : (ret.truncate 32).slt 0#32 = true := by simpa using hLt
      have hResNext : pureBsearchOrd cmpOrd lo mid = pureBsearchOrd cmpOrd 0 nmemb := by
        rw [← hResEq, pureBsearchOrd_step_lt cmpOrd hlt hOrd]
      simp only [W.bits, BitVec.sub_zero, hEqF, Bool.false_eq_true, ↓reduceIte, Val.ty,
        ↓reduceDIte, hMod31, hShift, hLtT, bv32_zext64_trunc32]
      rw [ite_eq_right (by decide)]
      wp_erased_enter; wp_erased_steps
      rw [ite_eq_left (by decide)]
      wp_erased_enter; wp_erased_steps
      rw [hmid_bv, BitVec.zero_or, bv64_ule_ofNat_eq (by omega) (by omega)]
      by_cases hNext : lo < mid
      · rw [ite_eq_right (by simp [show ¬(mid ≤ lo) by omega])]
        refine hExit 4 _ emptyWorld (by simp) (Or.inl ⟨rfl, ⟨rfl, hnm_lt, x3, lo, mid,
          hx3, hNext, by omega, hResNext, rfl⟩, ?_⟩)
        simp only [loopMeas, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64)]
        omega
      · rw [ite_eq_left (by simp [show mid ≤ lo by omega])]
        v4_step_all
        exact hRetZero emptyWorld F rfl (by rw [← hResNext, pureBsearchOrd_of_ge cmpOrd (by omega)])
    · -- Case `.eq`: found at `mid` via block 5 → block 6 → block 8
      rw [hOrd] at hEq
      have hEqT : (ret.truncate 32 == 0#32) = true := by simpa using hEq
      have hResHit : pureBsearchOrd cmpOrd 0 nmemb = some mid := by
        rw [← hResEq, pureBsearchOrd_step_eq cmpOrd hlt hOrd]
      simp only [W.bits, BitVec.sub_zero, hEqT, ↓reduceIte, Val.ty, ↓reduceDIte]
      rw [ite_eq_right (by decide)]
      wp_erased_enter; wp_erased_steps
      rw [ite_eq_right (by decide)]
      v4_step_all
      rw [hmid_bv, helem_bv, BitVec.zero_or]
      exact hRetSome emptyWorld F mid rfl hResHit
    · -- Case `.gt`: recurse on `[mid + 1, hi)` via block 2 → block 3 → (block 7 | block 4)
      rw [hOrd] at hEq hLt
      have hEqF : (ret.truncate 32 == 0#32) = false := by simpa using hEq
      have hLtF : (ret.truncate 32).slt 0#32 = false := by simpa using hLt
      have hResNext : pureBsearchOrd cmpOrd (mid + 1) hi = pureBsearchOrd cmpOrd 0 nmemb := by
        rw [← hResEq, pureBsearchOrd_step_gt cmpOrd hlt hOrd]
      simp only [W.bits, BitVec.sub_zero, hEqF, Bool.false_eq_true, ↓reduceIte, Val.ty,
        ↓reduceDIte, hMod31, hShift, hLtF, bv32_zext64_trunc32]
      rw [ite_eq_left (by decide)]
      wp_erased_enter; wp_erased_steps
      wp_erased_enter; wp_erased_steps
      have hmid1 : BitVec.ofNat 64 mid + 1#64 = BitVec.ofNat 64 (mid + 1) :=
        (BitVec.ofNat_add mid 1).symm
      rw [hmid_bv, hmid1, bv64_ule_ofNat_eq (by omega) (by omega)]
      by_cases hNext : mid + 1 < hi
      · rw [ite_eq_right (by simp [show ¬(hi ≤ mid + 1) by omega])]
        refine hExit 4 _ emptyWorld (by simp) (Or.inl ⟨rfl, ⟨rfl, hnm_lt, x3, mid + 1, hi,
          hx3, hNext, hhi, hResNext, rfl⟩, ?_⟩)
        simp only [loopMeas, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : mid + 1 < 2 ^ 64)]
        omega
      · rw [ite_eq_left (by simp [show hi ≤ mid + 1 by omega])]
        v4_step_all
        exact hRetZero emptyWorld F rfl (by rw [← hResNext, pureBsearchOrd_of_ge cmpOrd (by omega)])
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0, 1, 7, 8], exits := [4] })
    (midPost := fun b largs w => b = 4 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hw, x2, x3, hx2, hx3, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hw; subst hargs
    have hnm_lt : nmemb < 2 ^ 64 := by rw [← hx2]; exact x2.isLt
    wp_erased_steps
    by_cases hz : x2 = 0#64
    · subst hz; rw [ite_eq_left (by decide)]; v4_step_all
      have hnm0 : nmemb = 0 := by simpa using hx2.symm
      exact hRetZero emptyWorld F rfl (by rw [hnm0, pureBsearchOrd_of_ge cmpOrd (Nat.le_refl 0)])
    · have hcond : (x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hz
      have hpos : 0 < nmemb := by
        rcases Nat.eq_zero_or_pos nmemb with h0 | hp
        · exfalso; apply hz; apply BitVec.eq_of_toNat_eq; simp [hx2, h0]
        · exact hp
      have hx2_eq : x2 = BitVec.ofNat 64 nmemb := by
        apply BitVec.eq_of_toNat_eq; simp [hx2, Nat.mod_eq_of_lt hnm_lt]
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_enter; wp_erased_steps
      exact hExit 4 _ emptyWorld (by simp)
        ⟨rfl, rfl, hnm_lt, x3, 0, nmemb, hx3, hpos, Nat.le_refl _, rfl,
          by simp [hx2_eq]⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

/-! ## 3. Public Template Theorems -/

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `bsearch` (`0` relocations, `NoTpidr`,
    symbolic comparator stack `cmpStack` with total `stackNeed := 96 + cmpStack`). -/
theorem bsearch_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx))
    (hMatch : matchesNoRelocAtom bsearchCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) := by
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun tgt ccId sp =>
      tgt = compar ∧ ccId = 1 ∧ ∃ idx, idx < nmemb ∧ sp = cmpV4Spec key base size Inv cmpOrd idx
    callConvs := bsearch_ccTable
  }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
      bsearch_cc (96 + cmpStack) .sysv bsearch_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit bsearchCanonAtom
      (constAtomAddrPlacement atom.id pl) ctx bsearch_ccTable bsearch_cc bsearch_hints bsearch_l1
      envCtx cmpStack (fun _ => 0)
      (by rfl)
      (by intro l hl; exact hl)
      (Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch))
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
      bsearch_atom_ok
      bsearch_no_tpidr
      (by intro _ h; cases h)
      (by intro _ _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc spec hDesc hLookup hCall => by
        simp only [bsearch_hints, List.mem_singleton] at hDesc
        subst hDesc
        have hCc : calleeCc = tplCc2_1 := by
          have : bsearch_ccTable.lookup 1 = some tplCc2_1 := rfl
          rw [this] at hLookup; exact (Option.some.inj hLookup).symm
        subst hCc
        rcases hCall with ⟨rfl, _, idx, hIdx, rfl⟩
        refine ⟨cmpStack, CallSig.c 2 1 cmpStack .sysv, Nat.le_refl _,
          callConvToCallSig?_tplCc2_1 cmpStack, ?_⟩
        refine fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_tplCc2_1 cmpStack)
          (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) (hcmp idx hIdx)
        · change (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1] =
              [Val.int .w64 key, Val.int .w64 (base + BitVec.ofNat 64 (idx * size))]⌝ ∗ Inv) ⊢
            (⌜rb.x0 = key ∧ rb.x1 = base + BitVec.ofNat 64 (idx * size)⌝ ∗ Inv)
          refine pure_sepConj_elim_left fun hEq => pure_sepConj_intro_left ?_ (Entails.refl _)
          simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hEq
          exact ⟨hEq.1, hEq.2⟩
        · change (⌜(rb'.x0.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
              (rb'.x0.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝ ∗ Inv) ⊢
            (∃ₛ ret : BitVec 64,
              ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 ret] ∧
                (ret.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
                (ret.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝ ∗ Inv)
          refine pure_sepConj_elim_left fun ⟨hE, hL⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
          exact pure_sepConj_intro_left ⟨rfl, hE, hL⟩ (Entails.refl _))).forget
  have hAbi := abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (stSpec := invShallowState Inv)
    (callSpec := bsearchV4Spec key base compar nmemb size Inv cmpOrd)
    rfl rfl rfl hLower
    (fun args => by
      dsimp only [bsearchV4Spec]
      refine pure_sepConj_elim_left fun hArgs => ?_
      refine Entails.trans ?_ (sepExists_intro _ emptyWorld)
      rw [interpWorld_invShallowState]
      exact pure_sepConj_intro_left ⟨rfl, hArgs⟩ (Entails.refl _))
    (fun _ _ => bsearch_regionLift (fun idx hIdx => ⟨rfl, rfl, idx, hIdx, rfl⟩))
  refine AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec bsearch_cc (96 + cmpStack)
      (bsearchV4Spec key base compar nmemb size Inv cmpOrd))
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hAbi
  · change (⌜rb.x0 = key ∧ rb.x1 = base ∧ rb.x2.toNat = nmemb ∧ rb.x3.toNat = size ∧
        rb.x4 = compar⌝ ∗ Inv) ⊢
      (⌜∃ x2 x3 : BitVec 64, x2.toNat = nmemb ∧ x3.toNat = size ∧
        [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x3,
          Val.int .w64 rb.x4] =
        [Val.int .w64 key, Val.int .w64 base, Val.int .w64 x2, Val.int .w64 x3,
          Val.int .w64 compar]⌝ ∗ Inv)
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4⟩ =>
      pure_sepConj_intro_left ⟨rb.x2, rb.x3, h2, h3, by simp [h0, h1, h4]⟩ (Entails.refl _)
  · change (⌜[Val.int .w64 rb'.x0] =
        [Val.int .w64 (bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb))]⌝ ∗ Inv) ⊢
      (⌜rb'.x0 = bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb)⌝ ∗ Inv)
    refine pure_sepConj_elim_left fun hRet => pure_sepConj_intro_left ?_ (Entails.refl _)
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet
    exact hRet

/-- `AtomId`-parametric V4 proof for `bsearch` over `bsearchAtomOf id`. -/
theorem bsearch_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hcode : ctx ⊢ CodeAtomLoaded (bsearchAtomOf id) pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) :=
  bsearch_codeAtom_ok hcode key base compar nmemb size cmpStack Inv cmpOrd hcmp
    (matches_bsearchAtomOf id)

/-- Symbol-address V4 proof for `bsearch` over any matching `CodeAtom`. -/
theorem bsearch_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "bsearch" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx))
    (hMatch : matchesNoRelocAtom bsearchCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "bsearch") ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) := by
  rw [hsym]
  exact bsearch_codeAtom_ok hcode key base compar nmemb size cmpStack Inv cmpOrd hcmp hMatch

/-- Symbol-address V4 proof for `bsearch` over `bsearchAtomOf id`. -/
theorem bsearch_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "bsearch" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (bsearchAtomOf id) pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx)) :
    AbiCallOk onExit (pl.symAddr "bsearch") ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) :=
  bsearch_codeAtom_sym_ok hsym hcode key base compar nmemb size cmpStack Inv cmpOrd hcmp
    (matches_bsearchAtomOf id)

end

end VerifiedLibraries.Musl
