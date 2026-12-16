/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.DivTi3V4

/-!
# 128-Bit Division Wrappers (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.DivTi3`)

Placement-generic ProofLib V4 proofs for the `compiler_builtins` 128-bit division
entry points in `RustStdAtoms`:
- `__udivti3` (`udivti3Atom`, 10 insns, `stackNeed := 48`) against `udivti3Spec`
- `__divti3` (`divti3Atom`, 30 insns, `stackNeed := 64`) against `divti3Spec`
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

private theorem u128OfPair_msb (lo hi : BitVec 64) :
    (u128OfPair lo hi).msb = hi.msb := by
  unfold u128OfPair
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
  simp

private theorem sshiftRight_63_eq (x : BitVec 64) :
    x.sshiftRight 63 = if x.msb then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h63 : x.getLsbD 63 = x.msb := (BitVec.msb_eq_getLsbD_last x).symm
  have hnot : ¬ 64 ≤ i := by omega
  simp only [BitVec.getLsbD_sshiftRight, hnot, decide_false, Bool.not_false, Bool.true_and]
  cases hm : x.msb
  · by_cases hlt : 63 + i < 64
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [hlt, ↓reduceIte, h63, hm, Bool.false_eq_true, BitVec.getLsbD_zero]
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true, BitVec.getLsbD_zero]
  · by_cases hlt : 63 + i < 64
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [hlt, ↓reduceIte, h63, hm, BitVec.getLsbD_allOnes, hi, decide_true]
    · simp only [hlt, ↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]

private theorem u128OfPair_neg (lo hi : BitVec 64) :
    u128OfPair (-lo) (if lo = 0#64 then -hi else ~~~hi) = -(u128OfPair lo hi) := by
  apply BitVec.eq_of_toNat_eq
  rw [u128OfPair_toNat, BitVec.toNat_neg (u128OfPair lo hi), u128OfPair_toNat]
  have hlo := lo.isLt
  have hhi := hi.isLt
  by_cases hlo0 : lo = 0#64
  · subst hlo0
    simp only [↓reduceIte, BitVec.neg_zero, BitVec.toNat_zero, Nat.zero_add, BitVec.toNat_neg]
    by_cases hhi0 : hi.toNat = 0
    · simp [hhi0]
    · have h1 : (2 ^ 64 - hi.toNat) % 2 ^ 64 = 2 ^ 64 - hi.toNat := by omega
      have h2 : (2 ^ 128 - 2 ^ 64 * hi.toNat) % 2 ^ 128 = 2 ^ 128 - 2 ^ 64 * hi.toNat := by omega
      rw [h1, h2]
      omega
  · have hlo_pos : 0 < lo.toNat :=
      Nat.pos_of_ne_zero fun h => hlo0 (BitVec.eq_of_toNat_eq (by simpa using h))
    simp only [hlo0, ↓reduceIte, BitVec.toNat_neg, BitVec.toNat_not]
    have h1 : (2 ^ 64 - lo.toNat) % 2 ^ 64 = 2 ^ 64 - lo.toNat := by omega
    have h2 : (2 ^ 128 - (lo.toNat + 2 ^ 64 * hi.toNat)) % 2 ^ 128 =
        2 ^ 128 - (lo.toNat + 2 ^ 64 * hi.toNat) := by omega
    rw [h1, h2]
    omega

private theorem abs128_pair_v4 (lo hi : BitVec 64) :
    let mask := hi.sshiftRight 63
    let xLo := (lo ^^^ mask) - mask
    let xHi := (hi ^^^ mask) - mask - (if BitVec.ult (lo ^^^ mask) mask = true then 1#64 else 0#64)
    u128OfPair xLo xHi =
      if (u128OfPair lo hi).msb then -(u128OfPair lo hi) else u128OfPair lo hi := by
  dsimp only
  rw [u128OfPair_msb, sshiftRight_63_eq]
  cases hm : hi.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero, BitVec.sub_zero]
    have hult : BitVec.ult lo 0#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_zero, decide_eq_false_iff_not]; omega
    simp [hult]
  · simp only [↓reduceIte, BitVec.xor_allOnes]
    have hlo_eq : ~~~lo - BitVec.allOnes 64 = -lo := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_neg]
      have hlo := lo.isLt
      omega
    have hdec : BitVec.ult (~~~lo) (BitVec.allOnes 64) = decide (lo ≠ 0#64) := by
      apply Bool.eq_iff_iff.mpr
      have hlo := lo.isLt
      simp only [BitVec.ult, BitVec.toNat_not, BitVec.toNat_allOnes, decide_eq_true_eq]
      constructor
      · intro h heq; subst heq; simp at h
      · intro hne
        have hpos : 0 < lo.toNat :=
          Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
    have hhi_eq :
        ~~~hi - BitVec.allOnes 64 - (if decide (lo ≠ 0#64) = true then 1#64 else 0#64) =
          if lo = 0#64 then -hi else ~~~hi := by
      have hhi := hi.isLt
      by_cases h : lo = 0#64
      · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          BitVec.sub_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_neg]
        omega
      · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_allOnes]
        simp only [BitVec.toNat_ofNat]
        omega
    rw [hlo_eq, hdec, hhi_eq]
    exact u128OfPair_neg lo hi

private theorem u128Lo_neg (x : BitVec 128) : -u128Lo x = u128Lo (-x) := by
  have h := u128OfPair_neg (u128Lo x) (u128Hi x)
  rw [u128OfPair_lo_hi] at h
  rw [← h, u128Lo_ofPair]

private theorem u128Hi_neg (x : BitVec 128) :
    -u128Hi x - (if u128Lo x = 0#64 then 0#64 else 1#64) = u128Hi (-x) := by
  have h := u128OfPair_neg (u128Lo x) (u128Hi x)
  rw [u128OfPair_lo_hi] at h
  rw [← h, u128Hi_ofPair]
  have hhi := (u128Hi x).isLt
  by_cases hlo : u128Lo x = 0#64
  · simp [hlo]
  · simp only [hlo, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_not]
    simp only [BitVec.toNat_ofNat]
    omega

private theorem abs128_ne_zero {x : BitVec 128} (hx : x ≠ 0#128) :
    (if x.msb then -x else x) ≠ 0#128 := by
  cases x.msb
  · simpa using hx
  · simp only [↓reduceIte]
    intro h
    apply hx
    have hneg := congrArg (- ·) h
    simpa using hneg

private theorem val_ite_w64 (b : Bool) (x y : BitVec 64) :
    (if b = true then Val.int W.w64 x else Val.int W.w64 y) =
    Val.int W.w64 (if b = true then x else y) := by
  cases b <;> rfl

private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem bv64_ofNat_ite01 (b : Bool) :
    BitVec.ofNat 64 (if b = true then 1 else 0) = if b = true then 1#64 else 0#64 := by
  cases b <;> rfl

private theorem ptsToU64_quad_to_uninit (base : BitVec 64) (w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 base .full w0 ∗
     ptsToU64 (base + 8#64) .full w1 ∗
     ptsToU64 (base + 16#64) .full w2 ∗
     ptsToU64 (base + 24#64) .full w3) ⊢ |==> ptsToUninit base 32 := by
  have h0 : ptsToU64 base .full w0 ⊢ |==> ptsToUninit base 8 := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full base (leBytes64 w0)
  have h1 : ptsToU64 (base + 8#64) .full w1 ⊢ |==> ptsToUninit (base + 8#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using
      ptsTo_uninit_of_full (base + 8#64) (leBytes64 w1)
  have h2 : ptsToU64 (base + 16#64) .full w2 ⊢ |==> ptsToUninit (base + 16#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using
      ptsTo_uninit_of_full (base + 16#64) (leBytes64 w2)
  have h3 : ptsToU64 (base + 24#64) .full w3 ⊢ |==> ptsToUninit (base + 24#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using
      ptsTo_uninit_of_full (base + 24#64) (leBytes64 w3)
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 h3))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono ?_
  have hc01 : (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8) ⊢ ptsToUninit base 16 :=
    ptsToUninit_coalesce_entails rfl
  have hc012 : (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 8) ⊢ ptsToUninit base 24 :=
    ptsToUninit_coalesce_entails rfl
  have hc0123 : (ptsToUninit base 24 ∗ ptsToUninit (base + 24#64) 8) ⊢ ptsToUninit base 32 :=
    ptsToUninit_coalesce_entails rfl
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8) ∗ ptsToUninit (base + 16#64) 8) ∗
    ptsToUninit (base + 24#64) 8) ?_
  refine Entails.trans (sepConj_mono (sepConj_mono hc01 (Entails.refl _)) (Entails.refl _)) ?_
  refine Entails.trans (sepConj_mono hc012 (Entails.refl _)) hc0123

private theorem decodeLE_w64_leBytes64 (w : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 w) = Val.int .w64 w := by
  simp only [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]

private def u128DivRemV4Spec : V4CallSpec SepProp where
  cc := ccId_sret 4
  pre := fun args =>
    match args with
    | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 dLo, Val.int .w64 dHi, Val.int .w64 sret] =>
        ⌜u128OfPair dLo dHi ≠ 0#128 ∧ sret.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sret 32
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [Val.int .w64 nLo, Val.int .w64 nHi, Val.int .w64 dLo, Val.int .w64 dHi, Val.int .w64 sret],
      [] =>
        let n := u128OfPair nLo nHi
        let d := u128OfPair dLo dHi
        ptsToU64 sret .full (u128Lo (n / d)) ∗
        ptsToU64 (sret + 8#64) .full (u128Hi (n / d)) ∗
        ptsToU64 (sret + 16#64) .full (u128Lo (n % d)) ∗
        ptsToU64 (sret + 24#64) .full (u128Hi (n % d))
    | _, _ => ⌜False⌝

private def divTi3EnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec => sym = 0 ∧ cc = ccId_sret 4 ∧ spec = u128DivRemV4Spec
  callsInd := fun _ _ _ => False

private theorem u128DivRem_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hdiv : AbiCallOk onExit (pl.symAddr u128DivRemSym) ctx u128DivRemSpec) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr u128DivRemSym)
      (V4CallSpec.toCallSpec (aapcs64SretCallSig 4 0 .sysv) u128DivRemV4Spec) := by
  refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := ccSret4) (stackNeed := 0) (flavor := .sysv)
    (callConvToCallSig?_ccSret4 0 .sysv) (Nat.le_refl 0) ?_ ?_ hdiv
  · intro rb
    simp only [readCallConvArgs, ccSret4, aapcs64Sret, u128DivRemV4Spec, u128DivRemSpec]
    exact Entails.refl _
  · intro rb rb'
    simp only [readCallConvArgs, readCallConvRets, ccSret4, aapcs64Sret,
      u128DivRemV4Spec, u128DivRemSpec]
    exact Entails.refl _

private def udivti3V4Spec : V4CallSpec SepProp where
  cc := ccId_gpr 4 2
  pre := fun args =>
    match args with
    | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 dLo, Val.int .w64 dHi] =>
        ⌜u128OfPair dLo dHi ≠ 0#128⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [Val.int .w64 nLo, Val.int .w64 nHi, Val.int .w64 dLo, Val.int .w64 dHi],
      [Val.int .w64 r0, Val.int .w64 r1] =>
        let q := u128OfPair nLo nHi / u128OfPair dLo dHi
        ⌜r0 = u128Lo q ∧ r1 = u128Hi q⌝
    | _, _ => ⌜False⌝

private def divti3V4Spec : V4CallSpec SepProp where
  cc := ccId_gpr 4 2
  pre := fun args =>
    match args with
    | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 dLo, Val.int .w64 dHi] =>
        ⌜u128OfPair dLo dHi ≠ 0#128⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [Val.int .w64 nLo, Val.int .w64 nHi, Val.int .w64 dLo, Val.int .w64 dHi],
      [Val.int .w64 r0, Val.int .w64 r1] =>
        let q := BitVec.sdiv (u128OfPair nLo nHi) (u128OfPair dLo dHi)
        ⌜r0 = u128Lo q ∧ r1 = u128Hi q⌝
    | _, _ => ⌜False⌝

private theorem udivti3V4Spec_pre_noTpidr (args : List Val) :
    SepNoTpidr (udivti3V4Spec.pre args) := by
  dsimp only [udivti3V4Spec]
  split <;> infer_instance

private theorem udivti3V4Spec_post_noTpidr (args rets : List Val) :
    SepNoTpidr (udivti3V4Spec.post args rets) := by
  dsimp only [udivti3V4Spec]
  split <;> infer_instance

private theorem divti3V4Spec_pre_noTpidr (args : List Val) :
    SepNoTpidr (divti3V4Spec.pre args) := by
  dsimp only [divti3V4Spec]
  split <;> infer_instance

private theorem divti3V4Spec_post_noTpidr (args rets : List Val) :
    SepNoTpidr (divti3V4Spec.post args rets) := by
  dsimp only [divti3V4Spec]
  split <;> infer_instance

/-- Full 128-bit unsigned division proof for `__udivti3` (`udivti3Atom`). -/
theorem udivti3_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded udivti3Atom pl)
    (hven : pl.veneerAt udivti3Atom.id 0x10 = none)
    (hdiv : AbiCallOk onExit (pl.symAddr u128DivRemSym) ctx u128DivRemSpec) :
    AbiCallOk onExit (pl.atomAddr udivti3Atom.id) ctx udivti3Spec := by
  have hVen : ctx ⊢ AtomVeneersLoaded udivti3Atom pl :=
    Entails.trans (affine_elim ctx)
      (atomVeneersLoaded_of_relocs (by
        intro r hr _
        have hrel : udivti3Atom.relocs =
            [{ offset := 0x10, kind := .call26, target := .sym u128DivRemSym false, addend := 0 }] := by
          decide
        rw [hrel] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hven))
  have hLower := udivti3_lower_l2 (onExit := onExit) pl ctx divTi3EnvCtx hcode hVen (by
    intro spec ⟨_, _, hEq⟩
    subst hEq
    exact ⟨rfl, u128DivRem_fnSpecAt hdiv⟩)
  haveI : ∀ args, SepNoTpidr (udivti3V4Spec.pre args) := udivti3V4Spec_pre_noTpidr
  haveI : ∀ args rets, SepNoTpidr (udivti3V4Spec.post args rets) := udivti3V4Spec_post_noTpidr
  refine abiCallOk_of_v4_tpidr (v4Spec := udivti3V4Spec) (Nat.le_refl 48)
    (fun rb => by
      simp only [readCallConvArgs, cc4_2, aapcs64CallConv, udivti3Spec, udivti3V4Spec]
      exact Entails.refl _)
    (fun rb rb' => by
      simp only [readCallConvArgs, readCallConvRets, cc4_2, aapcs64CallConv,
        udivti3Spec, udivti3V4Spec]
      exact Entails.refl _)
    hLower ?_
  intro tp args ab
  dsimp only [udivti3V4Spec]
  split
  · rename_i nLo nHi dLo dHi
    dsimp only [udivti3_l2, allocaRes_singleton]
    refine pure_sepConj_elim_left fun hd_ne => ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    wp_erased_enter
    wp_erased_pure
    refine wpOps_call_erased_rule arm64V4Arch divTi3EnvCtx { tlsBase := tp } ab (fun out _ => onExit out)
      (spec := u128DivRemV4Spec) (F := emp) ⟨rfl, rfl, rfl⟩ ?_ fun retVals => ?_
    · dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.map, u128DivRemV4Spec]
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      exact sepConj_mono (pure_sepConj_intro_left ⟨hd_ne, hab_bnd⟩ (Entails.refl _)) (Entails.refl _)
    · dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.map, u128DivRemV4Spec]
      rcases retVals with _ | _
      · refine Entails.trans (sepConj_elim_left _ _) ?_
        let q := u128OfPair nLo nHi / u128OfPair dLo dHi
        let r := u128OfPair nLo nHi % u128OfPair dLo dHi
        let st := memState4
          ⟨.mut, ⟨ab 0, 8⟩⟩ (leBytes64 (u128Lo q))
          ⟨.mut, ⟨ab 0 + 8#64, 8⟩⟩ (leBytes64 (u128Hi q))
          ⟨.mut, ⟨ab 0 + 16#64, 8⟩⟩ (leBytes64 (u128Lo r))
          ⟨.mut, ⟨ab 0 + 24#64, 8⟩⟩ (leBytes64 (u128Hi r))
        have hStEq : (ptsToU64 (ab 0) .full (u128Lo q) ∗ ptsToU64 (ab 0 + 8#64) .full (u128Hi q) ∗
            ptsToU64 (ab 0 + 16#64) .full (u128Lo r) ∗ ptsToU64 (ab 0 + 24#64) .full (u128Hi r)) =
            Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
          change _ = (ptsToU64 (ab 0) .full (u128Lo q) ∗ (ptsToU64 (ab 0 + 8#64) .full (u128Hi q) ∗
            (ptsToU64 (ab 0 + 16#64) .full (u128Lo r) ∗ (ptsToU64 (ab 0 + 24#64) .full (u128Hi r) ∗ emp)))) ∗ emp
          rw [sepConj_emp, sepConj_emp]
        have hWs : st.WellSized := memStateOfEntries_wellSized _ fun i o bs h => by
          match i with
          | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | 2 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | 3 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | _ + 4 => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
        have hNw0 : (ab 0).toNat + 8 ≤ 2 ^ 64 := by omega
        have hNw1 : (ab 0 + 8#64).toNat + 8 ≤ 2 ^ 64 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        dsimp only
        rw [hStEq]
        wp_erased_pure
        refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
          rfl hNw0 hWs (by simp) (by simp [MemW.bytes]) ?_
        rw [loadVal_w64_eq (v := u128Lo q) (by
          simp only [st, MemState.readSlice, memState4, memStateOfEntries,
            List.getElem?_cons_zero, MemW.bytes, List.drop_zero]
          exact List.take_of_length_le (Nat.le_of_eq (length_leBytes64 _)))]
        wp_erased_pure
        refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 1) (off := 0)
          rfl hNw1 hWs (by simp) (by simp [MemW.bytes]) ?_
        rw [loadVal_w64_eq (v := u128Hi q) (by
          simp only [st, MemState.readSlice, memState4, memStateOfEntries,
            List.getElem?_cons_succ, List.getElem?_cons_zero, MemW.bytes, List.drop_zero]
          exact List.take_of_length_le (Nat.le_of_eq (length_leBytes64 _)))]
        wp_erased_steps
        rw [← hStEq]
        refine Entails.trans (ptsToU64_quad_to_uninit (ab 0) _ _ _ _) ?_
        refine bupd_mono ?_
        refine pure_sepConj_intro_right ⟨rfl, rfl⟩ ?_
        refine pure_sepConj_intro_left hab_bnd ?_
        exact by sep_perm
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

@[fn_spec "__udivti3"]
theorem udivti3_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "__udivti3" = pl.atomAddr udivti3Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded udivti3Atom pl)
    (hven : pl.veneerAt udivti3Atom.id 0x10 = none)
    (hdiv : AbiCallOk onExit (pl.symAddr u128DivRemSym) ctx u128DivRemSpec) :
    AbiCallOk onExit (pl.symAddr "__udivti3") ctx udivti3Spec := by
  rw [hsym]
  exact udivti3_atom_ok hcode hven hdiv

/-- Full 128-bit signed truncating division proof for `__divti3` (`divti3Atom`). -/
theorem divti3_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded divti3Atom pl)
    (hven : pl.veneerAt divti3Atom.id 0x44 = none)
    (hdiv : AbiCallOk onExit (pl.symAddr u128DivRemSym) ctx u128DivRemSpec) :
    AbiCallOk onExit (pl.atomAddr divti3Atom.id) ctx divti3Spec := by
  have hVen : ctx ⊢ AtomVeneersLoaded divti3Atom pl :=
    Entails.trans (affine_elim ctx)
      (atomVeneersLoaded_of_relocs (by
        intro r hr _
        have hrel : divti3Atom.relocs =
            [{ offset := 0x44, kind := .call26, target := .sym u128DivRemSym false, addend := 0 }] := by
          decide
        rw [hrel] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hven))
  have hLower := divti3_lower_l2 (onExit := onExit) pl ctx divTi3EnvCtx hcode hVen (by
    intro spec ⟨_, _, hEq⟩
    subst hEq
    exact ⟨rfl, u128DivRem_fnSpecAt hdiv⟩)
  haveI : ∀ args, SepNoTpidr (divti3V4Spec.pre args) := divti3V4Spec_pre_noTpidr
  haveI : ∀ args rets, SepNoTpidr (divti3V4Spec.post args rets) := divti3V4Spec_post_noTpidr
  refine abiCallOk_of_v4_tpidr (v4Spec := divti3V4Spec) (Nat.le_refl 64)
    (fun rb => by
      simp only [readCallConvArgs, cc4_2, aapcs64CallConv, divti3Spec, divti3V4Spec]
      exact Entails.refl _)
    (fun rb rb' => by
      simp only [readCallConvArgs, readCallConvRets, cc4_2, aapcs64CallConv,
        divti3Spec, divti3V4Spec]
      exact Entails.refl _)
    hLower ?_
  intro tp args ab
  dsimp only [divti3V4Spec]
  split
  · rename_i nLo nHi dLo dHi
    dsimp only [divti3_l2, allocaRes_singleton]
    refine pure_sepConj_elim_left fun hd_ne => ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    have habsN := abs128_pair_v4 nLo nHi
    have habsD := abs128_pair_v4 dLo dHi
    dsimp only at habsN habsD
    have hd_abs_ne :
        u128OfPair ((dLo ^^^ dHi.sshiftRight 63) - dHi.sshiftRight 63)
          ((dHi ^^^ dHi.sshiftRight 63) - dHi.sshiftRight 63 -
            if BitVec.ult (dLo ^^^ dHi.sshiftRight 63) (dHi.sshiftRight 63) = true then 1#64 else 0#64) ≠ 0#128 := by
      rw [habsD]
      exact abs128_ne_zero hd_ne
    wp_erased_enter
    wp_erased_pure
    simp only [BitVec.zero_or, evalSbb, bv64_ofNat_ite01]
    refine wpOps_call_erased_rule arm64V4Arch divTi3EnvCtx { tlsBase := tp } ab (fun out _ => onExit out)
      (spec := u128DivRemV4Spec) (F := emp) ⟨rfl, rfl, rfl⟩ ?_ fun retVals => ?_
    · dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.map, u128DivRemV4Spec]
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      exact sepConj_mono (pure_sepConj_intro_left ⟨hd_abs_ne, hab_bnd⟩ (Entails.refl _)) (Entails.refl _)
    · dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.map, u128DivRemV4Spec]
      rcases retVals with _ | _
      · refine Entails.trans (sepConj_elim_left _ _) ?_
        let qAbs :=
          u128OfPair ((nLo ^^^ nHi.sshiftRight 63) - nHi.sshiftRight 63)
            ((nHi ^^^ nHi.sshiftRight 63) - nHi.sshiftRight 63 -
              if BitVec.ult (nLo ^^^ nHi.sshiftRight 63) (nHi.sshiftRight 63) = true then 1#64 else 0#64) /
          u128OfPair ((dLo ^^^ dHi.sshiftRight 63) - dHi.sshiftRight 63)
            ((dHi ^^^ dHi.sshiftRight 63) - dHi.sshiftRight 63 -
              if BitVec.ult (dLo ^^^ dHi.sshiftRight 63) (dHi.sshiftRight 63) = true then 1#64 else 0#64)
        let rAbs :=
          u128OfPair ((nLo ^^^ nHi.sshiftRight 63) - nHi.sshiftRight 63)
            ((nHi ^^^ nHi.sshiftRight 63) - nHi.sshiftRight 63 -
              if BitVec.ult (nLo ^^^ nHi.sshiftRight 63) (nHi.sshiftRight 63) = true then 1#64 else 0#64) %
          u128OfPair ((dLo ^^^ dHi.sshiftRight 63) - dHi.sshiftRight 63)
            ((dHi ^^^ dHi.sshiftRight 63) - dHi.sshiftRight 63 -
              if BitVec.ult (dLo ^^^ dHi.sshiftRight 63) (dHi.sshiftRight 63) = true then 1#64 else 0#64)
        let st := memState4
          ⟨.mut, ⟨ab 0, 8⟩⟩ (leBytes64 (u128Lo qAbs))
          ⟨.mut, ⟨ab 0 + 8#64, 8⟩⟩ (leBytes64 (u128Hi qAbs))
          ⟨.mut, ⟨ab 0 + 16#64, 8⟩⟩ (leBytes64 (u128Lo rAbs))
          ⟨.mut, ⟨ab 0 + 24#64, 8⟩⟩ (leBytes64 (u128Hi rAbs))
        have hStEq : (ptsToU64 (ab 0) .full (u128Lo qAbs) ∗ ptsToU64 (ab 0 + 8#64) .full (u128Hi qAbs) ∗
            ptsToU64 (ab 0 + 16#64) .full (u128Lo rAbs) ∗ ptsToU64 (ab 0 + 24#64) .full (u128Hi rAbs)) =
            Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
          change _ = (ptsToU64 (ab 0) .full (u128Lo qAbs) ∗ (ptsToU64 (ab 0 + 8#64) .full (u128Hi qAbs) ∗
            (ptsToU64 (ab 0 + 16#64) .full (u128Lo rAbs) ∗ (ptsToU64 (ab 0 + 24#64) .full (u128Hi rAbs) ∗ emp)))) ∗ emp
          rw [sepConj_emp, sepConj_emp]
        have hWs : st.WellSized := memStateOfEntries_wellSized _ fun i o bs h => by
          match i with
          | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | 2 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | 3 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact length_leBytes64 _
          | _ + 4 => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
        have hNw0 : (ab 0).toNat + 8 ≤ 2 ^ 64 := by omega
        have hNw1 : (ab 0 + 8#64).toNat + 8 ≤ 2 ^ 64 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        dsimp only
        rw [hStEq]
        wp_erased_pure
        refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
          rfl hNw0 hWs (by simp) (by simp [MemW.bytes]) ?_
        rw [loadVal_w64_eq (v := u128Lo qAbs) (by
          simp only [st, MemState.readSlice, memState4, memStateOfEntries,
            List.getElem?_cons_zero, MemW.bytes, List.drop_zero]
          exact List.take_of_length_le (Nat.le_of_eq (length_leBytes64 _)))]
        wp_erased_pure
        refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 1) (off := 0)
          rfl hNw1 hWs (by simp) (by simp [MemW.bytes]) ?_
        rw [loadVal_w64_eq (v := u128Hi qAbs) (by
          simp only [st, MemState.readSlice, memState4, memStateOfEntries,
            List.getElem?_cons_succ, List.getElem?_cons_zero, MemW.bytes, List.drop_zero]
          exact List.take_of_length_le (Nat.le_of_eq (length_leBytes64 _)))]
        wp_erased_steps
        simp only [evalSbb, bv64_ofNat_ite01, val_ite_w64, Val.ty, ↓reduceIte]
        have hqAbs_eq : qAbs =
            (if (u128OfPair nLo nHi).msb then -(u128OfPair nLo nHi) else u128OfPair nLo nHi) /
            (if (u128OfPair dLo dHi).msb then -(u128OfPair dLo dHi) else u128OfPair dLo dHi) := by
          dsimp only [qAbs]
          rw [habsN, habsD]
        have hult0 : BitVec.ult 0#64 (u128Lo qAbs) = decide (u128Lo qAbs ≠ 0#64) := by
          apply Bool.eq_iff_iff.mpr
          simp only [BitVec.ult, BitVec.toNat_zero, decide_eq_true_eq]
          constructor
          · intro h heq; rw [heq] at h; simp at h
          · intro hne
            exact Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
        have hneg_lo : 0#64 - u128Lo qAbs = u128Lo (-qAbs) := by
          rw [BitVec.zero_sub, u128Lo_neg]
        have hneg_hi :
            0#64 - u128Hi qAbs - (if BitVec.ult 0#64 (u128Lo qAbs) = true then 1#64 else 0#64) =
              u128Hi (-qAbs) := by
          rw [BitVec.zero_sub, hult0, ← u128Hi_neg]
          by_cases h : u128Lo qAbs = 0#64 <;> simp [h]
        have hres :
            (if BitVec.slt (dHi ^^^ nHi) 0#64 = true then 0#64 - u128Lo qAbs else u128Lo qAbs) =
              u128Lo (BitVec.sdiv (u128OfPair nLo nHi) (u128OfPair dLo dHi)) ∧
            (if BitVec.slt (dHi ^^^ nHi) 0#64 = true then
              0#64 - u128Hi qAbs - (if BitVec.ult 0#64 (u128Lo qAbs) = true then 1#64 else 0#64)
             else u128Hi qAbs) =
              u128Hi (BitVec.sdiv (u128OfPair nLo nHi) (u128OfPair dLo dHi)) := by
          rw [hneg_lo, hneg_hi, BitVec.slt_zero_eq_msb, BitVec.msb_xor, hqAbs_eq,
            BitVec.sdiv_eq, u128OfPair_msb, u128OfPair_msb]
          cases nHi.msb <;> cases dHi.msb <;>
            simp only [Bool.xor_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte] <;>
            exact ⟨rfl, rfl⟩
        rw [← hStEq]
        refine Entails.trans (ptsToU64_quad_to_uninit (ab 0) _ _ _ _) ?_
        refine bupd_mono ?_
        refine pure_sepConj_intro_right hres ?_
        refine pure_sepConj_intro_left hab_bnd ?_
        exact by sep_perm
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

@[fn_spec "__divti3"]
theorem divti3_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "__divti3" = pl.atomAddr divti3Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded divti3Atom pl)
    (hven : pl.veneerAt divti3Atom.id 0x44 = none)
    (hdiv : AbiCallOk onExit (pl.symAddr u128DivRemSym) ctx u128DivRemSpec) :
    AbiCallOk onExit (pl.symAddr "__divti3") ctx divti3Spec := by
  rw [hsym]
  exact divti3_atom_ok hcode hven hdiv

end VerifiedLibraries.RustStd

end
