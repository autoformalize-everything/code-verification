/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.MemcmpDecomp
import VerifiedLibraries.MuslRust.Generated.BcmpDecomp

/-!
# `memcmp` & `bcmp` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Memcmp`)

Verifies the `musl` byte-comparison code atoms in `MuslRustAtoms` via ProofLib V4 `Shallow`
(`NoTpidr`):
- `memcmpAtom` (`52` B, `13` insns): `memcmp_atom_ok`, `@[fn_spec "memcmp"] memcmp_sym_ok`
- `bcmpAtom` (`4` B, `1` insn `b memcmp` tail-call): `bcmp_atom_ok`, `@[fn_spec "bcmp"] bcmp_sym_ok`
against `bcmpSpec` (`w0 = 0 ↔ bs1 = bs2`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.MemcmpDecomp
open VerifiedLibraries.MuslRust.Generated.BcmpDecomp

private theorem u8_eq_of_zext32_eq {a b : BitVec 8}
    (h : BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := a.isLt; omega),
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := b.isLt; omega)] at ht
  exact BitVec.eq_of_toNat_eq ht

private theorem zext32_sub_eq_zero_iff (a b : BitVec 8) :
    BitVec.zeroExtend 32 a - BitVec.zeroExtend 32 b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have heq : BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b := by
      have h2 := congrArg (· + BitVec.zeroExtend 32 b) h
      simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h2
      exact h2
    exact u8_eq_of_zext32_eq heq
  · rintro rfl
    exact BitVec.sub_self _

private theorem sub1_add_succ_eq (base idx : BitVec 64) :
    (base - 1#64) + (idx + 1#64) = base + idx := by
  rw [BitVec.add_comm idx 1#64, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem trunc32_zext64_u8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem trunc32_zext64_u32 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem loadVal_w8_memState2_0 {o0 o1 : Origin} {bs1 bs2 : List (BitVec 8)}
    {idx : Nat} (h : idx < bs1.length) :
    (memState2 o0 bs1 o1 bs2).loadVal .w8 ⟨0, idx, 1⟩ = .int .w8 (bs1[idx]'h) := by
  simp only [MemState.loadVal, MemState.readSlice, memState2, memStateOfEntries,
    List.getElem?_cons_zero]
  rw [List.drop_eq_getElem_cons h]
  rfl

private theorem loadVal_w8_memState2_1 {o0 o1 : Origin} {bs1 bs2 : List (BitVec 8)}
    {idx : Nat} (h : idx < bs2.length) :
    (memState2 o0 bs1 o1 bs2).loadVal .w8 ⟨1, idx, 1⟩ = .int .w8 (bs2[idx]'h) := by
  simp only [MemState.loadVal, MemState.readSlice, memState2, memStateOfEntries,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [List.drop_eq_getElem_cons h]
  rfl

private theorem take_succ_eq_of_getElem {bs1 bs2 : List (BitVec 8)} {idx : Nat}
    (h1 : idx < bs1.length) (h2 : idx < bs2.length)
    (hpref : bs1.take idx = bs2.take idx) (hElem : bs1[idx] = bs2[idx]) :
    bs1.take (idx + 1) = bs2.take (idx + 1) := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      hpref, hElem]

private def bcmpV4Spec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ⌜∃ len : BitVec 64,
      args = [.int .w64 p1, .int .w64 p2, .int .w64 len] ∧
      len.toNat = bs1.length ∧
      bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧
      p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗
    ptsTo p2 dq2 bs2
  post := fun _ rets =>
    ⌜∃ rv : BitVec 64, rets = [.int .w64 rv] ∧ (rv.truncate 32 = 0#32 ↔ bs1 = bs2)⌝ ∗
    ptsTo p1 dq1 bs1 ∗
    ptsTo p2 dq2 bs2

private def memcmpEmptyEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem wp_memcmp_loop (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length = bs2.length) (hlenLt : bs1.length < 2 ^ 64)
    (hNw1 : p1.toNat + bs1.length ≤ 2 ^ 64) (hNw2 : p2.toNat + bs2.length ≤ 2 ^ 64)
    (post : List Val → SepProp)
    (hPost : ∀ rv : BitVec 64, (rv.truncate 32 = 0#32 ↔ bs1 = bs2) →
      (Shallow.interp (L := arm64V4Arch.logic)
        (memState2 ⟨.immut dq1, ⟨p1, bs1.length⟩⟩ bs1 ⟨.immut dq2, ⟨p2, bs2.length⟩⟩ bs2) ∗ emp) ⊢
        post [.int .w64 rv]) :
    ∀ (rem idx : Nat), idx + rem = bs1.length → bs1.take idx = bs2.take idx →
      (Shallow.interp (L := arm64V4Arch.logic)
        (memState2 ⟨.immut dq1, ⟨p1, bs1.length⟩⟩ bs1 ⟨.immut dq2, ⟨p2, bs2.length⟩⟩ bs2) ∗ emp) ⊢
        wpBlockTerm arm64V4Arch .erased memcmpEmptyEnvCtx { tlsBase := 0#64 } memcmp_l2 ab
          post post (fun out _ => onExit out) 1
          [.int .w64 p1, .int .w64 (p2 - 1#64),
           .int .w64 (BitVec.ofNat 64 bs1.length), .int .w64 (BitVec.ofNat 64 idx)] := by
  let o0 : Origin := ⟨.immut dq1, ⟨p1, bs1.length⟩⟩
  let o1 : Origin := ⟨.immut dq2, ⟨p2, bs2.length⟩⟩
  let st : MemState := memState2 o0 bs1 o1 bs2
  have hWs : st.WellSized := by
    refine memStateOfEntries_wellSized _ fun i o bs h => ?_
    match i with
    | 0 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    | 1 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    | _ + 2 => simp at h
  intro rem
  induction rem with
  | zero =>
      intro idx hsum hpref
      have hidxEq : idx = bs1.length := by omega
      have hbsEq : bs1 = bs2 := by
        have h1 : bs1.take bs1.length = bs1 := List.take_length
        have h2 : bs2.take bs1.length = bs2 := by rw [hlen]; exact List.take_length
        rw [hidxEq, h1, h2] at hpref
        exact hpref
      wp_erased_enter
      wp_erased_steps
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_
      · intro _
        wp_erased_enter
        wp_erased_steps
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        wp_erased_enter
        wp_erased_steps
        refine wpTerm_ret_erased (A := arm64V4Arch) ?_
        exact hPost 0#64 ⟨fun _ => hbsEq, fun _ => rfl⟩
      · intro hfalse
        exfalso
        change (BitVec.ofNat 64 idx == BitVec.ofNat 64 bs1.length) = false at hfalse
        simp [hidxEq] at hfalse
  | succ k ih =>
      intro idx hsum hpref
      have hidxLt1 : idx < bs1.length := by omega
      have hidxLt2 : idx < bs2.length := by omega
      have hne : BitVec.ofNat 64 idx ≠ BitVec.ofNat 64 bs1.length := by
        intro heq
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt] at ht
        omega
      wp_erased_enter
      wp_erased_steps
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_
      · intro htrue
        exfalso
        change (BitVec.ofNat 64 idx == BitVec.ofNat 64 bs1.length) = true at htrue
        simp [hne] at htrue
      · intro _
        wp_erased_enter
        wp_erased_steps
        refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := idx) (w := .w8)
          (o := o0) rfl hNw1 hWs rfl (by exact hidxLt1) ?_
        rw [loadVal_w8_memState2_0 hidxLt1]
        wp_erased_steps
        refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 1) (off := idx) (w := .w8)
          (o := o1) rfl hNw2 hWs (by simp [envGet, Val.as64, o1, sub1_add_succ_eq])
          (by exact hidxLt2) ?_
        rw [loadVal_w8_memState2_1 hidxLt2]
        wp_erased_steps
        refine wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_
        · intro heqBytes
          have hbEq : bs1[idx] = bs2[idx] := by
            change ((bs1[idx]'hidxLt1).zeroExtend 32 == (bs2[idx]'hidxLt2).zeroExtend 32) = true at heqBytes
            exact u8_eq_of_zext32_eq (beq_iff_eq.mp heqBytes)
          change _ ⊢ wpBlockTerm arm64V4Arch .erased memcmpEmptyEnvCtx { tlsBase := 0#64 } memcmp_l2 ab
            post post (fun out _ => onExit out) 1
            [.int .w64 p1, .int .w64 (p2 - 1#64),
             .int .w64 (BitVec.ofNat 64 bs1.length), .int .w64 (BitVec.ofNat 64 idx + 1#64)]
          rw [show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
          exact ih (idx + 1) (by omega) (take_succ_eq_of_getElem hidxLt1 hidxLt2 hpref hbEq)
        · intro hneBytes
          have hbNe : bs1[idx] ≠ bs2[idx] := by
            intro heq
            change ((bs1[idx]'hidxLt1).zeroExtend 32 == (bs2[idx]'hidxLt2).zeroExtend 32) = false at hneBytes
            simp [heq] at hneBytes
          have hbsNe : bs1 ≠ bs2 := by
            intro heq
            exact hbNe (by subst heq; rfl)
          wp_erased_enter
          wp_erased_steps
          refine wpTerm_br_erased (A := arm64V4Arch) ?_
          wp_erased_enter
          wp_erased_steps
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          change _ ⊢ post [.int .w64
            ((((bs1[idx]'hidxLt1).zeroExtend 64).truncate 32 -
              ((bs2[idx]'hidxLt2).zeroExtend 64).truncate 32).zeroExtend 64)]
          refine hPost _ ?_
          rw [trunc32_zext64_u32, trunc32_zext64_u8, trunc32_zext64_u8,
              zext32_sub_eq_zero_iff]
          exact ⟨fun h => absurd h hbNe, fun h => absurd h hbsNe⟩

private theorem wp_memcmp (onExit : ProcessOutcome → Prop)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (args : List Val) (ab : AllocaId → BitVec 64) :
    (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2).pre args ⊢
      wpFnTerm arm64V4Arch .erased memcmpEmptyEnvCtx { tlsBase := 0#64 } memcmp_l2 ab
        ((bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2).post args)
        ((bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2).post args)
        (fun out _ => onExit out) args := by
  dsimp only [bcmpV4Spec]
  refine pure_sepConj_elim_left fun ⟨len, hargs, hlenNat, hlen, hbnd1, hbnd2⟩ => ?_
  subst hargs
  have hlenLt : bs1.length < 2 ^ 64 := by
    have := len.isLt; omega
  have hlenBv : len = BitVec.ofNat 64 bs1.length := by
    rw [← hlenNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let st : MemState := memState2 ⟨.immut dq1, ⟨p1, bs1.length⟩⟩ bs1 ⟨.immut dq2, ⟨p2, bs2.length⟩⟩ bs2
  have hInterp : Shallow.interp (L := arm64V4Arch.logic) st =
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) := by
    change (ptsTo p1 dq1 bs1 ∗ (ptsTo p2 dq2 bs2 ∗ emp)) = _
    rw [sepConj_emp]
  refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) st ∗ emp)
    (by rw [hInterp]; sep_perm) ?_
  wp_erased_enter
  wp_erased_steps
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  change _ ⊢ wpBlockTerm arm64V4Arch .erased memcmpEmptyEnvCtx { tlsBase := 0#64 } memcmp_l2 ab _ _ _ 1
    [.int .w64 p1, .int .w64 (p2 - 1#64), .int .w64 len, .int .w64 0#64]
  rw [hlenBv]
  refine wp_memcmp_loop onExit ab p1 p2 dq1 dq2 bs1 bs2 hlen hlenLt hbnd1 hbnd2 _
    (fun rv hiff => ?_) bs1.length 0 (Nat.zero_add _) rfl
  refine Entails.trans (by rw [hInterp]; sep_perm :
    Shallow.interp (L := arm64V4Arch.logic) st ∗ emp ⊢ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ?_
  exact pure_sepConj_intro_left ⟨rv, rfl, hiff⟩ (Entails.refl _)

private def bcmpEnvCtx (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym ccId spec =>
    sym = 0 ∧ ccId = 1 ∧ spec = bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2
  callsInd := fun _ _ _ => False

private theorem bcmpSpec_pre_to_v4 (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (rb : MachineRegs) :
    (bcmpSpec p1 p2 dq1 dq2 bs1 bs2).pre rb ⊢
      (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2).pre (readCallConvArgs cc3_1 rb) := by
  change (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
    (⌜∃ len : BitVec 64,
      [Val.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] =
        [.int .w64 p1, .int .w64 p2, .int .w64 len] ∧
      len.toNat = bs1.length ∧ bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
  refine sepConj_mono_left _ (pure_elim fun ⟨hx0, hx1, hlenNat, hlen, hb1, hb2⟩ => ?_)
  exact pure_intro ⟨rb.x2, by rw [hx0, hx1], hlenNat, hlen, hb1, hb2⟩

private theorem bcmpSpec_post_of_v4 (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (rb rb' : MachineRegs) :
    (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2).post (readCallConvArgs cc3_1 rb)
      (readCallConvRets cc3_1 rb') ⊢
    (bcmpSpec p1 p2 dq1 dq2 bs1 bs2).post rb rb' := by
  change (⌜∃ rv : BitVec 64, [Val.int .w64 rb'.x0] = [.int .w64 rv] ∧
      (rv.truncate 32 = 0#32 ↔ bs1 = bs2)⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
    (⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
  refine sepConj_mono_left _ (pure_elim fun ⟨rv, hrv, hiff⟩ => ?_)
  have heq : rb'.x0 = rv := by simpa using hrv
  exact pure_intro (by rw [heq]; exact hiff)

public section

/-- `memcmpAtom` satisfies `bcmpSpec p1 p2 dq1 dq2 bs1 bs2`. -/
theorem memcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcmpAtom.id) ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2)
    (by rw [memcmp_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 0)
    (bcmpSpec_pre_to_v4 p1 p2 dq1 dq2 bs1 bs2)
    (bcmpSpec_post_of_v4 p1 p2 dq1 dq2 bs1 bs2)
    (memcmp_lowerSound onExit pl ctx memcmpEmptyEnvCtx hcode
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (wp_memcmp onExit p1 p2 dq1 dq2 bs1 bs2)

@[fn_spec "memcmp"]
theorem memcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact memcmp_atom_ok hcode p1 p2 dq1 dq2 bs1 bs2

/-- `bcmpAtom` (1-instruction `b memcmp` tail-call) satisfies `bcmpSpec` given `memcmp`. -/
theorem bcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hven : pl.veneerAt bcmpAtom.id 0 = none)
    (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : AbiCallOk onExit (pl.symAddr "memcmp") ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) :
    AbiCallOk onExit (pl.atomAddr bcmpAtom.id) ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  have hVenLoaded : ctx ⊢ AtomVeneersLoaded bcmpAtom pl := by
    refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
    refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
    have h0 : r.offset = 0 := by revert r hr; decide
    rw [h0]; exact hven
  have hLower := bcmp_lowerSound onExit pl ctx
    (bcmpEnvCtx p1 p2 dq1 dq2 bs1 bs2) hbcmp hVenLoaded (by
      intro desc calleeCc sig spec hMem hCc hSig hcall
      simp only [bcmp_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      change some cc3_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc3_1] at hSig; cases hSig
      rcases hcall with ⟨_, _, rfl⟩
      refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero] using
        fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl 0)
          (fun rb => by
            change (⌜∃ len : BitVec 64,
                [Val.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] =
                  [.int .w64 p1, .int .w64 p2, .int .w64 len] ∧
                len.toNat = bs1.length ∧ bs1.length = bs2.length ∧
                p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
                ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
              (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
                p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
                ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
            refine sepConj_mono_left _ (pure_elim fun ⟨len, hargs, hlenNat, hlen, hb1, hb2⟩ => ?_)
            have ⟨hx0, hx1, hx2⟩ : rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2 = len := by
              simpa using hargs
            exact pure_intro ⟨hx0, hx1, by rw [hx2]; exact hlenNat, hlen, hb1, hb2⟩)
          (fun _ rb' => by
            change (⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
              (⌜∃ rv : BitVec 64, [Val.int .w64 rb'.x0] = [.int .w64 rv] ∧
                (rv.truncate 32 = 0#32 ↔ bs1 = bs2)⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
            exact sepConj_mono_left _ (pure_elim fun hiff => pure_intro ⟨rb'.x0, rfl, hiff⟩))
          hmemcmp)
  refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2)
    (by rw [bcmp_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 0)
    (bcmpSpec_pre_to_v4 p1 p2 dq1 dq2 bs1 bs2)
    (bcmpSpec_post_of_v4 p1 p2 dq1 dq2 bs1 bs2)
    hLower fun args ab => ?_
  dsimp only [bcmpV4Spec]
  refine pure_sepConj_elim_left fun ⟨len, hargs, hlenNat, hlen, hb1, hb2⟩ => ?_
  subst hargs
  wp_erased_enter
  wp_erased_steps
  refine wpTerm_tailCall_erased (A := arm64V4Arch)
    (spec := bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2) (F := emp)
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, bcmpV4Spec]
    refine Entails.trans (by sep_perm :
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ∗ emp) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨len, rfl, hlenNat, hlen, hb1, hb2⟩ (Entails.refl _))
  · intro rets
    dsimp only [bcmpV4Spec]
    exact sepConj_elim_left _ _

@[fn_spec "bcmp"]
theorem bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym_bcmp : pl.symAddr "bcmp" = pl.atomAddr bcmpAtom.id)
    (hsym_memcmp : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id)
    (hven : pl.veneerAt bcmpAtom.id 0 = none)
    (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym_bcmp]
  exact bcmp_atom_ok hven hbcmp (memcmp_sym_ok hsym_memcmp hmemcmp p1 p2 dq1 dq2 bs1 bs2)

end -- public section

end VerifiedLibraries.MuslRust
