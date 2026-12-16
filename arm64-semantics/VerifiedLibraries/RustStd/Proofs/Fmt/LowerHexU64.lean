/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Pure.Hex

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
import VerifiedLibraries.RustStd.Proofs.Fmt.LowerHexU64V4

/-!
# `<u64 / usize as core::fmt::LowerHex>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.LowerHexU64`)

ProofLib V4 machine-code verification of
`rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom`, which implements both:
- `@[fn_spec "_RNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmt"]` (`<u64 as LowerHex>::fmt`)
- `@[fn_spec "_RNvXsC_NtNtCs2kXltWtc1W_4core3fmt3numyNtB7_8LowerHex3fmt"]` (`<usize as LowerHex>::fmt`)

Formats `*valPtr` in reverse into a 16-byte stack scratch buffer using the 16-byte lowercase hex
lookup table `cst16_off80Atom` (`"0123456789abcdef"`), proving exact equivalence with
`Pure.formatLowerHexNat v.toNat`, and calls `Formatter::pad_integral` on the non-alternate unpadded
path (`padIntegralNoAltSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2

public section

/-- V2 `CallSpec` for `core::fmt::Formatter::pad_integral(fmt, is_nonnegative=1, prefix_ptr,
    prefix_len, buf_ptr, buf_len)` on the non-alternate unpadded path (`ALTERNATE = 0`,
    `SIGN_PLUS = 0`, `width = 0`), where `prefix_ptr`/`prefix_len` are ignored. -/
@[expose] def padIntegralNoAltSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (stackNeed : Nat)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (bufPtr : BitVec 64) (bdq : Dfrac) (digits : List (BitVec 8)) (s : σ) : CallSpec :=
  .fn6 (stackNeed := stackNeed)
    (pre := fun fp nonneg _ _ bp bl =>
      ⌜fp = fmtPtr ∧ nonneg.truncate 32 = 1#32 ∧
        bp = bufPtr ∧ bl = BitVec.ofNat 64 digits.length ∧
        flags &&& 0x800000#32 = 0#32 ∧
        flags &&& 0x200000#32 = 0#32 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0 ∧
        bufPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ptsTo bufPtr bdq digits ∗
      vt.recv dataPtr s false)
    (post := fun _ _ _ _ _ _ ret =>
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ptsTo bufPtr bdq digits ∗
      ∃ₛ (failed : Bool) (s' : σ),
        ⌜vt.onWrite s digits s' failed ∧
          ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed)

/-- V2 `CallSpec` for `<u64 / usize as core::fmt::LowerHex>::fmt(&v, fmt)` on the non-alternate
    unpadded path, emitting `Pure.formatLowerHexNat v.toNat`. -/
@[expose] def coreFmtUsizeLowerHexSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (padStackNeed : Nat)
    (valPtr : BitVec 64) (vdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (v : BitVec 64) (s : σ) : CallSpec :=
  .fn2 (stackNeed := 32 + (padStackNeed + 16))
    (pre := fun vp fp =>
      ⌜vp = valPtr ∧ fp = fmtPtr ∧
        flags &&& 0x800000#32 = 0#32 ∧
        flags &&& 0x200000#32 = 0#32 ∧
        valPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
      ptsTo valPtr vdq (leBytes64 v) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr s false)
    (post := fun _ _ ret =>
      ptsTo valPtr vdq (leBytes64 v) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ∃ₛ (failed : Bool) (s' : σ),
        ⌜vt.onWrite s (Pure.formatLowerHexNat v.toNat) s' failed ∧
          ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed)

end

/-! ## Private Helpers & V4 Loop Proof -/

private theorem abiCallOk_intro_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (h rb cap hsp hcap)
  dsimp only
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

private theorem cst16_off80Atom_bytes :
    cst16_off80Atom.bytes = Pure.hexLowerLut := by
  decide +kernel

private theorem hexLowerLut_readSlice1 (d : Nat) (hd : d < 16) :
    readSlice Pure.hexLowerLut d 1 = [Pure.lowerHexDigit d] := by
  have hall : ∀ x : Fin 16, readSlice Pure.hexLowerLut x.val 1 = [Pure.lowerHexDigit x.val] := by
    decide +kernel
  exact hall ⟨d, hd⟩

private theorem encodeLE_w8_singleton (b : BitVec 8) :
    ProofLib.V4.Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

private theorem reclaim_scratch16 (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = 16) :
    (ptsToUninit s off ∗ ptsTo (s + BitVec.ofNat 64 off) .full bs) ⊢ |==> ptsToUninit s 16 := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : off + bs.length ≤ 2 ^ 64), hsum]
  exact Entails.refl _

private theorem bv64_neg_sub1 (w : Nat) :
    (0#64 - BitVec.ofNat 64 w) - 1#64 = 0#64 - BitVec.ofNat 64 (w + 1) := by
  bv_solve

private theorem bv64_neg_neg (w : Nat) :
    0#64 - (0#64 - BitVec.ofNat 64 w) = BitVec.ofNat 64 w := by
  bv_solve

private theorem bv64_buf_store_addr (base : BitVec 64) (written fuel' : Nat)
    (hsum : written + (fuel' + 1) = 16) :
    base + (0#64 - BitVec.ofNat 64 written) + 15#64 = base + BitVec.ofNat 64 fuel' := by
  have hw : (0#64 - BitVec.ofNat 64 written) + 15#64 = BitVec.ofNat 64 fuel' := by
    have h15 : (15#64 : BitVec 64) = BitVec.ofNat 64 (written + fuel') := by
      rw [show written + fuel' = 15 by omega]
    rw [h15, BitVec.ofNat_add]
    bv_solve
  rw [BitVec.add_assoc, hw]

private theorem bv64_buf_exit_addr (base : BitVec 64) (written fuel' : Nat)
    (hsum : written + (fuel' + 1) = 16) :
    base + (0#64 - BitVec.ofNat 64 (written + 1)) + 16#64 = base + BitVec.ofNat 64 fuel' := by
  have hw : (0#64 - BitVec.ofNat 64 (written + 1)) + 16#64 = BitVec.ofNat 64 fuel' := by
    have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 ((written + 1) + fuel') := by
      rw [show (written + 1) + fuel' = 16 by omega]
    rw [h16, BitVec.ofNat_add]
    bv_solve
  rw [BitVec.add_assoc, hw]

private theorem ptsTo_cons_from_split (base : BitVec 64) (fuel' : Nat) (b : BitVec 8)
    (acc : List (BitVec 8)) (hbnd : base.toNat + (fuel' + 1 + acc.length) ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 fuel') .full [b] ∗
      ptsTo (base + BitVec.ofNat 64 (fuel' + 1)) .full acc) ⊢
      ptsTo (base + BitVec.ofNat 64 fuel') .full (b :: acc) := by
  have hf_lt : fuel' < 2 ^ 64 := by
    have := base.isLt; omega
  have hbase_f : (base + BitVec.ofNat 64 fuel').toNat = base.toNat + fuel' := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt,
      Nat.mod_eq_of_lt (by omega)]
  have haddr : base + BitVec.ofNat 64 fuel' + BitVec.ofNat 64 1 =
      base + BitVec.ofNat 64 (fuel' + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have happ := AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 fuel') (dq := .full)
    (bs1 := [b]) (bs2 := acc) (by simp only [List.length_cons, List.length_nil]; omega)
  simp only [List.length_cons, List.length_nil, List.singleton_append] at happ
  rw [haddr] at happ
  exact Entails.of_eq happ.symm

section V4Proof

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

private def padNoAltV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digits : List (BitVec 8)) (s : σ) (bufPtr : BitVec 64) : V4CallSpec SepProp where
  cc := ccId_gpr 6 1
  pre args :=
    match args with
    | [.int .w64 fp, .int .w64 nonneg, .int .w64 _, .int .w64 _, .int .w64 bp, .int .w64 bl] =>
        ⌜fp = fmtPtr ∧ nonneg.truncate 32 = 1#32 ∧
          bp = bufPtr ∧ bl = BitVec.ofNat 64 digits.length ∧
          flags &&& 0x800000#32 = 0#32 ∧ flags &&& 0x200000#32 = 0#32 ∧
          fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0 ∧
          bufPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo bufPtr .full digits ∗
        vt.recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [.int .w64 ret] =>
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo bufPtr .full digits ∗
        ∃ₛ (failed : Bool) (s' : σ),
          ⌜vt.onWrite s digits s' failed ∧
            ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    | _ => ⌜False⌝

private theorem lowerHex_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (v : BitVec 64) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (_hSym2 : envCtx.symAddr 2 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId)
    (hCallPad : ∀ bufPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padNoAltV4Spec vt fmtPtr dataPtr fdq flags prec (Pure.formatLowerHexNat v.toNat) s bufPtr))
    (hab_bnd : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hlut_bnd : (pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64)
    (hfl1 : flags &&& 0x800000#32 = 0#32)
    (hfl2 : flags &&& 0x200000#32 = 0#32)
    (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) :
    let post : List Val → SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗
        match rets with
        | [.int .w64 ret] =>
            ptsTo valPtr vdq (leBytes64 v) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ (failed : Bool) (s' : σ),
              ⌜vt.onWrite s (Pure.formatLowerHexNat v.toNat) s' failed ∧
                ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝)
    ∀ (fuel : Nat) (curV : BitVec 64) (written : Nat) (acc : List (BitVec 8)),
      written + fuel = 16 →
      0 < fuel →
      acc.length = written →
      curV.toNat < 16 ^ fuel →
      (written = 0 → curV = v ∧ acc = []) →
      (0 < written → curV ≠ 0#64 ∧
        Pure.formatLowerHexNat v.toNat = Pure.formatLowerHexNat curV.toNat ++ acc) →
      (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗
        ptsToUninit (ab 0) fuel ∗
        ptsTo (ab 0 + BitVec.ofNat 64 fuel) .full acc ∗
        ptsTo valPtr vdq (leBytes64 v) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } lowerHexU64_l2 ab
        post post (fun out _ => onExit out) 1
        [.int .w64 fmtPtr, .int .w64 (0#64 - BitVec.ofNat 64 written),
         .int .w64 curV, .int .w64 (ab 0), .int .w64 (pl.atomAddr cst16_off80AtomId)] := by
  intro post fuel
  induction fuel with
  | zero => intro _ _ _ _ hpos; omega
  | succ fuel' ih =>
    intro curV written acc hsum _ hacclen hcurLt hw0 hwpos
    have hmod : (curV &&& 0xf#64).toNat = curV.toNat % 16 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod curV.toNat 4
    have hd_lt : curV.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hbv_mod : curV &&& 0xf#64 = BitVec.ofNat 64 (curV.toNat % 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [hmod, BitVec.toNat_ofNat,
        show (curV.toNat % 16) % 2 ^ 64 = curV.toNat % 16 by omega]
    let dig : BitVec 8 := Pure.lowerHexDigit (curV.toNat % 16)
    let wLut : WorldState SepProp :=
      ⟨memStateSingleImmut .discarded (pl.atomAddr cst16_off80AtomId) Pure.hexLowerLut,
       ptsToUninit (ab 0) (fuel' + 1) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
         ptsTo valPtr vdq (leBytes64 v) ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false⟩
    have hWsLut : wLut.mem.WellSized :=
      memStateSingleImmut_wellSized .discarded (pl.atomAddr cst16_off80AtomId) Pure.hexLowerLut
    have hNwLut : (⟨pl.atomAddr cst16_off80AtomId, Pure.hexLowerLut.length⟩ : Extent).NoWrap := by
      change (pl.atomAddr cst16_off80AtomId).toNat + Pure.hexLowerLut.length ≤ 2 ^ 64
      rw [Pure.hexLowerLut_length]; exact hlut_bnd
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep wLut ∗ emp)
      (by
        change _ ⊢ ((ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
            ptsTo valPtr vdq (leBytes64 v) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) ∗ emp
        sep_perm) ?_
    wp_erased_enter; wp_erased_pure
    -- Load digit from LUT at [lutAddr + (curV &&& 0xf)]
    refine wpOps_cons_load_world_off_erased (oid := 0) (off := curV.toNat % 16) rfl hNwLut hWsLut
      (by simp [envGet, hbv_mod])
      (by change curV.toNat % 16 + 1 ≤ Pure.hexLowerLut.length; rw [Pure.hexLowerLut_length]; omega) ?_
    have hLdig : wLut.mem.readSlice ⟨0, curV.toNat % 16, MemW.w8.bytes⟩ = [dig] :=
      hexLowerLut_readSlice1 (curV.toNat % 16) hd_lt
    rw [loadVal_w8_eq hLdig]
    wp_erased_pure
    -- Split ptsToUninit (ab 0) (fuel' + 1) into fuel' and 1, store dig at [ab 0 + fuel']
    have hsplit : ptsToUninit (ab 0) (fuel' + 1) =
        ptsToUninit (ab 0) fuel' ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 :=
      ptsToUninit_add (by change fuel' + 1 ≤ 2 ^ 64; omega)
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 ∗
        (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗
          ptsToUninit (ab 0) fuel' ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
          ptsTo valPtr vdq (leBytes64 v) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false))
      (by
        change ((ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
            ptsTo valPtr vdq (leBytes64 v) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) ∗ emp ⊢ _
        rw [hsplit]; sep_perm) ?_
    refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch)
      (a := ab 0 + BitVec.ofNat 64 fuel')
      (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
    · exact bv64_buf_store_addr (ab 0) written fuel' hsum
    simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    rw [show Val.encodeLE .w8 (envGet _ 4) = [dig] from rfl]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hacc_join : (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) :=
      ptsTo_cons_from_split (ab 0) fuel' dig acc (by omega)
    have hdiv : (curV >>> 4#64).toNat = curV.toNat / 16 := by
      change (curV >>> 4).toNat = curV.toNat / 16
      rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow curV.toNat 4
    have hfmt_eq : Pure.formatLowerHexNat v.toNat =
        (if curV.toNat / 16 = 0 then dig :: acc
         else Pure.formatLowerHexNat (curV.toNat / 16) ++ (dig :: acc)) := by
      by_cases hwz : written = 0
      · obtain ⟨hcv, hacc⟩ := hw0 hwz
        subst hcv hacc
        by_cases hq : curV.toNat / 16 = 0
        · simp only [hq, ↓reduceIte]
          rw [Pure.formatLowerHexNat_lt16 (by omega)]
          dsimp only [dig]
          rw [Nat.mod_eq_of_lt (by omega : curV.toNat < 16)]
        · simp only [hq, ↓reduceIte]
          rw [Pure.formatLowerHexNat_ge16 (by omega)]
      · obtain ⟨hcne, hinv⟩ := hwpos (by omega)
        have hcpos : 0 < curV.toNat := by
          cases hcv : curV.toNat with
          | zero => exact False.elim (hcne (BitVec.eq_of_toNat_eq hcv))
          | succ _ => exact Nat.zero_lt_succ _
        rw [hinv]
        by_cases hq : curV.toNat / 16 = 0
        · simp only [hq, ↓reduceIte]
          rw [Pure.formatLowerHexNat_lt16 (by omega)]
          dsimp only [dig]
          rw [Nat.mod_eq_of_lt (by omega : curV.toNat < 16), List.singleton_append]
        · simp only [hq, ↓reduceIte]
          rw [Pure.formatLowerHexNat_ge16 (by omega), List.append_assoc]; rfl
    cases hnext : ((curV >>> 4#64) != 0#64)
    · -- Exit loop: curV >>> 4 == 0, jump to block 2
      have hq0 : curV.toNat / 16 = 0 := by
        have hbz : curV >>> 4#64 = 0#64 := by simpa [bne] using hnext
        rw [← hdiv, hbz]; rfl
      have hres_eq : Pure.formatLowerHexNat v.toNat = dig :: acc := by
        simpa [hq0] using hfmt_eq
      refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by simpa [envGet, Val.asBool] using hnext) ?_
      simp only [envGetList, bv64_neg_sub1]
      -- Block 2: call pad_integral(fmtPtr, 1, prefixPtr, 2, ab 0 + fuel', written + 1)
      wp_erased_enter; wp_erased_pure
      let digPtr := ab 0 + BitVec.ofNat 64 fuel'
      have hdig_bnd : digPtr.toNat + (Pure.formatLowerHexNat v.toNat).length ≤ 2 ^ 64 := by
        rw [hres_eq]
        have hf_lt : fuel' < 2 ^ 64 := by have := (ab 0).isLt; omega
        have hadd : digPtr.toNat = (ab 0).toNat + fuel' := by
          dsimp only [digPtr]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt,
            Nat.mod_eq_of_lt (by omega)]
        simp only [List.length_cons, hacclen]; omega
      let padSpec := padNoAltV4Spec vt fmtPtr dataPtr fdq flags prec
        (Pure.formatLowerHexNat v.toNat) s digPtr
      refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (spec := padSpec) (F := ptsToUninit (ab 0) fuel' ∗ ptsTo valPtr vdq (leBytes64 v))
        (hCallPad digPtr) ?_ ?_
      · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, envGetList, BitVec.zero_or,
          bv64_buf_exit_addr (ab 0) written fuel' hsum, bv64_neg_neg]
        dsimp only [padSpec, padNoAltV4Spec]
        refine Entails.trans (Q := ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗
            ((ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗
              ptsToUninit (ab 0) fuel' ∗ ptsTo valPtr vdq (leBytes64 v))) (by sep_perm) ?_
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans (sepConj_mono_left _ hacc_join) ?_
        rw [← hres_eq]
        refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo digPtr .full (Pure.formatLowerHexNat v.toNat) ∗ vt.recv dataPtr s false) ∗
            (ptsToUninit (ab 0) fuel' ∗ ptsTo valPtr vdq (leBytes64 v))) (by sep_perm) ?_
        have hlen_eq : BitVec.ofNat 64 (written + 1) =
            BitVec.ofNat 64 (Pure.formatLowerHexNat v.toNat).length := by
          rw [hres_eq]; simp only [List.length_cons, hacclen]
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, hlen_eq, hfl1, hfl2, hfb, hfa, hdig_bnd⟩ (Entails.refl _))
      · intro retVals
        simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
        dsimp only [padSpec, padNoAltV4Spec]
        split
        · rename_i r0
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          rw [show envGetList ([Val.int .w64 r0].reverse ++ _) [0] = [Val.int .w64 r0] from rfl]
          dsimp only [post]
          refine Entails.trans (Q := (ptsToUninit (ab 0) fuel' ∗
                ptsTo digPtr .full (Pure.formatLowerHexNat v.toNat)) ∗
              (ptsTo valPtr vdq (leBytes64 v) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                ∃ₛ failed s', ⌜vt.onWrite s (Pure.formatLowerHexNat v.toNat) s' failed ∧
                    r0.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
                  vt.recv dataPtr s' failed)) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _
            (reclaim_scratch16 (ab 0) (Pure.formatLowerHexNat v.toNat)
              (by rw [hres_eq]; simp only [List.length_cons, hacclen]; omega))) ?_
          refine Entails.trans (bupd_frame_r _ _) ?_
          refine bupd_mono ?_
          refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
          refine Entails.trans (sepConj_mono_left _ (pure_intro hab_bnd)) ?_
          sep_perm
        · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    · -- Continue loop: curV >>> 4 != 0
      have hqne : curV >>> 4#64 ≠ 0#64 := by simpa [bne] using hnext
      have hqpos : 0 < curV.toNat / 16 := by
        cases hq : curV.toNat / 16 with
        | zero =>
          have : (curV >>> 4#64).toNat = 0 := by rw [hdiv, hq]
          exact False.elim (hqne (BitVec.eq_of_toNat_eq this))
        | succ _ => exact Nat.zero_lt_succ _
      have hfuel'_pos : 0 < fuel' := by
        cases fuel' with
        | zero =>
          have : curV.toNat < 16 := by simpa using hcurLt
          omega
        | succ _ => omega
      have hqlt : (curV >>> 4#64).toNat < 16 ^ fuel' := by
        rw [hdiv]
        have : curV.toNat < 16 * 16 ^ fuel' := by
          simpa [Nat.pow_succ, Nat.mul_comm] using hcurLt
        omega
      have hinv' : Pure.formatLowerHexNat v.toNat =
          Pure.formatLowerHexNat (curV >>> 4#64).toNat ++ (dig :: acc) := by
        rw [hdiv]
        have hq0 : curV.toNat / 16 ≠ 0 := by omega
        simpa [hq0] using hfmt_eq
      refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by simpa [envGet, Val.asBool] using hnext) ?_
      simp only [envGetList, bv64_neg_sub1]
      refine Entails.trans ?_ (ih (curV >>> 4#64) (written + 1) (dig :: acc)
        (by omega) hfuel'_pos (by simp [hacclen]) hqlt (fun h => by omega) (fun _ => ⟨hqne, hinv'⟩))
      refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
          (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗
            ptsToUninit (ab 0) fuel' ∗
            ptsTo valPtr vdq (leBytes64 v) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hacc_join) ?_
      sep_perm

end V4Proof

/-! ## Atom & Symbol Contracts -/

public section

/-- Atom-level V4 verification of `<u64 / usize as core::fmt::LowerHex>::fmt`. -/
theorem coreFmtUsizeLowerHex_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (padStackNeed : Nat)
    (valPtr : BitVec 64) (vdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (v : BitVec 64) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hlut_bound : (pl.atomAddr cst16_off80Atom.id).toNat + 16 ≤ 2 ^ 64)
    (hPad : ∀ (bufPtr : BitVec 64),
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
        (padIntegralNoAltSpec vt padStackNeed fmtPtr dataPtr fdq flags prec
          bufPtr .full (Pure.formatLowerHexNat v.toNat) s)) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom.id)
      (coreFmtUsizeLowerHexSpec vt padStackNeed valPtr vdq fmtPtr dataPtr fdq flags prec v s) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym == 1 then pl.atomAddr cst16_off80AtomId
        else if sym == 2 then pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId
        else 0#64
      calls := fun sym cc sp =>
        sym = 0 ∧ cc = ccId_gpr 6 1 ∧
          ∃ bufPtr, sp = padNoAltV4Spec vt fmtPtr dataPtr fdq flags prec
            (Pure.formatLowerHexNat v.toNat) s bufPtr
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 vp, .int .w64 fp] =>
            ctx ∗
            ⌜vp = valPtr ∧ fp = fmtPtr ∧
              flags &&& 0x800000#32 = 0#32 ∧ flags &&& 0x200000#32 = 0#32 ∧
              valPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat % 8 = 0 ∧
              fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
            ptsTo valPtr vdq (leBytes64 v) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ret] =>
            ptsTo valPtr vdq (leBytes64 v) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ (failed : Bool) (s' : σ),
              ⌜vt.onWrite s (Pure.formatLowerHexNat v.toNat) s' failed ∧
                ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  have hLower := lowerHexU64_lower_l2 (onExit := onExit) pl ctx envCtx padStackNeed
    hcode hven rfl rfl (fun sig sp hSig hCall => by
      rcases hCall with ⟨_, _, bufPtr, rfl⟩
      refine ⟨rfl, ?_⟩
      have habi := abiCallOk_of_fnSpecAt (hPad bufPtr)
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := padStackNeed) hSig
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) habi)
  have hAbi : AbiCallOk onExit
      (pl.atomAddr rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom.id)
      ctx (coreFmtUsizeLowerHexSpec vt padStackNeed valPtr vdq fmtPtr dataPtr fdq flags prec v s).toAbiSpec := by
    refine abiCallOk_intro_ctx ?_
    refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
      (stackNeed := 32 + padStackNeed) (fn := lowerHexU64_l2) (v4Spec := v4Spec)
      (by change 32 + padStackNeed ≤ 32 + (padStackNeed + 16); omega)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
    intro args ab
    dsimp only [v4Spec, lowerHexU64_l2, allocaRes, allocaResAux, wpFnTerm]
    rw [sepConj_emp]
    split
    · rename_i vp fp
      refine Entails.trans (Q := ⌜vp = valPtr ∧ fp = fmtPtr ∧
          flags &&& 0x800000#32 = 0#32 ∧ flags &&& 0x200000#32 = 0#32 ∧
          valPtr.toNat + 8 ≤ 2 ^ 64 ∧ valPtr.toNat % 8 = 0 ∧
          fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
          (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
            (ctx ∗ ptsTo valPtr vdq (leBytes64 v) ∗ ptsToUninit (ab 0) 16 ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false))) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hvp, hfp, hfl1, hfl2, hvb, hva, hfb, hfa⟩ => ?_
      refine pure_sepConj_elim_left fun hab_bnd => ?_
      rw [hvp, hfp]
      have hlutPts : ctx ⊢ ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut := by
        have h1 := Entails.trans hlut (roDataAtomLoaded_noRelocs (by decide))
        rwa [cst16_off80Atom_bytes] at h1
      let w0 : WorldState SepProp :=
        ⟨memStateSingleImmut vdq valPtr (leBytes64 v),
         ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗
           ptsToUninit (ab 0) 16 ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false⟩
      have hWs0 : w0.mem.WellSized := memStateSingleImmut_wellSized vdq valPtr (leBytes64 v)
      have hNwVal : (⟨valPtr, (leBytes64 v).length⟩ : Extent).NoWrap := by
        change valPtr.toNat + (leBytes64 v).length ≤ 2 ^ 64
        simpa using hvb
      refine Entails.trans (sepConj_mono_left _ hlutPts) ?_
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
        (by
          change _ ⊢ ((ptsTo valPtr vdq (leBytes64 v) ∗ emp) ∗
            (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗
              ptsToUninit (ab 0) 16 ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false)) ∗ emp
          sep_perm) ?_
      wp_erased_enter
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hNwVal hWs0
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hLv : w0.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 v := rfl
      rw [loadVal_w64_eq hLv]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      simp only [envGetList]
      have h16pow : (16 : Nat) ^ 16 = 2 ^ 64 := by decide
      have hvlt16 : v.toNat < 16 ^ 16 := by rw [h16pow]; exact v.isLt
      have hloop := lowerHex_loop (onExit := onExit) (pl := pl) (ctx := ctx)
        vt valPtr vdq fmtPtr dataPtr fdq flags prec v s envCtx ab rfl
        (fun bp => ⟨rfl, rfl, bp, rfl⟩) hab_bnd hlut_bound hfl1 hfl2 hfb hfa
        16 v 0 [] rfl (by omega) rfl hvlt16 (fun _ => ⟨rfl, rfl⟩) (fun h => by omega)
      refine Entails.trans ?_ hloop
      change ((ptsTo valPtr vdq (leBytes64 v) ∗ emp) ∗
        (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded Pure.hexLowerLut ∗
          ptsToUninit (ab 0) 16 ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false)) ∗ emp ⊢ _
      rw [ptsTo_nil]
      sep_perm
    · exact pure_sepConj_elim_left False.elim
  exact fnSpecAt_iff_abiCallOk.mpr hAbi

/-- V2 `FnSpecAt` lift of `pad_integral_any_prefix_sym_ok` discharging `padIntegralNoAltSpec`
    directly from the `VerifiedLibraries.RustStd` `pad_integral` and `write_prefix` atoms. -/
theorem pad_integral_no_alt_fn_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (bufPtr : BitVec 64) (bdq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      (padIntegralNoAltSpec vt (Nat.max 160 vt.stackNeed) fmtPtr dataPtr fdq flags prec
        bufPtr bdq digits s) := by
  refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq
    (spec := padIntegralNoAltSpec vt (Nat.max 160 vt.stackNeed) fmtPtr dataPtr fdq flags prec
      bufPtr bdq digits s)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [padIntegralNoAltSpec, padIntegralAnyPrefixSpec, CallSpec.fn6,
        GenericCallSpec.pre, CallSpec.a64, AbiVal.as64, CallSpec.listGetD,
        AtomSep.ABI.V2.CallSpec.ofAbiSpec, List.map]
      refine sepConj_mono_left _ (pure_elim ?_)
      rintro ⟨hfp, hnn, hbp, hbl, hf23, hf21, hfb, hfa, hbb⟩
      exact pure_intro ⟨hfp, hnn, hbp, hbl, hfa, hfb, hbb, hf21, hf23⟩)
    (fun _ rb' _ => by
      dsimp only [padIntegralNoAltSpec, padIntegralAnyPrefixSpec, CallSpec.fn6,
        GenericCallSpec.post, CallSpec.a64, AbiVal.as64, CallSpec.listGetD,
        AtomSep.ABI.V2.CallSpec.ofAbiSpec, List.map]
      exact Entails.refl _)
    (pad_integral_any_prefix_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
      bufPtr bdq digits s hsym_pad hcode_pad hcode_wp hven_wp)

/-- Symbol-level V4 `@[fn_spec]` contract for `<u64 as core::fmt::LowerHex>::fmt`,
    discharging `Formatter::pad_integral` internally via `pad_integral_no_alt_fn_ok`. -/
@[fn_spec "_RNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmt"]
theorem coreFmtU64LowerHex_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (v : BitVec 64) (s : σ)
    (hsym : pl.symAddr "_RNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hlut_bound : (pl.atomAddr cst16_off80Atom.id).toNat + 16 ≤ 2 ^ 64)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmt")
      (coreFmtUsizeLowerHexSpec vt (Nat.max 160 vt.stackNeed) valPtr vdq fmtPtr dataPtr fdq flags prec v s) := by
  rw [hsym]
  exact coreFmtUsizeLowerHex_atom_ok vt (Nat.max 160 vt.stackNeed) valPtr vdq fmtPtr dataPtr fdq
    flags prec v s hcode hven hlut hlut_bound
    (fun bufPtr => pad_integral_no_alt_fn_ok vt fmtPtr dataPtr fdq flags prec bufPtr .full
      (Pure.formatLowerHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp)

/-- Symbol-level V4 `@[fn_spec]` contract for `<usize as core::fmt::LowerHex>::fmt`
    (shares the same compiled section as `<u64 as core::fmt::LowerHex>::fmt`),
    discharging `Formatter::pad_integral` internally via `pad_integral_no_alt_fn_ok`. -/
@[fn_spec "_RNvXsC_NtNtCs2kXltWtc1W_4core3fmt3numyNtB7_8LowerHex3fmt"]
theorem coreFmtUsizeLowerHex_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (v : BitVec 64) (s : σ)
    (hsym : pl.symAddr "_RNvXsC_NtNtCs2kXltWtc1W_4core3fmt3numyNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hlut_bound : (pl.atomAddr cst16_off80Atom.id).toNat + 16 ≤ 2 ^ 64)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsC_NtNtCs2kXltWtc1W_4core3fmt3numyNtB7_8LowerHex3fmt")
      (coreFmtUsizeLowerHexSpec vt (Nat.max 160 vt.stackNeed) valPtr vdq fmtPtr dataPtr fdq flags prec v s) := by
  rw [hsym]
  exact coreFmtUsizeLowerHex_atom_ok vt (Nat.max 160 vt.stackNeed) valPtr vdq fmtPtr dataPtr fdq
    flags prec v s hcode hven hlut hlut_bound
    (fun bufPtr => pad_integral_no_alt_fn_ok vt fmtPtr dataPtr fdq flags prec bufPtr .full
      (Pure.formatLowerHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp)

end

end VerifiedLibraries.RustStd
