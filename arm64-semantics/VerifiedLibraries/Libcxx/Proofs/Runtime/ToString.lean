/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V4.Upper
import ProofLib.BV.Solve
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.Base10U32Decomp
import VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
import VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.ToStringBase10Wp
import VerifiedLibraries.Libcxx.Proofs.V4.ToStringWp

/-!
# LLVM `libc++` `std::to_string` Runtime Machine-Code Proofs

Placement-generic ProofLib V4 `Shallow` machine-code contracts (`AbiCallOk`, `FnSpecAt`, and
`@[fn_spec]` exports) for LLVM `22.1.8` `libc++` decimal formatting in `string.cpp`:
1. `std::__1::__itoa::__base_10_u32(char*, uint32_t)` (`std_1_itoa_base_10_u32Atom`, 237 insns,
   leaf, `stackNeed = 0`, `.rodata` table `std_1_itoa_digits_base_10Atom`).
2. `std::__1::to_string(int)` (`std_1_to_stringAtom`, 65 insns, `sret` in `x8`, `stackNeed = 64`),
   constructing an SSO `LibcxxStringSsoAt` (`1..11` bytes) with zero heap allocation.
3. `std::__1::to_string(unsigned long)` (`string_std_1_to_string_s137Atom`, 105 insns, `sret`
   in `x8`, `stackNeed = 80`), constructing an SSO `LibcxxStringSsoAt` (`1..20` bytes) with zero
   heap allocation.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.Base10U32Decomp
open VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
open VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp

/-! ## 1. Public Specifications -/

public section

/-- AAPCS64 `AbiSpec` for `std::__1::__itoa::__base_10_u32(char* dst, uint32_t val)`
    (`stackNeed := 0`). Writes `bs := decimalBytesNat val.toNat` (`1 ≤ bs.length ≤ 10`) into
    `ptsToUninit dst 10`, leaving `ptsToUninit (dst + bs.length) (10 - bs.length)`, and returns
    `dst + bs.length`. -/
@[expose] def base10U32Spec (val : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 10
  post := fun rb rb' =>
    let bs := decimalBytesNat val.toNat
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (10 - bs.length)

#derive_abi_frames base10U32Spec

/-- V2 `CallSpec` for `std::__1::to_string(int)` (`std_1_to_stringAtom`, `stackNeed := 64`,
    indirect `sret` return in `x8`). Always constructs an SSO `LibcxxStringSsoAt` (`1..11` bytes)
    with zero heap allocation. -/
@[expose] def toStringIntSpec (val : BitVec 32) : CallSpec :=
  .sret1 (stackNeed := 64)
    (pre := fun sretPtr x0 =>
      ⌜x0.truncate 32 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 24)
    (post := fun sretPtr _ =>
      LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))

/-- V2 `CallSpec` for `std::__1::to_string(unsigned long)` (`string_std_1_to_string_s137Atom`,
    `stackNeed := 80`, indirect `sret` return in `x8`). Always constructs an SSO
    `LibcxxStringSsoAt` (`1..20` bytes) with zero heap allocation. -/
@[expose] def toStringSizeSpec (val : BitVec 64) : CallSpec :=
  .sret1 (stackNeed := 80)
    (pre := fun sretPtr x0 =>
      ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 24)
    (post := fun sretPtr _ =>
      LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))

end -- public section

/-! ## 2. Private Bridge & Relocation Helpers -/

private theorem abiCallOk_intro_ctx_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => P ∗ spec.pre rb
        post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have hdup : ctx ⊢ ctx ∗ P :=
    Entails.trans (by rw [← pers_dup ctx]; exact Entails.refl _) (sepConj_mono_right _ hP)
  refine Reaches.conseq ?_ (fun _ => Entails.refl _) (hok rb cap hsp hcap)
  exact Entails.trans (sepConj_mono_left _ hdup) (by dsimp only [AbiSpec.pre]; sep_perm)

private theorem abiCallOk_materialize_uninit
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {stackNeed : Nat} {flavor : AbiFlavor} {addr : MachineRegs → BitVec 64} {len : Nat}
    {preRest : MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      AbiCallOk onExit entry ctx
        { stackNeed := stackNeed
          pre := fun rb => ptsTo (addr rb) .full bs ∗ preRest rb
          post := post } flavor) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => ptsToUninit (addr rb) len ∗ preRest rb
        post := post } flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [AbiSpec.pre, AbiSpec.post]
  refine Reaches.conseq (by sep_perm) (fun _ => Entails.refl _)
    (Reaches.materialize_uninit (addr rb) len fun bs hlen =>
      Reaches.conseq (by dsimp only [AbiSpec.pre]; sep_perm) (fun _ => Entails.refl _)
        ((AbiCallOk.def_iff.mp (h bs hlen)) rb cap hsp hcap))

private theorem digits_rodata_pts {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl) :
    ctx ⊢ (⌜(pl.atomAddr std_1_itoa_digits_base_10Atom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr std_1_itoa_digits_base_10Atom.id) .discarded
        std_1_itoa_digits_base_10Atom.bytes) := by
  let tblAddr := pl.atomAddr std_1_itoa_digits_base_10Atom.id
  have hro_pts : ctx ⊢ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes := by
    have h := roDataAtomLoaded_extract_slice (atom := std_1_itoa_digits_base_10Atom) (pl := pl)
      (off := 0) (len := 200) (by decide) rfl digits_base_10_bytes_len
    have heq : (std_1_itoa_digits_base_10Atom.bytes.drop 0).take 200 =
        std_1_itoa_digits_base_10Atom.bytes := by
      simp [List.take_of_length_le (show std_1_itoa_digits_base_10Atom.bytes.length ≤ 200 by
        rw [digits_base_10_bytes_len]; decide)]
    rw [heq, BitVec.add_zero] at h
    exact Entails.trans hro h
  have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.refl _
  refine Entails.trans hdup (sepConj_mono ?_ hro_pts)
  have hne : std_1_itoa_digits_base_10Atom.bytes ≠ [] := by
    intro h; have := digits_base_10_bytes_len; rw [h] at this; exact absurd this (by decide)
  refine Entails.trans hro_pts (Entails.trans (ptsTo_va_bound hne)
    (pure_elim fun h => pure_intro (by
      rw [digits_base_10_bytes_len] at h
      dsimp only [tblAddr, USER_VA_LIMIT] at h
      omega)))

private theorem toStringIntAtom_live_relocs :
    ∀ r ∈ std_1_to_stringAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset toStringInt_hints r.offset →
      r.offset = 0x84 ∨ r.offset = 0xe4 := by
  unfold isLiveAtomOffset
  decide

private theorem toStringSizeAtom_live_relocs :
    ∀ r ∈ string_std_1_to_string_s137Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset toStringSize_hints r.offset →
      r.offset = 0x2c ∨ r.offset = 0x68 ∨ r.offset = 0x184 := by
  unfold isLiveAtomOffset
  decide

/-! ## 3. `std::__1::__itoa::__base_10_u32` (`std_1_itoa_base_10_u32Atom`) -/

public section

/-- `AbiCallOk` contract for `std::__1::__itoa::__base_10_u32` (`std_1_itoa_base_10_u32Atom`,
    `stackNeed := 0`). Handles all 10 loop-free decimal digit-count branches (`0 ≤ val < 2^32`). -/
theorem base10U32_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr std_1_itoa_base_10_u32Atom.id) ctx (base10U32Spec val) := by
  let tblAddr := pl.atomAddr std_1_itoa_digits_base_10Atom.id
  refine abiCallOk_intro_ctx_pre (digits_rodata_pts hro) ?_
  let matAbi : AbiSpec :=
    { stackNeed := 0
      pre := fun rb => ptsToUninit rb.x0 10 ∗
        (⌜tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) ∗
        ⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64⌝
      post := (base10U32Spec val).post }
  suffices hmat : AbiCallOk onExit (pl.atomAddr std_1_itoa_base_10_u32Atom.id) ctx matAbi from
    AbiCallOk.conseq (spec := matAbi) (Nat.le_refl 0)
      (fun rb => by dsimp only [matAbi, base10U32Spec]; sep_perm)
      (fun _ _ => Entails.refl _) hmat
  refine abiCallOk_materialize_uninit (addr := fun rb => rb.x0) (len := 10) fun bs0 hbs0 => ?_
  let envCtx : Arm64EnvCtx :=
    { calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      symAddr := fun _ => tblAddr
      callConvs := base10U32_ccTable }
  have hrel : ∀ r ∈ std_1_itoa_base_10_u32Atom.relocs, r.kind ≠ .call26 ∧ r.kind ≠ .jump26 := by
    decide
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded std_1_itoa_base_10_u32Atom base10U32_hints pl :=
    Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hk _ => by
        have ⟨h1, h2⟩ := hrel r hr
        rcases hk with hk | hk
        · exact absurd hk h1
        · exact absurd hk h2)
  have hLower := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit std_1_itoa_base_10_u32Atom pl ctx base10U32_ccTable base10U32_cc
    base10U32_hints base10U32_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) (by decide) hcode hVenLive
    ((Bool.and_eq_true _ _).mp base10U32_atom_no_tpidr_ok).1
    (fun _ _ => Nat.le_refl 0)
    (fun _ _ _ _ hMem => by simp [base10U32_hints] at hMem)
    (hSyms := by
      intro d hd; simp only [base10U32_hints, List.mem_singleton] at hd; subst hd
      simp [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_tbl, tblAddr])).forget
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 1
      (fun xs => match xs with
        | [dst, x1] =>
            ⌜x1.truncate 32 = val ∧ dst.toNat + 10 ≤ 2 ^ 64 ∧ tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
            ptsTo dst .full bs0 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [dst, _], [ret0] =>
            ⌜ret0 = dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗
            ptsTo dst .full (decimalBytesNat val.toNat) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
              (10 - (decimalBytesNat val.toNat).length)
        | _, _ => ⌜False⌝)
  refine abiCallOk_of_v4_noTpidr (cc := base10U32_cc) (stackNeed := 0) (fn := base10U32_l1)
    (v4Spec := v4Spec) (Nat.le_refl 0)
    (fun rb => by
      change (ptsTo rb.x0 .full bs0 ∗ (⌜tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
          ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) ∗
          ⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64⌝) ⊢
        (⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64 ∧ tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full bs0 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes)
      refine Entails.trans (Q := ⌜tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
          ⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64⌝ ∗
          (ptsTo rb.x0 .full bs0 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes))
        (by sep_perm) ?_
      exact pure_sepConj_elim_left fun htbl => pure_sepConj_elim_left fun ⟨h1, h2⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, htbl⟩ (Entails.refl _))
    (fun rb rb' => by
      change (⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗
          ptsTo rb.x0 .full (decimalBytesNat val.toNat) ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length)) ⊢ _
      exact Entails.refl _)
    hLower fun args ab => ?_
  refine matchGprList_sep_elim2
    (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
      (fun rets => |==> (allocaRes base10U32_l1.allocas ab ∗ v4Spec.post vs rets))
      (fun rets => |==> (allocaRes base10U32_l1.allocas ab ∗ v4Spec.post vs rets))
      (fun out _ => onExit out) vs) fun dst x1 => ?_
  have hAlloc : allocaRes base10U32_l1.allocas ab = emp := rfl
  rw [hAlloc]
  refine Entails.trans (Q := ⌜x1.truncate 32 = val ∧ dst.toNat + 10 ≤ 2 ^ 64 ∧ tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
      (ptsTo dst .full bs0 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes))
    (by
      change ((⌜x1.truncate 32 = val ∧ dst.toNat + 10 ≤ 2 ^ 64 ∧ tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
          ptsTo dst .full bs0 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) ∗ emp) ⊢ _
      sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hval, hdst, htbl⟩ => ?_
  have hPostMono : ∀ rets,
      (|==> (allocaRes base10U32_l1.allocas ab ∗
        ⌜rets = [.int .w64 (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)]⌝ ∗
        ptsTo dst .full (decimalBytesNat val.toNat) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
          (10 - (decimalBytesNat val.toNat).length))) ⊢
      |==> (emp ∗ v4Spec.post [.int .w64 dst, .int .w64 x1] rets) := by
    intro rets
    rw [hAlloc]
    refine bupd_mono (sepConj_mono_right _ ?_)
    refine pure_sepConj_elim_left fun hEq => ?_
    subst hEq
    dsimp only [v4Spec, mkV4GprSpec, matchGprList]
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  exact Entails.trans (base10U32_wpFnTerm rfl htbl hval hdst hbs0)
    (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
      hPostMono hPostMono (fun _ _ h => h) _)

/-- V2 `FnSpecAt` contract for `std::__1::__itoa::__base_10_u32` (`std_1_itoa_base_10_u32Atom`,
    `stackNeed := 0`). -/
theorem base10U32_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_itoa_base_10_u32Atom.id)
      (CallSpec.ofAbiSpec (.c 2 1 0) (base10U32Spec val)) :=
  fnSpecAt_of_abiCallOk_c 2 1 (base10U32_abi_ok hcode hro hsym_tbl val)

/-- Symbol-addressed `@[fn_spec]` contract for
    `_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj`. -/
@[fn_spec "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj"]
theorem libcxx_base10_u32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj") ctx (base10U32Spec val) :=
  hsym ▸ base10U32_abi_ok hcode hro hsym_tbl val

end -- public section

/-! ## 4. Private V4 Callee Lifting (`__base_10_u32` and `memcpy`) -/

private theorem fnSpecAt_toStringBase10V4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_itoa_base_10_u32Atom.id)
      (V4CallSpec.toCallSpec (.c 2 1 0) (toStringBase10V4Spec val)) :=
  fnSpecAt_of_abiCallOk_v4_sysv (cc := aapcs64CallConv 2 1 0 0 false) (stackNeed := 0)
    rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (base10U32_abi_ok hcode hro hsym_tbl val)

private theorem fnSpecAt_toStringMemcpyV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {bs : List (BitVec 8)}
    (hmc : AbiCallOk onExit entry ctx (memcpyUninitSpec .full bs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (.c 3 1 0) (toStringMemcpyV4Spec bs)) :=
  fnSpecAt_of_abiCallOk_v4_sysv (cc := aapcs64CallConv 3 1 0 0 false) (stackNeed := 0)
    rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _)
    (fun rb rb' => by
      change (memcpyUninitSpec .full bs).post rb rb' ⊢
        (toStringMemcpyV4Spec bs).post
          [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
      dsimp only [memcpyUninitSpec, toStringMemcpyV4Spec, mkV4GprSpec, matchGprList]
      sep_perm)
    hmc

/-! ## 5. `std::to_string(int)` (`std_1_to_stringAtom`) -/

public section

/-- `AbiCallOk` contract for `std::__1::to_string(int)` (`std_1_to_stringAtom`,
    `stackNeed := 64`). -/
theorem toStringInt_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_to_stringAtom pl)
    (hven_b10 : pl.veneerAt std_1_to_stringAtom.id 0x84 = none)
    (hven_mc : pl.veneerAt std_1_to_stringAtom.id 0xe4 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt32 val))) :
    AbiCallOk onExit (pl.atomAddr std_1_to_stringAtom.id) ctx (toStringIntSpec val).toAbiSpec := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ ∃ u : BitVec 32, spec = toStringBase10V4Spec u) ∨
        (sym = 1 ∧ cc = 2 ∧ spec = toStringMemcpyV4Spec (decimalBytesInt32 val))
      callsInd := fun _ _ _ => False
      callConvs := toStringInt_ccTable }
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded std_1_to_stringAtom toStringInt_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases toStringIntAtom_live_relocs r hr hkind hlive with h | h <;> rw [h]
    · exact hven_b10
    · exact hven_mc
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit std_1_to_stringAtom pl ctx toStringInt_ccTable toStringInt_cc
    toStringInt_hints toStringInt_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) (by decide) hcode hVenLive
    ((Bool.and_eq_true _ _).mp toStringInt_atom_no_tpidr_ok).1
    (fun _ _ => Nat.le_refl 0)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [toStringInt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · cases hCc
        change some (CallSig.c 2 1 0 .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨_, _, u, rfl⟩ | ⟨h0, _⟩
        · refine ⟨by simp [LinkPlacement.isUndefWeakTarget, hnonweak_b10], ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_b10] using
            fnSpecAt_toStringBase10V4 hcode_b10 hro_tbl hsym_tbl u
        · cases h0
      · cases hCc
        change some (CallSig.c 3 1 0 .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨h1, _⟩ | ⟨_, _, rfl⟩
        · cases h1
        · exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
              fnSpecAt_toStringMemcpyV4 hmc⟩)
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun xs => match xs with
        | [x0, sretPtr] => ⌜x0.truncate 32 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 24
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [_, sretPtr] => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val)
        | _ => ⌜False⌝)
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec) (Nat.le_refl 64)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower fun args ab habLayout => ?_
  refine matchGprList_sep_elim2
    (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringInt_l1 ab
      (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗ v4Spec.post vs rets))
      (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗ v4Spec.post vs rets))
      (fun out _ => onExit out) vs) fun x0 sretPtr => ?_
  dsimp only [toStringInt_l1, allocaRes, allocaResAux]
  refine Entails.trans (Q := ⌜x0.truncate 32 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hx0, hsret⟩ => ?_)
  refine Entails.trans (Q := ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun hab => ?_)
  have hab_al : (ab 0).toNat % 16 = 0 := by
    rcases habLayout with ⟨sp0, hsp_al, hsp_ge, rfl⟩
    change (sp0 + BitVec.ofInt 64 (-64)).toNat % 16 = 0
    rw [show sp0 + BitVec.ofInt 64 (-64) = sp0 - 64#64 by bv_omega, BitVec.toNat_sub]; simp; omega
  refine Entails.trans (Q := ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 16) (by sep_perm) ?_
  exact toStringInt_wpFnTerm hx0 hsret hab hab_al
    (fun u => Or.inl ⟨rfl, rfl, u, rfl⟩)
    (Or.inr ⟨rfl, rfl, rfl⟩)

/-- V2 `FnSpecAt` contract for `std::__1::to_string(int)` (`std_1_to_stringAtom`,
    `stackNeed := 64`). -/
theorem toStringInt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_to_stringAtom pl)
    (hven_b10 : pl.veneerAt std_1_to_stringAtom.id 0x84 = none)
    (hven_mc : pl.veneerAt std_1_to_stringAtom.id 0xe4 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt32 val))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_to_stringAtom.id) (toStringIntSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringInt_abi_ok hcode hven_b10 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEi`. -/
@[fn_spec "_ZNSt3__19to_stringEi"]
theorem libcxx_to_string_int_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEi" = pl.atomAddr std_1_to_stringAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_to_stringAtom pl)
    (hven_b10 : pl.veneerAt std_1_to_stringAtom.id 0x84 = none)
    (hven_mc : pl.veneerAt std_1_to_stringAtom.id 0xe4 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt32 val))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEi") ctx (toStringIntSpec val).toAbiSpec :=
  hsym ▸ toStringInt_abi_ok hcode hven_b10 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc

/-! ## 6. `std::to_string(unsigned long)` (`string_std_1_to_string_s137Atom`) -/

/-- `AbiCallOk` contract for `std::__1::to_string(unsigned long)`
    (`string_std_1_to_string_s137Atom`, `stackNeed := 80`). -/
theorem toStringSize_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s137Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_to_string_s137Atom.id) ctx (toStringSizeSpec val).toAbiSpec := by
  let tblAddr := pl.atomAddr std_1_itoa_digits_base_10Atom.id
  refine abiCallOk_intro_ctx_pre (digits_rodata_pts hro_tbl) ?_
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => tblAddr
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ ∃ u : BitVec 32, spec = toStringBase10V4Spec u) ∨
        (sym = 2 ∧ cc = 2 ∧ spec = toStringMemcpyV4Spec (decimalBytesNat val.toNat))
      callsInd := fun _ _ _ => False
      callConvs := toStringSize_ccTable }
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded string_std_1_to_string_s137Atom toStringSize_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases toStringSizeAtom_live_relocs r hr hkind hlive with h | h | h <;> rw [h]
    · exact hven_b10_1
    · exact hven_b10_2
    · exact hven_mc
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit string_std_1_to_string_s137Atom pl ctx toStringSize_ccTable toStringSize_cc
    toStringSize_hints toStringSize_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) (by decide) hcode hVenLive
    ((Bool.and_eq_true _ _).mp toStringSize_atom_no_tpidr_ok).1
    (fun _ _ => Nat.le_refl 0)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [toStringSize_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · cases hCc
        change some (CallSig.c 2 1 0 .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨_, _, u, rfl⟩ | ⟨h0, _⟩
        · refine ⟨by simp [LinkPlacement.isUndefWeakTarget, hnonweak_b10], ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_b10] using
            fnSpecAt_toStringBase10V4 hcode_b10 hro_tbl hsym_tbl u
        · cases h0
      · cases hCc
        change some (CallSig.c 3 1 0 .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨h2, _⟩ | ⟨_, _, rfl⟩
        · cases h2
        · exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
              fnSpecAt_toStringMemcpyV4 hmc⟩)
    (hSyms := by
      intro d hd; simp only [toStringSize_hints, List.mem_singleton] at hd; subst hd
      simp [envCtx, tblAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_tbl])
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun xs => match xs with
        | [x0, sretPtr] =>
            ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
            ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
            ptsToUninit sretPtr 24
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [_, sretPtr] => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat)
        | _ => ⌜False⌝)
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec) (Nat.le_refl 80)
    (fun rb => by
      change ((⌜tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) ∗
        ⌜rb.x0 = val ∧ rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x8 24) ⊢
        (⌜rb.x0 = val ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧ tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
          ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ ptsToUninit rb.x8 24)
      refine Entails.trans (Q := ⌜tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗ ⌜rb.x0 = val ∧ rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
          (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ ptsToUninit rb.x8 24)) (by sep_perm) ?_
      exact pure_sepConj_elim_left fun htbl => pure_sepConj_elim_left fun ⟨hx0, hsret⟩ =>
        pure_sepConj_intro_left ⟨hx0, hsret, htbl⟩ (Entails.refl _))
    (fun _ _ => Entails.refl _) hLower fun args ab _ => ?_
  refine matchGprList_sep_elim2
    (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringSize_l1 ab
      (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗ v4Spec.post vs rets))
      (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗ v4Spec.post vs rets))
      (fun out _ => onExit out) vs) fun x0 sretPtr => ?_
  dsimp only [toStringSize_l1, allocaRes, allocaResAux]
  refine Entails.trans (Q := ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tblAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hx0, hsret, htbl⟩ => ?_)
  subst x0
  refine Entails.trans (Q := ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun hab => ?_)
  refine Entails.trans
    (Q := ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
          ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 32)
    (by sep_perm) ?_
  exact toStringSize_wpFnTerm rfl htbl hsret hab
    (fun u => Or.inl ⟨rfl, rfl, u, rfl⟩)
    (Or.inr ⟨rfl, rfl, rfl⟩)

/-- V2 `FnSpecAt` contract for `std::__1::to_string(unsigned long)`
    (`string_std_1_to_string_s137Atom`, `stackNeed := 80`). -/
theorem toStringSize_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s137Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_to_string_s137Atom.id) (toStringSizeSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringSize_abi_ok hcode hven_b10_1 hven_b10_2 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEm`. -/
@[fn_spec "_ZNSt3__19to_stringEm"]
theorem libcxx_to_string_size_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEm" = pl.atomAddr string_std_1_to_string_s137Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s137Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEm") ctx (toStringSizeSpec val).toAbiSpec :=
  hsym ▸ toStringSize_abi_ok hcode hven_b10_1 hven_b10_2 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc

end -- public section

end VerifiedLibraries.Libcxx
