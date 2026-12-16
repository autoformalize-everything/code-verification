/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignum
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecDragon
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonModel
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonBridge
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonLoops
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpEntry

/-!
# Verified `dragon::format_shortest` (`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragon`)

ProofLib V4 machine-code verification of `core::num::imp::flt2dec::strategy::dragon::format_shortest`
over abstract `pl : LinkPlacement`, decomposed across:
- `Flt2DecDragonModel`: `DragonLoadedCtx`, `DragonDecodedOwn`, pure mirror, `DragonValid`, `AbiSpec`.
- `Flt2DecDragonBridge`: pure bridge to `Pure.Float.dragonShortest`.
- `Generated/Float/Flt2DecDragonV4` / `Flt2DecDragonV4`: generated sharded V4 Cert 1 + Cert 2
  lowering (`dragon_l2`, `dragon_lower_l2`, zero `tpidrOwn`).
- `Flt2DecDragonLoops` / `Flt2DecDragonV4WpStages` / `Flt2DecDragonV4WpBody` /
  `Flt2DecDragonDigitLoop` / `Flt2DecDragonV4WpScale46` / `Flt2DecDragonV4WpScale25` /
  `Flt2DecDragonScale` / `Flt2DecDragonV4WpEntry`: V4 WP proofs (`Blk0..Blk144`).
- `Flt2DecDragon` (this file): callee dispatch, `dragon_format_shortest_atom_ok`, and
  `dragon_format_shortest_pure_{atom,sym}_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges FloatV4
open VerifiedLibraries.MuslRust

/-! ## 1. Whole-Atom `AbiCallOk` Theorem (`dragon_format_shortest_atom_ok`) -/

private theorem abiCallOk_of_ctx_eq {onExit : ProcessOutcome → Prop} {a b : BitVec 64}
    {Ctx : SepProp} {spec : AbiSpec}
    (heq : Ctx ⊢ ⌜a = b⌝)
    (hok : AbiCallOk onExit b Ctx spec) :
    AbiCallOk onExit a Ctx spec := by
  intro rb cap hsp hcap
  refine Reaches.mono_pre (P' := ⌜a = b⌝ ∗ (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb))
    (Entails.trans (sepConj_mono (assert_pure_left heq) Entails.rfl) (by sep_perm)) ?_
  exact Reaches.pure_left fun h => h ▸ hok rb cap hsp hcap

private def dragonFormatShortestV4Spec (sretPtr decodedPtr bufPtr : BitVec 64) (dq : Dfrac)
    (mant minus plus : BitVec 64) (exp : BitVec 16) (inclusive : Bool) (bufLen : Nat) :
    V4CallSpec SepProp where
  cc := 53
  pre args :=
    ⌜args = [.int .w64 decodedPtr, .int .w64 bufPtr,
             .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 sretPtr] ∧
      sretPtr.toNat + 18 ≤ 2 ^ 64 ∧
      bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
      DragonValid mant minus plus exp inclusive bufLen⌝ ∗
    DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
    ptsToUninit sretPtr 18 ∗
    ptsToUninit bufPtr bufLen
  post _ rets :=
    ⌜rets = []⌝ ∗
    DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
    (∃ₛ digits : List (BitVec 8), ∃ₛ k : BitVec 16,
      ⌜dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (digits, k) ∧
        digits.length ≤ bufLen⌝ ∗
      ptsToU64 sretPtr .full bufPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 digits.length) ∗
      ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 k) ∗
      ptsTo bufPtr .full digits ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length))

private def memsetFixedSpec (dst byteVal lenBv : BitVec 64) (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := (memsetSpec oldBs).stackNeed
  pre rb := ⌜rb.x0 = dst ∧ rb.x1 = byteVal ∧ rb.x2 = lenBv⌝ ∗ (memsetSpec oldBs).pre rb
  post _ rb' := ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (List.replicate lenBv.toNat (byteVal.truncate 8))

private theorem abiCallOk_memsetFixed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {Ctx : SepProp} (dst byteVal lenBv : BitVec 64) (oldBs : List (BitVec 8))
    (hok : AbiCallOk onExit entry Ctx (memsetSpec oldBs)) :
    AbiCallOk onExit entry Ctx (memsetFixedSpec dst byteVal lenBv oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetFixedSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dst ∧ rb.x1 = byteVal ∧ rb.x2 = lenBv⌝ ∗
      (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (memsetSpec oldBs).pre rb)) (by sep_perm) ?_
  refine Reaches.pure_left ?_
  rintro ⟨hx0, hx1, hx2⟩
  refine Reaches.mono_post (fun pc' => ?_) (hok rb cap hsp hcap)
  refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  dsimp only [memsetSpec]
  rw [hx0, hx1, hx2]
  sep_perm

private theorem dragon_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hven_mp10 : ∀ off ∈ [0x158, 0x160, 0x17c, 0x190, 0x1a4, 0x1b8],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id off = none)
    (hctx : Ctx ⊢ DragonLoadedCtx pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs)) :
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ dragon_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      dragonEnvCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (Ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)) := by
  have hctx_bignum : Ctx ⊢ BignumLoadedCtx pl :=
    Entails.trans hctx (by unfold DragonLoadedCtx; exact sepConj_elim_left _ _)
  have hctx_pow2_code : Ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom pl :=
    Entails.trans hctx_bignum (by unfold BignumLoadedCtx; exact sepConj_elim_left _ _)
  have hctx_syms : Ctx ⊢
      ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
       pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
       pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ := by
    refine Entails.trans hctx_bignum ?_
    unfold BignumLoadedCtx
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
      (sepConj_elim_right _ _))))))))
  have hsym_pow2 : Ctx ⊢ ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id⌝ :=
    Entails.trans hctx_syms (pure_elim fun h => pure_intro h.1)
  have hsym_pow10 : Ctx ⊢ ⌜pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ :=
    Entails.trans hctx_syms (pure_elim fun h => pure_intro h.2.2)
  intro desc calleeCc sig spec hmem hcc hsig hcall
  simp only [dragon_callees, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · -- sym 0: Big32x40::mul_pow2
    have hlk : rustStdCallConvTable.lookup (ccId_gpr 2 1) = some cc2_1 := rfl
    rw [hlk] at hcc; cases hcc
    refine ⟨rfl, ?_⟩
    have hres : pl.resolveTarget (.sym big32x40MulPow2Sym false) 0 = pl.symAddr big32x40MulPow2Sym :=
      BitVec.add_zero _
    rw [hres]
    rcases hcall with ⟨_, _, ⟨ptr, v, n, rfl⟩ | ⟨ptr, v, sz, n, rfl⟩⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · refine fnSpecAt_of_abiCallOk_v4 hsig (by dsimp only [big32x40MulPow2Spec]; decide) ?_ ?_
        (abiCallOk_of_ctx_eq hsym_pow2 (big32x40_mul_pow2_atom_ok hven_mp2 hctx_pow2_code hmemset ptr v n))
      · intro rb
        have ha : readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
        dsimp only [dragonMulPow2V4Spec, big32x40MulPow2Spec]; rw [ha]
        refine pure_sepConj_elim_left ?_
        rintro ⟨hargs, hn, hpos, hlt⟩
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
        rcases hargs with ⟨hx0, hx1⟩
        have hp : rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧
            n < 1280 ∧ (0 < v ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280 := ⟨hx0, hx1, hn, hpos, hlt⟩
        exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
      · intro rb rb'
        have hr : readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] := rfl
        dsimp only [dragonMulPow2V4Spec, big32x40MulPow2Spec]; rw [hr]
        refine pure_sepConj_elim_left ?_
        intro hr0
        exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) (by rw [hr0])) Entails.rfl)
    · refine fnSpecAt_of_abiCallOk_v4 hsig (by dsimp only [big32x40MulPow2RawSpec]; decide) ?_ ?_
        (abiCallOk_of_ctx_eq hsym_pow2 (big32x40_mul_pow2_raw_atom_ok hven_mp2 hctx_pow2_code hmemset ptr v sz n))
      · intro rb
        have ha : readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
        dsimp only [dragonMulPow2RawV4Spec, big32x40MulPow2RawSpec]; rw [ha]
        refine pure_sepConj_elim_left ?_
        rintro ⟨hargs, hn, hsz, hpos, hlt⟩
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
        rcases hargs with ⟨hx0, hx1⟩
        have hp : rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧
            n < 1280 ∧ sz + n / 32 ≤ 40 ∧ (0 < sz ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280 :=
          ⟨hx0, hx1, hn, hsz, hpos, hlt⟩
        exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
      · intro rb rb'
        have hr : readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] := rfl
        dsimp only [dragonMulPow2RawV4Spec, big32x40MulPow2RawSpec]; rw [hr]
        refine pure_sepConj_elim_left ?_
        intro hr0
        exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) (by rw [hr0])) Entails.rfl)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  · -- sym 1: dragon::mul_pow10
    have hlk : rustStdCallConvTable.lookup (ccId_gpr 2 1) = some cc2_1 := rfl
    rw [hlk] at hcc; cases hcc
    refine ⟨rfl, ?_⟩
    have hres : pl.resolveTarget (.sym dragonMulPow10Sym false) 0 = pl.symAddr dragonMulPow10Sym :=
      BitVec.add_zero _
    rw [hres]
    rcases hcall with ⟨h0, _⟩ | ⟨_, _, ptr, v, n, rfl⟩ | ⟨h0, _⟩
    · exact absurd h0 (by decide)
    · refine fnSpecAt_of_abiCallOk_v4 hsig (by dsimp only [dragonMulPow10Spec]; decide) ?_ ?_
        (abiCallOk_of_ctx_eq hsym_pow10 (dragon_mul_pow10_atom_ok hven_mp2 hven_mp10 hctx_bignum hmemset ptr v n))
      · intro rb
        have ha : readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
        dsimp only [dragonMulPow10V4Spec, dragonMulPow10Spec]; rw [ha]
        refine pure_sepConj_elim_left ?_
        rintro ⟨hargs, hn, hpos, hlt⟩
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
        rcases hargs with ⟨hx0, hx1⟩
        have hp : rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧
            n < 512 ∧ (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280 := ⟨hx0, hx1, hn, hpos, hlt⟩
        exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
      · intro rb rb'
        have hr : readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] := rfl
        dsimp only [dragonMulPow10V4Spec, dragonMulPow10Spec]; rw [hr]
        refine pure_sepConj_elim_left ?_
        intro hr0
        exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) (by rw [hr0])) Entails.rfl)
    · exact absurd h0 (by decide)
  · -- sym 2: memset
    have hlk : rustStdCallConvTable.lookup (ccId_gpr 3 1) = some cc3_1 := rfl
    rw [hlk] at hcc; cases hcc
    refine ⟨rfl, ?_⟩
    have hres : pl.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset" :=
      BitVec.add_zero _
    rw [hres]
    rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, dst, byteVal, lenBv, oldBs, rfl⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · refine fnSpecAt_of_abiCallOk_v4 hsig (by dsimp only [memsetFixedSpec, memsetSpec]; decide) ?_ ?_
        (abiCallOk_memsetFixed dst byteVal lenBv oldBs (hmemset oldBs))
      · intro rb
        have ha : readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
        dsimp only [dragonMemsetV4Spec, memsetFixedSpec, memsetSpec]; rw [ha]
        refine pure_sepConj_elim_left ?_
        rintro ⟨hargs, hlen, hbnd⟩
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
        rcases hargs with ⟨hx0, hx1, hx2⟩
        rw [hx0, hx2]
        have hp1 : dst = dst ∧ rb.x1 = byteVal ∧ lenBv = lenBv := ⟨rfl, hx1, rfl⟩
        have hp2 : oldBs.length = lenBv.toNat ∧ dst.toNat + lenBv.toNat ≤ 2 ^ 64 := ⟨hlen, hbnd⟩
        exact Entails.trans (by sep_perm)
          (sepConj_mono (pure_intro (P := emp) hp1)
            (Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp2) Entails.rfl)))
      · intro rb rb'
        have hr : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
        dsimp only [dragonMemsetV4Spec, memsetFixedSpec]; rw [hr]
        refine pure_sepConj_elim_left ?_
        intro hr0
        exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) (by rw [hr0])) Entails.rfl)

/-- Whole-atom `AbiCallOk` contract for `core::num::imp::flt2dec::strategy::dragon::format_shortest`. -/
theorem dragon_format_shortest_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hven_mp10 : ∀ off ∈ [0x158, 0x160, 0x17c, 0x190, 0x1a4, 0x1b8],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id off = none)
    (hven_fs : ∀ off ∈ [0x17c, 0x188, 0x194, 0x1b8, 0x414, 0x454, 0x4a8, 0x930, 0x1d0, 0x1dc, 0x1e8, 0x9b8, 0xa0c],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id off = none)
    (hctx : Ctx ⊢ DragonLoadedCtx pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs))
    (sretPtr decodedPtr bufPtr : BitVec 64) (dq : Dfrac)
    (mant minus plus : BitVec 64) (exp : BitVec 16) (inclusive : Bool) (bufLen : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id) Ctx
      (dragonFormatShortestSpec sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen) := by
  have hctx_code_full : Ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom pl := by
    have hdrag_code : DragonLoadedCtx pl ⊢ CodeAtomLoaded
        rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom pl := by
      dsimp only [DragonLoadedCtx]
      exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
    exact Entails.trans hctx hdrag_code
  have hCode : Ctx ⊢ CodeAtomLoaded
      (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom 0xa30) pl :=
    Entails.trans hctx_code_full
      (codeAtomLoaded_prefix (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hVen : Ctx ⊢ AtomVeneersLoaded
      (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom 0xa30) pl := by
    have hrel_ok : (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom 0xa30).relocs.all
        (fun r => !(r.kind == .call26 || r.kind == .jump26) ||
          decide (r.offset ∈ [0x17c, 0x188, 0x194, 0x1b8, 0x414, 0x454, 0x4a8, 0x930, 0x1d0, 0x1dc, 0x1e8, 0x9b8, 0xa0c])) = true := by
      decide +kernel
    have hven_emp : emp ⊢ AtomVeneersLoaded
        (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom 0xa30) pl := by
      refine atomVeneersLoaded_of_relocs ?_
      intro r hr hk
      have hr' := (List.all_eq_true.mp hrel_ok) r hr
      have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
        rcases hk with h | h <;> simp [h]
      simp only [hk', Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
      exact hven_fs r.offset hr'
    exact Entails.trans (by sep_perm : Ctx ⊢ emp ∗ Ctx)
      (Entails.trans (sepConj_mono hven_emp Entails.rfl) (sepConj_elim_left _ _))
  have hLower := dragon_lower_l2 onExit pl Ctx dragonEnvCtx hCode hVen
    (dragon_callees_ok hven_mp2 hven_mp10 hctx hmemset)
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := dragonFormatShortestV4Spec sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen)
    (Nat.le_refl 1712) ?_ ?_ hLower ?_
  · intro rb
    have ha : readCallConvArgs ccSret3 rb =
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x8] := rfl
    dsimp only [dragonFormatShortestSpec, dragonFormatShortestV4Spec]; rw [ha]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hx8, hx0, hx1, hx2, hsret, hbuf, hval⟩
    have hp : ([Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x8] =
        [.int .w64 decodedPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 sretPtr]) ∧
        sretPtr.toNat + 18 ≤ 2 ^ 64 ∧ bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
        DragonValid mant minus plus exp inclusive bufLen := by
      rw [hx8, hx0, hx1, hx2]; exact ⟨rfl, hsret, hbuf, hval⟩
    exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl)
  · intro rb rb'
    dsimp only [dragonFormatShortestSpec, dragonFormatShortestV4Spec]
    exact sepConj_elim_right _ _
  · intro args ab
    dsimp only [dragonFormatShortestV4Spec]
    have halloc : allocaRes dragon_l2.allocas ab =
        (⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1408 ∗ emp) :=
      allocaRes_singleton { size := 1408, align := 8 } ab
    rw [halloc, sepConj_assoc]
    refine pure_sepConj_elim_left ?_
    rintro ⟨rfl, hsret_bnd, hbuf_bnd, hvalid⟩
    refine Entails.trans (Q := ⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗
        (DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
         ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr bufLen ∗ ptsToUninit (ab 0) 1408))
      (by sep_perm) (pure_sepConj_elim_left fun hbase_bnd => ?_)
    exact dragon_blk0_to_49_ok (onExit := onExit) (ab := ab)
      hbase_bnd hsret_bnd hbuf_bnd hvalid

section
open VerifiedLibraries.RustStd.Pure.Float

private theorem dragon_format_shortest_pure_weaken {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {Ctx : SepProp} {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d))
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac} {bufLen : Nat}
    (hok : AbiCallOk onExit entry Ctx
      (dragonFormatShortestSpec sretPtr decodedPtr bufPtr dq
        (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
        (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive bufLen)) :
    AbiCallOk onExit entry Ctx
      (dragonFormatShortestPureSpec sretPtr decodedPtr bufPtr dq d bufLen) := by
  intro rb cap hsp hcap
  dsimp only [dragonFormatShortestPureSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x8 = sretPtr ∧ rb.x0 = decodedPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bufLen ∧
        sretPtr.toNat + 18 ≤ 2 ^ 64 ∧ bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
        17 ≤ bufLen ∧ bufLen < 2 ^ 64⌝ ∗
      (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       DragonDecodedOwn decodedPtr dq (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
         (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive ∗
       ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr bufLen))
    (by sep_perm) ?_
  refine Reaches.pure_left ?_
  rintro ⟨hx8, hx0, hx1, hx2, hsret, hbuf, h17, h64⟩
  have hvalid := dragonValid_of_decodeF64 hdec h17 h64
  have hpure := dragonFormatShortestPure_eq_dragonShortest hdec h17 h64
  have hcall := hok rb cap hsp hcap
  refine Reaches.mono_pre (P' := Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (dragonFormatShortestSpec sretPtr decodedPtr bufPtr dq
        (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
        (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive bufLen).pre rb) ?_ ?_
  · dsimp only [dragonFormatShortestSpec]
    have hp : rb.x8 = sretPtr ∧ rb.x0 = decodedPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bufLen ∧
        sretPtr.toNat + 18 ≤ 2 ^ 64 ∧ bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
        DragonValid (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
          (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive bufLen :=
      ⟨hx8, hx0, hx1, hx2, hsret, hbuf, hvalid⟩
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (pure_intro (P := emp) hp) Entails.rfl) (by sep_perm))
  · refine Reaches.mono_post (fun pc' => ?_) hcall
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    dsimp only [dragonFormatShortestSpec]
    rw [hpure]
    refine sepConj_mono Entails.rfl ?_
    refine sepExists_elim fun digits => sepExists_elim fun k => ?_
    refine pure_sepConj_elim_left ?_
    rintro ⟨hEq, _⟩
    rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, rfl⟩
    exact Entails.rfl

/-- Whole-atom `AbiCallOk` contract for `dragon::format_shortest` stated directly in terms of
    `Pure.Float.dragonShortest d` for any nonzero finite `f64` decoded by `Pure.Float.decodeF64`. -/
theorem dragon_format_shortest_pure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hven_mp10 : ∀ off ∈ [0x158, 0x160, 0x17c, 0x190, 0x1a4, 0x1b8],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id off = none)
    (hven_fs : ∀ off ∈ [0x17c, 0x188, 0x194, 0x1b8, 0x414, 0x454, 0x4a8, 0x930, 0x1d0, 0x1dc, 0x1e8, 0x9b8, 0xa0c],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id off = none)
    (hctx : Ctx ⊢ DragonLoadedCtx pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs))
    {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d))
    (sretPtr decodedPtr bufPtr : BitVec 64) (dq : Dfrac) (bufLen : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id) Ctx
      (dragonFormatShortestPureSpec sretPtr decodedPtr bufPtr dq d bufLen) :=
  dragon_format_shortest_pure_weaken hdec
    (dragon_format_shortest_atom_ok hven_mp2 hven_mp10 hven_fs hctx hmemset sretPtr decodedPtr bufPtr dq
      (BitVec.ofNat 64 d.mant) (BitVec.ofNat 64 d.minus)
      (BitVec.ofNat 64 d.plus) (BitVec.ofInt 16 d.exp) d.inclusive bufLen)

end

#derive_fn_specs sym "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortest"
  from dragon_format_shortest_atom_ok as dragon_format_shortest_sym_ok

#derive_fn_specs sym "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortest"
  from dragon_format_shortest_pure_atom_ok as dragon_format_shortest_pure_sym_ok

end VerifiedLibraries.RustStd

end
