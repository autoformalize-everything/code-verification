/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Detect.CacheInitV4
import ProofLib.Core.V4.L2.Raise

/-!
# V4 L1/L2 Certificates for `std_detect::detect::cache::detect_and_initialize` (`VerifiedLibraries.RustStd.Proofs.Detect.CacheInitV4`)

Isolated sharded Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) certificates for
`rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom` (`560` insns, `15` CFG
blocks on the `getauxval` fast path with the `/proc/cpuinfo` fallback at `0xbc` marked `dead`).
Keeps `hints`, `l1`, `cert1`, and `cert2` private and exports only `@[expose] def cacheInit_l2`
and `cacheInit_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

private abbrev detectAndInitAtomV4 : CodeAtom :=
  rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom

private abbrev atHwcapFromSymV4 : String :=
  "_RNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4from"

private abbrev stdDetectCacheSymV4 : String :=
  "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE"

private theorem cacheInit_noTls : fnUsesTlsBase cacheInit_l1 = false := by
  decide +kernel

private theorem cacheInit_live_relocs_check :
    detectAndInitAtomV4.relocs.all (fun r =>
      if (r.kind == .call26 || r.kind == .jump26) &&
         cacheInit_hints.blocks.any (fun b =>
           !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4))
      then r.offset == 0x20 || r.offset == 0x2c || r.offset == 0x48
      else true) = true := by
  decide +kernel

public section

/-- Placement-generic `tpidr`-free V4 L2 lowering theorem for
    `std_detect::detect::cache::detect_and_initialize` (live-only veneers). -/
theorem cacheInit_lower_l2 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom pl)
    (hGotCache : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" false))
    (hSym2 : envCtx.symAddr 2 =
      pl.gotSlot (.sym "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" false))
    (hVenAux1 : pl.veneerAt
      rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id 0x20 = none)
    (hVenAux2 : pl.veneerAt
      rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id 0x2c = none)
    (hVenHwcap : pl.veneerAt
      rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id 0x48 = none)
    (hGetauxval : ∀ spec, envCtx.calls 0 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget (.sym "getauxval" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "getauxval")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec)))
    (hAtHwcap : ∀ spec, envCtx.calls 1 (ccId_sret 2) spec →
      pl.isUndefWeakTarget (.sym "_RNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4from" false) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4from")
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 0 .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id)
      ctx envCtx cc0_0 304 .sysv cacheInit_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded detectAndInitAtomV4 cacheInit_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr hkind hlive
    have hall := List.all_eq_true.mp cacheInit_live_relocs_check r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with hk | hk <;> simp [hk]
    have hl : cacheInit_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true := by
      rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
      exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
    simp only [hk, hl, Bool.and_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with (h20 | h2c) | h48
    · rw [h20]; exact hVenAux1
    · rw [h2c]; exact hVenAux2
    · rw [h48]; exact hVenHwcap
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr detectAndInitAtomV4.id)
      ctx envCtx cc0_0 304 .sysv cacheInit_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit detectAndInitAtomV4 pl ctx
      rustStdCallConvTable cc0_0 cacheInit_hints cacheInit_l1 envCtx
      rfl (by intro l hl; exact hl) cacheInit_noTls hCode hVen cacheInit_cert1
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [cacheInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · have hccEq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 1 1 32 .sysv := Option.some.inj (hsig.symm.trans rfl)
          subst hsigEq
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hGetauxval spec hcall
        · have hccEq : calleeCc = ccSret2 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = aapcs64SretCallSig 2 0 .sysv := Option.some.inj (hsig.symm.trans rfl)
          subst hsigEq
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hAtHwcap spec hcall)
      (by intro _ h; cases h)
      (by intro _ _ _ _ _ h; cases h)
      (by
        intro desc hmem
        simp only [cacheInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        exact ⟨by simpa [BitVec.add_zero] using hSym2, hGotCache⟩)
  have hPers : arm64V4Arch.logic.Persistent emp :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPers cacheInit_l2 cacheInit_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp hPers
      cacheInit_l1 cacheInit_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) cacheInit_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := cacheInit_l1) (hPers := hPers)
    rfl (affine_elim _) hRef hL1

end

end VerifiedLibraries.RustStd
