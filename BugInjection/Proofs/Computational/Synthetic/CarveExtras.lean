/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit

/-!
# Extra Trait-Vtable Projection Helpers (`Synthetic.CarveExtras`)

Provides `storesTraitVtables_of_atoms` and `storesTraitVtables_of_cliAll` on top of
`Common.CarveKit` without modifying the shared `Common/` namespace.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Synthetic.CarveExtras

open AtomSep (
  SepProp SepPersistent Entails
  pure_elim pure_intro pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_bounds)
open LibsignalBinary.Proofs.LinkBase (CliAllLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom loadSessionSym storeSessionSym
  getIdentityKeyPairSym getLocalRegistrationIdSym saveIdentitySym isTrustedIdentitySym
  getIdentitySym getPreKeySym removePreKeySym getSignedPreKeySym getKyberPreKeySym
  markKyberPreKeyUsedSym
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (dup_entails)
open BugInjection.Proofs.Computational.Common.CarveKit (rodata_reloc_sym64)

/-- Extract `StoresTraitVtablesLoaded pl` from the 5 trait-vtable `.rodata` atoms (works for both
abstract and concrete `pl`). -/
theorem storesTraitVtables_of_atoms {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (h34 : ctx ⊢ RODataAtomLoaded sessionStoreVtAtom pl := by extract_loaded_ctx)
    (h35 : ctx ⊢ RODataAtomLoaded identityStoreVtAtom pl := by extract_loaded_ctx)
    (h36 : ctx ⊢ RODataAtomLoaded preKeyStoreVtAtom pl := by extract_loaded_ctx)
    (h37 : ctx ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom pl := by extract_loaded_ctx)
    (h38 : ctx ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom pl := by extract_loaded_ctx) :
    ctx ⊢ StoresTraitVtablesLoaded pl := by
  have hbAll := dup_entails (h34.trans (roDataAtomLoaded_bounds sessionStoreVtAtom pl))
    (dup_entails (h35.trans (roDataAtomLoaded_bounds identityStoreVtAtom pl))
    (dup_entails (h36.trans (roDataAtomLoaded_bounds preKeyStoreVtAtom pl))
    (dup_entails (h37.trans (roDataAtomLoaded_bounds signedPreKeyStoreVtAtom pl))
      (h38.trans (roDataAtomLoaded_bounds kyberPreKeyStoreVtAtom pl)))))
  have hbPure : ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48 ∧
      (pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 ∧
      (pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ :=
    hbAll.trans <| pure_sepConj_elim_left fun p1 =>
      pure_sepConj_elim_left fun p2 =>
      pure_sepConj_elim_left fun p3 =>
      pure_sepConj_elim_left fun p4 =>
      pure_elim fun p5 =>
      pure_intro ⟨p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2⟩
  unfold StoresTraitVtablesLoaded; dsimp only
  exact dup_entails hbPure
    (dup_entails (h34.trans (rodata_reloc_sym64 pl sessionStoreVtAtom 0x18 loadSessionSym))
    (dup_entails (h34.trans (rodata_reloc_sym64 pl sessionStoreVtAtom 0x20 storeSessionSym))
    (dup_entails (h35.trans (rodata_reloc_sym64 pl identityStoreVtAtom 0x18 getIdentityKeyPairSym))
    (dup_entails (h35.trans (rodata_reloc_sym64 pl identityStoreVtAtom 0x20 getLocalRegistrationIdSym))
    (dup_entails (h35.trans (rodata_reloc_sym64 pl identityStoreVtAtom 0x28 saveIdentitySym))
    (dup_entails (h35.trans (rodata_reloc_sym64 pl identityStoreVtAtom 0x30 isTrustedIdentitySym))
    (dup_entails (h35.trans (rodata_reloc_sym64 pl identityStoreVtAtom 0x38 getIdentitySym))
    (dup_entails (h36.trans (rodata_reloc_sym64 pl preKeyStoreVtAtom 0x18 getPreKeySym))
    (dup_entails (h36.trans (rodata_reloc_sym64 pl preKeyStoreVtAtom 0x28 removePreKeySym))
    (dup_entails (h37.trans (rodata_reloc_sym64 pl signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym))
    (dup_entails (h38.trans (rodata_reloc_sym64 pl kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym))
      (h38.trans (rodata_reloc_sym64 pl kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)))))))))))))

/-- Extract `StoresTraitVtablesLoaded pl` directly from `CliAllLoadedCtx pl`. -/
theorem storesTraitVtables_of_cliAll {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ StoresTraitVtablesLoaded pl := by
  have hmain : ctx ⊢ CliMainDataCtxPart1 pl :=
    hctx.trans (by unfold CliAllLoadedCtx CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)
  exact storesTraitVtables_of_atoms
    (hmain.trans (by unfold CliMainDataCtxPart1; sep_cancel))
    (hmain.trans (by unfold CliMainDataCtxPart1; sep_cancel))
    (hmain.trans (by unfold CliMainDataCtxPart1; sep_cancel))
    (hmain.trans (by unfold CliMainDataCtxPart1; sep_cancel))
    (hmain.trans (by unfold CliMainDataCtxPart1; sep_cancel))

end BugInjection.Proofs.Computational.Synthetic.CarveExtras
end
