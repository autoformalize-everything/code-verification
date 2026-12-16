/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Detect.AtHwcapV4

/-!
# ProofLib V4 Lowering Certificate for `<AtHwcap as From<AuxVec>>::from`
(`VerifiedLibraries.RustStd.Proofs.Detect.AtHwcapV4`)

Kernel-checked placement-generic V4 lowering certificate for the 168-instruction NEON routine
`rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom`.
Exports only `@[expose] def atHwcap_l2` and `atHwcap_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.Arm64.V4

private abbrev atHwcapAtomV4 : CodeAtom :=
  rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom

private theorem atHwcap_noTls : fnUsesTlsBase atHwcap_l2 = false := by
  decide +kernel

private theorem atHwcap_noCallRelocs :
    atHwcapAtomV4.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true := by
  decide +kernel

/-- Placement-generic `tpidr`-free V4 lowering soundness for `<AtHwcap as From<AuxVec>>::from`. -/
public theorem atHwcap_lower_l2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom
      pl)
    (hData : ∀ s : SymId, s < 34 →
      envCtx.symAddr s = match s with
        | 0 => pl.atomAddr std_detect_cst16_off0AtomId
        | 1 => pl.atomAddr std_detect_cst16_off10AtomId
        | 2 => pl.atomAddr cst16_off20AtomId
        | 3 => pl.atomAddr cst16_off30AtomId
        | 4 => pl.atomAddr cst16_off40AtomId
        | 5 => pl.atomAddr cst16_off50AtomId
        | 6 => pl.atomAddr cst16_off60AtomId
        | 7 => pl.atomAddr cst16_off70AtomId
        | 8 => pl.atomAddr std_detect_cst16_off80AtomId
        | 9 => pl.atomAddr cst16_off90AtomId
        | 10 => pl.atomAddr cst16_offa0AtomId
        | 11 => pl.atomAddr cst16_offb0AtomId
        | 12 => pl.atomAddr cst16_offc0AtomId
        | 13 => pl.atomAddr cst16_offd0AtomId
        | 14 => pl.atomAddr cst16_offe0AtomId
        | 15 => pl.atomAddr std_detect_cst16_offf0AtomId
        | 16 => pl.atomAddr cst16_off100AtomId
        | 17 => pl.atomAddr cst16_off110AtomId
        | 18 => pl.atomAddr cst16_off120AtomId
        | 19 => pl.atomAddr cst16_off130AtomId
        | 20 => pl.atomAddr cst16_off140AtomId
        | 21 => pl.atomAddr cst16_off150AtomId
        | 22 => pl.atomAddr cst16_off160AtomId
        | 23 => pl.atomAddr cst16_off170AtomId
        | 24 => pl.atomAddr cst16_off180AtomId
        | 25 => pl.atomAddr cst16_off190AtomId
        | 26 => pl.atomAddr cst16_off1a0AtomId
        | 27 => pl.atomAddr cst16_off1b0AtomId
        | 28 => pl.atomAddr cst16_off1c0AtomId
        | 29 => pl.atomAddr cst16_off1d0AtomId
        | 30 => pl.atomAddr cst16_off1e0AtomId
        | 31 => pl.atomAddr cst16_off1f0AtomId
        | 32 => pl.atomAddr std_detect_cst8_off0AtomId
        | 33 => pl.atomAddr cst8_off8AtomId
        | _ => 0#64) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr
        rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom.id)
      ctx envCtx (aapcs64Sret 2) 0 .sysv atHwcap_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded atHwcapAtomV4 pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_noCallRelocs atHwcap_noCallRelocs)
  refine arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit atHwcapAtomV4 pl ctx
    arm64DefaultCallConvTable (aapcs64Sret 2) atHwcap_hints atHwcap_l2 envCtx
    arm64DefaultCallConvTable_lookup_sret (fun _ h => h) atHwcap_noTls hCode hVen atHwcap_cert1
    (by intro _ _ _ _ h; cases h)
    (fun desc hmem => ?_)
  simp only [atHwcap_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
     apply congrArg (· + BitVec.ofInt 64 0)
     refine (hData _ ?_).trans rfl
     decide)

end VerifiedLibraries.RustStd
