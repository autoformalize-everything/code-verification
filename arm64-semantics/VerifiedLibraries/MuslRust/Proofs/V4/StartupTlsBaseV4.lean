/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Generated.StartupTlsBaseV4
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomViews
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Effects.Hoare
import ProofLib.IPM
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomRules
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for Startup & TLS Base Atoms (`MuslRust`)

Kernel-verified (`decide +kernel`) L0 → L1 (`checkMuslAtom` / V4 segment rules) and L1 → L2
(`checkRaise`) lowering certificates for startup/TLS atoms requiring `MuslAtomBridge`
features beyond `arm64-decompile`:
- merged 4-insn `_init` (`initAtom` + `crtn_init_s3Atom`) and `_fini` (`finiAtom` +
  `crtn_fini_s4Atom`),
- `do_initAtom` (`__do_init`, `deadOffsets := [0x20]`, interleaved ADRP/LDST + weak GOT) and
  `do_finiAtom` (`__do_fini`, `deadOffsets := [0x20, 0x5c]`, interleaved ADRP/LDST + weak GOT),
- `init_tpAtom` (`__init_tp`, V4 split around `bl __set_thread_area` so `tpidrOwn .full`
  transitions cleanly before freezing to `tpidrOwn .discarded`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

/-! ## 1. Shared Private Helpers -/

private def savedAllInReg : PreservedMap Arm64Loc :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

/-! ## 2. Exported L2 V4 Functions -/

public section

/-- Exported L2 V4 CFG for 1-instruction `ret` stubs (`dummy`, `__init_ssp`, `__funcs_on_exit`)
    and merged 4-instruction `_init` / `_fini`, synthesized out-of-source into
    `VerifiedLibraries.MuslRust.Generated.StartupTlsBaseV4`. -/
@[expose] def dummy_l2 : V4Fn := initMerged_l2

end -- public section

/-! ## 3. Private L1 Definitions, Hints, Masks, & Certificates -/

private theorem word32OfBytesLE_append_left (a b : List (BitVec 8)) (h : 4 ≤ a.length) :
    Arm64.word32OfBytesLE (a ++ b) 0 = Arm64.word32OfBytesLE a 0 := by
  match a with
  | b0 :: b1 :: b2 :: b3 :: rest =>
      simp [Arm64.word32OfBytesLE, List.getD]
  | [] | [_] | [_, _] | [_, _, _] => simp at h

private theorem drop4_append_len8 (a b : List (BitVec 8)) (h : a.length = 8) :
    (a ++ b).drop 4 = a.drop 4 ++ b := by
  rw [List.drop_append_of_le_length (by omega)]

private theorem drop8_append_len8 (a b : List (BitVec 8)) (h : a.length = 8) :
    (a ++ b).drop 8 = b := by
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]

private theorem merge_two_8byte_noReloc_atoms (a1 a2 merged : CodeAtom) (pl : LinkPlacement)
    (hid : merged.id = a1.id)
    (hbytes : merged.bytes = a1.bytes ++ a2.bytes)
    (halign : merged.align = a1.align)
    (hrel1 : a1.relocs = []) (hrel2 : a2.relocs = []) (hrelm : merged.relocs = [])
    (hlen1 : a1.bytes.length = 8) (hlen2 : a2.bytes.length = 8)
    (hfall : pl.atomAddr a2.id = pl.atomAddr a1.id + 8#64) :
    (CodeAtomLoaded a1 pl ∗ CodeAtomLoaded a2 pl) ⊢ CodeAtomLoaded merged pl := by
  unfold CodeAtomLoaded
  refine Entails.trans (Q := (∃ₛ s1, ⌜codeAtomRealizesSlice a1 pl s1 = true⌝ ∗ codeAt (pl.atomAddr a1.id) s1) ∗
      (∃ₛ s2, ⌜codeAtomRealizesSlice a2 pl s2 = true⌝ ∗ codeAt (pl.atomAddr a2.id) s2)) (Entails.refl _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun s1 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun s2 => ?_
  refine Entails.trans
    (Q := ⌜codeAtomRealizesSlice a1 pl s1 = true⌝ ∗ ⌜codeAtomRealizesSlice a2 pl s2 = true⌝ ∗
      (codeAt (pl.atomAddr a1.id) s1 ∗ codeAt (pl.atomAddr a2.id) s2))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hr1 => pure_sepConj_elim_left fun hr2 => ?_
  refine Entails.trans ?_ (sepExists_intro _ (s1 ++ s2))
  unfold codeAtomRealizesSlice at hr1 hr2
  simp only [hrel1, hrel2, hlen1, hlen2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_nil] at hr1 hr2
  rcases hr1 with ⟨⟨⟨⟨⟨_, hs1len⟩, hAl1⟩, hBnd1⟩, _⟩, hw1⟩
  rcases hr2 with ⟨⟨⟨⟨⟨_, hs2len⟩, _⟩, hBnd2⟩, _⟩, hw2⟩
  simp only [codeAtomRealizesWords, relaxableAdrpAddAt, relaxableGotPairAt, relaxableTlsIePairAt,
    relocSiteAt, hrel1, hrel2, List.find?_nil, Nat.reduceDiv, Bool.and_eq_true, beq_iff_eq] at hw1 hw2
  have hBndM : (pl.atomAddr a1.id).toNat + 16 ≤ 2 ^ 48 := by
    rw [hfall] at hBnd2
    have h8 : (pl.atomAddr a1.id + 8#64).toNat = (pl.atomAddr a1.id).toNat + 8 := by
      rw [BitVec.toNat_add]; change ((pl.atomAddr a1.id).toNat + 8) % 2 ^ 64 = _; omega
    omega
  have hrealM : codeAtomRealizesSlice merged pl (s1 ++ s2) = true := by
    unfold codeAtomRealizesSlice
    simp only [hid, hbytes, halign, hrelm, List.length_append, hlen1, hlen2, hs1len, hs2len,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_nil]
    refine ⟨⟨⟨⟨⟨trivial, trivial⟩, hAl1⟩, hBndM⟩, trivial⟩, ?_⟩
    simp only [codeAtomRealizesWords, relaxableAdrpAddAt, relaxableGotPairAt, relaxableTlsIePairAt,
      relocSiteAt, hrelm, List.find?_nil, Nat.reduceAdd, Nat.reduceDiv, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [word32OfBytesLE_append_left s1 s2 (by omega),
          word32OfBytesLE_append_left a1.bytes a2.bytes (by omega)]
      exact hw1.1
    · rw [drop4_append_len8 s1 s2 hs1len, drop4_append_len8 a1.bytes a2.bytes hlen1,
          word32OfBytesLE_append_left (s1.drop 4) s2 (by simp [hs1len]),
          word32OfBytesLE_append_left (a1.bytes.drop 4) a2.bytes (by simp [hlen1])]
      exact hw1.2
    · rw [List.drop_drop, List.drop_drop,
          drop8_append_len8 s1 s2 hs1len, drop8_append_len8 a1.bytes a2.bytes hlen1]
      exact hw2.1
    · have hdrop12 : ∀ (x y : List (BitVec 8)), x.length = 8 →
          (((x ++ y).drop 4).drop 4).drop 4 = y.drop 4 := by
        intro x y hx
        have h8 : ((x ++ y).drop 4).drop 4 = y := by
          rw [List.drop_drop]; exact drop8_append_len8 x y hx
        rw [h8]
      rw [hdrop12 s1 s2 hs1len, hdrop12 a1.bytes a2.bytes hlen1]
      exact hw2.2
  refine pure_sepConj_intro_left hrealM ?_
  rw [hid, hfall]
  have hlenEq : BitVec.ofNat 64 s1.length = 8#64 := by rw [hs1len]
  rw [← hlenEq, ← codeAt_append (by rw [hs1len, hs2len]; decide)]
  exact Entails.refl _

-- 3c. `__do_init` (`do_initAtom`) mask + certs
private def doInitMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == do_initAtom.id && off == 0x30 then none else pl.veneerAt id off
    undefWeak := fun s =>
      if s == "__dead_0x30" then pl.undefWeak "__register_frame_info" else pl.undefWeak s
    symAddr := fun s =>
      if s == "__dead_0x30" then
        (pl.veneerAt do_initAtom.id 0x30).getD (pl.symAddr "__register_frame_info")
      else pl.symAddr s }

private theorem doInit_relocs_props :
    ∀ r ∈ do_initAtom.relocs,
      (r.offset ≠ 0x30 ∧ r.kind ≠ .call26 ∧ r.kind ≠ .jump26 ∧
        r.target ≠ .sym "__dead_0x30" true ∧ r.target ≠ .sym "__dead_0x30" false) ∨
      (r.offset = 0x30 ∧ r.kind = .jump26 ∧ r.target = .sym "__register_frame_info" true ∧
        r.addend = 0) := by
  decide

private theorem doInitLive_relocSiteAt (off : Nat) :
    relocSiteAt doInitLiveAtom.relocs off =
      (relocSiteAt do_initAtom.relocs off).map (fun r =>
        if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true } else r) := by
  have hAux : ∀ (rs : List RelocSite),
      relocSiteAt (rs.map fun r =>
          if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true } else r) off =
        (relocSiteAt rs off).map (fun r =>
          if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true } else r) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
        unfold relocSiteAt at ih ⊢
        simp only [List.map_cons, List.find?_cons]
        have hOff : (if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true } else r).offset =
            r.offset := by split <;> rfl
        rw [hOff]
        cases (r.offset == off) with
        | true => rfl
        | false => exact ih
  exact hAux do_initAtom.relocs

private theorem doInit_noPairAt (off : Nat) :
    (relaxableAdrpAddAt do_initAtom off = none ∧ relaxableAdrpAddAt doInitLiveAtom off = none) ∧
    (relaxableGotPairAt do_initAtom off = none ∧ relaxableGotPairAt doInitLiveAtom off = none) ∧
    (relaxableTlsIePairAt do_initAtom off = none ∧ relaxableTlsIePairAt doInitLiveAtom off = none) := by
  have h1 : ∀ k < 14, relaxableAdrpAddAt do_initAtom (4 * k) = none ∧
      relaxableGotPairAt do_initAtom (4 * k) = none ∧
      relaxableTlsIePairAt do_initAtom (4 * k) = none := by decide
  have h2 : ∀ k < 14, relaxableAdrpAddAt doInitLiveAtom (4 * k) = none ∧
      relaxableGotPairAt doInitLiveAtom (4 * k) = none ∧
      relaxableTlsIePairAt doInitLiveAtom (4 * k) = none := by decide
  have hRelBounds : ∀ r ∈ do_initAtom.relocs, r.offset % 4 = 0 ∧ r.offset < 56 := by decide
  have hne : ∀ (a : CodeAtom), (∀ r ∈ a.relocs, r.offset % 4 = 0 ∧ r.offset < 56) →
      (∀ k < 14, relaxableAdrpAddAt a (4 * k) = none ∧ relaxableGotPairAt a (4 * k) = none ∧
        relaxableTlsIePairAt a (4 * k) = none) →
      relaxableAdrpAddAt a off = none ∧ relaxableGotPairAt a off = none ∧
        relaxableTlsIePairAt a off = none := by
    intro a hrb hall
    cases hr : relocSiteAt a.relocs off with
    | none =>
        exact ⟨by unfold relaxableAdrpAddAt; simp [hr],
          by unfold relaxableGotPairAt; simp [hr],
          by unfold relaxableTlsIePairAt; simp [hr]⟩
    | some r =>
        have ⟨hmem, hoff⟩ := relocSiteAt_some hr
        have ⟨hm, hlt⟩ := hrb r hmem
        subst hoff
        have heq : 4 * (r.offset / 4) = r.offset := by omega
        rw [← heq]; exact hall (r.offset / 4) (by omega)
  have hRelLive : ∀ r ∈ doInitLiveAtom.relocs, r.offset % 4 = 0 ∧ r.offset < 56 := by decide
  have ⟨a1, b1, c1⟩ := hne do_initAtom hRelBounds h1
  have ⟨a2, b2, c2⟩ := hne doInitLiveAtom hRelLive h2
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩

private theorem doInit_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt do_initAtom.relocs off = some r) :
    singleRelocRealizesWord do_initAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord doInitLiveAtom.id (doInitMaskPl pl) pc off w0 wElf0
        (if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true } else r) := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  subst hoff
  rcases doInit_relocs_props r hmem with ⟨hne30, hnc, hnj, hnd1, hnd2⟩ | ⟨h30, hk, ht, hadd⟩
  · have hbe : (r.offset == 0x30) = false := beq_false_of_ne hne30
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hRes : (doInitMaskPl pl).resolveTarget r.target r.addend = pl.resolveTarget r.target r.addend := by
      cases htgt : r.target with
      | atom id a => rfl
      | sym s w =>
          have hne : s ≠ "__dead_0x30" := by
            intro h; subst h; cases w
            · exact hnd2 htgt
            · exact hnd1 htgt
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, doInitMaskPl, hne]
    have hGot : (doInitMaskPl pl).gotSlot r.target = pl.gotSlot r.target := rfl
    unfold singleRelocRealizesWord
    rw [hRes]
    cases hrk : r.kind <;> simp_all [doInitMaskPl]
  · simp [h30, singleRelocRealizesWord, hk, ht, hadd, doInitLiveAtom, doInitMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem doInit_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords do_initAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords doInitLiveAtom (doInitMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords, doInitLive_relocSiteAt]
      cases h : relocSiteAt do_initAtom.relocs off with
      | none => rfl
      | some r => exact doInit_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
      have ⟨⟨ha1, ha2⟩, ⟨hg1, hg2⟩, ⟨ht1, ht2⟩⟩ := doInit_noPairAt off
      simp only [codeAtomRealizesWords, ha1, ha2, hg1, hg2, ht1, ht2, doInitLive_relocSiteAt]
      congr 1
      · cases h : relocSiteAt do_initAtom.relocs off with
        | none => rfl
        | some r => exact doInit_singleReloc_mask pl _ off _ _ h
      · exact doInit_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem doInit_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded do_initAtom pl ⊢ CodeAtomLoaded doInitLiveAtom (doInitMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  have hRelOk : (doInitLiveAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ doInitLiveAtom.bytes.length)) = true := by decide
  have hRelOk0 : (do_initAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ do_initAtom.bytes.length)) = true := by decide
  unfold codeAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  rw [hRelOk0] at hreal
  rw [hRelOk]
  have hId : (doInitMaskPl pl).atomAddr doInitLiveAtom.id = pl.atomAddr do_initAtom.id := rfl
  have hBytes : doInitLiveAtom.bytes = do_initAtom.bytes := rfl
  have hAlign : doInitLiveAtom.align = do_initAtom.align := rfl
  rw [hId, hBytes, hAlign]
  rw [← doInit_realizesWords_mask pl (pl.atomAddr do_initAtom.id)]
  exact hreal

private theorem doInit_veneers_mask (pl : LinkPlacement) :
    emp ⊢ AtomVeneersLoaded doInitLiveAtom (doInitMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have h30 : r.offset = 0x30 := by
    revert r hr hkind; decide
  simp [doInitLiveAtom, doInitMaskPl, h30]

-- 3d. `__do_fini` (`do_finiAtom`) mask + certs
private def doFiniMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == do_finiAtom.id && (off == 0x30 || off == 0x4c || off == 0x64) then none
      else pl.veneerAt id off
    undefWeak := fun s =>
      if s == "__dead_0x30" then pl.undefWeak "__cxa_finalize"
      else if s == "__dead_0x4c" then pl.undefWeak "__deregister_frame_info"
      else if s == "__dead_0x64" then pl.undefWeak "__deregister_frame_info"
      else pl.undefWeak s
    symAddr := fun s =>
      if s == "__dead_0x30" then
        (pl.veneerAt do_finiAtom.id 0x30).getD (pl.symAddr "__cxa_finalize")
      else if s == "__dead_0x4c" then
        (pl.veneerAt do_finiAtom.id 0x4c).getD (pl.symAddr "__deregister_frame_info")
      else if s == "__dead_0x64" then
        (pl.veneerAt do_finiAtom.id 0x64).getD (pl.symAddr "__deregister_frame_info")
      else pl.symAddr s }

private def doFiniMapReloc (r : RelocSite) : RelocSite :=
  if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true }
  else if r.offset == 0x4c then { r with target := .sym "__dead_0x4c" true }
  else if r.offset == 0x64 then { r with target := .sym "__dead_0x64" true }
  else r

private theorem doFini_relocs_props :
    ∀ r ∈ do_finiAtom.relocs,
      (r.offset ≠ 0x30 ∧ r.offset ≠ 0x4c ∧ r.offset ≠ 0x64 ∧
        r.kind ≠ .call26 ∧ r.kind ≠ .jump26 ∧
        r.target ≠ .sym "__dead_0x30" true ∧ r.target ≠ .sym "__dead_0x30" false ∧
        r.target ≠ .sym "__dead_0x4c" true ∧ r.target ≠ .sym "__dead_0x4c" false ∧
        r.target ≠ .sym "__dead_0x64" true ∧ r.target ≠ .sym "__dead_0x64" false) ∨
      (r.offset = 0x30 ∧ r.kind = .call26 ∧ r.target = .sym "__cxa_finalize" true ∧ r.addend = 0) ∨
      (r.offset = 0x4c ∧ r.kind = .jump26 ∧ r.target = .sym "__deregister_frame_info" true ∧ r.addend = 0) ∨
      (r.offset = 0x64 ∧ r.kind = .jump26 ∧ r.target = .sym "__deregister_frame_info" true ∧ r.addend = 0) := by
  decide

private theorem doFiniLive_relocSiteAt (off : Nat) :
    relocSiteAt doFiniLiveAtom.relocs off =
      (relocSiteAt do_finiAtom.relocs off).map doFiniMapReloc := by
  have hAux : ∀ (rs : List RelocSite),
      relocSiteAt (rs.map doFiniMapReloc) off = (relocSiteAt rs off).map doFiniMapReloc := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
        unfold relocSiteAt at ih ⊢
        simp only [List.map_cons, List.find?_cons]
        have hOff : (doFiniMapReloc r).offset = r.offset := by
          unfold doFiniMapReloc
          by_cases h1 : r.offset == 0x30
          · simp [h1]
          · by_cases h2 : r.offset == 0x4c
            · simp [h1, h2]
            · by_cases h3 : r.offset == 0x64 <;> simp [h1, h2, h3]
        rw [hOff]
        cases (r.offset == off) with
        | true => rfl
        | false => exact ih
  exact hAux do_finiAtom.relocs

private theorem doFini_noTlsPairAt (off : Nat) :
    relaxableTlsIePairAt do_finiAtom off = none ∧
    relaxableTlsIePairAt doFiniLiveAtom off = none := by
  have h1 : ∀ k < 29, relaxableTlsIePairAt do_finiAtom (4 * k) = none := by decide
  have h2 : ∀ k < 29, relaxableTlsIePairAt doFiniLiveAtom (4 * k) = none := by decide
  have hrb1 : ∀ r ∈ do_finiAtom.relocs, r.offset % 4 = 0 ∧ r.offset < 116 := by decide
  have hrb2 : ∀ r ∈ doFiniLiveAtom.relocs, r.offset % 4 = 0 ∧ r.offset < 116 := by decide
  have hne : ∀ (a : CodeAtom), (∀ r ∈ a.relocs, r.offset % 4 = 0 ∧ r.offset < 116) →
      (∀ k < 29, relaxableTlsIePairAt a (4 * k) = none) →
      relaxableTlsIePairAt a off = none := by
    intro a hrb hall
    cases hr : relocSiteAt a.relocs off with
    | none => unfold relaxableTlsIePairAt; simp [hr]
    | some r =>
        have ⟨hmem, hoff⟩ := relocSiteAt_some hr
        have ⟨hm, hlt⟩ := hrb r hmem
        subst hoff
        have heq : 4 * (r.offset / 4) = r.offset := by omega
        rw [← heq]; exact hall (r.offset / 4) (by omega)
  exact ⟨hne do_finiAtom hrb1 h1, hne doFiniLiveAtom hrb2 h2⟩

private theorem doFini_adrpAdd_eq (pl : LinkPlacement) (off : Nat) :
    relaxableAdrpAddAt doFiniLiveAtom off = relaxableAdrpAddAt do_finiAtom off ∧
    (∀ rd r1, relaxableAdrpAddAt do_finiAtom off = some (rd, r1) →
      (doFiniMaskPl pl).resolveTarget r1.target r1.addend = pl.resolveTarget r1.target r1.addend) := by
  have hne : ∀ k < 29,
      relaxableAdrpAddAt doFiniLiveAtom (4 * k) = relaxableAdrpAddAt do_finiAtom (4 * k) ∧
      (match relaxableAdrpAddAt do_finiAtom (4 * k) with
       | none => true
       | some (_, r1) => r1.target == .sym ".eh_frame" false) = true := by decide
  have hrb : ∀ r ∈ do_finiAtom.relocs, r.offset % 4 = 0 ∧ r.offset < 116 := by decide
  cases hr : relocSiteAt do_finiAtom.relocs off with
  | none =>
      have hrL : relocSiteAt doFiniLiveAtom.relocs off = none := by rw [doFiniLive_relocSiteAt, hr]; rfl
      refine ⟨by unfold relaxableAdrpAddAt; simp [hr, hrL], fun _ _ h => by
        unfold relaxableAdrpAddAt at h; simp [hr] at h⟩
  | some r =>
      have ⟨hmem, hoff⟩ := relocSiteAt_some hr
      have ⟨hm, hlt⟩ := hrb r hmem
      subst hoff
      have heq : 4 * (r.offset / 4) = r.offset := by omega
      rw [← heq]
      have ⟨hEq, hTgt⟩ := hne (r.offset / 4) (by omega)
      refine ⟨hEq, fun rd r1 h => ?_⟩
      rw [h] at hTgt
      have ht : r1.target = .sym ".eh_frame" false := beq_iff_eq.mp hTgt
      simp [ht, LinkPlacement.resolveTarget, LinkPlacement.targetBase, doFiniMaskPl]

private theorem doFini_gotPair_eq (pl : LinkPlacement) (off : Nat) :
    relaxableGotPairAt doFiniLiveAtom off = relaxableGotPairAt do_finiAtom off ∧
    (∀ rd r1, relaxableGotPairAt do_finiAtom off = some (rd, r1) →
      (doFiniMaskPl pl).targetBase r1.target = pl.targetBase r1.target ∧
      (doFiniMaskPl pl).gotSlot r1.target = pl.gotSlot r1.target) := by
  have hne : ∀ k < 29,
      relaxableGotPairAt doFiniLiveAtom (4 * k) = relaxableGotPairAt do_finiAtom (4 * k) ∧
      (match relaxableGotPairAt do_finiAtom (4 * k) with
       | none => true
       | some (_, r1) => r1.target == .sym "__deregister_frame_info" true) = true := by decide
  have hrb : ∀ r ∈ do_finiAtom.relocs, r.offset % 4 = 0 ∧ r.offset < 116 := by decide
  cases hr : relocSiteAt do_finiAtom.relocs off with
  | none =>
      have hrL : relocSiteAt doFiniLiveAtom.relocs off = none := by rw [doFiniLive_relocSiteAt, hr]; rfl
      refine ⟨by unfold relaxableGotPairAt; simp [hr, hrL], fun _ _ h => by
        unfold relaxableGotPairAt at h; simp [hr] at h⟩
  | some r =>
      have ⟨hmem, hoff⟩ := relocSiteAt_some hr
      have ⟨hm, hlt⟩ := hrb r hmem
      subst hoff
      have heq : 4 * (r.offset / 4) = r.offset := by omega
      rw [← heq]
      have ⟨hEq, hTgt⟩ := hne (r.offset / 4) (by omega)
      refine ⟨hEq, fun rd r1 h => ?_⟩
      rw [h] at hTgt
      have ht : r1.target = .sym "__deregister_frame_info" true := beq_iff_eq.mp hTgt
      simp [ht, LinkPlacement.targetBase, doFiniMaskPl]

private theorem doFini_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt do_finiAtom.relocs off = some r) :
    singleRelocRealizesWord do_finiAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord doFiniLiveAtom.id (doFiniMaskPl pl) pc off w0 wElf0
        (doFiniMapReloc r) := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  subst hoff
  rcases doFini_relocs_props r hmem with
    ⟨hne30, hne4c, hne64, hnc, hnj, h1, h2, h3, h4, h5, h6⟩ |
    ⟨h30, hk, ht, hadd⟩ | ⟨h4c, hk, ht, hadd⟩ | ⟨h64, hk, ht, hadd⟩
  · have hmap : doFiniMapReloc r = r := by
      unfold doFiniMapReloc
      simp [beq_false_of_ne hne30, beq_false_of_ne hne4c, beq_false_of_ne hne64]
    rw [hmap]
    have hRes : (doFiniMaskPl pl).resolveTarget r.target r.addend = pl.resolveTarget r.target r.addend := by
      cases htgt : r.target with
      | atom id a => rfl
      | sym s w =>
          have hn1 : s ≠ "__dead_0x30" := by
            intro h; subst h; cases w with | false => exact h2 htgt | true => exact h1 htgt
          have hn2 : s ≠ "__dead_0x4c" := by
            intro h; subst h; cases w with | false => exact h4 htgt | true => exact h3 htgt
          have hn3 : s ≠ "__dead_0x64" := by
            intro h; subst h; cases w with | false => exact h6 htgt | true => exact h5 htgt
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, doFiniMaskPl, hn1, hn2, hn3]
    unfold singleRelocRealizesWord
    rw [hRes]
    cases hrk : r.kind <;> simp_all [doFiniMaskPl]
  · simp [doFiniMapReloc, h30, singleRelocRealizesWord, hk, ht, hadd, doFiniLiveAtom, doFiniMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [doFiniMapReloc, h4c, singleRelocRealizesWord, hk, ht, hadd, doFiniLiveAtom, doFiniMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [doFiniMapReloc, h64, singleRelocRealizesWord, hk, ht, hadd, doFiniLiveAtom, doFiniMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem doFini_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords do_finiAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords doFiniLiveAtom (doFiniMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords, doFiniLive_relocSiteAt]
      cases h : relocSiteAt do_finiAtom.relocs off with
      | none => rfl
      | some r => exact doFini_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
      have ⟨hAdrpEq, hAdrpTgt⟩ := doFini_adrpAdd_eq pl off
      have ⟨hGotEq, hGotTgt⟩ := doFini_gotPair_eq pl off
      have ⟨hTls1, hTls2⟩ := doFini_noTlsPairAt off
      simp only [codeAtomRealizesWords, hAdrpEq, hGotEq, hTls1, hTls2, doFiniLive_relocSiteAt]
      cases hA : relaxableAdrpAddAt do_finiAtom off with
      | some p =>
          rcases p with ⟨rd, r1⟩
          dsimp only
          rw [hAdrpTgt rd r1 hA]
          congr 1
          exact doFini_realizesWords_mask pl base k' (off + 8) _ _
      | none =>
          dsimp only
          cases hG : relaxableGotPairAt do_finiAtom off with
          | some p =>
              rcases p with ⟨rd, r1⟩
              dsimp only
              have ⟨hTb, hGs⟩ := hGotTgt rd r1 hG
              rw [hTb, hGs]
              congr 1
              exact doFini_realizesWords_mask pl base k' (off + 8) _ _
          | none =>
              dsimp only
              congr 1
              · cases h : relocSiteAt do_finiAtom.relocs off with
                | none => rfl
                | some r => exact doFini_singleReloc_mask pl _ off _ _ h
              · exact doFini_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem doFini_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded do_finiAtom pl ⊢ CodeAtomLoaded doFiniLiveAtom (doFiniMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  have hRelOk : (doFiniLiveAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ doFiniLiveAtom.bytes.length)) = true := by decide
  have hRelOk0 : (do_finiAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ do_finiAtom.bytes.length)) = true := by decide
  unfold codeAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  rw [hRelOk0] at hreal
  rw [hRelOk]
  have hId : (doFiniMaskPl pl).atomAddr doFiniLiveAtom.id = pl.atomAddr do_finiAtom.id := rfl
  have hBytes : doFiniLiveAtom.bytes = do_finiAtom.bytes := rfl
  have hAlign : doFiniLiveAtom.align = do_finiAtom.align := rfl
  rw [hId, hBytes, hAlign]
  rw [← doFini_realizesWords_mask pl (pl.atomAddr do_finiAtom.id)]
  exact hreal

private theorem doFini_veneers_mask (pl : LinkPlacement) :
    emp ⊢ AtomVeneersLoaded doFiniLiveAtom (doFiniMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hcases : r.offset = 0x30 ∨ r.offset = 0x4c ∨ r.offset = 0x64 := by
    revert r hr hkind; decide
  rcases hcases with h | h | h <;> simp [doFiniLiveAtom, doFiniMaskPl, h]

/-! ## 4. Exported Placement-Generic Lowering Theorems (Parts 1–4) -/

public section

/-- Placement-generic V4 lowering for merged 4-insn `_init` (`initAtom` + `crtn_init_s3Atom`). -/
theorem init_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded initAtom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl)
    (hfall : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr initAtom.id) ctx envCtx
      cc0_0 16 .sysv dummy_l2 := by
  have hMerged : ctx ⊢ CodeAtomLoaded initMergedAtom pl :=
    Entails.trans hCode
      (merge_two_8byte_noReloc_atoms initAtom crtn_init_s3Atom initMergedAtom pl
        rfl rfl rfl rfl rfl rfl rfl rfl hfall)
  have hVen : ctx ⊢ AtomVeneersLoaded initMergedAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit initMergedAtom pl ctx
    muslCcTable cc0_0 initMerged_hints initMerged_l1 envCtx rfl (fun _ h => h) hMerged hVen
    initMerged_cert1 (by intro d _ _ _ h; simp [initMerged_hints] at h)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      dummy_l2 initMerged_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      initMerged_l1 dummy_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default]) initMerged_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := initMerged_l1) rfl (Entails.refl _) hRef hLower1

/-- Placement-generic V4 lowering for merged 4-insn `_fini` (`finiAtom` + `crtn_fini_s4Atom`). -/
theorem fini_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded finiAtom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl)
    (hfall : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr finiAtom.id) ctx envCtx
      cc0_0 16 .sysv dummy_l2 := by
  have hMerged : ctx ⊢ CodeAtomLoaded finiMergedAtom pl :=
    Entails.trans hCode
      (merge_two_8byte_noReloc_atoms finiAtom crtn_fini_s4Atom finiMergedAtom pl
        rfl rfl rfl rfl rfl rfl rfl rfl hfall)
  have hVen : ctx ⊢ AtomVeneersLoaded finiMergedAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit finiMergedAtom pl ctx
    muslCcTable cc0_0 finiMerged_hints finiMerged_l1 envCtx rfl (fun _ h => h) hMerged hVen
    finiMerged_cert1 (by intro d _ _ _ h; simp [finiMerged_hints] at h)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      dummy_l2 finiMerged_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      finiMerged_l1 dummy_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default]) finiMerged_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := finiMerged_l1) rfl (Entails.refl _) hRef hLower1

/-- Placement-generic V4 lowering for `do_initAtom` (`__do_init`). -/
theorem do_init_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded do_initAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "__register_frame_info" true))
    (hInit : envCtx.symAddr 0 = pl.atomAddr initialized_3266Atom.id)
    (hReg : envCtx.symAddr 1 = pl.symAddr "__register_frame_info")
    (hRegPage : envCtx.symAddr 2 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__register_frame_info" true))) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr do_initAtom.id) ctx envCtx
      cc0_0 0 .sysv do_init_l2 := by
  have hCode' : ctx ⊢ CodeAtomLoaded doInitLiveAtom (doInitMaskPl pl) :=
    Entails.trans hCode (doInit_codeAtom_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded doInitLiveAtom (doInitMaskPl pl) :=
    Entails.trans (affine_elim ctx) (doInit_veneers_mask pl)
  have hLower1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr do_initAtom.id) ctx envCtx
      cc0_0 0 .sysv do_init_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit doInitLiveAtom (doInitMaskPl pl) ctx muslCcTable
      cc0_0 do_init_hints do_init_l1 envCtx rfl (fun _ h => h) hCode' hVen' do_init_cert1
      (by intro d _ _ _ h; simp [do_init_hints] at h)
      (hDataRefs := by
        intro desc hd
        simp only [do_init_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, doInitMaskPl, hInit]; rfl)
      (hGotRefs := by
        intro desc hd
        simp only [do_init_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        refine ⟨?_, ?_, ?_⟩
        · simp [LinkPlacement.targetBase, doInitMaskPl, hReg]
        · simp [doInitMaskPl, hRegPage]
        · exact Entails.trans hGot (GotSlotFrozen.transport rfl
            (by simp [LinkPlacement.targetBase, doInitMaskPl])))
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      do_init_l2 do_init_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      do_init_l1 do_init_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default]) do_init_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := do_init_l1) rfl (Entails.refl _) hRef hLower1

/-- Placement-generic V4 lowering for `do_finiAtom` (`__do_fini`). -/
theorem do_fini_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded do_finiAtom pl)
    (hGotCxa : ctx ⊢ GotSlotFrozen pl (.sym "__cxa_finalize" true))
    (hGotDereg : ctx ⊢ GotSlotFrozen pl (.sym "__deregister_frame_info" true))
    (hFin : envCtx.symAddr 0 = pl.atomAddr finalized_3275Atom.id)
    (hCxa : envCtx.symAddr 1 = pl.symAddr "__cxa_finalize")
    (hCxaPage : envCtx.symAddr 2 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__cxa_finalize" true)))
    (hDereg : envCtx.symAddr 3 = pl.symAddr "__deregister_frame_info")
    (hDeregPage : envCtx.symAddr 4 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__deregister_frame_info" true))) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr do_finiAtom.id) ctx envCtx
      cc0_0 0 .sysv do_fini_l2 := by
  have hCode' : ctx ⊢ CodeAtomLoaded doFiniLiveAtom (doFiniMaskPl pl) :=
    Entails.trans hCode (doFini_codeAtom_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded doFiniLiveAtom (doFiniMaskPl pl) :=
    Entails.trans (affine_elim ctx) (doFini_veneers_mask pl)
  have hLower1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr do_finiAtom.id) ctx envCtx
      cc0_0 0 .sysv do_fini_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit doFiniLiveAtom (doFiniMaskPl pl) ctx muslCcTable
      cc0_0 do_fini_hints do_fini_l1 envCtx rfl (fun _ h => h) hCode' hVen' do_fini_cert1
      (by intro d _ _ _ h; simp [do_fini_hints] at h)
      (hDataRefs := by
        intro desc hd
        simp only [do_fini_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, doFiniMaskPl, hFin]; rfl)
      (hGotRefs := by
        intro desc hd
        simp only [do_fini_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · refine ⟨?_, ?_, ?_⟩
          · simp [LinkPlacement.targetBase, doFiniMaskPl, hCxa]
          · simp [doFiniMaskPl, hCxaPage]
          · exact Entails.trans hGotCxa (GotSlotFrozen.transport rfl
              (by simp [LinkPlacement.targetBase, doFiniMaskPl]))
        · refine ⟨?_, ?_, ?_⟩
          · simp [LinkPlacement.targetBase, doFiniMaskPl, hDereg]
          · simp [doFiniMaskPl, hDeregPage]
          · exact Entails.trans hGotDereg (GotSlotFrozen.transport rfl
              (by simp [LinkPlacement.targetBase, doFiniMaskPl])))
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      do_fini_l2 do_fini_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      do_fini_l1 do_fini_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default]) do_fini_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := do_fini_l1) rfl (Entails.refl _) hRef hLower1

end -- public section

/-! ## 5. V4 Split-Stage Lowering for `__init_tp` (`init_tpAtom`) -/

private def initTpSpilled : PreservedMap Arm64Loc :=
  [(.x 19, .spilled (-16) .w64), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-32) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def initTpHints : MuslAtomHints :=
  { frameSize := 32, maxCalleeStack := 0, chunks := [.saved, .saved, .saved, .saved],
    blocks := [],
    dataRefs := [
      { sym := 2, target := .sym "__libc" false, addend := 0, symAddend := 0 },
      { sym := 3, target := .sym "__thread_list_lock" false, addend := 0, symAddend := 0 },
      { sym := 4, target := .sym "__sysinfo" false, addend := 0, symAddend := 0 },
      { sym := 5, target := .sym "__libc" false, addend := 56, symAddend := 0 }],
    svcCalls := [{ off := 0x48, sym := 6, ccId := 3, argLocs := [.x8, .x0], exiting := false }] }

public section

/-- Exported V4 L1 ops for `init_tpAtom` offsets `+0x28 .. +0x30` (`libc.can_do_threads := 1`). -/
@[expose] def init_tp_libc_ops : List Op :=
  [.pure (.symAddr 2 0) [],
   .pure (.const .w64 0xfffffffffffff000#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.const .w32 0x00000001#32) [],
   .pure (.zext .w32 .w64) [0],
   .pure (.symAddr 2 0) [],
   .pure (.const .w64 0x0000000000000fff#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.bin .add .w64) [5, 0],
   .pure (.trunc .w64 .w8) [4],
   .store .w8 1 0]

/-- Exported V4 L1 ops for `init_tpAtom` offsets `+0x34 .. +0x78` (`SYS_set_tid_address` +
    thread descriptor initialization, leaving return value `0#64` at `envGet env' 13`). -/
@[expose] def init_tp_tail_ops : List Op :=
  [.pure (.const .w32 0x00000002#32) [],
   .pure (.zext .w32 .w64) [0],
   .pure (.symAddr 3 0) [],
   .pure (.const .w64 0xfffffffffffff000#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.const .w64 0x0000000000000060#64) [],
   .pure (.symAddr 3 0) [],
   .pure (.const .w64 0x0000000000000fff#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.bin .add .w64) [4, 0],
   .pure (.const .w64 0x0000000000000028#64) [],
   .pure (.bin .add .w64) [11, 0],
   .pure (.trunc .w64 .w32) [10],
   .store .w32 1 0,
   .call 6 3 [7, 3],
   .pure (.symAddr 4 0) [],
   .pure (.const .w64 0xfffffffffffff000#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.const .w64 0x0000000000000000#64) [],
   .pure (.bin .or .w64) [0, 4],
   .pure (.const .w64 0x0000000000000078#64) [],
   .pure (.bin .add .w64) [20, 0],
   .pure (.symAddr 5 0) [],
   .pure (.const .w64 0xfffffffffffff000#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.symAddr 4 0) [],
   .pure (.const .w64 0x0000000000000fff#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.bin .add .w64) [10, 0],
   .load .w64 0,
   .pure (.symAddr 5 0) [],
   .pure (.const .w64 0x0000000000000fff#64) [],
   .pure (.bin .and .w64) [1, 0],
   .pure (.bin .add .w64) [8, 0],
   .pure (.const .w32 0x00000000#32) [],
   .pure (.zext .w32 .w64) [0],
   .pure (.const .w64 0x0000000000000008#64) [],
   .pure (.bin .add .w64) [36, 0],
   .store .w64 0 37,
   .pure (.const .w64 0x0000000000000008#64) [],
   .pure (.bin .add .w64) [1, 0],
   .store .w64 0 39,
   .pure (.const .w64 0x0000000000000018#64) [],
   .pure (.bin .add .w64) [40, 0],
   .store .w64 0 12,
   .pure (.const .w64 0x0000000000000020#64) [],
   .pure (.bin .add .w64) [42, 0],
   .pure (.trunc .w64 .w32) [24],
   .store .w32 1 0,
   .pure (.const .w64 0x0000000000000078#64) [],
   .pure (.bin .add .w64) [45, 0],
   .store .w64 0 25,
   .pure (.const .w64 0x0000000000000098#64) [],
   .pure (.bin .add .w64) [47, 0],
   .store .w64 0 15]

end -- public section

private theorem codeAtomLoaded_decoded {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {insn : _root_.Arm64.Instr}
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn)
    (hsvc : insn = .system false 0#16 →
      word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord) :
    CodeAtomLoaded atom pl ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  refine Entails.trans (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom) ?_
  refine pure_sepConj_elim_left fun hAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE atom.bytes off))
  exact pure_sepConj_intro_left ⟨hAl, hdec, hsvc⟩ Entails.rfl

private theorem l1Ctx_dup_local (ctx : SepProp) :
    l1Ctx arm64L0Machine .erased ctx ⊢
      (l1Ctx arm64L0Machine .erased ctx ∗ l1Ctx arm64L0Machine .erased ctx) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ □ ctx) := Entails.of_eq (pers_dup (□ ctx))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ □ ctx) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ (□ ctx ∗ emp))
  sep_perm

private theorem l1Ctx_dup_extract_local {ctx P : SepProp} (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased ctx ⊢ (l1Ctx arm64L0Machine .erased ctx ∗ P) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ P) :=
    Entails.trans (Entails.of_eq (pers_dup (□ ctx)))
      (sepConj_mono (Entails.refl _) (Entails.trans (pers_elim ctx) h))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ P) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ P)
  sep_perm

private theorem mk_initial_state (rb : MachineRegs) (tp : BitVec 64) :
    ∃ s0 : _root_.Arm64.State,
      MachineRegs.ofState s0 = rb ∧ s0.tpidrEl0 = tp ∧ s0.sp = rb.sp := by
  let s0 : _root_.Arm64.State :=
    arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  exact ⟨s0, arm64ApplyRegs_ofState rb _, arm64ApplyRegs_tpidr rb _, by
    have h := arm64ApplyRegs_ofState rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
    exact congrArg MachineRegs.sp h⟩

private theorem arm64_sim_insn_chain
    {ctx : SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {ops1 ops2 : List Op} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (h1 : Arm64InsnSimOk .erased ctx cc pc nextPc insn st st' ops1)
    (h2 : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit nextPc cont)
    (hMode : ctx ⊢ arm64ModeCtx .erased)
    (hCode : ctx ⊢ arm64DecodedAt pc insn) :
    (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  refine sim_ops_append arm64L0Machine .erased ctx envCtx cfg cc
    (fs.withSpOffset st.spOffset) (fs.withSpOffset st'.spOffset) rfl
    onExit pc nextPc st.locMap st'.locMap st.savedMap st'.savedMap st.retState st'.retState
    ops1 ops2 env tr s k cont ?_ h2
  have hStep := h1 envCtx cfg fs onExit env tr s
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k)
  dsimp only [FrameState.withSpOffset]
  ipm enter as [hCtx, hRel, hWp]
  ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract_local hMode
  ipm have [hCtx2, hD] consuming hCtx1 by l1Ctx_dup_extract_local hCode
  ipm goal apply by hStep
  ipm frame!
  ipm goal exact hRel

/-- Single-instruction step kind for straight-line V4 MuslRust segments. -/
private inductive MuslSegStep where
  | alu (ops : List Op)
  | str (ops : List Op)
  | stp (ops : List Op)
  | adrp
  | addLo12
  | ldstLo12
  | svc

/-- Decidable straight-line segment checker chaining ALU, `STR`, `STP`, standalone
    `.adrpHi21`/`.addLo12`/`.ldst*Lo12`, and non-exiting `SVC #0` rules. -/
private def checkMuslSeg (atom : CodeAtom) (cc : CallConv Arm64Loc) (hints : MuslAtomHints) :
    List MuslSegStep → Nat → Arm64StepState → List Op → Option Arm64StepState
  | [], _, st, remOps => if remOps.isEmpty then some st else none
  | step :: rest, off, st, remOps =>
      if !(off % 4 == 0 && off + 4 ≤ atom.bytes.length) then none
      else
        match step with
        | .alu ops =>
            if relocSiteAt atom.relocs off != none then none
            else
              match _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
              | some insn =>
                  if insn == .system false 0#16 then none
                  else
                    match checkArm64AluInsn .erased cc insn st ops, matchExactOpsPrefix ops remOps with
                    | some st', some opsRest => checkMuslSeg atom cc hints rest (off + 4) st' opsRest
                    | _, _ => none
              | none => none
        | .str ops =>
            if relocSiteAt atom.relocs off != none then none
            else
              match _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
              | some (.str sz rt addr) =>
                  match checkStrInsn cc sz rt addr st ops, matchExactOpsPrefix ops remOps with
                  | some st', some opsRest => checkMuslSeg atom cc hints rest (off + 4) st' opsRest
                  | _, _ => none
              | _ => none
        | .stp ops =>
            if relocSiteAt atom.relocs off != none then none
            else
              match _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
              | some (.stp .W64 rt1 rt2 addr) =>
                  match checkStp64Insn cc rt1 rt2 addr st ops, matchExactOpsPrefix ops remOps with
                  | some st', some opsRest => checkMuslSeg atom cc hints rest (off + 4) st' opsRest
                  | _, _ => none
              | _ => none
        | .adrp =>
            match checkMuslAtomSingleAdrp atom cc hints off st remOps with
            | some (st', opsRest) => checkMuslSeg atom cc hints rest (off + 4) st' opsRest
            | none => none
        | .addLo12 =>
            match checkMuslAtomSingleAddLo12 atom cc hints off st remOps with
            | some (st', opsRest) => checkMuslSeg atom cc hints rest (off + 4) st' opsRest
            | none => none
        | .ldstLo12 =>
            match checkMuslAtomSingleLdstLo12 atom cc hints off st remOps with
            | some (st', opsRest) => checkMuslSeg atom cc hints rest (off + 4) st' opsRest
            | none => none
        | .svc =>
            if relocSiteAt atom.relocs off != none then none
            else if word32OfBytesLE atom.bytes off != AtomSep.svc0InstrWord then none
            else
              match checkMuslAtomSvcCall cc hints off st remOps with
              | some (st', opsRest) => checkMuslSeg atom cc hints rest (off + 4) st' opsRest
              | none => none

/-- Boolean equality for `Arm64StepState` (with `spills = []`) so segment certificates discharge
    via `decide +kernel`. -/
private def arm64StepStateEq (a b : Arm64StepState) : Bool :=
  arm64LocMapEq a.locMap b.locMap &&
  (a.spOffset == b.spOffset) &&
  arm64SavedMapEq a.savedMap b.savedMap &&
  SavedLocState.beq a.retState b.retState &&
  a.spills.isEmpty && b.spills.isEmpty

private theorem arm64LocEq_eq {a b : Arm64Loc} (h : arm64LocEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [arm64LocEq, arm64LocIdx] at h <;>
    first | rfl | omega | (congr; exact Fin.ext (by omega))

private theorem savedLocState_eq_of_beq {a b : SavedLocState} (h : SavedLocState.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> simp [SavedLocState.beq] at h
  · rfl
  · rcases h with ⟨h1, h2⟩; subst h1
    cases ‹MemW› <;> cases ‹MemW› <;> simp [memWEq] at h2 <;> rfl

private theorem arm64LocMapEq_eq : ∀ {a b : LocMap Arm64Loc}, arm64LocMapEq a b = true → a = b
  | [], [], _ => rfl
  | (l1, v1) :: xs, (l2, v2) :: ys, h => by
      simp only [arm64LocMapEq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hl, hv⟩, hrest⟩
      have hl' : l1 = l2 := arm64LocEq_eq hl
      subst hl'; subst hv; rw [arm64LocMapEq_eq hrest]
  | [], _ :: _, h => by simp [arm64LocMapEq] at h
  | _ :: _, [], h => by simp [arm64LocMapEq] at h

private theorem arm64SavedMapEq_eq : ∀ {a b : PreservedMap Arm64Loc}, arm64SavedMapEq a b = true → a = b
  | [], [], _ => rfl
  | (l1, s1) :: xs, (l2, s2) :: ys, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true] at h
      rcases h with ⟨⟨hl, hs⟩, hrest⟩
      have hl' : l1 = l2 := arm64LocEq_eq hl
      have hs' : s1 = s2 := savedLocState_eq_of_beq hs
      subst hl'; subst hs'; rw [arm64SavedMapEq_eq hrest]
  | [], _ :: _, h => by simp [arm64SavedMapEq] at h
  | _ :: _, [], h => by simp [arm64SavedMapEq] at h

private theorem arm64StepStateEq_eq {a b : Arm64StepState} (h : arm64StepStateEq a b = true) :
    a = b := by
  cases a with | mk lm1 sp1 sm1 rs1 spl1 =>
  cases b with | mk lm2 sp2 sm2 rs2 spl2 =>
  simp only [arm64StepStateEq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  rw [arm64LocMapEq_eq h1, h2, arm64SavedMapEq_eq h3, savedLocState_eq_of_beq h4, h5, h6]

/-- Decidable straight-line segment checker returning `Bool` for `decide +kernel`. -/
private def checkMuslSegBool (atom : CodeAtom) (cc : CallConv Arm64Loc) (hints : MuslAtomHints)
    (steps : List MuslSegStep) (off : Nat) (st stEnd : Arm64StepState) (remOps : List Op) : Bool :=
  match checkMuslSeg atom cc hints steps off st remOps with
  | some st' => arm64StepStateEq st' stEnd
  | none => false

private theorem checkMuslSeg_of_bool {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : MuslAtomHints} {steps : List MuslSegStep} {off : Nat}
    {st stEnd : Arm64StepState} {remOps : List Op}
    (h : checkMuslSegBool atom cc hints steps off st stEnd remOps = true) :
    checkMuslSeg atom cc hints steps off st remOps = some stEnd := by
  unfold checkMuslSegBool at h
  cases hRes : checkMuslSeg atom cc hints steps off st remOps with
  | none => simp [hRes] at h
  | some st' =>
      simp only [hRes] at h
      rw [arm64StepStateEq_eq h]

private theorem matchExactOpsPrefix_eq {pref remOps opsRest : List Op}
    (h : matchExactOpsPrefix pref remOps = some opsRest) :
    remOps = pref ++ opsRest := by
  unfold matchExactOpsPrefix at h
  split at h
  · rename_i heq
    cases h
    have hTake : remOps.take pref.length = pref := (arm64OpsEq_iff _ _).mp heq
    have hJoin := List.take_append_drop pref.length remOps
    rw [hTake] at hJoin
    exact hJoin.symm
  · cases h

private theorem checkMuslSeg_sound {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls → desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r])) :
    ∀ (steps : List MuslSegStep) (off : Nat) (st stEnd : Arm64StepState) (remOps : List Op)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      checkMuslSeg atom cc hints steps off st remOps = some stEnd →
      (∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
          L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
            (fs.withSpOffset stEnd.spOffset) stEnd.locMap stEnd.savedMap stEnd.retState env' tr' s' ∗
          k env') ⊢
        WpAtEff (fun out _ => onExit out)
          (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4 * steps.length)) cont) →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) remOps env k) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont
  | [], off, st, stEnd, remOps, env, tr, s, hChk, hCont => by
      simp only [checkMuslSeg, List.isEmpty_iff] at hChk
      split at hChk
      · rename_i hNil
        subst hNil
        cases hChk
        simpa [wpOps] using hCont s env tr
      · cases hChk
  | step :: rest, off, st, stEnd, remOps, env, tr, s, hChk, hCont => by
      simp only [checkMuslSeg] at hChk
      split at hChk
      · cases hChk
      · rename_i hBndNot
        have hBnd : off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length := by
          cases h1 : (off % 4 == 0) <;> cases h2 : decide (off + 4 ≤ atom.bytes.length) <;>
            simp [h1, h2] at hBndNot
          exact ⟨by simpa using h1, of_decide_eq_true h2⟩
        have hNextOff : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 =
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
          rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 4).symm
        have hEndOff : off + 4 + 4 * rest.length = off + 4 * (step :: rest).length := by
          simp only [List.length_cons]; omega
        have hMode : (effErased ∗ ctx) ⊢ arm64ModeCtx .erased :=
          Entails.trans (sepConj_elim_left _ _) effErased_to_channels
        cases step with
        | alu ops =>
            dsimp only at hChk
            split at hChk
            · cases hChk
            · rename_i hRelNone
              have hNone : relocSiteAt atom.relocs off = none := by
                cases hr : relocSiteAt atom.relocs off with
                | none => rfl
                | some _ => simp [hr] at hRelNone
              cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
              | none => simp [hDec] at hChk
              | some insn =>
                  simp only [hDec] at hChk
                  split at hChk
                  · cases hChk
                  · rename_i hNotSvc
                    have hSvcImp : insn = .system false 0#16 →
                        word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord := by
                      intro hEq; exfalso; simp [hEq] at hNotSvc
                    cases hAlu : checkArm64AluInsn .erased cc insn st ops with
                    | none => simp [hAlu] at hChk
                    | some st1 =>
                        cases hPref : matchExactOpsPrefix ops remOps with
                        | none => simp [hAlu, hPref] at hChk
                        | some opsRest =>
                            simp only [hAlu, hPref] at hChk
                            rw [matchExactOpsPrefix_eq hPref]
                            have hCodeAt : (effErased ∗ ctx) ⊢
                                arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn :=
                              Entails.trans (sepConj_elim_right _ _)
                                (Entails.trans hCode
                                  (codeAtomLoaded_decoded hBnd.1 hBnd.2 hNone hAlignAtom hDec hSvcImp))
                            have hSim := checkArm64AluInsn_sound .erased (effErased ∗ ctx) cc
                              (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn st st1 ops hAlu
                            exact arm64_sim_insn_chain hSim (fun s1 env1 tr1 => by
                              rw [hNextOff]
                              exact checkMuslSeg_sound hAlignAtom hCode hDataRefs hSvcCalls rest
                                (off + 4) st1 stEnd opsRest env1 tr1 s1 hChk
                                (by rw [hEndOff]; exact hCont)) hMode hCodeAt
        | str ops =>
            dsimp only at hChk
            split at hChk
            · cases hChk
            · rename_i hRelNone
              have hNone : relocSiteAt atom.relocs off = none := by
                cases hr : relocSiteAt atom.relocs off with
                | none => rfl
                | some _ => simp [hr] at hRelNone
              cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
              | none => simp [hDec] at hChk
              | some insn =>
                  simp only [hDec] at hChk
                  cases insn with
                  | str sz rt addr =>
                      cases hStr : checkStrInsn cc sz rt addr st ops with
                      | none => simp [hStr] at hChk
                      | some st1 =>
                          cases hPref : matchExactOpsPrefix ops remOps with
                          | none => simp [hStr, hPref] at hChk
                          | some opsRest =>
                              simp only [hStr, hPref] at hChk
                              rw [matchExactOpsPrefix_eq hPref]
                              have hCodeAt : (effErased ∗ ctx) ⊢
                                  arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                                    (.str sz rt addr) :=
                                Entails.trans (sepConj_elim_right _ _)
                                  (Entails.trans hCode
                                    (codeAtomLoaded_decoded hBnd.1 hBnd.2 hNone hAlignAtom hDec
                                      (fun h => by cases h)))
                              have hMem : checkArm64MemInsn .erased cc
                                  (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                                  (.str sz rt addr) st ops = some st1 := hStr
                              have hSim := checkArm64MemInsn_sound .erased (effErased ∗ ctx) cc
                                (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                                (.str sz rt addr) st st1 ops hMem
                              exact arm64_sim_insn_chain hSim (fun s1 env1 tr1 => by
                                rw [hNextOff]
                                exact checkMuslSeg_sound hAlignAtom hCode hDataRefs hSvcCalls rest
                                  (off + 4) st1 stEnd opsRest env1 tr1 s1 hChk
                                  (by rw [hEndOff]; exact hCont)) hMode hCodeAt
                  | _ => simp at hChk
        | stp ops =>
            dsimp only at hChk
            split at hChk
            · cases hChk
            · rename_i hRelNone
              have hNone : relocSiteAt atom.relocs off = none := by
                cases hr : relocSiteAt atom.relocs off with
                | none => rfl
                | some _ => simp [hr] at hRelNone
              cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
              | none => simp [hDec] at hChk
              | some insn =>
                  simp only [hDec] at hChk
                  cases insn with
                  | stp w rt1 rt2 addr =>
                      cases w with
                      | W32 => simp at hChk
                      | W64 =>
                          cases hStp : checkStp64Insn cc rt1 rt2 addr st ops with
                          | none => simp [hStp] at hChk
                          | some st1 =>
                              cases hPref : matchExactOpsPrefix ops remOps with
                              | none => simp [hStp, hPref] at hChk
                              | some opsRest =>
                                  simp only [hStp, hPref] at hChk
                                  rw [matchExactOpsPrefix_eq hPref]
                                  have hCodeAt : (effErased ∗ ctx) ⊢
                                      arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                                        (.stp .W64 rt1 rt2 addr) :=
                                    Entails.trans (sepConj_elim_right _ _)
                                      (Entails.trans hCode
                                        (codeAtomLoaded_decoded hBnd.1 hBnd.2 hNone hAlignAtom hDec
                                          (fun h => by cases h)))
                                  have hSim := checkStp64Insn_sound .erased (effErased ∗ ctx) cc
                                    (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                                    rt1 rt2 addr st st1 ops hStp
                                  exact arm64_sim_insn_chain hSim (fun s1 env1 tr1 => by
                                    rw [hNextOff]
                                    exact checkMuslSeg_sound hAlignAtom hCode hDataRefs hSvcCalls rest
                                      (off + 4) st1 stEnd opsRest env1 tr1 s1 hChk
                                      (by rw [hEndOff]; exact hCont)) hMode hCodeAt
                  | _ => simp at hChk
        | adrp =>
            dsimp only at hChk
            cases hAdrp : checkMuslAtomSingleAdrp atom cc hints off st remOps with
            | none => simp [hAdrp] at hChk
            | some p =>
                rcases p with ⟨st1, opsRest⟩
                simp only [hAdrp] at hChk
                exact checkMuslAtomSingleAdrp_step hAlignAtom hCode hDataRefs hAdrp
                  (fun s1 env1 => by
                    rw [hNextOff]
                    exact checkMuslSeg_sound hAlignAtom hCode hDataRefs hSvcCalls rest
                      (off + 4) st1 stEnd opsRest env1 tr s1 hChk
                      (by rw [hEndOff]; exact hCont))
        | addLo12 =>
            dsimp only at hChk
            cases hAdd : checkMuslAtomSingleAddLo12 atom cc hints off st remOps with
            | none => simp [hAdd] at hChk
            | some p =>
                rcases p with ⟨st1, opsRest⟩
                simp only [hAdd] at hChk
                exact checkMuslAtomSingleAddLo12_step hAlignAtom hCode hDataRefs hAdd
                  (fun s1 env1 => by
                    rw [hNextOff]
                    exact checkMuslSeg_sound hAlignAtom hCode hDataRefs hSvcCalls rest
                      (off + 4) st1 stEnd opsRest env1 tr s1 hChk
                      (by rw [hEndOff]; exact hCont))
        | ldstLo12 =>
            dsimp only at hChk
            cases hLd : checkMuslAtomSingleLdstLo12 atom cc hints off st remOps with
            | none => simp [hLd] at hChk
            | some p =>
                rcases p with ⟨st1, opsRest⟩
                simp only [hLd] at hChk
                exact checkMuslAtomSingleLdstLo12_step hAlignAtom hCode hDataRefs hLd
                  (fun s1 env1 => by
                    rw [hNextOff]
                    exact checkMuslSeg_sound hAlignAtom hCode hDataRefs hSvcCalls rest
                      (off + 4) st1 stEnd opsRest env1 tr s1 hChk
                      (by rw [hEndOff]; exact hCont))
        | svc =>
            dsimp only at hChk
            split at hChk
            · cases hChk
            · rename_i hRelNone
              have hNone : relocSiteAt atom.relocs off = none := by
                cases hr : relocSiteAt atom.relocs off with
                | none => rfl
                | some _ => simp [hr] at hRelNone
              split at hChk
              · cases hChk
              · rename_i hSvcWordNot
                have hSvcWord : word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord := by
                  simpa using hSvcWordNot
                cases hSvc : checkMuslAtomSvcCall cc hints off st remOps with
                | none => simp [hSvc] at hChk
                | some p =>
                    rcases p with ⟨st1, opsRest⟩
                    simp only [hSvc] at hChk
                    exact checkMuslAtomSvcCall_step hAlignAtom hCode hBnd.1 hBnd.2 hNone
                      hSvcWord hSvcCalls hSvc (fun s1 env1 => by
                        rw [hNextOff]
                        exact checkMuslSeg_sound hAlignAtom hCode hDataRefs hSvcCalls rest
                          (off + 4) st1 stEnd opsRest env1 tr s1 hChk
                          (by rw [hEndOff]; exact hCont))

-- Certificates for `init_tpAtom` segments
private def initTpPrefixSt0 : Arm64StepState :=
  { locMap := [(.x 0, 0)], spOffset := 0, savedMap := savedAllInReg, retState := .inReg, spills := [] }

private def initTpPrefixSt1 : Arm64StepState :=
  { locMap := [(.x 0, 0)], spOffset := -32,
    savedMap := [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
                 (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
                 (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-32) .w64),
                 (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
                 (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)],
    retState := .spilled (-24) .w64, spills := [] }

private def initTpPrefixSt2 : Arm64StepState :=
  { initTpPrefixSt1 with locMap := [(.x 29, 0), (.x 0, 1)] }

private def initTpPrefixSt3 : Arm64StepState :=
  { locMap := [(.x 29, 0), (.x 0, 1)], spOffset := -32,
    savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private def initTpPrefixTailSteps : List MuslSegStep :=
  [.alu [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 2]],
   .alu [.pure (.const .w64 0xc8#64) [], .pure (.bin .add .w64) [4, 0]],
   .str [.store .w64 2 2]]

private def initTpPrefixTailOps : List Op :=
  [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 2],
   .pure (.const .w64 0xc8#64) [], .pure (.bin .add .w64) [4, 0],
   .store .w64 2 2]

private def initTpPrefixStEnd : Arm64StepState :=
  { locMap := [(.x 0, 0), (.x 19, 2), (.x 29, 4)], spOffset := -32,
    savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private def initTpPrefixHints : MuslAtomHints :=
  { frameSize := 32, maxCalleeStack := 0, chunks := [], blocks := [], dataRefs := [], svcCalls := [] }

private theorem initTp_prefix_tail_cert :
    checkMuslSeg init_tpAtom cc1_1 initTpPrefixHints initTpPrefixTailSteps 0x0c
      initTpPrefixSt3 initTpPrefixTailOps = some initTpPrefixStEnd :=
  checkMuslSeg_of_bool (by decide +kernel)

private def initTpLibcSteps : List MuslSegStep :=
  [.adrp,
   .alu [.pure (.const .w32 0x00000001#32) [], .pure (.zext .w32 .w64) [0]],
   .ldstLo12]

private def initTpLibcSt0 : Arm64StepState :=
  { locMap := [(.x 19, 0)], spOffset := -32,
    savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private def initTpLibcStEnd : Arm64StepState :=
  { locMap := [(.x 1, 5), (.x 0, 7), (.x 19, 10)], spOffset := -32,
    savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private theorem initTp_libc_cert :
    checkMuslSeg init_tpAtom cc1_1 initTpHints initTpLibcSteps 0x28
      initTpLibcSt0 init_tp_libc_ops = some initTpLibcStEnd :=
  checkMuslSeg_of_bool (by decide +kernel)

private def initTpTailSteps : List MuslSegStep :=
  [.alu [.pure (.const .w32 0x00000002#32) [], .pure (.zext .w32 .w64) [0]],
   .adrp,
   .alu [.pure (.const .w64 0x0000000000000060#64) []],
   .addLo12,
   .str [.pure (.const .w64 0x0000000000000028#64) [],
         .pure (.bin .add .w64) [11, 0],
         .pure (.trunc .w64 .w32) [10],
         .store .w32 1 0],
   .svc,
   .adrp,
   .alu [.pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 4]],
   .alu [.pure (.const .w64 0x0000000000000078#64) [], .pure (.bin .add .w64) [20, 0]],
   .adrp,
   .ldstLo12,
   .addLo12,
   .alu [.pure (.const .w32 0x00000000#32) [], .pure (.zext .w32 .w64) [0]],
   .stp [.pure (.const .w64 0x0000000000000008#64) [],
         .pure (.bin .add .w64) [36, 0],
         .store .w64 0 37,
         .pure (.const .w64 0x0000000000000008#64) [],
         .pure (.bin .add .w64) [1, 0],
         .store .w64 0 39],
   .str [.pure (.const .w64 0x0000000000000018#64) [],
         .pure (.bin .add .w64) [40, 0],
         .store .w64 0 12],
   .str [.pure (.const .w64 0x0000000000000020#64) [],
         .pure (.bin .add .w64) [42, 0],
         .pure (.trunc .w64 .w32) [24],
         .store .w32 1 0],
   .str [.pure (.const .w64 0x0000000000000078#64) [],
         .pure (.bin .add .w64) [45, 0],
         .store .w64 0 25],
   .str [.pure (.const .w64 0x0000000000000098#64) [],
         .pure (.bin .add .w64) [47, 0],
         .store .w64 0 15]]

private def initTpTailStEnd : Arm64StepState :=
  { locMap := [(.x 0, 13), (.x 1, 15), (.x 4, 19), (.x 2, 27), (.x 3, 29), (.x 8, 42), (.x 19, 48)],
    spOffset := -32, savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private theorem initTp_tail_cert :
    checkMuslSeg init_tpAtom cc1_1 initTpHints initTpTailSteps 0x34
      initTpLibcSt0 init_tp_tail_ops = some initTpTailStEnd :=
  checkMuslSeg_of_bool (by decide +kernel)

private theorem readLoc_x_eq_readMachineRegs (s : _root_.Arm64.State) (n : Fin 31) :
    Arm64Loc.readLoc s (.x n) = Arm64Loc.readMachineRegs (MachineRegs.ofState s) (.x n) := by
  match n with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩
  | ⟨16, _⟩ | ⟨17, _⟩ | ⟨18, _⟩ | ⟨19, _⟩ | ⟨20, _⟩ | ⟨21, _⟩ | ⟨22, _⟩ | ⟨23, _⟩
  | ⟨24, _⟩ | ⟨25, _⟩ | ⟨26, _⟩ | ⟨27, _⟩ | ⟨28, _⟩ | ⟨29, _⟩ | ⟨30, _⟩ => rfl
  | ⟨_ + 31, h⟩ => omega

private theorem readLoc_v_eq_readMachineRegs (s : _root_.Arm64.State) (n : Fin 32) :
    Arm64Loc.readLoc s (.v n) = Arm64Loc.readMachineRegs (MachineRegs.ofState s) (.v n) := by
  match n with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩
  | ⟨16, _⟩ | ⟨17, _⟩ | ⟨18, _⟩ | ⟨19, _⟩ | ⟨20, _⟩ | ⟨21, _⟩ | ⟨22, _⟩ | ⟨23, _⟩
  | ⟨24, _⟩ | ⟨25, _⟩ | ⟨26, _⟩ | ⟨27, _⟩ | ⟨28, _⟩ | ⟨29, _⟩ | ⟨30, _⟩ | ⟨31, _⟩ => rfl
  | ⟨_ + 32, h⟩ => omega

private theorem savedMap_interp_initTpSpilled (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (rb : MachineRegs)
    (hSp : fs.entrySp = rb.sp)
    (hSaved : ∀ l, fs.savedPreserved l = Arm64Loc.readLoc (arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := s.tpidrEl0 }) l) :
    PreservedMap.interp arm64L0Machine { fs with spOffset := -32 } initTpSpilled s =
      (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
       ⌜(MachineRegs.ofState s).x20 = rb.x20⌝ ∗
       ⌜(MachineRegs.ofState s).x21 = rb.x21⌝ ∗
       ⌜(MachineRegs.ofState s).x22 = rb.x22⌝ ∗
       ⌜(MachineRegs.ofState s).x23 = rb.x23⌝ ∗
       ⌜(MachineRegs.ofState s).x24 = rb.x24⌝ ∗
       ⌜(MachineRegs.ofState s).x25 = rb.x25⌝ ∗
       ⌜(MachineRegs.ofState s).x26 = rb.x26⌝ ∗
       ⌜(MachineRegs.ofState s).x27 = rb.x27⌝ ∗
       ⌜(MachineRegs.ofState s).x28 = rb.x28⌝ ∗
       ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
       ⌜(MachineRegs.ofState s).simd.v8 = rb.simd.v8⌝ ∗
       ⌜(MachineRegs.ofState s).simd.v9 = rb.simd.v9⌝ ∗
       ⌜(MachineRegs.ofState s).simd.v10 = rb.simd.v10⌝ ∗
       ⌜(MachineRegs.ofState s).simd.v11 = rb.simd.v11⌝ ∗
       ⌜(MachineRegs.ofState s).simd.v12 = rb.simd.v12⌝ ∗
       ⌜(MachineRegs.ofState s).simd.v13 = rb.simd.v13⌝ ∗
       ⌜(MachineRegs.ofState s).simd.v14 = rb.simd.v14⌝ ∗
       ⌜(MachineRegs.ofState s).simd.v15 = rb.simd.v15⌝ ∗
       emp) := by
  have h16 : rb.sp + intToBv64 (-16) = rb.sp - 16#64 := by unfold intToBv64; bv_omega
  have h32 : rb.sp + intToBv64 (-32) = rb.sp - 32#64 := by unfold intToBv64; bv_omega
  simp only [PreservedMap.interp, PreservedMap.entryRes, initTpSpilled, arm64L0Machine,
    arm64V4Arch, hSp, h16, h32, hSaved, ← Arm64Loc.readMachineRegs_ofState, arm64ApplyRegs_ofState,
    Arm64Loc.readMachineRegs, Val.as64, Val.encodeLE, Val.int.injEq, Val.v128.injEq, true_and]
  have hG19 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (19 : Fin 31).val) = r.x19 := readGpr_19
  have hG20 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (20 : Fin 31).val) = r.x20 := readGpr_20
  have hG21 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (21 : Fin 31).val) = r.x21 := readGpr_21
  have hG22 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (22 : Fin 31).val) = r.x22 := readGpr_22
  have hG23 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (23 : Fin 31).val) = r.x23 := readGpr_23
  have hG24 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (24 : Fin 31).val) = r.x24 := readGpr_24
  have hG25 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (25 : Fin 31).val) = r.x25 := readGpr_25
  have hG26 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (26 : Fin 31).val) = r.x26 := readGpr_26
  have hG27 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (27 : Fin 31).val) = r.x27 := readGpr_27
  have hG28 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (28 : Fin 31).val) = r.x28 := readGpr_28
  have hG29 : ∀ r : MachineRegs, r.readGpr (BitVec.ofNat 5 (29 : Fin 31).val) = r.x29 := readGpr_29
  have hV8 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (8 : Fin 32).val) = sr.v8 := simdRead_8
  have hV9 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (9 : Fin 32).val) = sr.v9 := simdRead_9
  have hV10 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (10 : Fin 32).val) = sr.v10 := simdRead_10
  have hV11 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (11 : Fin 32).val) = sr.v11 := simdRead_11
  have hV12 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (12 : Fin 32).val) = sr.v12 := simdRead_12
  have hV13 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (13 : Fin 32).val) = sr.v13 := simdRead_13
  have hV14 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (14 : Fin 32).val) = sr.v14 := simdRead_14
  have hV15 : ∀ sr : SimdRegs, sr.read (BitVec.ofNat 5 (15 : Fin 32).val) = sr.v15 := simdRead_15
  simp only [hG19, hG20, hG21, hG22, hG23, hG24, hG25, hG26, hG27, hG28, hG29,
    readVReg128_eq, hV8, hV9, hV10, hV11, hV12, hV13, hV14, hV15, heq_eq_eq]
  rfl

private theorem savedMap_interp_initTpSpilled_elim (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (rb : MachineRegs) (hSp : fs.entrySp = rb.sp)
    (hSaved : ∀ l, fs.savedPreserved l =
      Arm64Loc.readLoc (arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := s.tpidrEl0 }) l) :
    PreservedMap.interp arm64L0Machine { fs with spOffset := -32 } initTpSpilled s ⊢
      ⌜(MachineRegs.ofState s).x20 = rb.x20 ∧ (MachineRegs.ofState s).x21 = rb.x21 ∧
       (MachineRegs.ofState s).x22 = rb.x22 ∧ (MachineRegs.ofState s).x23 = rb.x23 ∧
       (MachineRegs.ofState s).x24 = rb.x24 ∧ (MachineRegs.ofState s).x25 = rb.x25 ∧
       (MachineRegs.ofState s).x26 = rb.x26 ∧ (MachineRegs.ofState s).x27 = rb.x27 ∧
       (MachineRegs.ofState s).x28 = rb.x28 ∧
       (MachineRegs.ofState s).simd.v8 = rb.simd.v8 ∧ (MachineRegs.ofState s).simd.v9 = rb.simd.v9 ∧
       (MachineRegs.ofState s).simd.v10 = rb.simd.v10 ∧ (MachineRegs.ofState s).simd.v11 = rb.simd.v11 ∧
       (MachineRegs.ofState s).simd.v12 = rb.simd.v12 ∧ (MachineRegs.ofState s).simd.v13 = rb.simd.v13 ∧
       (MachineRegs.ofState s).simd.v14 = rb.simd.v14 ∧ (MachineRegs.ofState s).simd.v15 = rb.simd.v15⌝ ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) := by
  rw [savedMap_interp_initTpSpilled fs s rb hSp hSaved]
  -- Move `x19` to the right via `sepConj_comm`
  rw [sepConj_comm (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19))]
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hx20 => pure_sepConj_elim_left fun hx21 =>
    pure_sepConj_elim_left fun hx22 => pure_sepConj_elim_left fun hx23 =>
    pure_sepConj_elim_left fun hx24 => pure_sepConj_elim_left fun hx25 =>
    pure_sepConj_elim_left fun hx26 => pure_sepConj_elim_left fun hx27 =>
    pure_sepConj_elim_left fun hx28 => ?_
  rw [sepConj_comm (ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29))]
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hv8 => pure_sepConj_elim_left fun hv9 =>
    pure_sepConj_elim_left fun hv10 => pure_sepConj_elim_left fun hv11 =>
    pure_sepConj_elim_left fun hv12 => pure_sepConj_elim_left fun hv13 =>
    pure_sepConj_elim_left fun hv14 => pure_sepConj_elim_left fun hv15 => ?_
  refine pure_sepConj_intro_left ⟨hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ ?_
  sep_perm

private theorem savedMap_interp_initTpSpilled_intro (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (rb : MachineRegs) (hSp : fs.entrySp = rb.sp)
    (hSaved : ∀ l, fs.savedPreserved l =
      Arm64Loc.readLoc (arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := s.tpidrEl0 }) l)
    (hx20 : (MachineRegs.ofState s).x20 = rb.x20) (hx21 : (MachineRegs.ofState s).x21 = rb.x21)
    (hx22 : (MachineRegs.ofState s).x22 = rb.x22) (hx23 : (MachineRegs.ofState s).x23 = rb.x23)
    (hx24 : (MachineRegs.ofState s).x24 = rb.x24) (hx25 : (MachineRegs.ofState s).x25 = rb.x25)
    (hx26 : (MachineRegs.ofState s).x26 = rb.x26) (hx27 : (MachineRegs.ofState s).x27 = rb.x27)
    (hx28 : (MachineRegs.ofState s).x28 = rb.x28)
    (hv8 : (MachineRegs.ofState s).simd.v8 = rb.simd.v8)
    (hv9 : (MachineRegs.ofState s).simd.v9 = rb.simd.v9)
    (hv10 : (MachineRegs.ofState s).simd.v10 = rb.simd.v10)
    (hv11 : (MachineRegs.ofState s).simd.v11 = rb.simd.v11)
    (hv12 : (MachineRegs.ofState s).simd.v12 = rb.simd.v12)
    (hv13 : (MachineRegs.ofState s).simd.v13 = rb.simd.v13)
    (hv14 : (MachineRegs.ofState s).simd.v14 = rb.simd.v14)
    (hv15 : (MachineRegs.ofState s).simd.v15 = rb.simd.v15) :
    (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29)) ⊢
      PreservedMap.interp arm64L0Machine { fs with spOffset := -32 } initTpSpilled s := by
  rw [savedMap_interp_initTpSpilled fs s rb hSp hSaved]
  refine sepConj_mono (Entails.refl _) ?_
  refine pure_sepConj_intro_left hx20 (pure_sepConj_intro_left hx21 (pure_sepConj_intro_left hx22
    (pure_sepConj_intro_left hx23 (pure_sepConj_intro_left hx24 (pure_sepConj_intro_left hx25
    (pure_sepConj_intro_left hx26 (pure_sepConj_intro_left hx27 (pure_sepConj_intro_left hx28 ?_))))))))
  refine Entails.trans (by sep_perm : ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ⊢
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗ emp) ?_
  refine sepConj_mono (Entails.refl _) ?_
  exact pure_sepConj_intro_left hv8 (pure_sepConj_intro_left hv9 (pure_sepConj_intro_left hv10
    (pure_sepConj_intro_left hv11 (pure_sepConj_intro_left hv12 (pure_sepConj_intro_left hv13
    (pure_sepConj_intro_left hv14 (pure_sepConj_intro_left hv15 (Entails.refl emp))))))))

private theorem arm64StepState_opt_eq {o : Option Arm64StepState} {st : Arm64StepState}
    (h : (match o with | some s => arm64StepStateEq s st | none => false) = true) :
    o = some st := by
  cases o with
  | none => cases h
  | some s => exact congrArg some (arm64StepStateEq_eq h)

private def initTpOps1c : List Op :=
  [.pure (.trunc .w64 .w32) [0],
   .pure (.const .w32 0#32) [],
   .pure (.bin .sub .w32) [1, 0],
   .pure (.const .w32 0#32) [],
   .pure (.cmp .slt .w32) [1, 0],
   .pure (.cmp .eq .w32) [2, 1],
   .pure (.cmp .uge .w32) [5, 4],
   .pure (.ovf .subS .w32) [6, 5]]

private def initTpSt1c : Arm64StepState :=
  { locMap := [(.x 0, 0), (.x 19, 1)], spOffset := -32,
    savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private def initTpSt20 : Arm64StepState :=
  { locMap := [(.flagV, 0), (.flagC, 1), (.flagZ, 2), (.flagN, 3), (.x 0, 8), (.x 19, 9)],
    spOffset := -32, savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private def initTpSt24 : Arm64StepState :=
  { locMap := [(.flagZ, 0), (.x 19, 1)], spOffset := -32,
    savedMap := initTpSpilled, retState := .spilled (-24) .w64, spills := [] }

private def initTpSt80 : Arm64StepState :=
  { locMap := [(.x 0, 13), (.x 1, 15), (.x 4, 19), (.x 2, 27), (.x 3, 29), (.x 8, 42)],
    spOffset := -32,
    savedMap := [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
                 (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
                 (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-32) .w64),
                 (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
                 (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)],
    retState := .spilled (-24) .w64, spills := [] }

private def initTpSt84 : Arm64StepState :=
  { locMap := [(.x 0, 13), (.x 1, 15), (.x 4, 19), (.x 2, 27), (.x 3, 29), (.x 8, 42)],
    spOffset := 0, savedMap := savedAllInReg, retState := .inReg, spills := [] }

private def initTpMcfg (base : BitVec 64) : MachCFG _root_.Arm64.Instr :=
  { entry := 0,
    blocks := [
      { addr := base + 0x88#64, insns := [], staticPcs := [] },
      { addr := base + 0x24#64, insns := [], staticPcs := [] },
      { addr := base + 0x34#64, insns := [], staticPcs := [] },
      { addr := base + 0x28#64, insns := [], staticPcs := [] }] }

private def initTpEntryLocs : BlockId → LocMap Arm64Loc
  | 1 => [(.flagZ, 0), (.x 19, 1)]
  | 3 => [(.x 19, 0)]
  | _ => []

private theorem initTp_chk1c :
    checkArm64FlagsInsn .erased cc1_1 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false)
      initTpSt1c initTpOps1c = some initTpSt20 :=
  arm64StepState_opt_eq (by decide +kernel)

private theorem initTp_chk20 (base : BitVec 64) :
    checkArm64Term cc1_1 (initTpMcfg base) initTpEntryLocs (fun _ => -32)
      (fun _ => initTpSpilled) (fun _ => .spilled (-24) .w64)
      (base + 0x20#64) (.bCond .LT 0x68#64) initTpSt20
      [.pure .boolXor [3, 0]] (.condBr 0 0 [] 1 [10, 3]) = true := by
  have h1 : (base + 0x20#64) + 0x68#64 = base + 0x88#64 := by bv_omega
  have h2 : (base + 0x20#64) + 4#64 = base + 0x24#64 := by bv_omega
  have hGround :
      (match arm64CondOps .LT initTpSt20.locMap with
        | none => false
        | some (expOps, expCondVar) =>
            arm64CtrlOpsEq [.pure .boolXor [3, 0]] expOps && (0 == expCondVar) &&
            (initTpSt20.spOffset == -32 && arm64SavedMapEq initTpSt20.savedMap initTpSpilled &&
              initTpSt20.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt20.locMap 1) (initTpEntryLocs 0) []) &&
            (initTpSt20.spOffset == -32 && arm64SavedMapEq initTpSt20.savedMap initTpSpilled &&
              initTpSt20.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt20.locMap 1) (initTpEntryLocs 1) [10, 3])) = true := by
    decide +kernel
  have hEq :
      checkArm64Term cc1_1 (initTpMcfg base) initTpEntryLocs (fun _ => -32)
        (fun _ => initTpSpilled) (fun _ => .spilled (-24) .w64)
        (base + 0x20#64) (.bCond .LT 0x68#64) initTpSt20
        [.pure .boolXor [3, 0]] (.condBr 0 0 [] 1 [10, 3]) =
      (match arm64CondOps .LT initTpSt20.locMap with
        | none => false
        | some (expOps, expCondVar) =>
            arm64CtrlOpsEq [.pure .boolXor [3, 0]] expOps && (0 == expCondVar) &&
            (initTpSt20.spOffset == -32 && arm64SavedMapEq initTpSt20.savedMap initTpSpilled &&
              initTpSt20.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt20.locMap 1) (initTpEntryLocs 0) []) &&
            (initTpSt20.spOffset == -32 && arm64SavedMapEq initTpSt20.savedMap initTpSpilled &&
              initTpSt20.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt20.locMap 1) (initTpEntryLocs 1) [10, 3])) := by
    simp only [checkArm64Term, checkBranchTarget, initTpMcfg, h1, h2,
      List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.true_and]
    rfl
  rw [hEq]; exact hGround

private theorem initTp_chk24 (base : BitVec 64) :
    checkArm64Term cc1_1 (initTpMcfg base) initTpEntryLocs (fun _ => -32)
      (fun _ => initTpSpilled) (fun _ => .spilled (-24) .w64)
      (base + 0x24#64) (.bCond .NE 0x10#64) initTpSt24
      [.pure .boolNot [0]] (.condBr 0 2 [] 3 [2]) = true := by
  have h1 : (base + 0x24#64) + 0x10#64 = base + 0x34#64 := by bv_omega
  have h2 : (base + 0x24#64) + 4#64 = base + 0x28#64 := by bv_omega
  have hGround :
      (match arm64CondOps .NE initTpSt24.locMap with
        | none => false
        | some (expOps, expCondVar) =>
            arm64CtrlOpsEq [.pure .boolNot [0]] expOps && (0 == expCondVar) &&
            (initTpSt24.spOffset == -32 && arm64SavedMapEq initTpSt24.savedMap initTpSpilled &&
              initTpSt24.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt24.locMap 1) (initTpEntryLocs 2) []) &&
            (initTpSt24.spOffset == -32 && arm64SavedMapEq initTpSt24.savedMap initTpSpilled &&
              initTpSt24.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt24.locMap 1) (initTpEntryLocs 3) [2])) = true := by
    decide +kernel
  have hEq :
      checkArm64Term cc1_1 (initTpMcfg base) initTpEntryLocs (fun _ => -32)
        (fun _ => initTpSpilled) (fun _ => .spilled (-24) .w64)
        (base + 0x24#64) (.bCond .NE 0x10#64) initTpSt24
        [.pure .boolNot [0]] (.condBr 0 2 [] 3 [2]) =
      (match arm64CondOps .NE initTpSt24.locMap with
        | none => false
        | some (expOps, expCondVar) =>
            arm64CtrlOpsEq [.pure .boolNot [0]] expOps && (0 == expCondVar) &&
            (initTpSt24.spOffset == -32 && arm64SavedMapEq initTpSt24.savedMap initTpSpilled &&
              initTpSt24.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt24.locMap 1) (initTpEntryLocs 2) []) &&
            (initTpSt24.spOffset == -32 && arm64SavedMapEq initTpSt24.savedMap initTpSpilled &&
              initTpSt24.retState.beq (.spilled (-24) .w64) &&
              checkTargetArgs (LocMap.shift initTpSt24.locMap 1) (initTpEntryLocs 3) [2])) := by
    simp only [checkArm64Term, checkBranchTarget, initTpMcfg, h1, h2,
      List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.true_and]
    rfl
  rw [hEq]; exact hGround

private theorem initTp_chk7c :
    checkArm64EpilogueLdrReload cc1_1 (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64))
      initTpTailStEnd = some (-16, initTpSt80) := by
  have h : (match checkArm64EpilogueLdrReload cc1_1 (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64))
      initTpTailStEnd with
      | some (off, st) => (off == -16) && arm64StepStateEq st initTpSt80
      | none => false) = true := by decide +kernel
  cases hc : checkArm64EpilogueLdrReload cc1_1 (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64))
      initTpTailStEnd with
  | none => rw [hc] at h; cases h
  | some p =>
      rcases p with ⟨off, st⟩
      rw [hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, arm64StepStateEq_eq h.2]

private theorem initTp_chk80 :
    checkArm64EpilogueLdpReload cc1_1 (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64))
      initTpSt80 = some (-32, initTpSt84) := by
  have h : (match checkArm64EpilogueLdpReload cc1_1 (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64))
      initTpSt80 with
      | some (off, st) => (off == -32) && arm64StepStateEq st initTpSt84
      | none => false) = true := by decide +kernel
  cases hc : checkArm64EpilogueLdpReload cc1_1 (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64))
      initTpSt80 with
  | none => rw [hc] at h; cases h
  | some p =>
      rcases p with ⟨off, st⟩
      rw [hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, arm64StepStateEq_eq h.2]

private theorem initTp_chk84 (base : BitVec 64) :
    checkArm64Term cc1_1 (initTpMcfg base) initTpEntryLocs (fun _ => -32)
      (fun _ => initTpSpilled) (fun _ => .spilled (-24) .w64)
      (base + 0x84#64) (.ret (.gpr 30#5)) initTpSt84 [] (.ret [13]) = true := by
  have hGround :
      (checkArm64Term cc1_1 (initTpMcfg 0#64) initTpEntryLocs (fun _ => -32)
        (fun _ => initTpSpilled) (fun _ => .spilled (-24) .w64)
        0x84#64 (.ret (.gpr 30#5)) initTpSt84 [] (.ret [13])) = true := by
    decide +kernel
  exact hGround

private theorem initTp_bytes_len : init_tpAtom.bytes.length = 144 := by decide +kernel

private theorem initTp_chk0 :
    checkArm64PrologueStpSpill cc1_1 (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64)))
      initTpPrefixSt0 = some (-32, initTpPrefixSt1) := by
  have h : (match checkArm64PrologueStpSpill cc1_1
      (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))) initTpPrefixSt0 with
      | some (off, st) => (off == -32) && arm64StepStateEq st initTpPrefixSt1
      | none => false) = true := by decide +kernel
  cases hc : checkArm64PrologueStpSpill cc1_1
      (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))) initTpPrefixSt0 with
  | none => rw [hc] at h; cases h
  | some p =>
      rcases p with ⟨off, st⟩
      rw [hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, arm64StepStateEq_eq h.2]

private theorem initTp_chk1 :
    checkSpAllocaAddrInsn cc1_1 (-32) (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
      initTpPrefixSt1 [.pure (.allocaAddr 0 0) []] = some initTpPrefixSt2 := by
  unfold checkSpAllocaAddrInsn
  dsimp only
  exact arm64StepState_opt_eq (by decide +kernel)

private theorem initTp_chk2 :
    checkArm64PrologueStrSpill cc1_1 (.str .W64 (.gpr 19#5) (.Offset .sp 16#64))
      initTpPrefixSt2 = some (-16, initTpPrefixSt3) := by
  have h : (match checkArm64PrologueStrSpill cc1_1
      (.str .W64 (.gpr 19#5) (.Offset .sp 16#64)) initTpPrefixSt2 with
      | some (off, st) => (off == -16) && arm64StepStateEq st initTpPrefixSt3
      | none => false) = true := by decide +kernel
  cases hc : checkArm64PrologueStrSpill cc1_1
      (.str .W64 (.gpr 19#5) (.Offset .sp 16#64)) initTpPrefixSt2 with
  | none => rw [hc] at h; cases h
  | some p =>
      rcases p with ⟨off, st⟩
      rw [hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, arm64StepStateEq_eq h.2]

private theorem initTp_decoded_at (pl : LinkPlacement) (off : Nat) (insn : _root_.Arm64.Instr)
    (hAl : off % 4 = 0) (hBnd : off + 4 ≤ 144)
    (hNoRel : relocSiteAt init_tpAtom.relocs off = none)
    (hDec : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes off) = some insn)
    (hNotSvc : insn = .system false 0#16 → word32OfBytesLE init_tpAtom.bytes off = AtomSep.svc0InstrWord) :
    CodeAtomLoaded init_tpAtom pl ⊢ arm64DecodedAt (pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 off) insn :=
  codeAtomLoaded_decoded hAl (by rw [initTp_bytes_len]; exact hBnd) hNoRel (by decide) hDec hNotSvc

private theorem initTp_dec_0 : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 0) =
    some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))) := by decide +kernel
private theorem initTp_dec_4 : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 4) =
    some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) := by decide +kernel
private theorem initTp_dec_8 : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 8) =
    some (.str .W64 (.gpr 19#5) (.Offset .sp 16#64)) := by decide +kernel
private theorem initTp_dec_1c : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 0x1c) =
    some (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) := by decide +kernel
private theorem initTp_dec_20 : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 0x20) =
    some (.bCond .LT 0x68#64) := by decide +kernel
private theorem initTp_dec_24 : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 0x24) =
    some (.bCond .NE 0x10#64) := by decide +kernel
private theorem initTp_dec_7c : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 0x7c) =
    some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64)) := by decide +kernel
private theorem initTp_dec_80 : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 0x80) =
    some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)) := by decide +kernel
private theorem initTp_dec_84 : _root_.Arm64.decode (word32OfBytesLE init_tpAtom.bytes 0x84) =
    some (.ret (.gpr 30#5)) := by decide +kernel

public section

/-- V4 lowering of `init_tpAtom` prefix `+0x00 .. +0x14` (6 instructions), discharging `tpidrOwn`
    cleanly via `reaches_elim_tpidr_discarded` so callers can frame `tpidrOwn .full oldTp`. -/
theorem init_tp_prefix_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 32 ≤ cap) :
    Reaches onExit (pl.atomAddr init_tpAtom.id)
      (CodeAtomLoaded init_tpAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit rb.x0 8)
      (fun pc' =>
        ⌜pc' = pl.atomAddr init_tpAtom.id + 0x18#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreserved { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := rb1.x29 } rb1 ∧
           rb1.x0 = rb.x0 + 0xc8#64⌝ ∗
          regsOwn rb1 ∗
          StackBelow (rb.sp - 32#64) (cap - 32) ∗
          ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
          ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
          ptsToUninit (rb.sp - 8#64) 8 ∗
          ptsTo rb.x0 .full (leBytes64 rb.x0)) := by
  let base := pl.atomAddr init_tpAtom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x18#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜CalleeSavedPreserved { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := rb1.x29 } rb1 ∧
       rb1.x0 = rb.x0 + 0xc8#64⌝ ∗
      regsOwn rb1 ∗
      StackBelow (rb.sp - 32#64) (cap - 32) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
      ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
      ptsToUninit (rb.sp - 8#64) 8 ∗
      ptsTo rb.x0 .full (leBytes64 rb.x0)
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ CodeAtomLoaded init_tpAtom pl
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  let insn0 : _root_.Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))
  let insn1 : _root_.Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
  let insn2 : _root_.Arm64.Instr := .str .W64 (.gpr 19#5) (.Offset .sp 16#64)
  have hCode0 : ctxEff ⊢ arm64DecodedAt base insn0 := by
    have h0 : base + BitVec.ofNat 64 0 = base := by simp
    rw [← h0]
    exact Entails.trans (sepConj_elim_right _ _)
      (initTp_decoded_at pl 0 insn0 (by decide) (by decide) (by decide +kernel) initTp_dec_0 (by decide))
  have hCode1 : ctxEff ⊢ arm64DecodedAt (base + 4#64) insn1 :=
    Entails.trans (sepConj_elim_right _ _)
      (initTp_decoded_at pl 4 insn1 (by decide) (by decide) (by decide +kernel) initTp_dec_4 (by decide))
  have hCode2 : ctxEff ⊢ arm64DecodedAt (base + 8#64) insn2 :=
    Entails.trans (sepConj_elim_right _ _)
      (initTp_decoded_at pl 8 insn2 (by decide) (by decide) (by decide +kernel) initTp_dec_8 (by decide))
  have hChk0 : checkArm64PrologueStpSpill cc1_1 insn0 initTpPrefixSt0 = some (-32, initTpPrefixSt1) :=
    initTp_chk0
  have hChk1 : checkSpAllocaAddrInsn cc1_1 (-32) insn1 initTpPrefixSt1 [.pure (.allocaAddr 0 0) []] =
      some initTpPrefixSt2 :=
    initTp_chk1
  have hChk2 : checkArm64PrologueStrSpill cc1_1 insn2 initTpPrefixSt2 = some (-16, initTpPrefixSt3) :=
    initTp_chk2
  -- Split `StackBelow rb.sp cap` into `StackBelow (rb.sp - 32) (cap - 32)` + four 8-byte slots
  have hStackSplit :
      StackBelow rb.sp cap ⊢
        ⌜32 ≤ rb.sp.toNat⌝ ∗
        StackBelow (rb.sp - 32#64) (cap - 32) ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-32)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-24)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
        ptsToUninit (rb.sp - 8#64) 8 := by
    have h1 := stackBelow_alloc (sp := rb.sp) (cap := cap) (frame := 32) hcap
    have hi32 : intToBv64 (-32) = (-32#64 : BitVec 64) := rfl
    have hi24 : intToBv64 (-24) = (-24#64 : BitVec 64) := rfl
    have hi16 : intToBv64 (-16) = (-16#64 : BitVec 64) := rfl
    have h32 : rb.sp + intToBv64 (-32) = rb.sp - 32#64 := by rw [hi32, BitVec.sub_eq_add_neg]
    have h24 : rb.sp + intToBv64 (-24) = (rb.sp - 32#64) + 8#64 := by
      rw [hi24, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h16 : rb.sp + intToBv64 (-16) = (rb.sp - 32#64) + 16#64 := by
      rw [hi16, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h8 : rb.sp - 8#64 = (rb.sp - 32#64) + 24#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [h32, h24, h16, h8]
    refine Entails.trans h1 ?_
    refine pure_sepConj_elim_left fun h32Le => ?_
    refine pure_sepConj_intro_left h32Le ?_
    have hSp1 : ptsToUninit (rb.sp - 32#64) 32 =
        (ptsToUninit (rb.sp - 32#64) 8 ∗ ptsToUninit ((rb.sp - 32#64) + 8#64) 24) :=
      ptsToUninit_split (rb.sp - 32#64) 8 24 (by omega)
    have hSp2 : ptsToUninit ((rb.sp - 32#64) + 8#64) 24 =
        (ptsToUninit ((rb.sp - 32#64) + 8#64) 8 ∗ ptsToUninit ((rb.sp - 32#64) + 16#64) 16) := by
      have heq : ((rb.sp - 32#64) + 8#64) + 8#64 = (rb.sp - 32#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [← heq]; exact ptsToUninit_split _ 8 16 (by omega)
    have hSp3 : ptsToUninit ((rb.sp - 32#64) + 16#64) 16 =
        (ptsToUninit ((rb.sp - 32#64) + 16#64) 8 ∗ ptsToUninit ((rb.sp - 32#64) + 24#64) 8) := by
      have heq : ((rb.sp - 32#64) + 16#64) + 8#64 = (rb.sp - 32#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
      rw [← heq]; exact ptsToUninit_split _ 8 8 (by omega)
    rw [hSp1, hSp2, hSp3]
    refine sepConj_mono (Entails.refl _) (sepConj_mono (sepOr_intro_left _ _)
      (sepConj_mono (sepOr_intro_left _ _) (sepConj_mono (sepOr_intro_left _ _) (Entails.refl _))))
  refine Entails.trans
    (Q := (effErased ∗ CodeAtomLoaded init_tpAtom pl) ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
      StackBelow rb.sp cap ∗ ptsToUninit rb.x0 8)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hStackSplit))) ?_
  refine Entails.trans
    (Q := ⌜32 ≤ rb.sp.toNat⌝ ∗
      (ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
        StackBelow (rb.sp - 32#64) (cap - 32) ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-32)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-24)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
        ptsToUninit (rb.sp - 8#64) 8 ∗
        ptsToUninit rb.x0 8))
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine pure_sepConj_elim_left fun hSp32 => ?_
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => rb.sp - 32#64 }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let env0 : List Val := [.int .w64 rb.x0]
  have hSavedTy : ∀ l : Arm64Loc, (fs0.savedPreserved l).ty = l.ty := fun l => Arm64Loc.readLoc_ty s0 l
  have hL1Ctx0 : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff := by
    unfold l1Ctx
    refine Entails.trans (by sep_perm : ctxEff ⊢ ctxEff ∗ emp) ?_
    exact sepConj_mono (SepPersistent.persistent (P := ctxEff)) (Entails.refl emp)
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt0.spOffset }
        initTpPrefixSt0.locMap initTpPrefixSt0.savedMap initTpPrefixSt0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) =
        (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc1_1
        { fs0 with spOffset := initTpPrefixSt0.spOffset } initTpPrefixSt0.retState s0 := by
      unfold retAddrRes
      simp only [initTpPrefixSt0, cc1_1, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hPres : emp ⊢ PreservedMap.interp arm64L0Machine
        { fs0 with spOffset := initTpPrefixSt0.spOffset } initTpPrefixSt0.savedMap s0 := by
      have hAll : initTpPrefixSt0.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc1_1 := rfl
      rw [hAll]
      exact PreservedMap.of_preservedMatch arm64L0Machine cc1_1
        { fs0 with spOffset := initTpPrefixSt0.spOffset } s0 (fun _ _ _ => rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        initTpPrefixSt0.locMap env0 s0 := by
      intro l v hLook
      simp only [initTpPrefixSt0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 0) = .int .w64 (MachineRegs.ofState s0).x0 := rfl
        rw [hx, hRb0]; rfl
      · cases hLook
    have hSpEq : s0.sp = rb.sp + intToBv64 0 := by rw [hSp0]; simp [intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono hPres hRet))
  -- Step `+0x00`: `stp x29, x30, [sp, #-0x20]!`
  have hSpAl0 : (s0.sp &&& 0xf#64) == 0#64 := by
    rw [hSp0, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change rb.sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact hsp
  have hStep0 := checkArm64PrologueStpSpill_sound .erased ctxEff cfg0 cc1_1
    (fun out _ => onExit out) base insn0 initTpPrefixSt0 initTpPrefixSt1 (-32) fs0 env0 [] s0 hChk0 hSpAl0
  let F0 := l1Ctx arm64L0Machine .erased ctxEff ∗
    StackBelow (rb.sp - 32#64) (cap - 32) ∗
    wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
    ptsToUninit (rb.sp - 8#64) 8 ∗ ptsToUninit rb.x0 8
  have hStep0F :
      (ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
        StackBelow (rb.sp - 32#64) (cap - 32) ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-32)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-24)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
        ptsToUninit (rb.sp - 8#64) 8 ∗ ptsToUninit rb.x0 8) ⊢
      arm64L0Machine.wpAtEffAt (fun out _ => onExit out) base (base + 4#64)
        ((∃ₛ s1, ∃ₛ tr1, L1StepRel arm64L0Machine .erased cfg0 cc1_1
            { fs0 with spOffset := initTpPrefixSt1.spOffset }
            initTpPrefixSt1.locMap initTpPrefixSt1.savedMap initTpPrefixSt1.retState env0 tr1 s1) ∗ F0) := by
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine F0 hStep0)
    have hPrep : ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt base insn0 ∗
        l1Ctx arm64L0Machine .erased ctxEff := by
      refine Entails.trans hL1Ctx0 (Entails.trans (l1Ctx_dup_local ctxEff)
        (sepConj_mono (Entails.refl _) ?_))
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode0)) (by sep_perm))
    have h24eq : (-32 : Int) + 8 = -24 := rfl
    dsimp only [F0, fs0]
    rw [h24eq]
    refine Entails.trans (sepConj_mono hPrep (sepConj_mono hEntryRel (Entails.refl _))) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _ ∗ _ ∗ _) ∗ _)
    sep_perm
  refine L0Machine.wpAtEffAt_bind arm64L0Machine hStep0F ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s1 => sepExists_elim fun tr1 => ?_
  -- Step `+0x04`: `mov x29, sp`
  let k1 : List Val → SepProp := fun env1 => ⌜env1 = .int .w64 (rb.sp - 32#64) :: env0⌝
  have hWp1 : emp ⊢ wpOps arm64V4Arch .erased envCtx0 cfg0 fs0.ab (fun out _ => onExit out)
      [.pure (.allocaAddr 0 0) []] env0 k1 := by
    wp_erased_pure
    simp only [wpOps, k1, fs0]
    exact pure_intro trivial
  have hAb0 : fs0.ab 0 = fs0.entrySp + intToBv64 (-32) := by
    dsimp only [fs0]; unfold intToBv64; bv_omega
  have hStep1 := checkSpAllocaAddrInsn_sound .erased ctxEff cc1_1 (-32) (base + 4#64) insn1
    initTpPrefixSt1 initTpPrefixSt2 [.pure (.allocaAddr 0 0) []] hChk1
    envCtx0 cfg0 fs0 (fun out _ => onExit out) env0 tr1 s1 k1 hAb0
  have h48 : (base + 4#64) + 4#64 = base + 8#64 := by bv_omega
  have hStep1F :
      (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt1.spOffset }
          initTpPrefixSt1.locMap initTpPrefixSt1.savedMap initTpPrefixSt1.retState env0 tr1 s1 ∗ F0) ⊢
      arm64L0Machine.wpAtEffAt (fun out _ => onExit out) (base + 4#64) (base + 8#64)
        ((∃ₛ s2, ∃ₛ env1, ∃ₛ tr2,
            L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt2.spOffset }
              initTpPrefixSt2.locMap initTpPrefixSt2.savedMap initTpPrefixSt2.retState env1 tr2 s2 ∗
            k1 env1) ∗ F0) := by
    rw [← h48]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine F0 hStep1)
    have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 4#64) insn1 ∗
        l1Ctx arm64L0Machine .erased ctxEff := by
      refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode1)) (by sep_perm))
    dsimp only [F0]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPrep)) ?_
    refine Entails.trans
      (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 4#64) insn1 ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt1.spOffset }
            initTpPrefixSt1.locMap initTpPrefixSt1.savedMap initTpPrefixSt1.retState env0 tr1 s1 ∗ emp) ∗
        (l1Ctx arm64L0Machine .erased ctxEff ∗ StackBelow (rb.sp - 32#64) (cap - 32) ∗
          wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
          ptsToUninit (rb.sp - 8#64) 8 ∗ ptsToUninit rb.x0 8))
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ hWp1))))
  refine L0Machine.wpAtEffAt_bind arm64L0Machine hStep1F ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s2 => sepExists_elim fun env1 => sepExists_elim fun tr2 => ?_
  dsimp only [k1]
  refine Entails.trans
    (Q := ⌜env1 = .int .w64 (rb.sp - 32#64) :: env0⌝ ∗
      (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt2.spOffset }
        initTpPrefixSt2.locMap initTpPrefixSt2.savedMap initTpPrefixSt2.retState env1 tr2 s2 ∗ F0))
    (by sep_perm) (pure_sepConj_elim_left fun hEnv1 => ?_)
  subst hEnv1
  -- Extract 16-byte alignment of `s2.sp = rb.sp - 32#64`
  have hS2Sp :
      L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt2.spOffset }
        initTpPrefixSt2.locMap initTpPrefixSt2.savedMap initTpPrefixSt2.retState
        (.int .w64 (rb.sp - 32#64) :: env0) tr2 s2 ⊢
      ⌜(s2.sp &&& 0xf#64) == 0#64⌝ ∗
      L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt2.spOffset }
        initTpPrefixSt2.locMap initTpPrefixSt2.savedMap initTpPrefixSt2.retState
        (.int .w64 (rb.sp - 32#64) :: env0) tr2 s2 := by
    unfold L1StepRel
    refine pure_sepConj_elim_left fun hPure => ?_
    have hSp2 : s2.sp = rb.sp + intToBv64 (-32) := hPure.2.1
    have hAl2 : (s2.sp &&& 0xf#64) == 0#64 := by
      rw [hSp2, beq_iff_eq]
      have hSub : rb.sp + intToBv64 (-32) = rb.sp - 32#64 := by unfold intToBv64; bv_omega
      rw [hSub]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change (rb.sp - 32#64).toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      have hle : 32#64 ≤ rb.sp := BitVec.le_def.mpr hSp32
      rw [BitVec.toNat_sub_of_le hle]
      change (rb.sp.toNat - 32) % 16 = 0
      omega
    exact pure_sepConj_intro_left hAl2 (pure_sepConj_intro_left hPure (Entails.refl _))
  refine Entails.trans (sepConj_mono_left _ hS2Sp) ?_
  refine Entails.trans
    (Q := ⌜(s2.sp &&& 0xf#64) == 0#64⌝ ∗
      (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt2.spOffset }
        initTpPrefixSt2.locMap initTpPrefixSt2.savedMap initTpPrefixSt2.retState
        (.int .w64 (rb.sp - 32#64) :: env0) tr2 s2 ∗ F0))
    (by sep_perm) (pure_sepConj_elim_left fun hSpAl2 => ?_)
  -- Step `+0x08`: `str x19, [sp, #0x10]`
  let F2 := l1Ctx arm64L0Machine .erased ctxEff ∗
    StackBelow (rb.sp - 32#64) (cap - 32) ∗ ptsToUninit (rb.sp - 8#64) 8 ∗ ptsToUninit rb.x0 8
  have hStep2 := checkArm64PrologueStrSpill_sound .erased ctxEff cfg0 cc1_1
    (fun out _ => onExit out) (base + 8#64) insn2 initTpPrefixSt2 initTpPrefixSt3 (-16) fs0
    (.int .w64 (rb.sp - 32#64) :: env0) tr2 s2 hChk2 hSpAl2
  have h8c : (base + 8#64) + 4#64 = base + 0x0c#64 := by bv_omega
  have hStep2F :
      (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt2.spOffset }
          initTpPrefixSt2.locMap initTpPrefixSt2.savedMap initTpPrefixSt2.retState
          (.int .w64 (rb.sp - 32#64) :: env0) tr2 s2 ∗ F0) ⊢
      arm64L0Machine.wpAtEffAt (fun out _ => onExit out) (base + 8#64) (base + 0x0c#64)
        ((∃ₛ s3, ∃ₛ tr3, L1StepRel arm64L0Machine .erased cfg0 cc1_1
            { fs0 with spOffset := initTpPrefixSt3.spOffset }
            initTpPrefixSt3.locMap initTpPrefixSt3.savedMap initTpPrefixSt3.retState
            (.int .w64 (rb.sp - 32#64) :: env0) tr3 s3) ∗ F2) := by
    rw [← h8c]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine F2 hStep2)
    have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 8#64) insn2 ∗
        l1Ctx arm64L0Machine .erased ctxEff := by
      refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode2)) (by sep_perm))
    dsimp only [F0, F2, fs0]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPrep)) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _ ∗ _) ∗ _)
    sep_perm
  refine L0Machine.wpAtEffAt_bind arm64L0Machine hStep2F ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s3 => sepExists_elim fun tr3 => ?_
  -- Step `+0x0c .. +0x14` (3 insns) via `checkMuslSeg_sound`
  let env2 : List Val := .int .w64 (rb.sp - 32#64) :: env0
  let kEnd : List Val → SepProp := fun env' =>
    ⌜envGet env' 0 = .int .w64 (rb.x0 + 0xc8#64) ∧ envGet env' 2 = .int .w64 rb.x0⌝ ∗
    StackBelow (rb.sp - 32#64) (cap - 32) ∗
    ptsToUninit (rb.sp - 8#64) 8 ∗
    ptsTo rb.x0 .full (leBytes64 rb.x0)
  have hWpTail :
      (StackBelow (rb.sp - 32#64) (cap - 32) ∗ ptsToUninit (rb.sp - 8#64) 8 ∗ ptsToUninit rb.x0 8) ⊢
      wpOps arm64V4Arch .erased envCtx0 cfg0 fs0.ab (fun out _ => onExit out)
        initTpPrefixTailOps env2 kEnd := by
    dsimp only [initTpPrefixTailOps, env2, env0]
    wp_erased_pure
    rw [BitVec.zero_or]
    wp_erased_store
    simp only [wpOps, kEnd, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    refine pure_sepConj_intro_left ⟨trivial, trivial⟩ ?_
    sep_perm
  have hSeg := checkMuslSeg_sound (atom := init_tpAtom) (pl := pl)
    (ctx := CodeAtomLoaded init_tpAtom pl) (cc := cc1_1) (hints := initTpPrefixHints)
    (onExit := onExit) (envCtx := envCtx0) (tp := tp) (fs := fs0) (k := kEnd)
    (cont := fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp)
    (by decide) (Entails.refl _)
    (by intro d hd; simp [initTpPrefixHints] at hd)
    (by intro d _ hd; simp [initTpPrefixHints] at hd)
    initTpPrefixTailSteps 0x0c initTpPrefixSt3 initTpPrefixStEnd initTpPrefixTailOps env2 tr3 s3
    initTp_prefix_tail_cert (fun s4 env4 tr4 => by
      have hOff18 : (0x0c : Nat) + 4 * initTpPrefixTailSteps.length = 0x18 := rfl
      rw [hOff18]
      refine Entails.trans ?_ (L0Machine.wpAtEff_refl arm64L0Machine)
      dsimp only [kEnd, L1StepRel, finalPost]
      refine Entails.trans
        (Q := ⌜envGet env4 0 = .int .w64 (rb.x0 + 0xc8#64) ∧ envGet env4 2 = .int .w64 rb.x0⌝ ∗
          ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            initTpPrefixStEnd.locMap env4 s4 ∧
            s4.sp = rb.sp + intToBv64 (-32) ∧ s4.tpidrEl0 = tp⌝ ∗
          (regsOwn (MachineRegs.ofState s4) ∗ tpidrOwn .discarded s4.tpidrEl0) ∗
          PreservedMap.interp arm64L0Machine { fs0 with spOffset := -32 } initTpSpilled s4 ∗
          retAddrRes arm64L0Machine cc1_1 { fs0 with spOffset := -32 } (.spilled (-24) .w64) s4 ∗
          StackBelow (rb.sp - 32#64) (cap - 32) ∗
          ptsToUninit (rb.sp - 8#64) 8 ∗ ptsTo rb.x0 .full (leBytes64 rb.x0) ∗
          (l1Ctx arm64L0Machine .erased ctxEff ∗ emp))
        (by
          change (l1Ctx arm64L0Machine .erased ctxEff ∗
            (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                initTpPrefixStEnd.locMap env4 s4 ∧
              s4.sp = rb.sp + intToBv64 (-32) ∧ s4.tpidrEl0 = tp⌝ ∗
              (regsOwn (MachineRegs.ofState s4) ∗ tpidrOwn .discarded s4.tpidrEl0) ∗ emp ∗
              PreservedMap.interp arm64L0Machine { fs0 with spOffset := -32 } initTpSpilled s4 ∗
              retAddrRes arm64L0Machine cc1_1 { fs0 with spOffset := -32 } (.spilled (-24) .w64) s4) ∗
            (⌜envGet env4 0 = .int .w64 (rb.x0 + 0xc8#64) ∧ envGet env4 2 = .int .w64 rb.x0⌝ ∗
              StackBelow (rb.sp - 32#64) (cap - 32) ∗
              ptsToUninit (rb.sp - 8#64) 8 ∗ ptsTo rb.x0 .full (leBytes64 rb.x0))) ⊢ _
          sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hE0, hE2⟩ =>
        pure_sepConj_elim_left fun ⟨hM4, hSp4, hTp4⟩ => ?_
      have hX0 : (MachineRegs.ofState s4).x0 = rb.x0 + 0xc8#64 := by
        have hm := hM4 (.x 0) 0 rfl
        rw [hE0] at hm
        change Val.int .w64 (MachineRegs.ofState s4).x0 = Val.int .w64 (rb.x0 + 0xc8#64) at hm
        injection hm with _ hv
      have hX19 : (MachineRegs.ofState s4).x19 = rb.x0 := by
        have hm := hM4 (.x 19) 2 rfl
        rw [hE2] at hm
        change Val.int .w64 (MachineRegs.ofState s4).x19 = Val.int .w64 rb.x0 at hm
        injection hm with _ hv
      have hSp4' : (MachineRegs.ofState s4).sp = rb.sp - 32#64 := by
        change s4.sp = rb.sp - 32#64; rw [hSp4]; unfold intToBv64; bv_omega
      have hRetEq : retAddrRes arm64L0Machine cc1_1 { fs0 with spOffset := -32 } (.spilled (-24) .w64) s4 =
          ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) := by
        unfold retAddrRes
        simp only [fs0, Val.encodeLE]
        have h24 : rb.sp + intToBv64 (-24) = rb.sp - 24#64 := by unfold intToBv64; bv_omega
        rw [h24]; rfl
      have hPresElim := savedMap_interp_initTpSpilled_elim fs0 s4 rb rfl (fun l => by
        dsimp only [fs0]
        rw [← Arm64Loc.readMachineRegs_ofState s0, ← Arm64Loc.readMachineRegs_ofState,
          hRb0, arm64ApplyRegs_ofState])
      rw [hRetEq, hTp4]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPresElim)) ?_
      refine Entails.trans
        (Q := ⌜(MachineRegs.ofState s4).x20 = rb.x20 ∧ (MachineRegs.ofState s4).x21 = rb.x21 ∧
          (MachineRegs.ofState s4).x22 = rb.x22 ∧ (MachineRegs.ofState s4).x23 = rb.x23 ∧
          (MachineRegs.ofState s4).x24 = rb.x24 ∧ (MachineRegs.ofState s4).x25 = rb.x25 ∧
          (MachineRegs.ofState s4).x26 = rb.x26 ∧ (MachineRegs.ofState s4).x27 = rb.x27 ∧
          (MachineRegs.ofState s4).x28 = rb.x28 ∧
          (MachineRegs.ofState s4).simd.v8 = rb.simd.v8 ∧ (MachineRegs.ofState s4).simd.v9 = rb.simd.v9 ∧
          (MachineRegs.ofState s4).simd.v10 = rb.simd.v10 ∧ (MachineRegs.ofState s4).simd.v11 = rb.simd.v11 ∧
          (MachineRegs.ofState s4).simd.v12 = rb.simd.v12 ∧ (MachineRegs.ofState s4).simd.v13 = rb.simd.v13 ∧
          (MachineRegs.ofState s4).simd.v14 = rb.simd.v14 ∧ (MachineRegs.ofState s4).simd.v15 = rb.simd.v15⌝ ∗
          (regsOwn (MachineRegs.ofState s4) ∗
            StackBelow (rb.sp - 32#64) (cap - 32) ∗
            ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
            ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
            ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
            ptsToUninit (rb.sp - 8#64) 8 ∗
            ptsTo rb.x0 .full (leBytes64 rb.x0)) ∗
          tpidrOwn .discarded tp ∗
          (l1Ctx arm64L0Machine .erased ctxEff ∗ emp))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (regsOwn (MachineRegs.ofState s4) ∗ StackBelow (rb.sp - 32#64) (cap - 32) ∗
          ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
          ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
          ptsToUninit (rb.sp - 8#64) 8 ∗ ptsTo rb.x0 .full (leBytes64 rb.x0)) ∗
        tpidrOwn .discarded tp) ?_
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s4))
      have hCs : CalleeSavedPreserved
          { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := (MachineRegs.ofState s4).x29 }
          (MachineRegs.ofState s4) :=
        ⟨hX19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, rfl, hSp4',
         congrArg (BitVec.truncate 64) hv8, congrArg (BitVec.truncate 64) hv9,
         congrArg (BitVec.truncate 64) hv10, congrArg (BitVec.truncate 64) hv11,
         congrArg (BitVec.truncate 64) hv12, congrArg (BitVec.truncate 64) hv13,
         congrArg (BitVec.truncate 64) hv14, congrArg (BitVec.truncate 64) hv15⟩
      exact pure_sepConj_intro_left ⟨hCs, hX0⟩ (Entails.refl _))
  dsimp only [F2]
  refine Entails.trans
    (Q := l1Ctx arm64L0Machine .erased ctxEff ∗
      L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := initTpPrefixSt3.spOffset }
        initTpPrefixSt3.locMap initTpPrefixSt3.savedMap initTpPrefixSt3.retState env2 tr3 s3 ∗
      (StackBelow (rb.sp - 32#64) (cap - 32) ∗ ptsToUninit (rb.sp - 8#64) 8 ∗ ptsToUninit rb.x0 8))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hWpTail)) ?_
  exact hSeg

/-- Direct `BL` call step for `init_tpAtom` offset `+0x18` (`bl __set_thread_area`), keeping
    `tpidrOwn .full` intact across the call with zero V1 `step_atom_*` usage. -/
theorem init_tp_call_set_thread_area_v4 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    {post : BitVec 64 → SepProp}
    (hCode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hCallee : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x18 (.sym "__set_thread_area" false)) ctx spec)
    (hCont : ∀ rbRet : MachineRegs,
      CalleeSavedPreserved { rb with x30 := pl.atomAddr init_tpAtom.id + 0x1c#64 } rbRet →
      Reaches onExit (pl.atomAddr init_tpAtom.id + 0x1c#64)
        (ctx ∗ regsOwn rbRet ∗ StackBelow rb.sp cap ∗
          spec.post { rb with x30 := pl.atomAddr init_tpAtom.id + 0x1c#64 } rbRet ∗ R)
        post) :
    Reaches onExit (pl.atomAddr init_tpAtom.id + 0x18#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre { rb with x30 := pl.atomAddr init_tpAtom.id + 0x1c#64 } ∗ R)
      post := by
  let pc := pl.atomAddr init_tpAtom.id + 0x18#64
  let retPc := pl.atomAddr init_tpAtom.id + 0x1c#64
  have hRetPc : pc + 4#64 = retPc := by dsimp only [pc, retPc]; bv_omega
  let r : RelocSite := { offset := 0x18, kind := .call26, target := .sym "__set_thread_area" false, addend := 0 }
  have hExtract : ctx ⊢ (ctx ∗ CodeAtomLoaded init_tpAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono (Entails.refl _) hCode)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded init_tpAtom pl ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := retPc } ∗ R))
    (Entails.trans (sepConj_mono_left _ hExtract) (by sep_perm)) ?_
  refine Reaches.mono_pre
    (sepConj_mono_left _ (codeAtomLoaded_word_singleReloc (atom := init_tpAtom) (pl := pl)
      (off := 0x18) (r := r) (by decide) (by decide +kernel) (by decide +kernel))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun wElf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hSingle, hPcAl⟩ => ?_
  have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
  have hOfInt0 : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [singleRelocRealizesWord, r, LinkPlacement.isUndefWeakTarget,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq,
    LinkPlacement.resolveTarget, hOfInt0, BitVec.add_zero] at hSingleComp
  rcases hSingleComp with ⟨hRange, hWElfEq⟩
  let dest := pl.callTarget init_tpAtom.id 0x18 (.sym "__set_thread_area" false)
  have hDestEq : (pl.veneerAt init_tpAtom.id 0x18).getD (pl.targetBase (.sym "__set_thread_area" false)) = dest := rfl
  rw [hDestEq] at hRange hWElfEq
  have hDec : _root_.Arm64.decode wElf = some (.bl (dest - pc)) := by
    rw [hWElfEq]
    exact decode_branchWord_bl (by decide) hRange
  have hStepBl :
      Reaches onExit pc
        (codeAt pc (leBytes32 wElf) ∗ regsOwn rb)
        (fun pc' => ⌜pc' = dest⌝ ∗ regsOwn { rb with x30 := retPc }) := by
    have hEval : evalPureInstr? pc (.bl (dest - pc)) rb = some (dest, { rb with x30 := retPc }) := by
      rw [evalPureInstr?_bl]
      have hPcD : pc + (dest - pc) = dest := by bv_omega
      rw [hPcD, hRetPc]
      rfl
    exact Reaches.step_evalPureInstr hPcAl hDec hEval
  let F := ctx ∗ ctx ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := retPc } ∗ R
  refine Reaches.mono_pre
    (P' := (codeAt pc (leBytes32 wElf) ∗ regsOwn rb) ∗ F)
    (by
      dsimp only [F]
      have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hDup)) (by sep_perm)) ?_
  refine Reaches.bind (Reaches.frame (R := F) hStepBl) fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = dest⌝ ∗
      ((ctx ∗ regsOwn { rb with x30 := retPc } ∗ StackBelow rb.sp cap ∗
        spec.pre { rb with x30 := retPc }) ∗ (ctx ∗ R)))
    (by dsimp only [F]; sep_perm) ?_
  refine Reaches.pure_left fun hPc1 => ?_
  subst hPc1
  have hCall := AbiCallOk.def_iff.mp hCallee { rb with x30 := retPc } cap hsp hcap
  refine Reaches.bind (Reaches.frame (R := ctx ∗ R) hCall) fun pc2 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc2 = retPc⌝ ∗
      (∃ₛ rbRet, ⌜CalleeSavedPreserved { rb with x30 := retPc } rbRet⌝ ∗
        regsOwn rbRet ∗ StackBelow rb.sp cap ∗
        spec.post { rb with x30 := retPc } rbRet) ∗ (ctx ∗ R))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hPc2 => ?_
  subst hPc2
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rbRet => ?_
  refine Reaches.mono_pre
    (P' := ⌜CalleeSavedPreserved { rb with x30 := retPc } rbRet⌝ ∗
      (ctx ∗ regsOwn rbRet ∗ StackBelow rb.sp cap ∗
        spec.post { rb with x30 := retPc } rbRet ∗ R))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hCs => ?_
  exact hCont rbRet hCs

/-- V4 lowering of `init_tpAtom` suffix `+0x1c .. +0x84` (27 instructions: `cmp w0, #0`, `b.lt`,
    `b.ne`, `init_tp_libc_ops` at `+0x28..+0x30`, `init_tp_tail_ops` at `+0x34..+0x78` including
    `SYS_set_tid_address`, epilogue `ldr x19`/`ldp x29, x30`, and `ret`), running under persistent
    `tpidrOwn .discarded tp`. -/
theorem init_tp_suffix_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx P Q : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (tp : BitVec 64) (rb rbMid : MachineRegs) (cap : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 32 ≤ cap)
    (hSp32 : 32 ≤ rb.sp.toNat)
    (hCsMid : CalleeSavedPreserved { rb with sp := rb.sp - 32#64, x19 := rb.x0, x29 := rbMid.x29 } rbMid)
    (hX0Zero : rbMid.x0 = 0#64)
    (hLibc0 : envCtx.symAddr 2 = pl.symAddr "__libc")
    (hLock : envCtx.symAddr 3 = pl.symAddr "__thread_list_lock")
    (hSysinfo : envCtx.symAddr 4 = pl.symAddr "__sysinfo")
    (hLibc56 : envCtx.symAddr 5 = pl.symAddr "__libc" + 56#64)
    (hSvc : ∀ spec, envCtx.calls 6 3 spec →
      ∀ (pc0 : BitVec 64) (rbS : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rbS ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([Arm64Loc.x8, Arm64Loc.x0].map (Arm64Loc.readMachineRegs rbS)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rbS with x0 := r } ∗
              spec.post ([Arm64Loc.x8, Arm64Loc.x0].map (Arm64Loc.readMachineRegs rbS)) [.int .w64 r]))
    (hWp : P ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } (fun _ => rb.sp - 32#64)
        (fun out _ => onExit out) init_tp_libc_ops [.int .w64 rb.x0]
        (fun env1 =>
          ⌜envGet env1 10 = .int .w64 rb.x0⌝ ∗
          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } (fun _ => rb.sp - 32#64)
            (fun out _ => onExit out) init_tp_tail_ops [.int .w64 rb.x0]
            (fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q))) :
    Reaches onExit (pl.atomAddr init_tpAtom.id + 0x1c#64)
      (ctx ∗ regsOwn rbMid ∗ tpidrOwn .discarded tp ∗
        StackBelow (rb.sp - 32#64) (cap - 32) ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
        ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 8#64) 8 ∗ P)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb rb' ∧ rb'.x0 = 0#64⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ Q) := by
  let base := pl.atomAddr init_tpAtom.id
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ ctx
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  have hCodeEff : ctxEff ⊢ CodeAtomLoaded init_tpAtom pl :=
    Entails.trans (sepConj_elim_right _ _) hCode
  obtain ⟨sMid, hRbMid, hTpMid, hSpMid⟩ := mk_initial_state rbMid tp
  let rbSaved : MachineRegs := { rb with simd := rbMid.simd }
  let sSaved : _root_.Arm64.State :=
    arm64ApplyRegs rbSaved { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  have hSavedRb : MachineRegs.ofState sSaved = rbSaved := arm64ApplyRegs_ofState rbSaved _
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc sSaved l, ab := fun _ => rb.sp - 32#64 }
  have hSavedTy : ∀ l : Arm64Loc, (fs0.savedPreserved l).ty = l.ty :=
    fun l => Arm64Loc.readLoc_ty sSaved l
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  -- Helper `dataRefs` and `svcCalls` discharges for `checkMuslSeg_sound`
  have hDataRefs : ∀ desc ∈ initTpHints.dataRefs,
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
    intro desc hd
    simp only [initTpHints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hLibc0]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hLock]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSysinfo]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hLibc56]
  have hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ initTpHints.svcCalls → desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rbS : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rbS ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rbS)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rbS with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rbS)) [.int .w64 r]) := by
    intro desc spec hd _ hCall pc0 rbS tp0 hAl
    simp only [initTpHints, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact hSvc spec hCall pc0 rbS tp0 hAl
  -- Initial `L1StepRel` at `+0x1c` (`x0 = 0`, `x19 = rb.x0`, `spOff = -32`, `initTpSpilled`)
  let st1c : Arm64StepState := initTpSt1c
  let env1c : List Val := [.int .w64 0#64, .int .w64 rb.x0]
  have hEntryRel :
      (regsOwn rbMid ∗ tpidrOwn .discarded tp ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
        ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19)) ⊢
      L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset st1c.spOffset)
        st1c.locMap st1c.savedMap st1c.retState env1c [] sMid := by
    unfold L1StepRel
    have hStOwn : (regsOwn rbMid ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn sMid := by
      change (regsOwn rbMid ∗ tpidrOwn .discarded tp) =
        (regsOwn (MachineRegs.ofState sMid) ∗ tpidrOwn .discarded sMid.tpidrEl0)
      rw [hRbMid, hTpMid]
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        st1c.locMap env1c sMid := by
      intro l v hLook
      simp only [st1c, initTpSt1c, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc sMid (.x 0) = .int .w64 (MachineRegs.ofState sMid).x0 := rfl
        rw [hx, hRbMid, hX0Zero]; rfl
      · split at hLook
        · rename_i heq; subst heq; cases hLook
          have hx : Arm64Loc.readLoc sMid (.x 19) = .int .w64 (MachineRegs.ofState sMid).x19 := rfl
          rw [hx, hRbMid, hCsMid.x19_eq]; rfl
        · cases hLook
    have hSpEq : sMid.sp = (fs0.withSpOffset st1c.spOffset).currentSp := by
      dsimp only [FrameState.withSpOffset, FrameState.currentSp, fs0, st1c, initTpSt1c]
      rw [hSpMid, hCsMid.sp_eq]
      have hi32 : intToBv64 (-32) = (-32#64 : BitVec 64) := rfl
      rw [hi32, BitVec.sub_eq_add_neg]
    have hRetEq : retAddrRes arm64L0Machine cc1_1 (fs0.withSpOffset (-32))
        (.spilled (-24) .w64) sMid = ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) := by
      unfold retAddrRes
      simp only [FrameState.withSpOffset, fs0, Val.encodeLE]
      have h24 : rb.sp + intToBv64 (-24) = rb.sp - 24#64 := by
        have hi24 : intToBv64 (-24) = (-24#64 : BitVec 64) := rfl
        rw [hi24, BitVec.sub_eq_add_neg]
      rw [h24]; rfl
    have hPresIntro := savedMap_interp_initTpSpilled_intro fs0 sMid rbSaved rfl
      (fun l => by dsimp only [fs0, sSaved]; rw [hTpMid])
      (by rw [hRbMid]; exact hCsMid.x20_eq) (by rw [hRbMid]; exact hCsMid.x21_eq)
      (by rw [hRbMid]; exact hCsMid.x22_eq) (by rw [hRbMid]; exact hCsMid.x23_eq)
      (by rw [hRbMid]; exact hCsMid.x24_eq) (by rw [hRbMid]; exact hCsMid.x25_eq)
      (by rw [hRbMid]; exact hCsMid.x26_eq) (by rw [hRbMid]; exact hCsMid.x27_eq)
      (by rw [hRbMid]; exact hCsMid.x28_eq)
      (by rw [hRbMid]) (by rw [hRbMid]) (by rw [hRbMid]) (by rw [hRbMid])
      (by rw [hRbMid]) (by rw [hRbMid]) (by rw [hRbMid]) (by rw [hRbMid])
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTpMid⟩ ?_
    dsimp only [st1c, initTpSt1c]
    rw [← hStOwn, hRetEq]
    change _ ⊢ (_ ∗ emp ∗ PreservedMap.interp arm64L0Machine { fs0 with spOffset := -32 } initTpSpilled sMid ∗ _)
    refine Entails.trans (by sep_perm :
      (regsOwn rbMid ∗ tpidrOwn .discarded tp ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
        ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19)) ⊢
      (regsOwn rbMid ∗ tpidrOwn .discarded tp) ∗ emp ∗
        (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19) ∗
         ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29)) ∗
        ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30)) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono hPresIntro (Entails.refl _)))
  -- Step `+0x1c` (`cmp w0, #0`), `+0x20` (`b.lt 0x88`), `+0x24` (`b.ne 0x34`)
  let insn1c : _root_.Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false
  let insn20 : _root_.Arm64.Instr := .bCond .LT 0x68#64
  let insn24 : _root_.Arm64.Instr := .bCond .NE 0x10#64
  let insn7c : _root_.Arm64.Instr := .ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64)
  let insn80 : _root_.Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
  let insn84 : _root_.Arm64.Instr := .ret (.gpr 30#5)
  have hCode1c : ctxEff ⊢ arm64DecodedAt (base + 0x1c#64) insn1c :=
    Entails.trans hCodeEff (initTp_decoded_at pl 0x1c insn1c (by decide) (by decide) (by decide +kernel) initTp_dec_1c (by decide))
  have hCode20 : ctxEff ⊢ arm64DecodedAt (base + 0x20#64) insn20 :=
    Entails.trans hCodeEff (initTp_decoded_at pl 0x20 insn20 (by decide) (by decide) (by decide +kernel) initTp_dec_20 (by decide))
  have hCode24 : ctxEff ⊢ arm64DecodedAt (base + 0x24#64) insn24 :=
    Entails.trans hCodeEff (initTp_decoded_at pl 0x24 insn24 (by decide) (by decide) (by decide +kernel) initTp_dec_24 (by decide))
  have hCode7c : ctxEff ⊢ arm64DecodedAt (base + 0x7c#64) insn7c :=
    Entails.trans hCodeEff (initTp_decoded_at pl 0x7c insn7c (by decide) (by decide) (by decide +kernel) initTp_dec_7c (by decide))
  have hCode80 : ctxEff ⊢ arm64DecodedAt (base + 0x80#64) insn80 :=
    Entails.trans hCodeEff (initTp_decoded_at pl 0x80 insn80 (by decide) (by decide) (by decide +kernel) initTp_dec_80 (by decide))
  have hCode84 : ctxEff ⊢ arm64DecodedAt (base + 0x84#64) insn84 :=
    Entails.trans hCodeEff (initTp_decoded_at pl 0x84 insn84 (by decide) (by decide) (by decide +kernel) initTp_dec_84 (by decide))
  let ops1c : List Op := initTpOps1c
  let st20 : Arm64StepState := initTpSt20
  have hChk1c : checkArm64FlagsInsn .erased cc1_1 insn1c st1c ops1c = some st20 := initTp_chk1c
  let mcfg : MachCFG _root_.Arm64.Instr := initTpMcfg base
  let entryLocs : BlockId → LocMap Arm64Loc := initTpEntryLocs
  let blkSpOff : BlockId → Int := fun _ => -32
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun _ => initTpSpilled
  let blkRet : BlockId → SavedLocState := fun _ => .spilled (-24) .w64
  have hChk20 : checkArm64Term cc1_1 mcfg entryLocs blkSpOff blkSaved blkRet
      (base + 0x20#64) insn20 st20 [.pure .boolXor [3, 0]] (.condBr 0 0 [] 1 [10, 3]) = true :=
    initTp_chk20 base
  let st24 : Arm64StepState := initTpSt24
  have hChk24 : checkArm64Term cc1_1 mcfg entryLocs blkSpOff blkSaved blkRet
      (base + 0x24#64) insn24 st24 [.pure .boolNot [0]] (.condBr 0 2 [] 3 [2]) = true :=
    initTp_chk24 base
  let st80 : Arm64StepState := initTpSt80
  let st84 : Arm64StepState := initTpSt84
  have hChk7c : checkArm64EpilogueLdrReload cc1_1 insn7c initTpTailStEnd = some (-16, st80) :=
    initTp_chk7c
  have hChk80 : checkArm64EpilogueLdpReload cc1_1 insn80 st80 = some (-32, st84) :=
    initTp_chk80
  have hChk84 : checkArm64Term cc1_1 mcfg entryLocs blkSpOff blkSaved blkRet
      (base + 0x84#64) insn84 st84 [] (.ret [13]) = true :=
    initTp_chk84 base
  let finalCont : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreserved rb rb' ∧ rb'.x0 = 0#64⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ Q
  let StackRest := StackBelow (rb.sp - 32#64) (cap - 32) ∗ ptsToUninit (rb.sp - 8#64) 8
  have hL1RetFalse : ∀ {pc' : BitVec 64} {R : SepProp},
      L1RetRel arm64L0Machine .erased cfg0 cc1_1 fs0 (fun _ => ⌜False⌝) pc' ⊢ R := by
    intro pc' R
    unfold L1RetRel
    refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => ?_
    change (_ ∗ _ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ R
    refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
  -- Epilogue continuation from `+0x7c` (`initTpTailStEnd`) to `finalCont`
  have hFrom7c : ∀ (s7c : _root_.Arm64.State) (env7c : List Val) (tr7c : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpTailStEnd.spOffset)
          initTpTailStEnd.locMap initTpTailStEnd.savedMap initTpTailStEnd.retState env7c tr7c s7c ∗
        (⌜envGet env7c 13 = .int .w64 0#64⌝ ∗ Q ∗ StackRest)) ⊢
      WpAtEff (fun out _ => onExit out) (base + 0x7c#64) finalCont := by
    intro s7c env7c tr7c
    refine Entails.trans
      (Q := ⌜envGet env7c 13 = .int .w64 0#64⌝ ∗
        (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpTailStEnd.spOffset)
            initTpTailStEnd.locMap initTpTailStEnd.savedMap initTpTailStEnd.retState env7c tr7c s7c ∗
          (Q ∗ StackRest)))
      (by sep_perm) (pure_sepConj_elim_left fun hRet0 => ?_)
    -- Extract 16-byte alignment of `s7c.sp = rb.sp - 32#64`
    have hSpAl7c :
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpTailStEnd.spOffset)
          initTpTailStEnd.locMap initTpTailStEnd.savedMap initTpTailStEnd.retState env7c tr7c s7c ⊢
        ⌜(s7c.sp &&& 0xf#64) == 0#64⌝ ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpTailStEnd.spOffset)
          initTpTailStEnd.locMap initTpTailStEnd.savedMap initTpTailStEnd.retState env7c tr7c s7c := by
      unfold L1StepRel
      refine pure_sepConj_elim_left fun hP => ?_
      have hAl : (s7c.sp &&& 0xf#64) == 0#64 := by
        have hS : s7c.sp = rb.sp - 32#64 := by
          dsimp only [arm64L0Machine] at hP
          rw [hP.2.1]; dsimp only [FrameState.withSpOffset, FrameState.currentSp, fs0, initTpTailStEnd]
          unfold intToBv64; bv_omega
        rw [hS, beq_iff_eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        change (rb.sp - 32#64).toNat &&& (2 ^ 4 - 1) = 0
        rw [Nat.and_two_pow_sub_one_eq_mod]
        have hle : 32#64 ≤ rb.sp := BitVec.le_def.mpr hSp32
        rw [BitVec.toNat_sub_of_le hle]; change (rb.sp.toNat - 32) % 16 = 0; omega
      exact pure_sepConj_intro_left hAl (pure_sepConj_intro_left hP (Entails.refl _))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSpAl7c)) ?_
    refine Entails.trans
      (Q := ⌜(s7c.sp &&& 0xf#64) == 0#64⌝ ∗
        (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpTailStEnd.spOffset)
            initTpTailStEnd.locMap initTpTailStEnd.savedMap initTpTailStEnd.retState env7c tr7c s7c ∗
          (Q ∗ StackRest)))
      (by sep_perm)
      (pure_sepConj_elim_left fun hAl7c => ?_)
    -- `+0x7c`: `ldr x19, [sp, #0x10]`
    have hStep7c := checkArm64EpilogueLdrReload_sound .erased ctxEff cfg0 cc1_1
      (fun out _ => onExit out) (base + 0x7c#64) insn7c initTpTailStEnd st80 (-16) fs0
      env7c tr7c s7c hChk7c hAl7c hSavedTy
    have h7c80 : (base + 0x7c#64) + 4#64 = base + 0x80#64 := by bv_omega
    let F7c := l1Ctx arm64L0Machine .erased ctxEff ∗ Q ∗ StackRest
    have hStep7cF :
        (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpTailStEnd.spOffset)
            initTpTailStEnd.locMap initTpTailStEnd.savedMap initTpTailStEnd.retState env7c tr7c s7c ∗
          (Q ∗ StackRest)) ⊢
        arm64L0Machine.wpAtEffAt (fun out _ => onExit out) (base + 0x7c#64) (base + 0x80#64)
          ((∃ₛ s80, ∃ₛ tr80, ∃ₛ bs19, ⌜bs19.length = 8⌝ ∗
              L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st80.spOffset }
                st80.locMap st80.savedMap st80.retState env7c tr80 s80 ∗
              ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs19) ∗ F7c) := by
      rw [← h7c80]
      refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine F7c hStep7c)
      have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
          l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗
          arm64DecodedAt (base + 0x7c#64) insn7c ∗ l1Ctx arm64L0Machine .erased ctxEff := by
        refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
        refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
          (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode7c)) (by sep_perm))
      dsimp only [F7c, FrameState.withSpOffset]
      refine Entails.trans (sepConj_mono_left _ hPrep) ?_
      change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _) ∗ _)
      sep_perm
    refine L0Machine.wpAtEffAt_bind arm64L0Machine hStep7cF ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun s80 => sepExists_elim fun tr80 => sepExists_elim fun bs19 => ?_
    refine Entails.trans
      (Q := ⌜bs19.length = 8⌝ ∗
        (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st80.spOffset }
            st80.locMap st80.savedMap st80.retState env7c tr80 s80 ∗
          ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs19 ∗ F7c))
      (by sep_perm)
      (pure_sepConj_elim_left fun hBs19 => ?_)
    have hSpAl80 :
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st80.spOffset }
          st80.locMap st80.savedMap st80.retState env7c tr80 s80 ⊢
        ⌜(s80.sp &&& 0xf#64) == 0#64⌝ ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st80.spOffset }
          st80.locMap st80.savedMap st80.retState env7c tr80 s80 := by
      unfold L1StepRel
      refine pure_sepConj_elim_left fun hP => ?_
      have hAl : (s80.sp &&& 0xf#64) == 0#64 := by
        have hS : s80.sp = rb.sp - 32#64 := by
          dsimp only [arm64L0Machine] at hP
          rw [hP.2.1]; dsimp only [FrameState.currentSp, fs0, st80, initTpSt80]
          have hi32 : intToBv64 (-32) = (-32#64 : BitVec 64) := rfl
          rw [hi32, BitVec.sub_eq_add_neg]
        rw [hS, beq_iff_eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        change (rb.sp - 32#64).toNat &&& (2 ^ 4 - 1) = 0
        rw [Nat.and_two_pow_sub_one_eq_mod]
        have hle : 32#64 ≤ rb.sp := BitVec.le_def.mpr hSp32
        rw [BitVec.toNat_sub_of_le hle]; change (rb.sp.toNat - 32) % 16 = 0; omega
      exact pure_sepConj_intro_left hAl (pure_sepConj_intro_left hP (Entails.refl _))
    refine Entails.trans (sepConj_mono_left _ hSpAl80) ?_
    refine Entails.trans
      (Q := ⌜(s80.sp &&& 0xf#64) == 0#64⌝ ∗
        (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st80.spOffset }
            st80.locMap st80.savedMap st80.retState env7c tr80 s80 ∗
          ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs19 ∗ F7c))
      (by sep_perm)
      (pure_sepConj_elim_left fun hAl80 => ?_)
    -- `+0x80`: `ldp x29, x30, [sp], #0x20`
    have hStep80 := checkArm64EpilogueLdpReload_sound .erased ctxEff cfg0 cc1_1
      (fun out _ => onExit out) (base + 0x80#64) insn80 st80 st84 (-32) fs0
      env7c tr80 s80 hChk80 hAl80 hSavedTy
    have h8084 : (base + 0x80#64) + 4#64 = base + 0x84#64 := by bv_omega
    let F80 := l1Ctx arm64L0Machine .erased ctxEff ∗ ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs19 ∗ Q ∗ StackRest
    have hStep80F :
        (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st80.spOffset }
            st80.locMap st80.savedMap st80.retState env7c tr80 s80 ∗
          ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs19 ∗ F7c) ⊢
        arm64L0Machine.wpAtEffAt (fun out _ => onExit out) (base + 0x80#64) (base + 0x84#64)
          ((∃ₛ s84, ∃ₛ tr84, ∃ₛ bs29 bs30, ⌜bs29.length = 8 ∧ bs30.length = 8⌝ ∗
              L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st84.spOffset }
                st84.locMap st84.savedMap st84.retState env7c tr84 s84 ∗
              ptsTo (fs0.entrySp + intToBv64 (-32)) .full bs29 ∗
              ptsTo (fs0.entrySp + intToBv64 (-32 + 8)) .full bs30) ∗ F80) := by
      rw [← h8084]
      refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine F80 hStep80)
      have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
          l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗
          arm64DecodedAt (base + 0x80#64) insn80 ∗ l1Ctx arm64L0Machine .erased ctxEff := by
        refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
        refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
          (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode80)) (by sep_perm))
      dsimp only [F7c, F80]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hPrep))) ?_
      change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _) ∗ _)
      sep_perm
    refine L0Machine.wpAtEffAt_bind arm64L0Machine hStep80F ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun s84 => sepExists_elim fun tr84 =>
      sepExists_elim fun bs29 => sepExists_elim fun bs30 => ?_
    refine Entails.trans
      (Q := ⌜bs29.length = 8 ∧ bs30.length = 8⌝ ∗
        (L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st84.spOffset }
            st84.locMap st84.savedMap st84.retState env7c tr84 s84 ∗
          ptsTo (fs0.entrySp + intToBv64 (-32)) .full bs29 ∗
          ptsTo (fs0.entrySp + intToBv64 (-32 + 8)) .full bs30 ∗ F80))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hBs29, hBs30⟩ => ?_)
    -- Reassemble `StackBelow rb.sp cap` from `StackBelow (rb.sp - 32) (cap - 32)` + four 8-byte slots
    have hStackJoin :
        (ptsTo (fs0.entrySp + intToBv64 (-32)) .full bs29 ∗
         ptsTo (fs0.entrySp + intToBv64 (-32 + 8)) .full bs30 ∗
         ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs19 ∗
         StackRest) ⊢
        |==> StackBelow rb.sp cap := by
      dsimp only [StackRest, fs0]
      have hi32 : intToBv64 (-32) = (-32#64 : BitVec 64) := rfl
      have hi24 : intToBv64 (-32 + 8) = (-24#64 : BitVec 64) := rfl
      have hi16 : intToBv64 (-16) = (-16#64 : BitVec 64) := rfl
      have h32 : rb.sp + intToBv64 (-32) = rb.sp - 32#64 := by rw [hi32, BitVec.sub_eq_add_neg]
      have h24 : rb.sp + intToBv64 (-32 + 8) = (rb.sp - 32#64) + 8#64 := by
        rw [hi24, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      have h16 : rb.sp + intToBv64 (-16) = (rb.sp - 32#64) + 16#64 := by
        rw [hi16, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      have h8 : rb.sp - 8#64 = (rb.sp - 32#64) + 24#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      rw [h32, h24, h16, h8]
      refine Entails.trans (bupd_sep_pair (ptsTo_uninit_of_full _ bs29)
        (bupd_sep_pair (ptsTo_uninit_of_full _ bs30)
          (bupd_sep_pair (ptsTo_uninit_of_full _ bs19) (bupd_intro _)))) (bupd_mono ?_)
      rw [hBs29, hBs30, hBs19]
      have hSp3 : (ptsToUninit ((rb.sp - 32#64) + 16#64) 8 ∗ ptsToUninit ((rb.sp - 32#64) + 24#64) 8) =
          ptsToUninit ((rb.sp - 32#64) + 16#64) 16 := by
        have heq : ((rb.sp - 32#64) + 16#64) + 8#64 = (rb.sp - 32#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
        rw [← heq]; exact (ptsToUninit_split _ 8 8 (by omega)).symm
      have hSp2 : (ptsToUninit ((rb.sp - 32#64) + 8#64) 8 ∗ ptsToUninit ((rb.sp - 32#64) + 16#64) 16) =
          ptsToUninit ((rb.sp - 32#64) + 8#64) 24 := by
        have heq : ((rb.sp - 32#64) + 8#64) + 8#64 = (rb.sp - 32#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [← heq]; exact (ptsToUninit_split _ 8 16 (by omega)).symm
      have hSp1 : (ptsToUninit (rb.sp - 32#64) 8 ∗ ptsToUninit ((rb.sp - 32#64) + 8#64) 24) =
          ptsToUninit (rb.sp - 32#64) 32 :=
        (ptsToUninit_split _ 8 24 (by omega)).symm
      refine Entails.trans
        (Q := StackBelow (rb.sp - 32#64) (cap - 32) ∗
          (ptsToUninit (rb.sp - 32#64) 8 ∗
            (ptsToUninit ((rb.sp - 32#64) + 8#64) 8 ∗
              (ptsToUninit ((rb.sp - 32#64) + 16#64) 8 ∗ ptsToUninit ((rb.sp - 32#64) + 24#64) 8))))
        (by sep_perm) ?_
      rw [hSp3, hSp2, hSp1]
      have hFree := stackBelow_free_uninit (sp := rb.sp) (rem := cap - 32) (frame := 32) hSp32
      rw [Nat.sub_add_cancel hcap] at hFree
      exact Entails.of_eq hFree
    -- `+0x84`: `ret` via `checkArm64Term_sound`
    let postRet : List Val → SepProp := fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗ StackBelow rb.sp cap ∗ Q
    have hRetStep := checkArm64Term_sound .erased ctxEff cc1_1 mcfg entryLocs blkSpOff blkSaved blkRet
      0 (base + 0x84#64) insn84 st84 [] (.ret [13]) hChk84 envCtx cfg0 fs0
      postRet (fun _ => ⌜False⌝) (fun out _ => onExit out) (fun _ _ => ⌜False⌝)
      finalCont env7c tr84 s84
      (fun tgt args mb tr' s' _ _ =>
        Entails.trans
          (Q := ⌜False⌝ ∗
            (l1Ctx arm64L0Machine .erased ctxEff ∗
              L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset (blkSpOff tgt))
                (entryLocs tgt) (blkSaved tgt) (blkRet tgt) args.reverse tr' s'))
          (by sep_perm) (pure_sepConj_elim_left False.elim))
      (fun pc' => sepOr_elim (by
        unfold L1RetRel
        refine sepExists_elim fun sRet => sepExists_elim fun rets => sepExists_elim fun trRet => ?_
        change (⌜pc' = rb.x30 ∧ cc1_1.retLocs.map (Arm64Loc.readLoc sRet) = rets ∧
            PreservedMatch Arm64Loc.readLoc .sp cc1_1 fs0.savedPreserved sRet ∧
            sRet.sp = rb.sp ∧ sRet.tpidrEl0 = tp⌝ ∗
          (regsOwn (MachineRegs.ofState sRet) ∗ tpidrOwn .discarded sRet.tpidrEl0) ∗
          emp ∗ emp ∗ (⌜rets = [.int .w64 0#64]⌝ ∗ StackBelow rb.sp cap ∗ Q)) ⊢ finalCont pc'
        dsimp only [finalCont]
        refine pure_sepConj_elim_left fun ⟨hPcRet, hRetReads, hPresRet, hSpRet, hTpRet⟩ => ?_
        refine Entails.trans
          (Q := ⌜rets = [.int .w64 0#64]⌝ ∗
            (regsOwn (MachineRegs.ofState sRet) ∗ tpidrOwn .discarded sRet.tpidrEl0) ∗
            StackBelow rb.sp cap ∗ Q ∗ emp ∗ emp)
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hRets => ?_
        have hX0Ret : (MachineRegs.ofState sRet).x0 = 0#64 := by
          rw [hRets] at hRetReads
          change [Val.int .w64 (MachineRegs.ofState sRet).x0] = [Val.int .w64 0#64] at hRetReads
          injection hRetReads with h1 _
          injection h1 with _ hv
        have hCcPres : CallConvPreserved cc1_1 rbSaved (MachineRegs.ofState sRet) := by
          intro l hMem
          by_cases hSpL : l = .sp
          · subst hSpL; exact congrArg (Val.int .w64) hSpRet
          · have hp := hPresRet l hMem hSpL
            dsimp only [fs0] at hp
            rw [← hSavedRb, Arm64Loc.readMachineRegs_ofState (s := sRet),
              Arm64Loc.readMachineRegs_ofState (s := sSaved)]
            exact hp
        have hCs1 : CalleeSavedPreserved rbSaved (MachineRegs.ofState sRet) :=
          calleeSavedPreserved_of_aapcs64Preserved (cc := cc1_1) (fun _ h => h) hCcPres
        have hCs : CalleeSavedPreserved rb (MachineRegs.ofState sRet) :=
          ⟨hCs1.x19_eq, hCs1.x20_eq, hCs1.x21_eq, hCs1.x22_eq, hCs1.x23_eq, hCs1.x24_eq,
           hCs1.x25_eq, hCs1.x26_eq, hCs1.x27_eq, hCs1.x28_eq, hCs1.x29_eq, hCs1.sp_eq,
           hCs1.d8_eq.trans hCsMid.d8_eq, hCs1.d9_eq.trans hCsMid.d9_eq,
           hCs1.d10_eq.trans hCsMid.d10_eq, hCs1.d11_eq.trans hCsMid.d11_eq,
           hCs1.d12_eq.trans hCsMid.d12_eq, hCs1.d13_eq.trans hCsMid.d13_eq,
           hCs1.d14_eq.trans hCsMid.d14_eq, hCs1.d15_eq.trans hCsMid.d15_eq⟩
        rw [hTpRet]
        refine pure_sepConj_intro_left hPcRet ?_
        refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState sRet))
        refine pure_sepConj_intro_left ⟨hCs, hX0Ret⟩ ?_
        sep_perm)
        hL1RetFalse)
    have hWpRet : (StackBelow rb.sp cap ∗ Q) ⊢
        wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) [] env7c
          (fun env' => wpTerm arm64V4Arch .erased envCtx 0 (fun _ _ => ⌜False⌝)
            postRet (fun _ => ⌜False⌝) (.ret [13]) env') := by
      dsimp only [wpOps]
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      simp only [postRet, envGetList, List.map_cons, List.map_nil, hRet0]
      exact pure_sepConj_intro_left trivial (Entails.refl _)
    have hPrep84 : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 0x84#64) insn84 := by
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode84)) (by sep_perm))
    dsimp only [F80]
    refine L0Machine.wpAtEff_bupd_left arm64L0Machine
      (P' := StackBelow rb.sp cap ∗
        (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st84.spOffset }
            st84.locMap st84.savedMap st84.retState env7c tr84 s84 ∗ Q)) ?_ ?_
    · refine Entails.trans
        (Q := (ptsTo (fs0.entrySp + intToBv64 (-32)) .full bs29 ∗
            ptsTo (fs0.entrySp + intToBv64 (-32 + 8)) .full bs30 ∗
            ptsTo (fs0.entrySp + intToBv64 (-16)) .full bs19 ∗ StackRest) ∗
          (l1Ctx arm64L0Machine .erased ctxEff ∗
            L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st84.spOffset }
              st84.locMap st84.savedMap st84.retState env7c tr84 s84 ∗ Q))
        (by sep_perm) ?_
      exact bupd_sep_pair hStackJoin (bupd_intro _)
    · refine Entails.trans
        (Q := l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_1 { fs0 with spOffset := st84.spOffset }
            st84.locMap st84.savedMap st84.retState env7c tr84 s84 ∗
          (StackBelow rb.sp cap ∗ Q))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono hPrep84 (sepConj_mono (Entails.refl _) hWpRet)) ?_
      exact Entails.trans (by sep_perm) hRetStep
  -- Chain `+0x34 .. +0x78` via `checkMuslSeg_sound`
  have hFrom34 : ∀ (s34 : _root_.Arm64.State) (tr34 : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpLibcSt0.spOffset)
          initTpLibcSt0.locMap initTpLibcSt0.savedMap initTpLibcSt0.retState [.int .w64 rb.x0] tr34 s34 ∗
        wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) init_tp_tail_ops
          [.int .w64 rb.x0] (fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q ∗ StackRest)) ⊢
      WpAtEff (fun out _ => onExit out) (base + 0x34#64) finalCont := by
    intro s34 tr34
    have hOff7c : (0x34 : Nat) + 4 * initTpTailSteps.length = 0x7c := rfl
    have hSeg := checkMuslSeg_sound (atom := init_tpAtom) (pl := pl) (ctx := ctx)
      (cc := cc1_1) (hints := initTpHints) (onExit := onExit) (envCtx := envCtx) (tp := tp)
      (fs := fs0) (k := fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q ∗ StackRest)
      (cont := finalCont) (by decide) hCode hDataRefs hSvcCalls
      initTpTailSteps 0x34 initTpLibcSt0 initTpTailStEnd init_tp_tail_ops [.int .w64 rb.x0] tr34 s34
      initTp_tail_cert (fun s7c env7c tr7c => by rw [hOff7c]; exact hFrom7c s7c env7c tr7c)
    exact hSeg
  -- Chain `+0x28 .. +0x30` via `checkMuslSeg_sound`
  have hFrom28 : ∀ (s28 : _root_.Arm64.State) (tr28 : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpLibcSt0.spOffset)
          initTpLibcSt0.locMap initTpLibcSt0.savedMap initTpLibcSt0.retState [.int .w64 rb.x0] tr28 s28 ∗
        (P ∗ StackRest)) ⊢
      WpAtEff (fun out _ => onExit out) (base + 0x28#64) finalCont := by
    intro s28 tr28
    have hOff34 : (0x28 : Nat) + 4 * initTpLibcSteps.length = 0x34 := rfl
    let k34 : List Val → SepProp := fun env1 =>
      ⌜envGet env1 10 = .int .w64 rb.x0⌝ ∗
      wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) init_tp_tail_ops
        [.int .w64 rb.x0] (fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q ∗ StackRest)
    have hWpFrame : (P ∗ StackRest) ⊢
        wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
          init_tp_libc_ops [.int .w64 rb.x0] k34 := by
      refine Entails.trans (sepConj_mono_left _ hWp) ?_
      refine Entails.trans (by sep_perm : (_ ∗ StackRest) ⊢ (StackRest ∗ _)) ?_
      refine Entails.trans (ProofLib.V4.L2.frame_wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab _
        StackRest init_tp_libc_ops _ _ (Or.inl rfl)) ?_
      refine wpOps_mono arm64V4Arch .erased envCtx cfg0 fs0.ab (hExit := fun _ _ h => h)
        init_tp_libc_ops _ fun env1 => ?_
      change (StackRest ∗ ⌜envGet env1 10 = .int .w64 rb.x0⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) init_tp_tail_ops
            [.int .w64 rb.x0] (fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q)) ⊢ _
      refine Entails.trans
        (Q := ⌜envGet env1 10 = .int .w64 rb.x0⌝ ∗
          (StackRest ∗
            wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) init_tp_tail_ops
              [.int .w64 rb.x0] (fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q)))
        (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      refine Entails.trans (ProofLib.V4.L2.frame_wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab _
        StackRest init_tp_tail_ops _ _ (Or.inl rfl)) ?_
      refine wpOps_mono arm64V4Arch .erased envCtx cfg0 fs0.ab (hExit := fun _ _ h => h)
        init_tp_tail_ops _ fun env' => by
          change (StackRest ∗ (⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q)) ⊢ _
          sep_perm
    have hSeg := checkMuslSeg_sound (atom := init_tpAtom) (pl := pl) (ctx := ctx)
      (cc := cc1_1) (hints := initTpHints) (onExit := onExit) (envCtx := envCtx) (tp := tp)
      (fs := fs0) (k := k34) (cont := finalCont) (by decide) hCode hDataRefs hSvcCalls
      initTpLibcSteps 0x28 initTpLibcSt0 initTpLibcStEnd init_tp_libc_ops [.int .w64 rb.x0] tr28 s28
      initTp_libc_cert (fun s34 env34 tr34 => by
        rw [hOff34]
        dsimp only [k34]
        refine Entails.trans
          (Q := ⌜envGet env34 10 = .int .w64 rb.x0⌝ ∗
            (l1Ctx arm64L0Machine .erased ctxEff ∗
              L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpLibcStEnd.spOffset)
                initTpLibcStEnd.locMap initTpLibcStEnd.savedMap initTpLibcStEnd.retState env34 tr34 s34 ∗
              wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) init_tp_tail_ops
                [.int .w64 rb.x0] (fun env' => ⌜envGet env' 13 = .int .w64 0#64⌝ ∗ Q ∗ StackRest)))
          (by sep_perm)
          (pure_sepConj_elim_left fun hE10 => ?_)
        have hTrim : L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpLibcStEnd.spOffset)
            initTpLibcStEnd.locMap initTpLibcStEnd.savedMap initTpLibcStEnd.retState env34 tr34 s34 ⊢
            L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset initTpLibcSt0.spOffset)
              initTpLibcSt0.locMap initTpLibcSt0.savedMap initTpLibcSt0.retState [.int .w64 rb.x0] tr34 s34 := by
          unfold L1StepRel
          refine pure_sepConj_elim_left fun ⟨hM, hSp, hTp⟩ => ?_
          refine pure_sepConj_intro_left ⟨?_, hSp, hTp⟩ (Entails.refl _)
          intro l v hLook
          simp only [initTpLibcSt0, LocMap.lookup] at hLook
          split at hLook
          · rename_i heq; subst heq; cases hLook
            have hm := hM (.x 19) 10 rfl
            rw [hE10] at hm; exact hm
          · cases hLook
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hTrim)) (hFrom34 s34 tr34))
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hWpFrame)) hSeg
  -- Chain `+0x1c` (`cmp w0, #0`) → `+0x20` (`b.lt 0x88`) → `+0x24` (`b.ne 0x34`) → `hFrom28`
  let jump24 : BlockId → List Val → SepProp := fun bid args =>
    if bid == 3 then ⌜args = [.int .w64 rb.x0]⌝ ∗ P ∗ StackRest else ⌜False⌝
  have hFrom24 : ∀ (s24 : _root_.Arm64.State) (tr24 : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset st24.spOffset)
          st24.locMap st24.savedMap st24.retState [.bool true, .int .w64 rb.x0] tr24 s24 ∗
        (P ∗ StackRest)) ⊢
      WpAtEff (fun out _ => onExit out) (base + 0x24#64) finalCont := by
    intro s24 tr24
    have hTerm24 := checkArm64Term_sound .erased ctxEff cc1_1 mcfg entryLocs blkSpOff blkSaved blkRet
      1 (base + 0x24#64) insn24 st24 [.pure .boolNot [0]] (.condBr 0 2 [] 3 [2]) hChk24
      envCtx cfg0 fs0 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun out _ => onExit out)
      jump24 finalCont [.bool true, .int .w64 rb.x0] tr24 s24
      (fun tgt args mb tr' s' hTgt hMb => by
        dsimp only [jump24]
        by_cases h3 : tgt = 3
        · subst h3
          simp only [mcfg, initTpMcfg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hMb
          subst hMb
          simp only [beq_self_eq_true, ↓reduceIte]
          refine Entails.trans
            (Q := ⌜args = [.int .w64 rb.x0]⌝ ∗
              (l1Ctx arm64L0Machine .erased ctxEff ∗
                L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset (blkSpOff 3))
                  (entryLocs 3) (blkSaved 3) (blkRet 3) args.reverse tr' s' ∗
                (P ∗ StackRest)))
            (by sep_perm)
            (pure_sepConj_elim_left fun hArgs => ?_)
          subst hArgs
          exact hFrom28 s' tr'
        · have hbf : (tgt == 3) = false := beq_false_of_ne h3
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim))
      (fun _ => sepOr_elim hL1RetFalse hL1RetFalse)
    have hWp24 : (P ∗ StackRest) ⊢
        wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
          [.pure .boolNot [0]] [.bool true, .int .w64 rb.x0]
          (fun env' => wpTerm arm64V4Arch .erased envCtx 1 jump24 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
            (.condBr 0 2 [] 3 [2]) env') := by
      wp_erased_pure
      dsimp only [wpOps]
      refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
      simp only [jump24, envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true, ↓reduceIte]
      exact pure_sepConj_intro_left trivial (Entails.refl _)
    have hPrep24 : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 0x24#64) insn24 := by
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode24)) (by sep_perm))
    refine Entails.trans (sepConj_mono hPrep24 (sepConj_mono (Entails.refl _) hWp24)) ?_
    exact Entails.trans (by sep_perm) hTerm24
  let jump20 : BlockId → List Val → SepProp := fun bid args =>
    if bid == 1 then ⌜args = [.int .w64 rb.x0, .bool true]⌝ ∗ P ∗ StackRest else ⌜False⌝
  have hFrom20 : ∀ (s20 : _root_.Arm64.State) (env20 : List Val) (tr20 : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset st20.spOffset)
          st20.locMap st20.savedMap st20.retState env20 tr20 s20 ∗
        wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
          [.pure .boolXor [3, 0]] env20
          (fun env' => wpTerm arm64V4Arch .erased envCtx 0 jump20 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
            (.condBr 0 0 [] 1 [10, 3]) env')) ⊢
      WpAtEff (fun out _ => onExit out) (base + 0x20#64) finalCont := by
    intro s20 env20 tr20
    have hTerm20 := checkArm64Term_sound .erased ctxEff cc1_1 mcfg entryLocs blkSpOff blkSaved blkRet
      0 (base + 0x20#64) insn20 st20 [.pure .boolXor [3, 0]] (.condBr 0 0 [] 1 [10, 3]) hChk20
      envCtx cfg0 fs0 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun out _ => onExit out)
      jump20 finalCont env20 tr20 s20
      (fun tgt args mb tr' s' _ hMb => by
        dsimp only [jump20]
        by_cases h1 : tgt = 1
        · subst h1
          simp only [mcfg, initTpMcfg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hMb
          subst hMb
          simp only [beq_self_eq_true, ↓reduceIte]
          refine Entails.trans
            (Q := ⌜args = [.int .w64 rb.x0, .bool true]⌝ ∗
              (l1Ctx arm64L0Machine .erased ctxEff ∗
                L1StepRel arm64L0Machine .erased cfg0 cc1_1 (fs0.withSpOffset (blkSpOff 1))
                  (entryLocs 1) (blkSaved 1) (blkRet 1) args.reverse tr' s' ∗
                (P ∗ StackRest)))
            (by sep_perm)
            (pure_sepConj_elim_left fun hArgs => ?_)
          subst hArgs
          exact hFrom24 s' tr'
        · have hbf : (tgt == 1) = false := beq_false_of_ne h1
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim))
      (fun _ => sepOr_elim hL1RetFalse hL1RetFalse)
    have hPrep20 : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 0x20#64) insn20 := by
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode20)) (by sep_perm))
    refine Entails.trans (sepConj_mono_left _ hPrep20) (Entails.trans (by sep_perm) hTerm20)
  have h1c20 : (base + 0x1c#64) + 4#64 = base + 0x20#64 := by bv_omega
  have hSim1c := checkArm64FlagsInsn_sound .erased ctxEff cc1_1 (base + 0x1c#64) insn1c st1c st20 ops1c hChk1c
  have hWp1c : (P ∗ StackRest) ⊢
      wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
        (ops1c ++ [.pure .boolXor [3, 0]]) env1c
        (fun env' => wpTerm arm64V4Arch .erased envCtx 0 jump20 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
          (.condBr 0 0 [] 1 [10, 3]) env') := by
    dsimp only [ops1c, env1c, List.cons_append, List.nil_append]
    wp_erased_pure
    dsimp only [wpOps]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
    simp only [jump20, envGetList, envGet, List.map_cons, List.map_nil, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true, ↓reduceIte]
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  have hL1Ctx : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff := by
    unfold l1Ctx
    refine Entails.trans (by sep_perm : ctxEff ⊢ ctxEff ∗ emp) ?_
    exact sepConj_mono (SepPersistent.persistent (P := ctxEff)) (Entails.refl emp)
  refine Entails.trans
    (Q := ctxEff ∗
      (regsOwn rbMid ∗ tpidrOwn .discarded tp ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29) ∗
        ptsTo (rb.sp - 24#64) .full (leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x19)) ∗
      (P ∗ StackRest))
    (by dsimp only [ctxEff, StackRest]; sep_perm) ?_
  refine Entails.trans (sepConj_mono hL1Ctx (sepConj_mono hEntryRel hWp1c)) ?_
  exact arm64_sim_insn_chain hSim1c (fun s20 env20 tr20 => by rw [h1c20]; exact hFrom20 s20 env20 tr20)
    hModeEff hCode1c

end -- public section

end VerifiedLibraries.MuslRust.V4

