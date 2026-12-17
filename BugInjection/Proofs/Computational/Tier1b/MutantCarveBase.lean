/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Shared Placement-Rebinding & Merged-ROData Helpers for Mutant ELF Carving (`MutantCarveBase`)

Image-free helper library shared across mutant `Carve.lean` and `Tier1a/MutantCarveHelpers.lean`:
- `rebindPl` / `rebindSepTreeExpr` / `rebindSepTreeWith`: redirects aliased `AtomId`s in a
  `LinkPlacement` while preserving all unaliased loaded/init assertions by structural recursion.
- `runtimeStdAliasCanonId`: the 5 `Runtime → RustStd` COMDAT/stdlib code atoms.
- `roData_of_realizes_eq`, `roData_of_merged`, `roData_xfer_relocs`, `codeAtom_xfer`: transfer
  loaded `.rodata` and code atoms across byte- and relocation-identical `SHF_MERGE`/mutant atoms.
- `MutantCliParsePrimaryCtx` and `MutantExtraPrimaryCtx`: primary slices before `SHF_MERGE` aliasing.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1b.MutantCarveBase

open Arm64
open AtomSep (
  SepProp SepPersistent Entails pers_dup sepConj_mono ptsTo
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
)
open VerifiedLibraries
open LibsignalBinary.Generated
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomRelocsMatch codeAtomLoaded_transfer
)

/-! ## 1. Standard `Runtime → RustStd` Alias Map & Generic Placement Rebinding -/

/-- Overlapping `Runtime`/`PanicHook` code and `.rodata` atoms shadowed by
`VerifiedLibraries.{MuslRust,RustStd}` in mutant placements. -/
@[expose] def runtimeStdAliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    if id.idx == Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id.idx then
      some RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
    else if id.idx == Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id.idx then
      some RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id
    else if id.idx == Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id.idx then
      some RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id
    else if id.idx == Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id.idx then
      some RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id
    else if id.idx == Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id.idx then
      some RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id
    else if id.idx == Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id.idx then
      some RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id
    else none
  else if id.unit == "musl_close" then
    if id.idx == Runtime.closeAtom.id.idx then
      some MuslRust.closeAtom.id
    else if id.idx == Runtime.aio_closeAtom.id.idx then
      some MuslRust.aio_closeAtom.id
    else none
  else if id.unit == "musl_getenv" then
    if id.idx == PanicHook.getenvAtom.id.idx then
      some MuslRust.getenvAtom.id
    else none
  else if id.unit == "core_ph" then
    if id.idx == PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id.idx then
      some RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id
    else none
  else if id.unit == "std_ph" then
    if id.idx == PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id.idx then
      some RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id
    else none
  else if id.unit == "musl_bcmp" then
    if id.idx == Runtime.bcmpAtom.id.idx then
      some MuslRust.bcmpAtom.id
    else none
  else if id.unit == "musl_memcmp" then
    if id.idx == Runtime.memcmpAtom.id.idx then
      some MuslRust.memcmpAtom.id
    else none
  else if id.unit == "rt_cb_lse_cas8_acq_rel" then
    if id.idx == Runtime.aarch64_cas8_acq_relAtom.id.idx then
      some RustStd.aarch64_cas8_acq_relAtom.id
    else none
  else if id.unit == "rt_cb_lse_ldadd8_rel" then
    if id.idx == Runtime.aarch64_ldadd8_relAtom.id.idx then
      some RustStd.aarch64_ldadd8_relAtom.id
    else none
  else if id.unit == "rt_cb_lse_ldadd8_relax" then
    if id.idx == Runtime.aarch64_ldadd8_relaxAtom.id.idx then
      some RustStd.aarch64_ldadd8_relaxAtom.id
    else none
  else if id.unit == "ph_cb_lse_ldadd4_rel" then
    if id.idx == PanicHook.aarch64_ldadd4_relAtom.id.idx then
      some RustStd.aarch64_ldadd4_relAtom.id
    else none
  else if id.unit == "alloc_cli" then
    if id.idx == Runtime.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id.idx then
      some RustStd.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id
    else if id.idx == Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id.idx then
      some RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id
    else if id.idx == Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id.idx then
      some RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id
    else if id.idx == Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id.idx then
      some RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id
    else if id.idx == Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id.idx then
      some RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id
    else if id.idx == Runtime.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id.idx then
      some RustStd.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id
    else if id.idx == Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6Atom.id.idx then
      some RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6Atom.id
    else if id.idx == Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id.idx then
      some RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id
    else if id.idx == Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35Atom.id.idx then
      some RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35Atom.id
    else if id.idx == Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37Atom.id.idx then
      some RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37Atom.id
    else none
  else none

/-- Rebind aliased atom IDs in `pl` to their canonical target addresses while leaving `symAddr`,
`undefWeak`, `gotSlot`, `veneerAt`, and all unaliased `atomAddr` entries identical. -/
@[expose] def rebindPl (aliasFn : AtomId → Option AtomId) (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id => match aliasFn id with | some canon => pl.atomAddr canon | none => pl.atomAddr id }

@[expose] def noAliasedTarget (aliasFn : AtomId → Option AtomId) : TargetRef → Bool
  | .atom id _ => (aliasFn id).isNone
  | .sym _ _ => true

@[expose] def noAliasedRelocs (aliasFn : AtomId → Option AtomId) (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget aliasFn r.target

theorem rebindPl_atomAddr_of_isNone (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (id : AtomId) (h : (aliasFn id).isNone = true) :
    (rebindPl aliasFn pl).atomAddr id = pl.atomAddr id := by
  unfold rebindPl; cases hc : aliasFn id <;> simp [hc] at h ⊢

private theorem rebindPl_targetBase_of_noAlias (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) (h : noAliasedTarget aliasFn t = true) :
    (rebindPl aliasFn pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id _ => simp only [LinkPlacement.targetBase, rebindPl_atomAddr_of_isNone aliasFn pl id h]

private theorem rebindPl_resolveTarget_of_noAlias (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) (a : Int) (h : noAliasedTarget aliasFn t = true) :
    (rebindPl aliasFn pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindPl_targetBase_of_noAlias aliasFn pl t h]

private theorem rebindPl_isUndefWeakTarget (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) :
    (rebindPl aliasFn pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with | atom _ _ => rfl | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindPl {aliasFn : AtomId → Option AtomId}
    {atomId : AtomId} {pl : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {r : RelocSite} (hno : noAliasedTarget aliasFn r.target = true) :
    singleRelocRealizesWord atomId (rebindPl aliasFn pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindPl_resolveTarget_of_noAlias aliasFn pl r.target r.addend hno,
      rebindPl_isUndefWeakTarget]; rfl

private theorem codeAtomRealizesWords_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : CodeAtom) (pl : LinkPlacement) (base : BitVec 64)
    (hno : noAliasedRelocs aliasFn atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindPl aliasFn pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r => exact singleRelocRealizesWord_rebindPl (List.all_eq_true.mp hno r (relocSiteAt_some hrel).1)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      have hno1 := List.all_eq_true.mp hno p.2 (relocSiteAt_some (relaxableAdrpAddAt_some hadrp).1).1
      simp only [rebindPl_resolveTarget_of_noAlias aliasFn pl p.2.target p.2.addend hno1,
        codeAtomRealizesWords_rebindPl aliasFn atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        have hno1 := List.all_eq_true.mp hno p.2 (relocSiteAt_some (relaxableGotPairAt_some hgot).1).1
        simp only [rebindPl_targetBase_of_noAlias aliasFn pl p.2.target hno1,
          codeAtomRealizesWords_rebindPl aliasFn atom pl base hno k' (off + 8)]; rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          have hno1 := List.all_eq_true.mp hno p.2 (relocSiteAt_some (relaxableTlsIePairAt_some htls).1).1
          simp only [rebindPl_targetBase_of_noAlias aliasFn pl p.2.target hno1,
            codeAtomRealizesWords_rebindPl aliasFn atom pl base hno k' (off + 8)]; rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0
                | some r => singleRelocRealizesWord atom.id (rebindPl aliasFn pl)
                    (base + BitVec.ofNat 64 off) off (word32OfBytesLE atomRest 0)
                    (word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0
                | some r => singleRelocRealizesWord atom.id pl
                    (base + BitVec.ofNat 64 off) off (word32OfBytesLE atomRest 0)
                    (word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              exact singleRelocRealizesWord_rebindPl (List.all_eq_true.mp hno r (relocSiteAt_some hrel).1)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindPl aliasFn atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64)
    (hno : noAliasedRelocs aliasFn atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindPl aliasFn pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none => rw [dataAtomRealizesBytes_rebindPl aliasFn atom pl base hno fuel (off + 1)]
      | some r =>
        have hno1 := List.all_eq_true.mp hno r (relocSiteAt_some hrel).1
        simp only [rebindPl_resolveTarget_of_noAlias aliasFn pl r.target r.addend hno1]
        cases r.kind <;> simp only [dataAtomRealizesBytes_rebindPl aliasFn atom pl base hno fuel]

private theorem dataAtomRealizesSlice_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement) (hself : (aliasFn atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasFn atom.relocs = true) (slice : List (BitVec 8)) :
    dataAtomRealizesSlice atom (rebindPl aliasFn pl) slice = dataAtomRealizesSlice atom pl slice := by
  unfold dataAtomRealizesSlice
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself,
    dataAtomRealizesBytes_rebindPl aliasFn atom pl (pl.atomAddr atom.id) hrel]

theorem codeAtomLoaded_rebindPl (aliasFn : AtomId → Option AtomId) (atom : CodeAtom)
    (pl : LinkPlacement) (hself : (aliasFn atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasFn atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindPl aliasFn pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindPl aliasFn pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself,
      codeAtomRealizesWords_rebindPl aliasFn atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself, hreal]

theorem roDataAtomLoaded_rebindPl (aliasFn : AtomId → Option AtomId) (atom : ObjDataAtom)
    (pl : LinkPlacement) (hself : (aliasFn atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasFn atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindPl aliasFn pl) := by
  unfold RODataAtomLoaded
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself,
    dataAtomRealizesSlice_rebindPl aliasFn atom pl hself hrel]

theorem rwDataAtomInit_rebindPl (aliasFn : AtomId → Option AtomId) (atom : ObjDataAtom)
    (pl : LinkPlacement) (hself : (aliasFn atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasFn atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindPl aliasFn pl) := by
  unfold RWDataAtomInit
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself,
    dataAtomRealizesSlice_rebindPl aliasFn atom pl hself hrel]

theorem bssDataAtomInit_rebindPl (aliasFn : AtomId → Option AtomId) (atom : ObjDataAtom)
    (pl : LinkPlacement) (hself : (aliasFn atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindPl aliasFn pl) := by
  unfold BssDataAtomInit
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself]

theorem gotSlotFrozen_rebindPl (aliasFn : AtomId → Option AtomId) (pl : LinkPlacement)
    (tgt : TargetRef) (hno : noAliasedTarget aliasFn tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindPl aliasFn pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindPl_targetBase_of_noAlias aliasFn pl tgt hno]; rfl

theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by rw [ha, hb]

/-! ## 2. Spatial & `SHF_MERGE` Helpers -/

theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

/-- Shared lift of `RODataAtomLoaded` across co-located atoms whose `dataAtomRealizesSlice` agree. -/
theorem roData_of_realizes_eq {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary secondary : ObjDataAtom) (hprim : ctx ⊢ RODataAtomLoaded primary pl)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (hreal : ∀ slice, dataAtomRealizesSlice primary pl slice = true →
      dataAtomRealizesSlice secondary pl slice = true) :
    ctx ⊢ RODataAtomLoaded secondary pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hr => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [haddr]; exact pure_sepConj_intro_left (hreal slice hr) Entails.rfl

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

/-- Derives `RODataAtomLoaded secondary pl` from a byte-identical primary `SHF_MERGE` atom
at the same linked address. -/
theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary pl := by extract_loaded_ctx)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl) (hr2 : secondary.relocs = [] := by rfl)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl :=
  roData_of_realizes_eq primary secondary hprim haddr fun slice hreal => by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]; dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩

/-- Checks that two relocation lists have identical offsets, kinds, and resolved target addresses
under `pl`. -/
@[expose] def dataAtomRelocsMatch (pl : LinkPlacement) : List RelocSite → List RelocSite → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 =>
    (r1.offset == r2.offset) && (r1.kind == r2.kind) &&
    (pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend) &&
    dataAtomRelocsMatch pl rs1 rs2
  | _, _ => false

private theorem relocSiteAt_eq_of_match {pl : LinkPlacement} :
    ∀ {rs1 rs2 : List RelocSite} (off : Nat),
      dataAtomRelocsMatch pl rs1 rs2 = true →
      match relocSiteAt rs1 off, relocSiteAt rs2 off with
      | none, none => True
      | some r1, some r2 =>
          r1.kind = r2.kind ∧
          pl.resolveTarget r1.target r1.addend = pl.resolveTarget r2.target r2.addend
      | _, _ => False
  | [], [], _, _ => trivial
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [dataAtomRelocsMatch] at h
  | r1 :: rs1, r2 :: rs2, off, h => by
    simp only [dataAtomRelocsMatch, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hoff, hkind⟩, hres⟩, hrest⟩
    simp only [relocSiteAt, List.find?, ← hoff]
    cases (r1.offset == off)
    · exact relocSiteAt_eq_of_match off hrest
    · exact ⟨hkind, hres⟩

private theorem dataAtomRealizesBytes_xfer {a1 a2 : ObjDataAtom} {pl : LinkPlacement}
    (base : BitVec 64) (hsz : a1.size = a2.size)
    (hrel : dataAtomRelocsMatch pl a1.relocs a2.relocs = true) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a1 pl base fuel off ar sr =
        dataAtomRealizesBytes a2 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, ← hsz]
    split
    · rfl
    · have hm := relocSiteAt_eq_of_match off hrel
      cases h1 : relocSiteAt a1.relocs off <;> cases h2 : relocSiteAt a2.relocs off <;>
        simp only [h1, h2] at hm
      · simp only [dataAtomRealizesBytes_xfer base hsz hrel fuel]
      · rcases hm with ⟨hkind, hres⟩; simp only [hkind, hres]
        cases ‹RelocSite›.kind <;> simp only [dataAtomRealizesBytes_xfer base hsz hrel fuel]

/-- Transfers `RODataAtomLoaded` across byte-identical `ObjDataAtom`s whose relocation lists
resolve to identical addresses in `pl` (supporting arbitrary relocation counts). -/
theorem roData_xfer_relocs {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary pl := by extract_loaded_ctx)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : primary.size = secondary.size := by decide)
    (hal : primary.align = secondary.align := by decide)
    (hbs : primary.bytes = secondary.bytes := by decide)
    (hrel : dataAtomRelocsMatch pl primary.relocs secondary.relocs = true := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl :=
  roData_of_realizes_eq primary secondary hprim haddr fun slice hreal => by
    unfold dataAtomRealizesSlice at hreal ⊢; dsimp only at hreal ⊢
    rw [haddr, ← hsz, ← hal, ← hbs, ← dataAtomRealizesBytes_xfer (pl.atomAddr primary.id) hsz hrel]
    exact hreal

/-- Transfers `CodeAtomLoaded` across byte- and relocation-identical `CodeAtom`s in `pl`. -/
theorem codeAtom_xfer {ctx : SepProp} {pl : LinkPlacement} (primary secondary : CodeAtom)
    (hp : ctx ⊢ CodeAtomLoaded primary pl)
    (hm : codeAtomRelocsMatch secondary primary pl pl = true := by decide) :
    ctx ⊢ CodeAtomLoaded secondary pl :=
  Entails.trans hp (codeAtomLoaded_transfer hm)

/-! ## 3. Shared Primary Slices of `CliParseLoadedCtx` & `LibsignalCliExtraLoaded` -/

/-- Primary atoms of `CliParseLoadedCtx` (all atoms except the `SHF_MERGE` secondary
`Cli.cst16_off30Atom`, which aliases `Cli.cst16_off20Atom`). -/
@[expose] def MutantCliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
  CodeAtomLoaded RustStd.rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  RODataAtomLoaded Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded Cli.cst16_off0Atom pl ∗
  RODataAtomLoaded Cli.cst16_off20Atom pl ∗
  RODataAtomLoaded Cli.cst4_offcAtom pl

/-- Primary atoms of `LibsignalCliExtraLoaded` (all atoms except the `SHF_MERGE` secondary
`Protocol.str1_1_off4dAtom`, which aliases `Cli.libsignal_cli_handshake_str1_1_off0Atom`). -/
@[expose] def MutantExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
  CodeAtomLoaded Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
  RODataAtomLoaded Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
  RODataAtomLoaded Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
  RODataAtomLoaded Runtime.str1_1_off271Atom pl ∗
  RODataAtomLoaded Runtime.cst16_off90Atom pl ∗
  RODataAtomLoaded Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
  RODataAtomLoaded Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
  RODataAtomLoaded Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  RODataAtomLoaded Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom pl ∗
  RODataAtomLoaded Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded Spqr.str1_1_off761Atom pl ∗
  RODataAtomLoaded Spqr.str1_1_off811Atom pl ∗
  RODataAtomLoaded Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom pl ∗
  RODataAtomLoaded Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom pl ∗
  RODataAtomLoaded Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

/-- Generic meta helper rewriting a carved `SepProp` binary tree from `pl` to `rebindPl aliasOfE pl`. -/
meta partial def rebindSepTreeExpr (aliasOfE pl' : Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let (a, b) := (e.appFn!.appArg!, e.appArg!)
    let (a', ha) ← rebindSepTreeExpr aliasOfE pl' a
    let (b', hb) ← rebindSepTreeExpr aliasOfE pl' b
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a' b',
      Lean.mkAppN (Lean.mkConst ``congr_sepConj) #[a, a', b, b', ha, hb])
  let mk2 (c thm : Lean.Name) (twoEq : Bool) :=
    let (x, plE) := (e.appFn!.appArg!, e.appArg!)
    let args := if twoEq then #[aliasOfE, x, plE, eqTrue, eqTrue] else #[aliasOfE, x, plE, eqTrue]
    (Lean.mkApp2 (Lean.mkConst c) x pl', Lean.mkAppN (Lean.mkConst thm) args)
  if e.isAppOfArity ``CodeAtomLoaded 2 then return mk2 ``CodeAtomLoaded ``codeAtomLoaded_rebindPl true
  if e.isAppOfArity ``RODataAtomLoaded 2 then return mk2 ``RODataAtomLoaded ``roDataAtomLoaded_rebindPl true
  if e.isAppOfArity ``RWDataAtomInit 2 then return mk2 ``RWDataAtomInit ``rwDataAtomInit_rebindPl true
  if e.isAppOfArity ``BssDataAtomInit 2 then return mk2 ``BssDataAtomInit ``bssDataAtomInit_rebindPl false
  if e.isAppOfArity ``GotSlotFrozen 2 then
    let (plE, tgtE) := (e.appFn!.appArg!, e.appArg!)
    return (Lean.mkApp2 (Lean.mkConst ``GotSlotFrozen) pl' tgtE,
      Lean.mkApp4 (Lean.mkConst ``gotSlotFrozen_rebindPl) aliasOfE plE tgtE eqTrue)
  return (e, ← Lean.Meta.mkEqRefl e)

/-- Generic meta helper rewriting a carved `SepProp` binary tree using named alias & placement constants. -/
meta def rebindSepTreeWith (aliasFnName plName : Lean.Name) (e : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) :=
  rebindSepTreeExpr (Lean.mkConst aliasFnName) (Lean.mkConst plName) e

end BugInjection.Proofs.Computational.Tier1b.MutantCarveBase
