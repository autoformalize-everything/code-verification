/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process.StaticCarve
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Cli.Base
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1b.MutantCarveBase
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Reusable Static-Carve & Placement Rebinding Helpers for Mutant ELFs (`MutantCarveHelpers`)

Image-free helpers shared across all 13 Tier 1a `DisproofComputational.lean` leaves,
delegating core placement-rebinding and `SHF_MERGE` transfer proofs to `Tier1b.MutantCarveBase`:
1. `aliasCanonId`, `aliasWithExtra`, `rebindPlWith`, `rebind_sep_prop%`, `rebind_sep_eq%`.
2. `roData_of_reloc_match`, `roData_of_merged_pl`, `codeAtomLoaded_transfer_fast`.
3. `MutantLoadedPlus` / `mutantLoaded_to_plus` and `CliParsePrimaryCtx` /
   `LibsignalCliExtraPrimaryCtx` / `cliAllLoaded_of_parts`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers

open Arm64
open AtomSep (
  SepProp SepPersistent Entails sepExists_elim sepExists_intro pure_sepConj_elim_left
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
)
open VerifiedLibraries
open VerifiedLibraries.MuslRust (MuslAllocDepsCtx memsetAtom)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom
  init_cpu_features_constructor_isra_0Atom
)
open LibsignalBinary.Generated
open LibsignalBinary.Proofs.LinkBase (CliAllLoadedCtx LibsignalCliExtraLoaded)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer codeAtomRelocsMatch
)
open BugInjection.Proofs.Computational.Tier1b.MutantCarveBase (
  runtimeStdAliasCanonId rebindPl rebindPl_atomAddr_of_isNone
  codeAtomLoaded_rebindPl roDataAtomLoaded_rebindPl rwDataAtomInit_rebindPl
  bssDataAtomInit_rebindPl gotSlotFrozen_rebindPl roData_of_realizes_eq roData_of_merged
  MutantCliParsePrimaryCtx rebindSepTreeExpr
)

/-! ## 1. Placement Rebinding & Balanced `SepProp` Tree Elaborators -/

/-- Maps overlapping `Runtime`/`PanicHook` atoms also claimed by
`VerifiedLibraries.{MuslRust,RustStd}` to their canonical `AtomId`s. -/
abbrev aliasCanonId : AtomId → Option AtomId := runtimeStdAliasCanonId

/-- Extends `aliasCanonId` with an explicit list of `(cleanId, mutantId)` atom rebindings. -/
def aliasWithExtra (extra : List (AtomId × AtomId)) (id : AtomId) : Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none => (extra.find? (fun p => p.1 == id)).map Prod.snd

/-- Rebind `atomAddr` in `pl` according to `aliasOf`. -/
abbrev rebindPlWith : (AtomId → Option AtomId) → LinkPlacement → LinkPlacement := rebindPl

abbrev noAliasedTarget := BugInjection.Proofs.Computational.Tier1b.MutantCarveBase.noAliasedTarget
abbrev noAliasedRelocs := BugInjection.Proofs.Computational.Tier1b.MutantCarveBase.noAliasedRelocs
abbrev rebindPlWith_atomAddr_of_isNone := rebindPl_atomAddr_of_isNone
abbrev codeAtomLoaded_rebindPlWith := codeAtomLoaded_rebindPl
abbrev roDataAtomLoaded_rebindPlWith := roDataAtomLoaded_rebindPl
abbrev rwDataAtomInit_rebindPlWith := rwDataAtomInit_rebindPl
abbrev bssDataAtomInit_rebindPlWith := bssDataAtomInit_rebindPl
abbrev gotSlotFrozen_rebindPlWith := gotSlotFrozen_rebindPl
abbrev congr_sepConj := @BugInjection.Proofs.Computational.Tier1b.MutantCarveBase.congr_sepConj
abbrev dup_entails := @BugInjection.Proofs.Computational.Tier1b.MutantCarveBase.dup_entails

theorem rebindPlWith_veneerAt_of_isNone (aliasOf : AtomId → Option AtomId)
    (pl : LinkPlacement) (id : AtomId) (off : Nat) (_h : (aliasOf id).isNone = true) :
    (rebindPlWith aliasOf pl).veneerAt id off = pl.veneerAt id off := rfl

meta def rebindSepTreeWith (aliasOfE pl' e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) :=
  rebindSepTreeExpr aliasOfE pl' e

private meta def elabRebindSep (retEq : Bool) (aliasId plId ctxId : Lean.Ident) :
    Lean.Elab.Term.TermElabM Lean.Expr := do
  let aliasE ← Lean.Elab.Term.elabIdent aliasId none
  let plE ← Lean.Elab.Term.elabIdent plId none
  let e ← Lean.Elab.Term.elabIdent ctxId none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, eqPrf) ← rebindSepTreeExpr aliasE plE body
  return if retEq then eqPrf else prop

elab "rebind_sep_prop% " aliasId:ident plId:ident ctxId:ident : term =>
  elabRebindSep false aliasId plId ctxId

elab "rebind_sep_eq% " aliasId:ident plId:ident ctxId:ident : term =>
  elabRebindSep true aliasId plId ctxId

/-! ## 2. Merged-ROData & Linear-Time `CodeAtomLoaded` Transfer -/

/-- Computable check that two `ObjDataAtom`s have identical relocation sites and resolved targets. -/
def dataRelocsMatch (a1 a2 : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  (List.range a1.size).all fun off =>
    match relocSiteAt a1.relocs off, relocSiteAt a2.relocs off with
    | none, none => true
    | some r1, some r2 =>
      (r1.kind == r2.kind) && (pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend)
    | _, _ => false

private theorem dataAtomRealizesBytes_reloc_congr {a1 a2 : ObjDataAtom}
    (pl : LinkPlacement) (base : BitVec 64) (hsz : a2.size = a1.size)
    (hm : dataRelocsMatch a1 a2 pl = true) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    unfold dataAtomRealizesBytes; rw [hsz]; split
    · rfl
    · rename_i hlt
      have hm_off := List.all_eq_true.mp hm off (List.mem_range.mpr (Nat.lt_of_not_le hlt))
      cases hr1 : relocSiteAt a1.relocs off <;> cases hr2 : relocSiteAt a2.relocs off <;>
        simp only [hr1, hr2] at hm_off
      · simp only [dataAtomRealizesBytes_reloc_congr pl base hsz hm fuel]
      · exact absurd hm_off (by decide)
      · exact absurd hm_off (by decide)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm_off
        rcases hm_off with ⟨hk, ht⟩; dsimp only; rw [← hk, ← ht]
        cases ‹RelocSite›.kind <;> simp only [dataAtomRealizesBytes_reloc_congr pl base hsz hm fuel]

/-- Project a `.rodata` atom (possibly with relocations) from a co-located matching `.rodata` atom. -/
theorem roData_of_reloc_match {ctx : SepProp} [SepPersistent ctx]
    (pl : LinkPlacement) (primary secondary : ObjDataAtom)
    (hprim : ctx ⊢ RODataAtomLoaded primary pl)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hrel : dataRelocsMatch primary secondary pl = true := by decide)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl :=
  roData_of_realizes_eq primary secondary hprim haddr fun slice hreal => by
    unfold dataAtomRealizesSlice at hreal ⊢; rw [haddr, hsz, hbs]; dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_reloc_congr pl (pl.atomAddr primary.id) hsz hrel]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩

/-- Project a secondary `.rodata` atom from a byte-identical merged primary `.rodata` atom. -/
theorem roData_of_merged_pl {ctx : SepProp} [SepPersistent ctx]
    (pl : LinkPlacement) (primary secondary : ObjDataAtom)
    (hprim : ctx ⊢ RODataAtomLoaded primary pl)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl) (hr2 : secondary.relocs = [] := by rfl)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl :=
  roData_of_merged primary hprim haddr hsz hbs hr1 hr2 hal

/-- Stride-4 strictly increasing offset check for zipped relocation pairs. -/
def relocsStride4Sorted : List (RelocSite × RelocSite) → Bool
  | [] | [_] => true
  | p :: q :: rest => decide (p.1.offset + 4 ≤ q.1.offset) && relocsStride4Sorted (q :: rest)

/-- Adjacent `offset` / `offset + 4` target-equality check for relaxable pairs. -/
def relocsAdjTargetMatch : List (RelocSite × RelocSite) → Bool
  | [] | [_] => true
  | p :: q :: rest =>
    (if q.1.offset == p.1.offset + 4 then (p.1.target == q.1.target) == (p.2.target == q.2.target)
     else true) && relocsAdjTargetMatch (q :: rest)

/-- Linear-time `O(R)` check that `a1` and `a2` realize identically under `pl`. -/
def codeAtomRelocsMatchFast (a1 a2 : CodeAtom) (pl : LinkPlacement) : Bool :=
  let pairs := List.zip a1.relocs a2.relocs
  a1.bytes == a2.bytes && a1.align == a2.align &&
  pl.atomAddr a1.id == pl.atomAddr a2.id && a1.relocs.length == a2.relocs.length &&
  pairs.all (fun (r1, r2) =>
    r1.offset == r2.offset && r1.kind == r2.kind && r1.addend == r2.addend &&
    (r1.target == r2.target ||
      (pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend &&
       pl.targetBase r1.target == pl.targetBase r2.target &&
       pl.isUndefWeakTarget r1.target == pl.isUndefWeakTarget r2.target &&
       pl.gotSlot r1.target == pl.gotSlot r2.target)) &&
    pl.veneerAt a1.id r1.offset == pl.veneerAt a2.id r2.offset) &&
  relocsStride4Sorted pairs && relocsAdjTargetMatch pairs

private def fastRelocPairMatches (id1 id2 : AtomId) (pl : LinkPlacement) (r1 r2 : RelocSite) : Prop :=
  r1.offset = r2.offset ∧ r1.kind = r2.kind ∧ r1.addend = r2.addend ∧
  pl.resolveTarget r1.target r1.addend = pl.resolveTarget r2.target r2.addend ∧
  pl.targetBase r1.target = pl.targetBase r2.target ∧
  pl.isUndefWeakTarget r1.target = pl.isUndefWeakTarget r2.target ∧
  pl.gotSlot r1.target = pl.gotSlot r2.target ∧
  pl.veneerAt id1 r1.offset = pl.veneerAt id2 r2.offset

private theorem relocsStride4Sorted_mem_ge {p : RelocSite × RelocSite}
    {xs : List (RelocSite × RelocSite)} (hs : relocsStride4Sorted (p :: xs) = true) :
    ∀ x ∈ xs, p.1.offset + 4 ≤ x.1.offset := by
  induction xs generalizing p with
  | nil => intro _ hx; cases hx
  | cons q rest ih =>
    simp only [relocsStride4Sorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
    · exact hs.1
    · have := ih hs.2 x hmem; omega

private theorem relocsAdjTarget_of_offset_add4 {pairs : List (RelocSite × RelocSite)}
    (hs : relocsStride4Sorted pairs = true) (ha : relocsAdjTargetMatch pairs = true)
    {p q : RelocSite × RelocSite} (hp : p ∈ pairs) (hq : q ∈ pairs)
    (hoff : q.1.offset = p.1.offset + 4) :
    (p.1.target == q.1.target) = (p.2.target == q.2.target) := by
  induction pairs with
  | nil => cases hp
  | cons x rest ih =>
    cases rest with
    | nil =>
      obtain rfl := List.mem_singleton.mp hp; obtain rfl := List.mem_singleton.mp hq; omega
    | cons y ys =>
      simp only [relocsStride4Sorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [relocsAdjTargetMatch, Bool.and_eq_true] at ha
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · simp only [hoff, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at ha; exact ha.1
        · have := relocsStride4Sorted_mem_ge hs.2 q hq''; omega
      · have := relocsStride4Sorted_mem_ge
            (by simp only [relocsStride4Sorted, Bool.and_eq_true, decide_eq_true_eq]; exact hs) p hp'
        omega
      · exact ih hs.2 ha.2 hp' hq'

private theorem fastSingleReloc_eq {id1 id2 : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r1 r2 : RelocSite}
    (hoff : r1.offset = off) (hm : fastRelocPairMatches id1 id2 pl r1 r2) :
    singleRelocRealizesWord id1 pl pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl pc off w0 wElf r2 := by
  rcases hm with ⟨ho, hk, _, hres, _, huw, hgot, hven⟩
  rw [hoff, ← ho, hoff] at hven; unfold singleRelocRealizesWord; rw [hk, hres, huw, hgot, hven]

private theorem fastFindZipMatch {rs1 rs2 : List RelocSite}
    {P : RelocSite → RelocSite → Prop} (hlen : rs1.length = rs2.length)
    (hall : ∀ p ∈ List.zip rs1 rs2, p.1.offset = p.2.offset ∧ P p.1 p.2) (off : Nat) :
    (relocSiteAt rs1 off = none ∧ relocSiteAt rs2 off = none) ∨
    (∃ r1 r2, relocSiteAt rs1 off = some r1 ∧ relocSiteAt rs2 off = some r2 ∧
      r1.offset = off ∧ (r1, r2) ∈ List.zip rs1 rs2 ∧ P r1 r2) := by
  induction rs1 generalizing rs2 with
  | nil => cases rs2 with | nil => exact .inl ⟨rfl, rfl⟩ | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      have hhd := hall (a1, a2) (by simp)
      have ho : a1.offset = a2.offset := hhd.1
      unfold relocSiteAt; simp only [List.find?_cons, ho]
      cases hhit : (a2.offset == off) with
      | true => exact .inr ⟨a1, a2, rfl, rfl, ho.trans (beq_iff_eq.mp hhit), by simp, hhd.2⟩
      | false =>
        rcases ih (by simpa using hlen) (fun p hp => hall p (by simp [hp])) with
          ⟨h1, h2⟩ | ⟨r1, r2, h1, h2, hor, hmem, hp⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨r1, r2, h1, h2, hor, by simp [hmem], hp⟩

private theorem fastCodeAtomRealizesWords_eq {a1 a2 : CodeAtom}
    {pl : LinkPlacement} {base : BitVec 64}
    (hbytes : a1.bytes = a2.bytes) (hlen : a1.relocs.length = a2.relocs.length)
    (hall : ∀ p ∈ List.zip a1.relocs a2.relocs, fastRelocPairMatches a1.id a2.id pl p.1 p.2)
    (hadj : ∀ p ∈ List.zip a1.relocs a2.relocs, ∀ q ∈ List.zip a1.relocs a2.relocs,
      q.1.offset = p.1.offset + 4 → (p.1.target == q.1.target) = (p.2.target == q.2.target)) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a1 pl base n off atomRest sliceRest =
        codeAtomRealizesWords a2 pl base n off atomRest sliceRest := by
  have hrelAt : ∀ off,
      (relocSiteAt a1.relocs off = none ∧ relocSiteAt a2.relocs off = none) ∨
      (∃ r1 r2, relocSiteAt a1.relocs off = some r1 ∧ relocSiteAt a2.relocs off = some r2 ∧
        r1.offset = off ∧ (r1, r2) ∈ List.zip a1.relocs a2.relocs ∧
        fastRelocPairMatches a1.id a2.id pl r1 r2) :=
    fastFindZipMatch hlen fun p hp => ⟨(hall p hp).1, hall p hp⟩
  have hrelax : ∀ (f : CodeAtom → Nat → Option (BitVec 32 × RelocSite)),
      (f = relaxableAdrpAddAt ∨ f = relaxableGotPairAt ∨ f = relaxableTlsIePairAt) →
      ∀ off, (f a1 off = none ∧ f a2 off = none) ∨
        (∃ rd r1 r2, f a1 off = some (rd, r1) ∧ f a2 off = some (rd, r2) ∧
          fastRelocPairMatches a1.id a2.id pl r1 r2) := by
    intro f hf off
    rcases hf with rfl | rfl | rfl <;> (
      first | unfold relaxableAdrpAddAt | unfold relaxableGotPairAt | unfold relaxableTlsIePairAt
      rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, ho1, hm1, hpm1⟩
      · rw [hn1, hn2]; exact .inl ⟨rfl, rfl⟩
      · rw [hs1, hs2]; dsimp only; rw [hpm1.2.1, hpm1.2.2.1]
        split
        · exact .inl ⟨rfl, rfl⟩
        · rcases hrelAt (off + 4) with ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', ho2, hm2, hpm2⟩
          · rw [hn1', hn2']; exact .inl ⟨rfl, rfl⟩
          · rw [hs1', hs2']; dsimp only
            rw [hbytes, hpm2.2.1, hpm2.2.2.1, hadj (r1, r2) hm1 (r1', r2') hm2 (by dsimp only; omega)]
            split
            · exact .inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
            · exact .inl ⟨rfl, rfl⟩)
  have hadrp := hrelax relaxableAdrpAddAt (.inl rfl)
  have hgot := hrelax relaxableGotPairAt (.inr (.inl rfl))
  have htls := hrelax relaxableTlsIePairAt (.inr (.inr rfl))
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off atomRest sliceRest
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      rcases hrelAt off with ⟨h1, h2⟩ | ⟨_, _, h1, h2, ho, _, hpm⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact fastSingleReloc_eq ho hpm
    | k' + 2 =>
      simp only [codeAtomRealizesWords]
      rcases hadrp off with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, hpm⟩
      · rw [h1, h2]
        rcases hgot off with ⟨h1g, h2g⟩ | ⟨_, _, _, h1g, h2g, hpm⟩
        · rw [h1g, h2g]
          rcases htls off with ⟨h1t, h2t⟩ | ⟨_, _, _, h1t, h2t, hpm⟩
          · rw [h1t, h2t]
            have hword :
                (match relocSiteAt a1.relocs off with
                  | none => word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0
                  | some r => singleRelocRealizesWord a1.id pl (base + BitVec.ofNat 64 off) off
                      (word32OfBytesLE atomRest 0) (word32OfBytesLE sliceRest 0) r) =
                (match relocSiteAt a2.relocs off with
                  | none => word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0
                  | some r => singleRelocRealizesWord a2.id pl (base + BitVec.ofNat 64 off) off
                      (word32OfBytesLE atomRest 0) (word32OfBytesLE sliceRest 0) r) := by
              rcases hrelAt off with ⟨hr1, hr2⟩ | ⟨_, _, hr1, hr2, ho, _, hpm⟩
              · rw [hr1, hr2]
              · rw [hr1, hr2]; exact fastSingleReloc_eq ho hpm
            exact congrArg₂ (· && ·) hword (ih (k' + 1) (by omega) (off + 4) _ _)
          · rw [h1t, h2t]; dsimp only
            rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1, ih k' (by omega) (off + 8) _ _]
        · rw [h1g, h2g]; dsimp only
          rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1, ih k' (by omega) (off + 8) _ _]
      · rw [h1, h2]; dsimp only; rw [hpm.2.2.2.1, ih k' (by omega) (off + 8) _ _]

/-- Fast `O(R)` transfer `CodeAtomLoaded a2 pl ⊢ CodeAtomLoaded a1 pl` under a shared placement. -/
theorem codeAtomLoaded_transfer_fast {a1 a2 : CodeAtom} {pl : LinkPlacement}
    (hmatch : codeAtomRelocsMatchFast a1 a2 pl = true) :
    CodeAtomLoaded a2 pl ⊢ CodeAtomLoaded a1 pl := by
  unfold codeAtomRelocsMatchFast at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨hbytes, halign⟩, haddr⟩, hlen⟩, hall0⟩, hsort⟩, hadj0⟩
  have hall : ∀ p ∈ List.zip a1.relocs a2.relocs, fastRelocPairMatches a1.id a2.id pl p.1 p.2 := by
    intro ⟨r1, r2⟩ hp
    have h := hall0 (r1, r2) hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, htgt⟩, h8⟩
    rcases htgt with heq | ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩
    · unfold fastRelocPairMatches; dsimp only; rw [heq, h3]; exact ⟨h1, h2, rfl, rfl, rfl, rfl, rfl, h8⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hadj : ∀ p ∈ List.zip a1.relocs a2.relocs, ∀ q ∈ List.zip a1.relocs a2.relocs,
      q.1.offset = p.1.offset + 4 → (p.1.target == q.1.target) = (p.2.target == q.2.target) :=
    fun _ hp _ hq hoff => relocsAdjTarget_of_offset_add4 hsort hadj0 hp hq hoff
  have hrelAll :
      a1.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a1.bytes.length)) =
      a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) := by
    rw [hbytes]
    have haux : ∀ (l1 l2 : List RelocSite), l1.length = l2.length →
        (∀ p ∈ List.zip l1 l2, p.1.offset = p.2.offset) →
        l1.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) =
        l2.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) := by
      intro l1; induction l1 with
      | nil => intro l2 hl _; cases l2 with | nil => rfl | cons _ _ => simp at hl
      | cons x1 xs1 ih =>
        intro l2 hl ho; cases l2 with
        | nil => simp at hl
        | cons x2 xs2 =>
          have hho : x1.offset = x2.offset := ho (x1, x2) (by simp)
          simp only [List.all_cons, hho]
          congr 1; exact ih xs2 (by simpa using hl) (fun p hp => ho p (by simp [hp]))
    exact haux a1.relocs a2.relocs hlen (fun p hp => (hall p hp).1)
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [haddr]; refine pure_sepConj_intro_left ?_ Entails.rfl
  rw [← hreal]; unfold codeAtomRealizesSlice; dsimp only
  rw [haddr, halign, hrelAll, fastCodeAtomRealizesWords_eq hbytes hlen hall hadj, hbytes]

/-! ## 3. Subsystem Projections (`MutantLoadedPlus`, `CliParsePrimaryCtx`, `CliAllLoadedCtx`) -/

/-- Augments a carved mutant `LoadedCtx` with the overlapping `Runtime`/`PanicHook`
code and `.rodata` atoms merged with `VerifiedLibraries.{MuslRust,RustStd}`. -/
def MutantLoadedPlus (pl : LinkPlacement) (base : SepProp) : SepProp :=
  base ∗
  CodeAtomLoaded Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ∗
  RODataAtomLoaded Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl ∗
  CodeAtomLoaded Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded Runtime.bcmpAtom pl ∗
  CodeAtomLoaded Runtime.memcmpAtom pl ∗
  CodeAtomLoaded Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl ∗
  CodeAtomLoaded Runtime.aarch64_cas8_acq_relAtom pl ∗
  CodeAtomLoaded Runtime.aarch64_ldadd8_relAtom pl ∗
  CodeAtomLoaded Runtime.aarch64_ldadd8_relaxAtom pl ∗
  CodeAtomLoaded PanicHook.aarch64_ldadd4_relAtom pl ∗
  CodeAtomLoaded Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded Runtime.closeAtom pl ∗
  CodeAtomLoaded Runtime.aio_closeAtom pl ∗
  CodeAtomLoaded PanicHook.getenvAtom pl ∗
  CodeAtomLoaded PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl ∗
  RODataAtomLoaded PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom pl ∗
  RODataAtomLoaded PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom pl

instance instSepPersistentMutantLoadedPlus (pl : LinkPlacement)
    (base : SepProp) [SepPersistent base] : SepPersistent (MutantLoadedPlus pl base) := by
  unfold MutantLoadedPlus; infer_instance

/-- Derives `MutantLoadedPlus pl base` from `base` via `codeAtomLoaded_transfer`,
`roData_of_merged_pl`, and `roData_of_reloc_match`. -/
theorem mutantLoaded_to_plus {pl : LinkPlacement} {base : SepProp} [SepPersistent base]
    (h1 : base ⊢ CodeAtomLoaded RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl)
    (h2 : base ⊢ RODataAtomLoaded RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl)
    (h3 : base ⊢ CodeAtomLoaded RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl)
    (h4 : base ⊢ CodeAtomLoaded RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl)
    (h5 : base ⊢ CodeAtomLoaded RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl)
    (h6 : base ⊢ CodeAtomLoaded RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl)
    (h7 : base ⊢ CodeAtomLoaded RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl := by
      extract_loaded_ctx)
    (h8 : base ⊢ CodeAtomLoaded MuslRust.bcmpAtom pl := by extract_loaded_ctx)
    (h9 : base ⊢ CodeAtomLoaded MuslRust.memcmpAtom pl := by extract_loaded_ctx)
    (h10 : base ⊢ CodeAtomLoaded RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl := by
      extract_loaded_ctx)
    (h11 : base ⊢ CodeAtomLoaded RustStd.aarch64_cas8_acq_relAtom pl := by extract_loaded_ctx)
    (h12 : base ⊢ CodeAtomLoaded RustStd.aarch64_ldadd8_relAtom pl := by extract_loaded_ctx)
    (h13 : base ⊢ CodeAtomLoaded RustStd.aarch64_ldadd8_relaxAtom pl := by extract_loaded_ctx)
    (h14 : base ⊢ CodeAtomLoaded RustStd.aarch64_ldadd4_relAtom pl := by extract_loaded_ctx)
    (h15 : base ⊢ CodeAtomLoaded RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl := by
      extract_loaded_ctx)
    (h16 : base ⊢ RODataAtomLoaded RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl := by
      extract_loaded_ctx)
    (h17 : base ⊢ CodeAtomLoaded RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl := by
      extract_loaded_ctx)
    (h18 : base ⊢ CodeAtomLoaded RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl := by
      extract_loaded_ctx)
    (h19 : base ⊢ CodeAtomLoaded MuslRust.closeAtom pl := by extract_loaded_ctx)
    (h20 : base ⊢ CodeAtomLoaded MuslRust.aio_closeAtom pl := by extract_loaded_ctx)
    (h21 : base ⊢ CodeAtomLoaded MuslRust.getenvAtom pl := by extract_loaded_ctx)
    (h22 : base ⊢ CodeAtomLoaded RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl := by
      extract_loaded_ctx)
    (h23 : base ⊢ RODataAtomLoaded RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom pl := by
      extract_loaded_ctx)
    (h24 : base ⊢ RODataAtomLoaded RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom pl := by
      extract_loaded_ctx)
    (hm1 : codeAtomRelocsMatch Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
      RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl pl = true := by decide)
    (ha2 : pl.atomAddr Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id =
      pl.atomAddr RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id := by decide)
    (hal2 : (pl.atomAddr Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat %
      Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.align.max 1 = 0 := by decide)
    (hm3 : codeAtomRelocsMatch Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
      RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl pl = true := by decide)
    (hm4 : codeAtomRelocsMatch Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
      RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl pl = true := by decide)
    (hm5 : codeAtomRelocsMatch Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
      RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl pl = true := by decide)
    (hm6 : codeAtomRelocsMatch Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
      RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl pl = true := by decide)
    (hm7 : codeAtomRelocsMatch Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom
      RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl pl = true := by decide)
    (hm8 : codeAtomRelocsMatch Runtime.bcmpAtom MuslRust.bcmpAtom pl pl = true := by decide)
    (hm9 : codeAtomRelocsMatch Runtime.memcmpAtom MuslRust.memcmpAtom pl pl = true := by decide)
    (hm10 : codeAtomRelocsMatch Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
      RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl pl = true := by decide)
    (hm11 : codeAtomRelocsMatch Runtime.aarch64_cas8_acq_relAtom
      RustStd.aarch64_cas8_acq_relAtom pl pl = true := by decide)
    (hm12 : codeAtomRelocsMatch Runtime.aarch64_ldadd8_relAtom
      RustStd.aarch64_ldadd8_relAtom pl pl = true := by decide)
    (hm13 : codeAtomRelocsMatch Runtime.aarch64_ldadd8_relaxAtom
      RustStd.aarch64_ldadd8_relaxAtom pl pl = true := by decide)
    (hm14 : codeAtomRelocsMatch PanicHook.aarch64_ldadd4_relAtom
      RustStd.aarch64_ldadd4_relAtom pl pl = true := by decide)
    (hm15 : codeAtomRelocsMatch Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom
      RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl pl = true := by decide)
    (ha16 : pl.atomAddr Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id =
      pl.atomAddr RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id := by decide)
    (hrel16 : dataRelocsMatch RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom
      Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl = true := by decide)
    (hal16 : (pl.atomAddr Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id).toNat %
      Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.align.max 1 = 0 := by decide)
    (hm17 : codeAtomRelocsMatch Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom
      RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl pl = true := by decide)
    (hm18 : codeAtomRelocsMatch Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom
      RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl pl = true := by decide)
    (hm19 : codeAtomRelocsMatch Runtime.closeAtom MuslRust.closeAtom pl pl = true := by decide)
    (hm20 : codeAtomRelocsMatch Runtime.aio_closeAtom MuslRust.aio_closeAtom pl pl = true := by decide)
    (hm21 : codeAtomRelocsMatch PanicHook.getenvAtom MuslRust.getenvAtom pl pl = true := by decide)
    (hm22 : codeAtomRelocsMatch PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom
      RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl pl = true := by decide)
    (ha23 : pl.atomAddr PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id =
      pl.atomAddr RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id := by decide)
    (hrel23 : dataRelocsMatch RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom
      PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom pl = true := by decide)
    (hal23 : (pl.atomAddr PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id).toNat %
      PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.align.max 1 = 0 := by decide)
    (ha24 : pl.atomAddr PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.id =
      pl.atomAddr RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.id := by decide)
    (hrel24 : dataRelocsMatch RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom
      PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom pl = true := by decide)
    (hal24 : (pl.atomAddr PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.id).toNat %
      PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.align.max 1 = 0 := by decide) :
    base ⊢ MutantLoadedPlus pl base := by
  unfold MutantLoadedPlus
  exact dup_entails Entails.rfl
    (dup_entails (Entails.trans h1 (codeAtomLoaded_transfer hm1))
    (dup_entails (roData_of_merged_pl pl _ _ h2 ha2 (by decide) (by decide) rfl rfl hal2)
    (dup_entails (Entails.trans h3 (codeAtomLoaded_transfer hm3))
    (dup_entails (Entails.trans h4 (codeAtomLoaded_transfer hm4))
    (dup_entails (Entails.trans h5 (codeAtomLoaded_transfer hm5))
    (dup_entails (Entails.trans h6 (codeAtomLoaded_transfer hm6))
    (dup_entails (Entails.trans h7 (codeAtomLoaded_transfer hm7))
    (dup_entails (Entails.trans h8 (codeAtomLoaded_transfer hm8))
    (dup_entails (Entails.trans h9 (codeAtomLoaded_transfer hm9))
    (dup_entails (Entails.trans h10 (codeAtomLoaded_transfer hm10))
    (dup_entails (Entails.trans h11 (codeAtomLoaded_transfer hm11))
    (dup_entails (Entails.trans h12 (codeAtomLoaded_transfer hm12))
    (dup_entails (Entails.trans h13 (codeAtomLoaded_transfer hm13))
    (dup_entails (Entails.trans h14 (codeAtomLoaded_transfer hm14))
    (dup_entails (Entails.trans h15 (codeAtomLoaded_transfer hm15))
    (dup_entails (roData_of_reloc_match pl _ _ h16 ha16 (by decide) (by decide) hrel16 hal16)
    (dup_entails (Entails.trans h17 (codeAtomLoaded_transfer hm17))
    (dup_entails (Entails.trans h18 (codeAtomLoaded_transfer hm18))
    (dup_entails (Entails.trans h19 (codeAtomLoaded_transfer hm19))
    (dup_entails (Entails.trans h20 (codeAtomLoaded_transfer hm20))
    (dup_entails (Entails.trans h21 (codeAtomLoaded_transfer hm21))
    (dup_entails (Entails.trans h22 (codeAtomLoaded_transfer hm22))
    (dup_entails (roData_of_reloc_match pl _ _ h23 ha23 (by decide) (by decide) hrel23 hal23)
      (roData_of_reloc_match pl _ _ h24 ha24 (by decide) (by decide) hrel24 hal24))))))))))))))))))))))))

/-- Rewrite a merged `.bss` atom to its co-located canonical `.bss` atom. -/
theorem bssData_eq_of_merged {pl : LinkPlacement} (primary secondary : ObjDataAtom)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (hsz : secondary.size = primary.size := by decide) :
    BssDataAtomInit secondary pl = BssDataAtomInit primary pl := by
  unfold BssDataAtomInit
  rw [haddr, hsz]

/-- Primary atoms of `CliParseLoadedCtx` (excluding the merged `cst16_off30`). -/
abbrev CliParsePrimaryCtx : LinkPlacement → SepProp := MutantCliParsePrimaryCtx

/-- Primary atoms of `LibsignalCliExtraLoaded` (excluding merged `str1_1_off4d`). -/
def LibsignalCliExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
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
  RODataAtomLoaded Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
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

theorem cliParseLoaded_of_primary {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hprim : ctx ⊢ CliParsePrimaryCtx pl) (hcst : ctx ⊢ RODataAtomLoaded Cli.cst16_off30Atom pl) :
    ctx ⊢ CliParseLoadedCtx pl := by
  refine Entails.trans (dup_entails hprim hcst) ?_
  dsimp only [CliParsePrimaryCtx]; unfold MutantCliParsePrimaryCtx CliParseLoadedCtx; sep_perm

theorem cliExtraLoaded_of_primary {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hprim : ctx ⊢ LibsignalCliExtraPrimaryCtx pl)
    (hstr : ctx ⊢ RODataAtomLoaded Protocol.str1_1_off4dAtom pl) :
    ctx ⊢ LibsignalCliExtraLoaded pl := by
  refine Entails.trans (dup_entails hprim hstr) ?_
  unfold LibsignalCliExtraPrimaryCtx LibsignalCliExtraLoaded; sep_perm

theorem cliAllLoaded_of_parts {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmain : ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx pl)
    (hfmt : ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmFmtHelpersCtx pl)
    (hparse : ctx ⊢ CliParseLoadedCtx pl)
    (hdrop : ctx ⊢ LibsignalBinary.Proofs.Cli.StoresDrop1.CliStoresDropLoadedCtx pl)
    (hstores : ctx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresLoadedCtx pl)
    (hspqr : ctx ⊢ LibsignalBinary.Proofs.Cli.SpqrSendPlacement.CliSpqrSendLoadedCtx pl)
    (hmisc : ctx ⊢
      MuslAllocDepsCtx pl ∗ CodeAtomLoaded memsetAtom pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
      MallocngExtCodeCtx pl ∗ CodeAtomLoaded init_have_lse_atomicsAtom pl ∗
      CodeAtomLoaded init_cpu_featuresAtom pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl) :
    ctx ⊢ CliAllLoadedCtx pl := by
  unfold CliAllLoadedCtx
  exact dup_entails hmain
    (dup_entails hfmt (dup_entails hparse (dup_entails hdrop (dup_entails hstores (dup_entails hspqr hmisc)))))

end BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
