/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import

/-!
# Shared Mutant-to-Clean Sub-Atom Transfer Kit (`Common.SubAtomKit`)

Provides image-free `LinkPlacement` relocation-transfer helpers so that straight-line or
block-level proofs written once against clean sub-atoms carved with `carveSubAtom` can be reused
directly on mutated code atoms (e.g. `Bug12DecryptSignal`, `Bug08`/`Bug14`/`Bug04` prekey
decryption, and `InitBob` / `TryDecrypt` variants) without duplicating `sym_steps` proofs or hex
byte arrays.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.SubAtomKit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Entails Reaches SepPersistent SepProp
  pers_dup pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left sepConj_elim_right
  sepConj_mono_left sepExists_mono
)
open Arm64.Obj (RelocKind)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement RelocSite TargetRef
  codeAtomRealizesSlice codeAtomRealizesWords relaxableAdrpAddAt relaxableGotPairAt
  relaxableTlsIePairAt relocSiteAt relocSiteAt_some singleRelocRealizesWord
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  codeAtomLoaded_rebindAtoms rebindPlAtoms remapAtomId remapReloc remapTarget remapTargetInj
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom shiftAtomPl shiftAtomPl_atomAddr_ne
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers shiftAtomPl_symAddr_apply
)

/-- Place `subId` at an arbitrary virtual address `addr` while leaving all other atoms, symbols,
GOT slots, and veneers unchanged from `pl`. -/
@[expose] def placeAtomAt (pl : LinkPlacement) (subId : AtomId) (addr : BitVec 64) :
    LinkPlacement :=
  { pl with
    atomAddr := fun id => if id == subId then addr else pl.atomAddr id }

theorem placeAtomAt_self (pl : LinkPlacement) (subId : AtomId) (addr : BitVec 64) :
    (placeAtomAt pl subId addr).atomAddr subId = addr := by
  simp [placeAtomAt]

theorem placeAtomAt_ne (pl : LinkPlacement) (subId id : AtomId) (addr : BitVec 64)
    (hne : id ≠ subId := by decide) :
    (placeAtomAt pl subId addr).atomAddr id = pl.atomAddr id := by
  simp [placeAtomAt, hne]

@[simp] theorem placeAtomAt_symAddr (pl : LinkPlacement) (subId : AtomId) (addr : BitVec 64) :
    (placeAtomAt pl subId addr).symAddr = pl.symAddr := rfl

theorem placeAtomAt_no_veneers {pl : LinkPlacement} {subId : AtomId} {addr : BitVec 64}
    (h : ∀ id off, pl.veneerAt id off = none) :
    ∀ id off, (placeAtomAt pl subId addr).veneerAt id off = none :=
  h

theorem liftPlaceSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (addr : BitVec 64) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((placeAtomAt pl subAtom.id addr).symAddr sym)
      (CodeAtomLoaded subAtom (placeAtomAt pl subAtom.id addr) ∗ ctx) spec :=
  AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftPlaceAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (addr : BitVec 64) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((placeAtomAt pl subAtom.id addr).atomAddr calleeId)
      (CodeAtomLoaded subAtom (placeAtomAt pl subAtom.id addr) ∗ ctx) spec := by
  rw [placeAtomAt_ne pl subAtom.id calleeId addr hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

/-- Whether a relocation kind inspects `pl.gotSlot`. -/
@[expose] def usesGotSlot : RelocKind → Bool
  | .adrGotPage | .ld64GotLo12Nc | .tlsieAdrGottprelPage21 | .tlsieLd64GottprelLo12Nc => true
  | _ => false

/-- Decidable check that no relocation site in `rs` uses a GOT/TLS-IE slot on an `.atom` target. -/
@[expose] def noAtomGotRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => match r.target with
    | .atom _ _ => !usesGotSlot r.kind
    | .sym _ _ => true

private theorem singleRelocRealizesWord_congr {a : CodeAtom} {pl1 pl2 : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hr : r ∈ a.relocs)
    (hven : ∀ off', pl1.veneerAt a.id off' = pl2.veneerAt a.id off')
    (htb : ∀ r' ∈ a.relocs, pl1.targetBase r'.target = pl2.targetBase r'.target)
    (huw : ∀ r' ∈ a.relocs, pl1.isUndefWeakTarget r'.target = pl2.isUndefWeakTarget r'.target)
    (hgot : ∀ r' ∈ a.relocs, usesGotSlot r'.kind = true →
      pl1.gotSlot r'.target = pl2.gotSlot r'.target) :
    singleRelocRealizesWord a.id pl1 pc off w0 wElf r =
      singleRelocRealizesWord a.id pl2 pc off w0 wElf r := by
  have hres : pl1.resolveTarget r.target r.addend = pl2.resolveTarget r.target r.addend := by
    unfold LinkPlacement.resolveTarget; rw [htb r hr]
  unfold singleRelocRealizesWord
  cases hk : r.kind <;> simp only [hres, hven, huw r hr]
  all_goals try rw [hgot r hr (by simp [hk, usesGotSlot])]

private theorem codeAtomRealizesWords_congr (a : CodeAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64)
    (hven : ∀ off', pl1.veneerAt a.id off' = pl2.veneerAt a.id off')
    (htb : ∀ r ∈ a.relocs, pl1.targetBase r.target = pl2.targetBase r.target)
    (huw : ∀ r ∈ a.relocs, pl1.isUndefWeakTarget r.target = pl2.isUndefWeakTarget r.target)
    (hgot : ∀ r ∈ a.relocs, usesGotSlot r.kind = true →
      pl1.gotSlot r.target = pl2.gotSlot r.target) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a pl1 base n off atomRest sliceRest =
        codeAtomRealizesWords a pl2 base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, _, _ => by
    unfold codeAtomRealizesWords; dsimp only
    cases hr : relocSiteAt a.relocs off with
    | none => rfl
    | some r => exact singleRelocRealizesWord_congr (relocSiteAt_some hr).1 hven htb huw hgot
  | k' + 2, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords; dsimp only
    have htail2 := codeAtomRealizesWords_congr a pl1 pl2 base hven htb huw hgot
      k' (off + 8) (atomRest.drop 8) (sliceRest.drop 8)
    cases ha : relaxableAdrpAddAt a off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      have hmem : r1 ∈ a.relocs := by
        unfold relaxableAdrpAddAt at ha
        cases hr1 : relocSiteAt a.relocs off with
        | none => simp [hr1] at ha
        | some r0 =>
          simp only [hr1] at ha
          split at ha
          · cases ha
          · cases hr2 : relocSiteAt a.relocs (off + 4) with
            | none => simp [hr2] at ha
            | some r2 =>
              simp only [hr2] at ha
              split at ha
              · injection ha with hEq; cases hEq; exact (relocSiteAt_some hr1).1
              · cases ha
      have hres : pl1.resolveTarget r1.target r1.addend = pl2.resolveTarget r1.target r1.addend := by
        unfold LinkPlacement.resolveTarget; rw [htb r1 hmem]
      simp only [hres, htail2]
    | none =>
      cases hg : relaxableGotPairAt a off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        have hmem_kind : r1 ∈ a.relocs ∧ usesGotSlot r1.kind = true := by
          unfold relaxableGotPairAt at hg
          cases hr1 : relocSiteAt a.relocs off with
          | none => simp [hr1] at hg
          | some r0 =>
            simp only [hr1] at hg
            split at hg
            · cases hg
            · next hne =>
              have hkind : r0.kind = .adrGotPage := (by simpa using hne : r0.kind = .adrGotPage ∧ r0.addend = 0).1
              cases hr2 : relocSiteAt a.relocs (off + 4) with
              | none => simp [hr2] at hg
              | some r2 =>
                simp only [hr2] at hg
                split at hg
                · injection hg with hEq; cases hEq
                  exact ⟨(relocSiteAt_some hr1).1, by simp [hkind, usesGotSlot]⟩
                · cases hg
        simp only [htb r1 hmem_kind.1, hgot r1 hmem_kind.1 hmem_kind.2, htail2]
      | none =>
        cases ht : relaxableTlsIePairAt a off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          have hmem_kind : r1 ∈ a.relocs ∧ usesGotSlot r1.kind = true := by
            unfold relaxableTlsIePairAt at ht
            cases hr1 : relocSiteAt a.relocs off with
            | none => simp [hr1] at ht
            | some r0 =>
              simp only [hr1] at ht
              split at ht
              · cases ht
              · next hne =>
                have hkind : r0.kind = .tlsieAdrGottprelPage21 :=
                  (by simpa using hne : r0.kind = .tlsieAdrGottprelPage21 ∧ r0.addend = 0).1
                cases hr2 : relocSiteAt a.relocs (off + 4) with
                | none => simp [hr2] at ht
                | some r2 =>
                  simp only [hr2] at ht
                  split at ht
                  · injection ht with hEq; cases hEq
                    exact ⟨(relocSiteAt_some hr1).1, by simp [hkind, usesGotSlot]⟩
                  · cases ht
          simp only [htb r1 hmem_kind.1, hgot r1 hmem_kind.1 hmem_kind.2, htail2]
        | none =>
          have htail1 := codeAtomRealizesWords_congr a pl1 pl2 base hven htb huw hgot
            (k' + 1) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
          cases hr : relocSiteAt a.relocs off with
          | none => simp only [htail1]
          | some r =>
            simp only [singleRelocRealizesWord_congr (relocSiteAt_some hr).1 hven htb huw hgot, htail1]
termination_by structural n => n

/-- Congruence of `CodeAtomLoaded a pl` across two `LinkPlacement`s agreeing on `a`'s address,
veneers, and every relocation target used by `a`. -/
theorem codeAtomLoaded_congr_pl {a : CodeAtom} {pl1 pl2 : LinkPlacement}
    (hself : pl1.atomAddr a.id = pl2.atomAddr a.id)
    (hven : ∀ off, pl1.veneerAt a.id off = pl2.veneerAt a.id off)
    (htb : ∀ r ∈ a.relocs, pl1.targetBase r.target = pl2.targetBase r.target)
    (huw : ∀ r ∈ a.relocs, pl1.isUndefWeakTarget r.target = pl2.isUndefWeakTarget r.target)
    (hgot : ∀ r ∈ a.relocs, usesGotSlot r.kind = true →
      pl1.gotSlot r.target = pl2.gotSlot r.target) :
    CodeAtomLoaded a pl1 ⊢ CodeAtomLoaded a pl2 := by
  unfold CodeAtomLoaded
  refine sepExists_mono fun slice => ?_
  refine pure_sepConj_elim_left fun hreal => ?_
  have hreal2 : codeAtomRealizesSlice a pl2 slice = true := by
    unfold codeAtomRealizesSlice at hreal ⊢; dsimp only at hreal ⊢
    rw [← hself, ← codeAtomRealizesWords_congr a pl1 pl2 (pl1.atomAddr a.id) hven htb huw hgot]
    exact hreal
  rw [← hself]
  exact pure_sepConj_intro_left hreal2 Entails.rfl

/-- Extract a clean `subClean` window from a clean `parent` at `startOff` directly under
`placeAtomAt pl subClean.id (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)`. -/
theorem codeAtomLoaded_subAtom_place {parent subClean : CodeAtom} {pl : LinkPlacement}
    {startOff : Nat}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hok : checkSubCodeAtom parent subClean startOff = true)
    (hnotSelf : subClean.relocs.all (fun r => match r.target with
      | .atom id _ => id != subClean.id | .sym _ _ => true) = true := by decide) :
    CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded subClean
        (placeAtomAt pl subClean.id (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) := by
  refine Entails.trans (codeAtomLoaded_subAtom hok) (codeAtomLoaded_congr_pl ?_ ?_ ?_ ?_ ?_)
  · rw [shiftAtomPl_atomAddr_self, placeAtomAt_self]
  · intro off; rw [shiftAtomPl_no_veneers hno_ven, placeAtomAt_no_veneers hno_ven]
  · intro r hr
    have hns := List.all_eq_true.mp hnotSelf r hr
    cases ht : r.target with
    | sym s w => rfl
    | atom id off =>
      rw [ht] at hns
      have hne : id ≠ subClean.id := by simpa using hns
      simp [LinkPlacement.targetBase, shiftAtomPl_atomAddr_ne _ _ _ _ _ hne,
        placeAtomAt_ne _ _ _ _ hne]
  · intro r _; cases r.target <;> rfl
  · intro r _ _; rfl

/-- Extract a clean `subClean` window from a mutated `parent` at `startOff` under `placeAtomAt`,
remapping `.atom` relocation targets via `pairs` whose addresses already agree under `pl`. -/
theorem codeAtomLoaded_subAtom_rebind_place
    {parent subRaw subClean : CodeAtom} {pl : LinkPlacement}
    {startOff : Nat} {pairs : List (AtomId × AtomId)}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hok : checkSubCodeAtom parent subRaw startOff = true)
    (hself : remapAtomId pairs subClean.id = subRaw.id)
    (hbytes : subRaw.bytes = subClean.bytes)
    (hrelocs : subRaw.relocs = subClean.relocs.map (remapReloc pairs))
    (halign : Nat.max subRaw.align 4 % Nat.max subClean.align 4 = 0)
    (hinj : remapTargetInj pairs subClean.relocs = true)
    (hnoGot : noAtomGotRelocs subClean.relocs = true)
    (hnotSelf : subClean.relocs.all (fun r => match r.target with
      | .atom id _ => id != subClean.id && remapAtomId pairs id != subRaw.id
      | .sym _ _ => true) = true)
    (haddr : ∀ r ∈ subClean.relocs, match r.target with
      | .atom id _ => pl.atomAddr (remapAtomId pairs id) = pl.atomAddr id
      | .sym _ _ => True) :
    CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded subClean
        (placeAtomAt pl subClean.id (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) := by
  let plShift := shiftAtomPl pl parent.id subRaw.id startOff
  refine Entails.trans (codeAtomLoaded_subAtom hok)
    (Entails.trans (codeAtomLoaded_rebindAtoms subRaw subClean plShift pairs hself hbytes hrelocs
      halign hinj) (codeAtomLoaded_congr_pl ?_ ?_ ?_ ?_ ?_))
  · simp [rebindPlAtoms, hself, plShift, shiftAtomPl_atomAddr_self, placeAtomAt_self]
  · intro off; simp [rebindPlAtoms, plShift, shiftAtomPl_no_veneers hno_ven, placeAtomAt_no_veneers hno_ven]
  · intro r hr
    have hns := List.all_eq_true.mp hnotSelf r hr
    have ha := haddr r hr
    cases ht : r.target with
    | sym s w => rfl
    | atom id off =>
      rw [ht] at hns ha
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hns
      simp [LinkPlacement.targetBase, rebindPlAtoms, remapTarget, plShift,
        shiftAtomPl_atomAddr_ne _ _ _ _ _ hns.2, placeAtomAt_ne _ _ _ _ hns.1, ha]
  · intro r _; cases r.target with
    | atom _ _ => rfl
    | sym _ w => cases w <;> rfl
  · intro r hr hgot
    have hng := List.all_eq_true.mp hnoGot r hr
    cases ht : r.target with
    | sym s w => rfl
    | atom id off => rw [ht] at hng; simp [hgot] at hng

end BugInjection.Proofs.Computational.SynRatchet.SubAtomKit
