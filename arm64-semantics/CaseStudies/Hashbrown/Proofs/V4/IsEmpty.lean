/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Generated.V4.HbIsEmptyV4

/-!
# Machine Verification of `hashbrown_is_empty` (`CaseStudies.Hashbrown.Proofs.V4.IsEmpty`)

Verifies the 4-instruction `hashbrown_is_empty(&map)` entry point
(`ldr x8, [x0, #0x18]; cmp x8, #0; cset w0, eq; ret`) against `hbIsEmptySpec` via ProofLib V4
`Shallow` (`HbIsEmptyV4.hbIsEmpty_lowerSound` + `abiCallOk_of_regionLiftTerm_noTpidr_noAllocas` +
`WorldState SepProp`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbIsEmptyV4

private theorem items_beq_zero_eq_isEmpty {entries : List BucketEntry}
    {growthLeft : Nat} {items : BitVec 64} {m : CliMap}
    (hinv : SwissTableInv entries growthLeft items.toNat)
    (href : RefinesAssocMap entries m) :
    (items == 0#64) = m.isEmpty := by
  have hcnt : items.toNat = entries.countP BucketEntry.isFull := by
    rcases hinv with ⟨rfl, _, h0⟩ | ⟨_, _, _, _, hitems, _⟩
    · simp [h0]
    · exact hitems
  have hlen : items.toNat = m.length := hcnt.trans href.2.1
  cases m with
  | nil =>
    have h0 : items = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hlen)
    simp [h0]
  | cons kv rest =>
    have hne : items ≠ 0#64 := by
      intro heq
      rw [heq] at hlen
      simp at hlen
    simp [hne]

private abbrev hbIsEmptyEnvCtx : Arm64EnvCtx :=
  { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }

/-- Atom-level contract for `hbIsEmptyAtom` (`hashbrown_is_empty`). -/
theorem hb_is_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbIsEmptyAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbIsEmptyAtom.id) ctx (hbIsEmptySpec block mapPtr entries m) := by
  have hVen : ctx ⊢ AtomVeneersLoaded hbIsEmptyAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs (by decide))
  let oHdr : Origin := ⟨.mut, ⟨mapPtr, 32⟩⟩
  let pre : MachineRegs → List Val → WorldState SepProp → Prop := fun _ args w =>
    ∃ h : RawMapHdr,
      args = [.int .w64 mapPtr] ∧
      mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
      RefinesAssocMap entries m ∧
      w = ⟨mkMem1 oHdr (rawMapHdrBytes h), TableBackingOwn block h entries⟩
  refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (abiSpec := hbIsEmptySpec block mapPtr entries m) (stSpec := sepPropState)
    (rv := { entry := hbIsEmpty_l2.entry, bodyBlocks := [], exits := [] })
    (pre := pre) (exitPost := fun _ _ _ => False) (hStack := Nat.le_refl 0)
    (hLower := hbIsEmpty_lowerSound onExit pl ctx hbIsEmptyEnvCtx hcode hVen) (hPre := ?_) (hLift := ?_)
  · intro rb
    have hArgs : readCallConvArgs hbIsEmpty_cc rb = [.int .w64 rb.x0] := rfl
    rw [hArgs]
    dsimp only [hbIsEmptySpec, U64MapOwn]
    refine pure_sepConj_elim_left fun hx0 => sepExists_elim fun h =>
      pure_sepConj_elim_left fun ⟨hne, hal, hbnd, hinv, href⟩ => ?_
    refine Entails.trans ?_
      (sepExists_intro _ ⟨mkMem1 oHdr (rawMapHdrBytes h), TableBackingOwn block h entries⟩)
    refine pure_sepConj_intro_left ⟨h, by rw [hx0], hne, hal, hbnd, hinv, href, rfl⟩ ?_
    rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, ← rawMapHdrOwn_eq_ptsTo]
    exact Entails.rfl
  · intro rb _ab args w F ⟨h, hargs, hne, hal, hbnd, hinv, href, hw⟩ _hExit
    subst hargs; subst hw
    wp_erased_steps
    refine wpOps_load_world (s := ⟨0, 24, 8⟩) (o := oHdr)
      rfl rfl ⟨rfl, oHdr, rfl, hbnd, Nat.le_refl 32, rfl⟩ (wellSized_mkMem1 (rawMapHdrBytes_length h)) ?_
    have hRead : Val.decodeLE .w64 ((mkMem1 oHdr (rawMapHdrBytes h)).readSlice ⟨0, 24, 8⟩) =
        .int .w64 h.items :=
      show Val.decodeLE .w64 (((rawMapHdrBytes h).drop 24).take 8) = .int .w64 h.items by
        rw [rawMapHdrBytes_take_24, val_decodeLE_w64]
    rw [hRead]
    dsimp only [L2.cmpPredInvert]
    wp_erased_steps
    refine Entails.trans (sepConj_elim_left _ _) (retPost_intro fun rb' hrets => ?_)
    have hRets : readCallConvRets hbIsEmpty_cc rb' = [.int .w64 rb'.x0] := rfl
    rw [hRets] at hrets
    have hbeq := items_beq_zero_eq_isEmpty hinv href
    have hrx0 : rb'.x0 = (if m.isEmpty then 1#64 else 0#64) := by
      injection hrets with hval
      injection hval with _ hx
      rw [hx]
      simp only [bne, hbeq]
      cases m.isEmpty <;> decide
    dsimp only [hbIsEmptySpec, U64MapOwn]
    rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, ← rawMapHdrOwn_eq_ptsTo]
    refine pure_sepConj_intro_left hrx0 (Entails.trans ?_ (sepExists_intro _ h))
    exact pure_sepConj_intro_left ⟨hne, hal, hbnd, hinv, href⟩ Entails.rfl

/-- Symbol-level contract for `hashbrown_is_empty` matching `HashbrownMapOps.is_empty_ok`. -/
@[fn_spec "hashbrown_is_empty"]
theorem hb_is_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbIsEmptyAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_is_empty") ctx (hbIsEmptySpec block mapPtr entries m) := by
  rw [hpl.sym_hb_is_empty]
  exact hb_is_empty_atom_ok block mapPtr entries m hcode

end CaseStudies.Hashbrown.Proofs.V4

end
