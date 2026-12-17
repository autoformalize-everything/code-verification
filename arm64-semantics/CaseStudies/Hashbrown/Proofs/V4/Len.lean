/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Generated.V4.HbLenV4

/-!
# Machine Verification of `hashbrown_len` (`CaseStudies.Hashbrown.Proofs.V4.Len`)

Verifies the 2-instruction `hashbrown_len(&map)` entry point (`ldr x0, [x0, #0x18]; ret`) against
`hbLenSpec` via ProofLib V4 `Shallow` (`HbLenV4.hbLen_lowerSound` +
`abiCallOk_of_regionLiftTerm_noTpidr_noAllocas` + `WorldState SepProp`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbLenV4

private theorem items_eq_ofNat_map_length {entries : List BucketEntry}
    {growthLeft : Nat} {items : BitVec 64} {m : CliMap}
    (hinv : SwissTableInv entries growthLeft items.toNat)
    (href : RefinesAssocMap entries m) :
    items = BitVec.ofNat 64 m.length := by
  have hcnt : items.toNat = entries.countP BucketEntry.isFull := by
    rcases hinv with ⟨rfl, _, h0⟩ | ⟨_, _, _, _, hitems, _⟩
    · simp [h0]
    · exact hitems
  have hlen : items.toNat = m.length := hcnt.trans href.2.1
  rw [← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private abbrev hbLenEnvCtx : Arm64EnvCtx :=
  { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }

/-- Atom-level contract for `hbLenAtom` (`hashbrown_len`). -/
theorem hb_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbLenAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbLenAtom.id) ctx (hbLenSpec block mapPtr entries m) := by
  have hVen : ctx ⊢ AtomVeneersLoaded hbLenAtom pl :=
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
    (abiSpec := hbLenSpec block mapPtr entries m) (stSpec := sepPropState)
    (rv := { entry := hbLen_l2.entry, bodyBlocks := [], exits := [] })
    (pre := pre) (exitPost := fun _ _ _ => False) (hStack := Nat.le_refl 0)
    (hLower := hbLen_lowerSound onExit pl ctx hbLenEnvCtx hcode hVen) (hPre := ?_) (hLift := ?_)
  · intro rb
    have hArgs : readCallConvArgs hbLen_cc rb = [.int .w64 rb.x0] := rfl
    rw [hArgs]
    dsimp only [hbLenSpec, U64MapOwn]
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
    wp_erased_steps
    refine Entails.trans (sepConj_elim_left _ _) (retPost_intro fun rb' hrets => ?_)
    have hRets : readCallConvRets hbLen_cc rb' = [.int .w64 rb'.x0] := rfl
    rw [hRets] at hrets
    have hrx0 : rb'.x0 = BitVec.ofNat 64 m.length := by
      injection hrets with hval
      injection hval with _ hx
      exact hx.trans (items_eq_ofNat_map_length hinv href)
    dsimp only [hbLenSpec, U64MapOwn]
    rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, ← rawMapHdrOwn_eq_ptsTo]
    refine pure_sepConj_intro_left hrx0 (Entails.trans ?_ (sepExists_intro _ h))
    exact pure_sepConj_intro_left ⟨hne, hal, hbnd, hinv, href⟩ Entails.rfl

/-- Symbol-level contract for `hashbrown_len` matching `HashbrownMapOps.len_ok`. -/
@[fn_spec "hashbrown_len"]
theorem hb_len_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbLenAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_len") ctx (hbLenSpec block mapPtr entries m) := by
  rw [hpl.sym_hb_len]
  exact hb_len_atom_ok block mapPtr entries m hcode

end CaseStudies.Hashbrown.Proofs.V4

end
