/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Generated.V4.HbNewV4

/-!
# Machine Verification of `hashbrown_new` (`CaseStudies.Hashbrown.Proofs.V4.New`)

Verifies `hashbrown_new()` (`x8 = mapPtr`) via ProofLib V4 `Shallow`: materializes
`ptsToUninit mapPtr 32` into mutable Origin 0 (`reaches_materialize_flatSlab`), places the 32-byte
`.rodata` empty-map template in discarded Origin 1 (`mkMem2`), executes the two 128-bit loads and
stores via `wpOps_load_world` / `wpOps_store_world`, and closes via
`reaches_of_regionLiftTerm_noTpidr_bupd`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbNewV4

private def emptyMapHdr (pl : LinkPlacement) : RawMapHdr :=
  { ctrl := pl.atomAddr hbEmptyCtrlDataAtom.id, bucketMask := 0#64, growthLeft := 0#64, items := 0#64 }

private theorem hbNewTemplate_realize_eq (pl : LinkPlacement) :
    realizeRODataBytes hbNewTemplateDataAtom pl = rawMapHdrBytes (emptyMapHdr pl) := by
  have hraw : realizeRODataBytes hbNewTemplateDataAtom pl =
      leBytes64 (pl.resolveTarget (.atom hbEmptyCtrlDataAtom.id 0) 0) ++
        (leBytes64 0#64 ++ (leBytes64 0#64 ++ leBytes64 0#64)) := rfl
  rw [hraw]
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz, BitVec.add_zero,
    rawMapHdrBytes, emptyMapHdr, List.append_assoc]

private theorem splice_copy32 {dst src : Bytes} (hd : dst.length = 32) (hs : src.length = 32) :
    spliceBytes (spliceBytes dst 0 16 ((src.drop 0).take 16)) 16 16 ((src.drop 16).take 16) = src := by
  unfold spliceBytes
  have h16 : (src.take 16).length = 16 := by rw [List.length_take, hs]; decide
  have hd16 : (src.drop 16).take 16 = src.drop 16 :=
    List.take_of_length_le (by rw [List.length_drop, hs]; decide)
  have hd32 : (src.take 16 ++ dst.drop 16).drop 32 = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_append, h16, List.length_drop, hd]; decide)
  rw [List.take_zero, List.drop_zero, List.nil_append, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega), hd16, hd32, List.append_nil, List.take_append_drop]

private def hbNewEnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun _ => pl.atomAddr hbNewTemplateDataAtom.id
    calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }

private theorem hbNewEnvCtx_syms (pl : LinkPlacement) :
    ∀ desc ∈ hbNew_hints.syms,
      (hbNewEnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hmem
  simp only [hbNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
  have hid : lanon_b95e6117cdb27b44b433125271dada84_1AtomId = hbNewTemplateDataAtom.id := rfl
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [hbNewEnvCtx, hid, LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz, BitVec.add_zero]

/-- Atom-level contract for `hbNewAtom` (`hashbrown_new`). -/
theorem hb_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (htmpl : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbNewAtom.id) ctx (hbNewSpec block mapPtr) := by
  have hVen : ctx ⊢ AtomVeneersLoaded hbNewAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hLower := hbNew_lowerSound onExit pl ctx (hbNewEnvCtx pl) hcode hVen (hbNewEnvCtx_syms pl)
  let tmplAddr := pl.atomAddr hbNewTemplateDataAtom.id
  let emptyHdr := emptyMapHdr pl
  let emptyBytes := rawMapHdrBytes emptyHdr
  let emptyCtrlPts : SepProp :=
    ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY)
  have hCtxRo : ctx ⊢ (ptsTo tmplAddr .discarded emptyBytes ∗ emptyCtrlPts) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono
      (Entails.trans htmpl (Entails.trans (roDataAtomLoaded_realizes_bytes _ pl)
        (by rw [hbNewTemplate_realize_eq pl]; exact Entails.rfl)))
      (Entails.trans hempty (roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl))))
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [hbNewSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = mapPtr ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit mapPtr 32 ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsTo tmplAddr .discarded emptyBytes ∗ emptyCtrlPts)))
    (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx)))
      (Entails.trans (Q := ctx ∗ _) (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hCtxRo) (by sep_perm)))) ?_
  refine Reaches.pure_left fun ⟨hx8, hne, hal, hbnd⟩ => ?_
  refine reaches_materialize_flatSlab mapPtr 32 hbnd fun slab hBase hLen => ?_
  let oDst : Origin := ⟨.mut, ⟨mapPtr, 32⟩⟩
  let oTmpl : Origin := ⟨.immut .discarded, ⟨tmplAddr, 32⟩⟩
  let w0 : WorldState SepProp := ⟨mkMem2 oDst slab.toBytes oTmpl emptyBytes, emptyCtrlPts⟩
  have hSlabLen : slab.toBytes.length = 32 := by rw [slab.toBytes_length, hLen]
  have hWs0 : w0.mem.WellSized := wellSized_mkMem2 hSlabLen (rawMapHdrBytes_length emptyHdr)
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (slab.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
        ptsTo tmplAddr .discarded emptyBytes ∗ emptyCtrlPts)) (by sep_perm) ?_
  refine reaches_of_regionLiftTerm_noTpidr_bupd
    (stSpec := sepPropState) (rv := { entry := hbNew_l2.entry, bodyBlocks := [], exits := [] })
    (pre := fun args w => args = [.int .w64 mapPtr] ∧ w = w0) (exitPost := fun _ _ _ => False)
    (hsp := hsp) (hcap := hcap) (hLower := hLower) (hPre := ?_) (hLift := ?_)
  · have hArgs : readCallConvArgs hbNew_cc rb = [.int .w64 rb.x8] := rfl
    rw [hArgs]
    refine Entails.trans ?_ (sepExists_intro _ w0)
    refine pure_sepConj_intro_left ⟨by rw [hx8], rfl⟩ ?_
    rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq]
    change (ptsTo slab.base .full slab.toBytes ∗ ptsTo tmplAddr .discarded emptyBytes ∗ emptyCtrlPts) ⊢ _
    rw [hBase]; dsimp only [w0, oDst, oTmpl, Kind.dq]; sep_perm
  · intro _ab args w F ⟨hargs, hw⟩ _hExit
    subst hargs; subst hw
    wp_erased_steps
    have hResTmpl0 : Resolves w0.mem.origins tmplAddr 16 ⟨1, 0, 16⟩ :=
      ⟨rfl, oTmpl, rfl, hpl.new_tmpl_bound, by dsimp only [oTmpl]; omega, (BitVec.add_zero tmplAddr).symm⟩
    have hResTmpl16 : Resolves w0.mem.origins (tmplAddr + 16#64) 16 ⟨1, 16, 16⟩ :=
      ⟨rfl, oTmpl, rfl, hpl.new_tmpl_bound, Nat.le_refl 32, rfl⟩
    have hResDst0 : Resolves w0.mem.origins mapPtr 16 ⟨0, 0, 16⟩ :=
      ⟨rfl, oDst, rfl, hbnd, by dsimp only [oDst]; omega, (BitVec.add_zero mapPtr).symm⟩
    have hWrDst0 : Writable w0.mem.origins ⟨0, 0, 16⟩ := ⟨oDst, rfl, rfl, hbnd, by dsimp only [oDst]; omega⟩
    have hSym0 : arm64V4Arch.symAddr (hbNewEnvCtx pl) 0 = tmplAddr := rfl
    rw [hSym0]
    -- Two 128-bit loads from `.rodata` Origin 1 + two 128-bit stores to `.mut` Origin 0
    refine wpOps_load_world (s := ⟨1, 0, 16⟩) (o := oTmpl) rfl rfl hResTmpl0 hWs0 ?_
    wp_erased_steps
    refine wpOps_load_world (s := ⟨1, 16, 16⟩) (o := oTmpl) rfl rfl hResTmpl16 hWs0 ?_
    refine wpOps_store_world (s := ⟨0, 0, 16⟩) rfl hWrDst0 hResDst0 hWs0 ?_
    dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [Val.encodeLE_decodeLE .w128 (readSlice_length_of_resolves hResTmpl0 hWs0)]
    let w1 := w0.withMem (w0.mem.writeSlice ⟨0, 0, 16⟩ (w0.mem.readSlice ⟨1, 0, 16⟩))
    have hWs1 : w1.mem.WellSized :=
      wellSized_writeSlice hWs0 (readSlice_length_of_resolves hResTmpl0 hWs0) fun o ho => by
        cases ho; dsimp only [oDst]; omega
    wp_erased_steps
    refine wpOps_store_world (s := ⟨0, 16, 16⟩) rfl
      ⟨oDst, rfl, rfl, hbnd, Nat.le_refl 32⟩ ⟨rfl, oDst, rfl, hbnd, Nat.le_refl 32, rfl⟩ hWs1 ?_
    dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [Val.encodeLE_decodeLE .w128 (readSlice_length_of_resolves hResTmpl16 hWs0)]
    wp_erased_steps
    refine Entails.trans (sepConj_elim_left _ _) (Entails.trans ?_ (bupd_intro _))
    refine retPost_intro fun _rb' _ => ?_
    let stFinal := w1.mem.writeSlice ⟨0, 16, 16⟩ (w0.mem.readSlice ⟨1, 16, 16⟩)
    have hFinal0 : stFinal.bytes 0 = emptyBytes := by
      dsimp only [stFinal, w1, WorldState.withMem]; v4_origin_rw
      exact splice_copy32 hSlabLen (rawMapHdrBytes_length emptyHdr)
    have hInterpFinal : interp (L := AtomSep.IPM.instIpmLogicAtomSep) stFinal =
        (rawMapHdrOwn mapPtr .full emptyHdr ∗ ptsTo tmplAddr .discarded emptyBytes) := by
      have hEq : interp (L := AtomSep.IPM.instIpmLogicAtomSep) stFinal =
          interp (L := AtomSep.IPM.instIpmLogicAtomSep) (mkMem2 oDst (stFinal.bytes 0) oTmpl emptyBytes) := by
        dsimp only [interp, stFinal, w1, w0, WorldState.withMem, MemState.writeSlice,
          MemState.writeOrigin, mkMem2]; rfl
      rw [hEq, hFinal0, interp_mkMem2_eq, ← rawMapHdrOwn_eq_ptsTo]
    rw [interpWorld_atom_eq, sepPropState_interp]
    change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) stFinal ∗ emptyCtrlPts) ⊢ _
    rw [hInterpFinal]
    dsimp only [U64MapOwn, TableBackingOwn]
    refine Entails.trans (Q := (rawMapHdrOwn mapPtr .full emptyHdr ∗ emptyCtrlPts) ∗
      ptsTo tmplAddr .discarded emptyBytes) (by sep_perm) ?_
    refine Entails.trans (sepConj_elim_left _ _) (Entails.trans ?_ (sepExists_intro _ emptyHdr))
    simp only [List.isEmpty_nil, ↓reduceIte]
    refine pure_sepConj_intro_left
      ⟨hne, hal, hbnd, Or.inl ⟨rfl, rfl, rfl⟩,
        ⟨List.Pairwise.nil, rfl, fun _ _ => ⟨fun h => by simp [assocLookup] at h, fun ⟨_, h⟩ => by simp at h⟩⟩⟩ ?_
    exact sepConj_mono_right _ (pure_sepConj_intro_left
      ⟨trivial, rfl, rfl, rfl, hpl.empty_ctrl_nonnull, hpl.empty_ctrl_align, hpl.empty_ctrl_bound⟩
      Entails.rfl)

/-- Symbol-level contract for `hashbrown_new` matching `HashbrownMapOps.new_ok`. -/
@[fn_spec "hashbrown_new"]
theorem hb_new_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (htmpl : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_new") ctx (hbNewSpec block mapPtr) := by
  rw [hpl.sym_hb_new]
  exact hb_new_atom_ok block mapPtr hpl hcode htmpl hempty

end CaseStudies.Hashbrown.Proofs.V4

end
