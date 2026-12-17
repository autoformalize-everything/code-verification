/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.SysconfDecomp

/-!
# MuslRust `sysconf(_SC_PAGESIZE)` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Sysconf`)

Verifies `sysconfAtom` against `sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc` (`_SC_PAGESIZE = 30`,
reading `values_4486Atom` and `[__libc + 0x30] = 4096`) via ProofLib V4 `Shallow` (`NoTpidr`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.SysconfDecomp

private theorem values_4486_bytes_len : values_4486Atom.bytes.length = values_4486Atom.size := by
  decide +kernel

private theorem values_4486_entry30 :
    (values_4486Atom.bytes.drop 60).take 2 = leBytes16 0xff04#16 := by
  decide +kernel

private def sysconfPagesizeV4Spec (pl : LinkPlacement) (dqLibc : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ∃ₛ name : BitVec 64,
      ⌜args = [.int .w64 name] ∧ name.truncate 32 = 30#32⌝ ∗
      ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16) ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64
  post := fun _ rets =>
    ⌜rets = [.int .w64 4096#64]⌝ ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64

private def sysconfEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s = 0 then pl.atomAddr values_4486AtomId
    else if s = 1 then pl.symAddr "__libc"
    else 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem wp_sysconf_pagesize (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) (args : List Val) (ab : AllocaId → BitVec 64) :
    (sysconfPagesizeV4Spec pl dqLibc).pre args ⊢
      wpFnTerm arm64V4Arch .erased (sysconfEnvCtx pl) { tlsBase := 0#64 } sysconf_l2 ab
        ((sysconfPagesizeV4Spec pl dqLibc).post args)
        ((sysconfPagesizeV4Spec pl dqLibc).post args)
        (fun out _ => onExit out) args := by
  dsimp only [sysconfPagesizeV4Spec, ptsToU64]
  refine sepExists_elim fun name => pure_sepConj_elim_left fun ⟨hargs, hname⟩ => ?_
  subst hargs
  refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap _ _ _) (shallow_ptsTo_noWrap _ _ _)) ?_
  refine Entails.trans (by sep_perm :
    (⌜(pl.atomAddr values_4486AtomId + 60#64).toNat + (leBytes16 0xff04#16).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16)) ∗
    (⌜(pl.symAddr "__libc" + 0x30#64).toNat + (leBytes64 4096#64).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64)) ⊢
    ⌜(pl.atomAddr values_4486AtomId + 60#64).toNat + 2 ≤ 2 ^ 64⌝ ∗
    ⌜(pl.symAddr "__libc" + 0x30#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    (ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16) ∗
      ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64))) ?_
  refine pure_sepConj_elim_left fun hNw0 => pure_sepConj_elim_left fun hNw1 => ?_
  let o0 : Origin := ⟨.immut .discarded, ⟨pl.atomAddr values_4486AtomId + 60#64, 2⟩⟩
  let o1 : Origin := ⟨.immut dqLibc, ⟨pl.symAddr "__libc" + 0x30#64, 8⟩⟩
  let st : MemState := memState2 o0 (leBytes16 0xff04#16) o1 (leBytes64 4096#64)
  have hWs : st.WellSized := by
    refine memStateOfEntries_wellSized _ fun i o bs h => ?_
    match i with
    | 0 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    | 1 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    | _ + 2 => simp at h
  have hInterp : Shallow.interp (L := arm64V4Arch.logic) st =
      (ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16) ∗
       ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64)) := by
    change (ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16) ∗
      (ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64) ∗ emp)) = _
    rw [sepConj_emp]
  have hLoad0 : st.loadVal .w16 ⟨0, 0, 2⟩ = .int .w16 0xff04#16 := val_decodeLE_w16 0xff04#16
  have hLoad1 : st.loadVal .w64 ⟨1, 0, 8⟩ = .int .w64 4096#64 := val_decodeLE_w64 4096#64
  refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic) st ∗ emp)
    (by rw [hInterp]; sep_perm) ?_
  -- Block 0: bounds check `name ≤ 250`
  wp_erased_enter
  wp_erased_steps
  refine wpTerm_condBr_split_erased (A := arm64V4Arch) ?_ ?_
  · intro hT
    change ((250#32).ult (name.truncate 32)) = true at hT
    rw [hname] at hT
    cases hT
  · intro _
    -- Block 1: load `values_4486[30] = -252` (`0xff04#16`)
    wp_erased_enter
    wp_erased_steps
    refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0) (w := .w16) (o := o0)
      rfl hNw0 hWs
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          hname, arm64V4Arch, sysconfEnvCtx, o0]
        simp)
      (Nat.le_refl 2) ?_
    rw [hLoad0]
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h => by cases h) fun _ => ?_
    -- Block 2: `cmn w20, #1; b.ge`
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun h => by cases h)
    -- Block 3: `cmn w20, #0x100; b.lt`
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h => by cases h) fun _ => ?_
    -- Block 4: `w1 = w20 & 0xff = 4; cmp w1, #7; b.hi`
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h => by cases h) fun _ => ?_
    -- Block 5: `cmp w1, #5; b.hi`
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h => by cases h) fun _ => ?_
    -- Block 6: `cmp w1, #3; b.eq`
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h => by cases h) fun _ => ?_
    -- Block 7: `b.ls`
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun h => by cases h)
    -- Block 8: load `[__libc + 0x30] = 4096#64`, `csel` -> `4096#64`
    wp_erased_enter
    wp_erased_steps
    refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 1) (off := 0) (w := .w64) (o := o1)
      rfl hNw1 hWs
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          arm64V4Arch, sysconfEnvCtx, o1, BitVec.add_zero]
        exact AtomSep.Pure.pageOf_add_lo12Of (pl.symAddr "__libc" + 0x30#64))
      (Nat.le_refl 8) ?_
    rw [hLoad1]
    wp_erased_steps
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    -- Block 13: ret `4096#64`
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    refine Entails.trans (by rw [hInterp]; sep_perm :
      Shallow.interp (L := arm64V4Arch.logic) st ∗ emp ⊢
        ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64) ∗
        ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16)) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact pure_sepConj_intro_left rfl (Entails.refl _)

private def sysconfPagesizeWithTableSpec (pl : LinkPlacement) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 400
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 30#32⌝ ∗
    ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16) ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64
  post := fun _ rb' =>
    ⌜rb'.x0 = 4096#64⌝ ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64

public section

/-- `sysconfAtom` satisfies `sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc`. -/
theorem sysconf_pagesize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) :
    AbiCallOk onExit (pl.atomAddr sysconfAtom.id)
      (CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl)
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc) := by
  let ctx := CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl
  have hVen : ctx ⊢ AtomLiveVeneersLoaded sysconfAtom sysconf_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    have hnone : ∀ r ∈ sysconfAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        isLiveAtomOffset sysconf_hints r.offset → False := by
      unfold isLiveAtomOffset; decide
    exact False.elim (hnone r hr hkind hlive)
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit sysconfAtom pl ctx
    sysconf_ccTable sysconf_cc sysconf_hints sysconf_l1 (sysconfEnvCtx pl)
    rfl (fun _ h => h) (by decide) (sepConj_elim_left _ _) hVen sysconf_atom_ok
    (fun d _ _ _ hd _ _ _ => by simp [sysconf_hints] at hd)
    (hSyms := fun d hd => by
      simp only [sysconf_hints, List.mem_singleton] at hd
      subst hd
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, sysconfEnvCtx])
    (hDataRefs := fun d hd => by
      simp only [sysconf_hints, List.mem_singleton] at hd
      subst hd
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, sysconfEnvCtx])
  have hLower := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := sysconf_l2) (fnLo := sysconf_l1)
    (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl _)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx) sysconf_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLower1
  have hOk : AbiCallOk onExit (pl.atomAddr sysconfAtom.id) ctx
      (sysconfPagesizeWithTableSpec pl dqLibc) := by
    refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := sysconfPagesizeV4Spec pl dqLibc)
      (by rw [sysconf_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl) (Nat.le_refl 400)
      ?_ ?_ hLower (wp_sysconf_pagesize onExit pl dqLibc)
    · intro rb
      dsimp only [sysconfPagesizeWithTableSpec, sysconfPagesizeV4Spec, readCallConvArgs, sysconf_cc,
        Arm64Loc.readMachineRegs]
      refine pure_sepConj_elim_left fun hname => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb.x0)
      exact pure_sepConj_intro_left ⟨rfl, hname⟩ (Entails.refl _)
    · intro _ rb'
      dsimp only [sysconfPagesizeWithTableSpec, sysconfPagesizeV4Spec, readCallConvRets, sysconf_cc,
        Arm64Loc.readMachineRegs]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = 4096#64 := by
        have h := List.cons.inj hret
        exact Val.int.inj h.1 |>.2 |> eq_of_heq
      exact pure_sepConj_intro_left hx0 (Entails.refl _)
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  have hslice : RODataAtomLoaded values_4486Atom pl ⊢
      ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16) := by
    have hs := roDataAtomLoaded_extract_slice (atom := values_4486Atom) (pl := pl)
      (off := 60) (len := 2) (by decide) rfl values_4486_bytes_len
    rw [values_4486_entry30] at hs
    exact hs
  have hdup : RODataAtomLoaded values_4486Atom pl ⊢
      RODataAtomLoaded values_4486Atom pl ∗
      ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded (leBytes16 0xff04#16) :=
    Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hslice)
  refine Reaches.mono_pre ?_ (hOk rb cap hsp hcap)
  dsimp only [ctx, sysconfPagesizeSpec, sysconfPagesizeWithTableSpec]
  refine Entails.trans
    (sepConj_mono_left _ (sepConj_mono_right _ hdup)) ?_
  sep_perm

@[fn_spec "sysconf"]
theorem sysconf_pagesize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "sysconf" = pl.atomAddr sysconfAtom.id) :
    AbiCallOk onExit (pl.symAddr "sysconf")
      (CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl)
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact sysconf_pagesize_atom_ok onExit pl dqLibc

end -- public section

end VerifiedLibraries.MuslRust
