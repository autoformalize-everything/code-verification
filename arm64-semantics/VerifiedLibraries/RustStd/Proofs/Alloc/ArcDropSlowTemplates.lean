/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecDropTemplates
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.Ldadd

/-!
# Parametric `alloc::sync::Arc<T>::drop_slow` Templates

Reusable, pool-polymorphic, placement-generic verification of the three canonical LLVM AArch64
monomorphizations of `alloc::sync::Arc<T>::drop_slow`:

1. **Shared Atomic Capability Bundle (`ArcLdadd8RelOps`)**: abstracts `__aarch64_ldadd8_rel`
   over linear or persistent LSE flag resources, with constructors `ofAtom` and `ofAtomPersistent`;
2. **Parametric `ADD Xd, Xn, #imm12` Encoder & Stepper**: `addXImm12Word`, `decode_addXImm12Word`,
   and `step_addXImm12_in_ctx`;
3. **Template 1 — Sized Non-`Drop` `Arc<T>::drop_slow` (`84` B, 21 insns)**:
   `arc_drop_slow_sized_template_atom_ok`, plus `RustArcInnerAt` / `RustArcUniqueAt` corollaries;
4. **Template 2 — Sized + Out-of-Line `drop_glue<T>` `Arc<T>::drop_slow` (`92` B, 23 insns)**:
   `arc_drop_slow_drop_template_atom_ok`, `arc_drop_slow_drop_of_dropContract`, and
   `RustArcInnerAt` / `RustArcUniqueAt` corollaries;
5. **Template 3 — Unsized Byte-Slice `Arc<str>` / `Arc<[u8]>` Non-`Drop` `drop_slow` (`96` B,
   24 insns)**: `arc_drop_slow_bytes_atom_ok` and live-slice corollary
   `arc_drop_slow_bytes_slice_atom_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Shared `__aarch64_ldadd8_rel` Capability Bundle (`ArcLdadd8RelOps`) -/

/-- Capability bundle for `__aarch64_ldadd8_rel(delta : x0, ptr : x1)` in `Arc::drop_slow`.
    `LseRes` may be `emp` when `__aarch64_have_lse_atomics` is persistent in `Ctx`, or
    `ptsToU8 lseAddr dqLse lseFlag` when threaded linearly. -/
structure ArcLdadd8RelOps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  LseRes : SepProp
  ldaddTarget : TargetRef
  ldadd_not_undef : pl.isUndefWeakTarget ldaddTarget = false
  ldadd_ok : ∀ (old0 : BitVec 64),
    AbiCallOk onExit (pl.resolveTarget ldaddTarget 0) Ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x1.toNat % 8 = 0⌝ ∗ LseRes ∗ ptsToU64 rb.x1 .full old0
        post := fun rb rb' =>
          ⌜rb'.x0 = old0 ∧ CalleeSavedPreserved rb rb'⌝ ∗ LseRes ∗
          ptsToU64 rb.x1 .full (old0 + rb.x0) }

/-- Construct `ArcLdadd8RelOps` from `aarch64_ldadd8_rel_atom_ok` with linear `ptsToU8` LSE
    flag resource. -/
def ArcLdadd8RelOps.ofAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ldaddTarget : TargetRef)
    (hndef : pl.isUndefWeakTarget ldaddTarget = false)
    (htarget : pl.resolveTarget ldaddTarget 0 = pl.atomAddr aarch64_ldadd8_relAtom.id)
    (dqLse : Dfrac) (lseFlag : BitVec 8) :
    ArcLdadd8RelOps onExit pl where
  Ctx := CodeAtomLoaded aarch64_ldadd8_relAtom pl
  LseRes := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag
  ldaddTarget := ldaddTarget
  ldadd_not_undef := hndef
  ldadd_ok old0 := by
    rw [htarget]
    intro rb cap hsp hcap
    have hrun := aarch64_ldadd8_rel_atom_ok onExit pl dqLse lseFlag old0 rb cap hsp hcap
    dsimp only [aarch64Ldadd8Spec] at hrun ⊢
    refine Reaches.conseq Entails.rfl (fun pc' => ?_) hrun
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine pure_sepConj_elim_left fun hcs => ?_
    refine pure_sepConj_intro_left hcs (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx0, hcs⟩ Entails.rfl

/-- Construct `ArcLdadd8RelOps` from `aarch64_ldadd8_rel_atom_ok` with persistent `.discarded`
    LSE flag inside `Ctx` (`LseRes := emp`). -/
def ArcLdadd8RelOps.ofAtomPersistent {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ldaddTarget : TargetRef)
    (hndef : pl.isUndefWeakTarget ldaddTarget = false)
    (htarget : pl.resolveTarget ldaddTarget 0 = pl.atomAddr aarch64_ldadd8_relAtom.id)
    (lseFlag : BitVec 8) :
    ArcLdadd8RelOps onExit pl where
  Ctx :=
    CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag
  LseRes := emp
  ldaddTarget := ldaddTarget
  ldadd_not_undef := hndef
  ldadd_ok old0 := by
    rw [htarget]
    intro rb cap hsp hcap
    let lse : SepProp := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag
    let ctx0 : SepProp := CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗ lse
    have hrun :=
      (AbiCallOk.mono_ctx (ctx' := ctx0)
        (sepConj_elim_left (CodeAtomLoaded aarch64_ldadd8_relAtom pl) lse)
        (aarch64_ldadd8_rel_atom_ok onExit pl .discarded lseFlag old0)) rb cap hsp hcap
    dsimp only [aarch64Ldadd8Spec] at hrun ⊢
    have hdup : ctx0 ⊢ ctx0 ∗ lse :=
      (Entails.of_eq (extract_pers_eq (sepConj_elim_right (CodeAtomLoaded aarch64_ldadd8_relAtom pl) lse))).trans
        (by dsimp only [ctx0]; sep_perm)
    refine Reaches.conseq ?_ (fun pc' => ?_) hrun
    · change (ctx0 ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x1.toNat % 8 = 0⌝ ∗ emp ∗ ptsToU64 rb.x1 .full old0)) ⊢
        (ctx0 ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x1.toNat % 8 = 0⌝ ∗ lse ∗ ptsToU64 rb.x1 .full old0))
      exact (sepConj_mono_left _ hdup).trans (by sep_perm)
    · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine pure_sepConj_elim_left fun hcs => ?_
      refine pure_sepConj_intro_left hcs (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_
      refine pure_sepConj_intro_left ⟨hx0, hcs⟩ ?_
      rw [emp_sepConj]
      exact sepConj_elim_right _ _

/-! ## 2. Parametric `ADD Xd, Xn, #imm12` Encoder, Decoder & Stepper -/

/-- Encode `ADD Xd, Xn, #imm12` (`sf = 1, op = 0, S = 0, sh = 0`). -/
@[expose] def addXImm12Word (rd rn : BitVec 5) (imm12 : Nat) : BitVec 32 :=
  0x91000000#32 ||| ((BitVec.ofNat 32 (imm12 % 4096)) <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private theorem and_submask_arc {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hM : M' &&& M = M') (hV : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M' = u &&& (M' &&& M) := by rw [hM]
    _ = (u &&& M) &&& M' := by rw [BitVec.and_comm M' M, BitVec.and_assoc]
    _ = V &&& M' := by rw [hu]
    _ = V' := hV

private theorem beq_false_of_and_ne_arc {u M V M' target : BitVec 32}
    (hu : u &&& M = V) (hsub : M' &&& M = M) (hne : target &&& M ≠ V) :
    ((u &&& M') == target) = false := by
  refine beq_false_of_ne fun heq => hne ?_
  rw [← heq, BitVec.and_assoc, hsub, hu]

private theorem beq_false_of_hdr_ne_arc {u M V target : BitVec 32}
    (hu : u &&& M = V) (hne : target &&& M ≠ V) : (u == target) = false :=
  beq_false_of_ne fun heq => hne (heq ▸ hu)

private theorem getLsbD_of_mask_arc {u M V : BitVec 32} {i : Nat}
    (hu : u &&& M = V) (hm : M.getLsbD i = true) :
    u.getLsbD i = V.getLsbD i := by
  have h := congrArg (fun x => x.getLsbD i) hu
  simp only [BitVec.getLsbD_and, hm, Bool.and_true] at h
  exact h

private theorem getLsbD_ofNat32_false_ge_arc {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    (BitVec.ofNat 32 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    rfl
  · simp [h32]

private theorem getLsbD_ofNat32_eq_arc {n k i : Nat} (hi : i < k) (hk : k ≤ 32) :
    (BitVec.ofNat 32 n).getLsbD i = (BitVec.ofNat k n).getLsbD i := by
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [hi, show i < 32 by omega]

private theorem getLsbD_setWidth32_bv5_false_ge_arc (r : BitVec 5) {i : Nat} (hi : 5 ≤ i) :
    (r.zeroExtend 32).getLsbD i = false := by
  change (BitVec.setWidth 32 r).getLsbD i = false
  rw [BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    unfold BitVec.getLsbD
    rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) hi))]
    rfl
  · simp [h32]

private theorem getLsbD_setWidth32_bv5_lt_arc (r : BitVec 5) {i : Nat} (hi : i < 5) :
    (r.zeroExtend 32).getLsbD i = r.getLsbD i := by
  change (BitVec.setWidth 32 r).getLsbD i = r.getLsbD i
  rw [BitVec.getLsbD_setWidth]
  simp [show i < 32 by omega]

private theorem addXImm12Word_and_hdr (rd rn : BitVec 5) (imm12 : Nat) :
    addXImm12Word rd rn imm12 &&& 0xffc00000#32 = 0x91000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold addXImm12Word
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases h22 : i < 22
  · have hm := (show ∀ j < 22, (0xffc00000#32).getLsbD j = false by decide) i h22
    have hv := (show ∀ j < 22, (0x91000000#32).getLsbD j = false by decide) i h22
    simp [hm, hv]
  · have himm := getLsbD_ofNat32_false_ge_arc (n := imm12 % 4096) (k := 12) (i := i - 10)
      (Nat.mod_lt _ (by decide)) (by omega)
    have hrn := getLsbD_setWidth32_bv5_false_ge_arc rn (i := i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge_arc rd (i := i) (by omega)
    have hm := (show ∀ j < 32, 22 ≤ j → (0xffc00000#32).getLsbD j = true by decide) i hi (by omega)
    simp [show ¬ i < 10 by omega, show ¬ i < 5 by omega, himm, hrn, hrd, hm]

/-- Kernel-checked `Arm64.decode` theorem for `addXImm12Word`. -/
theorem decode_addXImm12Word (rd rn : BitVec 5) (imm12 : Nat) (himm : imm12 < 4096) :
    Arm64.decode (addXImm12Word rd rn imm12) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits rd) (Reg.fromSPBits rn)
        (BitVec.ofNat 12 imm12) false) := by
  have hu := addXImm12Word_and_hdr rd rn imm12
  have h1 := beq_false_of_hdr_ne_arc hu (target := 0xd503201f#32) (by decide)
  have h2a := beq_false_of_and_ne_arc hu (M' := 0xffe0001f#32) (target := 0xd4000001#32) rfl (by decide)
  have h2b := beq_false_of_and_ne_arc hu (M' := 0xffe0001f#32) (target := 0xd4200000#32) rfl (by decide)
  have h2c := beq_false_of_and_ne_arc hu (M' := 0xfffff01f#32) (target := 0xd503201f#32) rfl (by decide)
  have h2d := beq_false_of_and_ne_arc hu (M' := 0xffff0000#32) (target := 0x00000000#32) rfl (by decide)
  have h2e := beq_false_of_and_ne_arc hu (M' := 0xffffffe0#32) (target := 0xd50b7420#32) rfl (by decide)
  have h3 : (addXImm12Word rd rn imm12 &&& 0x1f000000#32 == 0x10000000#32) = false := by
    rw [and_submask_arc hu (M' := 0x1f000000#32) (V' := 0x11000000#32) rfl rfl]; rfl
  have h4 : (addXImm12Word rd rn imm12 &&& 0x1f800000#32 == 0x11000000#32) = true := by
    rw [and_submask_arc hu (M' := 0x1f800000#32) (V' := 0x11000000#32) rfl rfl]; rfl
  have hsf : (addXImm12Word rd rn imm12).getLsbD 31 = true := getLsbD_of_mask_arc hu rfl
  have hb30 : (addXImm12Word rd rn imm12).getLsbD 30 = false := getLsbD_of_mask_arc hu rfl
  have hb29 : (addXImm12Word rd rn imm12).getLsbD 29 = false := getLsbD_of_mask_arc hu rfl
  have hsh : (addXImm12Word rd rn imm12).getLsbD 22 = false := getLsbD_of_mask_arc hu rfl
  have hext10 : (addXImm12Word rd rn imm12).extractLsb' 10 12 = BitVec.ofNat 12 imm12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold addXImm12Word; rw [Nat.mod_eq_of_lt himm]
    have hbase := (show ∀ j < 12, (0x91000000#32).getLsbD (10 + j) = false by decide) i hi
    have hrn := getLsbD_setWidth32_bv5_false_ge_arc rn (i := 10 + i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge_arc rd (i := 10 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 10 + i < 32 by omega, show ¬ (10 + i < 10) by omega, show ¬ (10 + i < 5) by omega,
      hbase, hrn, hrd, decide_true, decide_false, Bool.true_and, Bool.false_or, Bool.or_false,
      Bool.not_false, Nat.add_sub_cancel_left]
    exact getLsbD_ofNat32_eq_arc hi (by decide)
  have hext5 : (addXImm12Word rd rn imm12).extractLsb' 5 5 = rn := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold addXImm12Word
    have hbase := (show ∀ j < 5, (0x91000000#32).getLsbD (5 + j) = false by decide) i hi
    have hrd := getLsbD_setWidth32_bv5_false_ge_arc rd (i := 5 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 5 + i < 32 by omega, show 5 + i < 10 by omega, show ¬ (5 + i < 5) by omega,
      hbase, hrd, decide_true, decide_false, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.false_or, Bool.or_false, Nat.add_sub_cancel_left]
    exact getLsbD_setWidth32_bv5_lt_arc rn hi
  have hext0 : (addXImm12Word rd rn imm12).extractLsb' 0 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold addXImm12Word
    have hbase := (show ∀ j < 5, (0x91000000#32).getLsbD j = false by decide) i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show i < 32 by omega, show i < 10 by omega,
      hbase, decide_true, Nat.zero_add, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.false_or]
    exact getLsbD_setWidth32_bv5_lt_arc rd hi
  unfold Arm64.decode
  simp only [h1, h2a, h2b, h2c, h2d, h2e, h3, h4, hsf, hb30, hb29, hsh, hext10, hext5, hext0,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Step `ADD Xd, Xn, #imm12` from persistent code context `ctx` for arbitrary `imm12 < 4096`. -/
theorem step_addXImm12_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rd rn : BitVec 5} {imm12 : Nat} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (himm : imm12 < 4096)
    (hcode : ctx ⊢ codeAt pc (leBytes32 (addXImm12Word rd rn imm12)))
    (halign : pc.toNat % 4 = 0)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 (Reg.fromSPBits rd)
        (rb.readReg64 (Reg.fromSPBits rn) + BitVec.ofNat 64 imm12)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have heval : evalPureInstr? pc
      (.addSubImm .W64 .ADD (Reg.fromSPBits rd) (Reg.fromSPBits rn)
        (BitVec.ofNat 12 imm12) false) rb =
      some (pc + 4#64,
        rb.writeReg64 (Reg.fromSPBits rd)
          (rb.readReg64 (Reg.fromSPBits rn) + BitVec.ofNat 64 imm12)) := by
    dsimp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState]
    have himm64 : (BitVec.ofNat 12 imm12).zeroExtend 64 = BitVec.ofNat 64 imm12 := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (BitVec.ofNat 12 imm12)).toNat = (BitVec.ofNat 64 imm12).toNat
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt himm, Nat.mod_eq_of_lt (by omega : imm12 < 2 ^ 64)]
    have hrd : rb.readReg .W64 (Reg.fromSPBits rn) = rb.readReg64 (Reg.fromSPBits rn) := rfl
    have hwr : ∀ v, rb.writeReg .W64 (Reg.fromSPBits rd) v =
        rb.writeReg64 (Reg.fromSPBits rd) v := fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte, himm64, hrd, hwr]
  exact Reaches.step_pure_in_ctx hcode halign (decode_addXImm12Word rd rn imm12 himm) heval hcont

/-! ## Shared Private Helpers for `Arc::drop_slow` Templates -/

private def arcDropLdaddSym : String := "__ruststd_arc_drop_ldadd"
private def arcDropDeallocSym : String := "__ruststd_arc_drop_dealloc"
private def arcDropPayloadSym : String := "__ruststd_arc_drop_payload"

private def arcDropSizedTplAtomId : AtomId := ⟨"__ruststd_arc_drop_tpl", 0⟩
private def arcDropDropTplAtomId : AtomId := ⟨"__ruststd_arc_drop_tpl", 1⟩
private def arcDropBytesTplAtomId : AtomId := ⟨"__ruststd_arc_drop_tpl", 2⟩

private def arcDropTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId)
    (ldaddTarget deallocTarget : TargetRef) (dropTarget : Option TargetRef := none) :
    LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == arcDropLdaddSym then pl.resolveTarget ldaddTarget 0
    else if nm == arcDropDeallocSym then pl.resolveTarget deallocTarget 0
    else if nm == arcDropPayloadSym then
      match dropTarget with
      | some dt => pl.resolveTarget dt 0
      | none => pl.symAddr nm
    else pl.symAddr nm
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem arc_drop_2reloc_loaded_eq (pl : LinkPlacement) (dropAtom canonAtom : CodeAtom)
    (ldaddTarget deallocTarget : TargetRef) (offLdadd offDealloc : Nat)
    (hne_off : offLdadd ≠ offDealloc)
    (halign : dropAtom.align = canonAtom.align) (hbytes : dropAtom.bytes = canonAtom.bytes)
    (hrel_d : dropAtom.relocs =
      [ { offset := offLdadd, kind := .call26, target := ldaddTarget, addend := 0 },
        { offset := offDealloc, kind := .jump26, target := deallocTarget, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := offLdadd, kind := .call26, target := .sym arcDropLdaddSym false, addend := 0 },
        { offset := offDealloc, kind := .jump26, target := .sym arcDropDeallocSym false, addend := 0 } ])
    (hndef_ld : pl.isUndefWeakTarget ldaddTarget = false)
    (hndef_de : pl.isUndefWeakTarget deallocTarget = false)
    (hven : ∀ o, pl.veneerAt dropAtom.id o = none) :
    CodeAtomLoaded dropAtom pl =
      CodeAtomLoaded canonAtom
        (arcDropTplPlacement pl canonAtom.id dropAtom.id ldaddTarget deallocTarget) := by
  refine codeAtomLoaded_branch26_map_eq dropAtom canonAtom pl
    (arcDropTplPlacement pl canonAtom.id dropAtom.id ldaddTarget deallocTarget)
    (fun r => { r with
      target := if r.offset == offLdadd then .sym arcDropLdaddSym false
                else .sym arcDropDeallocSym false })
    halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [arcDropTplPlacement]
  · simp [hrel_d, hrel_c]
    intro h; exact absurd h.symm hne_off
  · intro r hr; simp [hrel_d] at hr
    rcases hr with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro r hr; simp [hrel_d] at hr
    rcases hr with rfl | rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [arcDropTplPlacement, LinkPlacement.resolveTarget]
      · simpa [arcDropTplPlacement, LinkPlacement.isUndefWeakTarget] using hndef_ld
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [arcDropTplPlacement, LinkPlacement.resolveTarget,
          beq_false_of_ne (Ne.symm hne_off), arcDropDeallocSym, arcDropLdaddSym]
      · simpa [arcDropTplPlacement, LinkPlacement.isUndefWeakTarget,
          beq_false_of_ne (Ne.symm hne_off)] using hndef_de

private theorem arc_drop_3reloc_loaded_eq (pl : LinkPlacement) (dropAtom canonAtom : CodeAtom)
    (dropTarget ldaddTarget deallocTarget : TargetRef)
    (halign : dropAtom.align = canonAtom.align) (hbytes : dropAtom.bytes = canonAtom.bytes)
    (hrel_d : dropAtom.relocs =
      [ { offset := 0x14, kind := .call26, target := dropTarget, addend := 0 },
        { offset := 0x28, kind := .call26, target := ldaddTarget, addend := 0 },
        { offset := 0x4c, kind := .jump26, target := deallocTarget, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := 0x14, kind := .call26, target := .sym arcDropPayloadSym false, addend := 0 },
        { offset := 0x28, kind := .call26, target := .sym arcDropLdaddSym false, addend := 0 },
        { offset := 0x4c, kind := .jump26, target := .sym arcDropDeallocSym false, addend := 0 } ])
    (hndef_dr : pl.isUndefWeakTarget dropTarget = false)
    (hndef_ld : pl.isUndefWeakTarget ldaddTarget = false)
    (hndef_de : pl.isUndefWeakTarget deallocTarget = false)
    (hven : ∀ o, pl.veneerAt dropAtom.id o = none) :
    CodeAtomLoaded dropAtom pl =
      CodeAtomLoaded canonAtom
        (arcDropTplPlacement pl canonAtom.id dropAtom.id ldaddTarget deallocTarget
          (some dropTarget)) := by
  refine codeAtomLoaded_branch26_map_eq dropAtom canonAtom pl
    (arcDropTplPlacement pl canonAtom.id dropAtom.id ldaddTarget deallocTarget (some dropTarget))
    (fun r => { r with
      target := if r.offset == 0x14 then .sym arcDropPayloadSym false
                else if r.offset == 0x28 then .sym arcDropLdaddSym false
                else .sym arcDropDeallocSym false })
    halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [arcDropTplPlacement]
  · simp [hrel_d, hrel_c]
  · intro r hr; simp [hrel_d] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro r hr; simp [hrel_d] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨rfl, rfl, ?_, hndef_dr⟩
      simp [arcDropTplPlacement, LinkPlacement.resolveTarget,
        arcDropPayloadSym, arcDropLdaddSym, arcDropDeallocSym]
    · refine ⟨rfl, rfl, ?_, hndef_ld⟩
      simp [arcDropTplPlacement, LinkPlacement.resolveTarget,
        arcDropPayloadSym, arcDropLdaddSym, arcDropDeallocSym]
    · refine ⟨rfl, rfl, ?_, hndef_de⟩
      simp [arcDropTplPlacement, LinkPlacement.resolveTarget,
        arcDropPayloadSym, arcDropLdaddSym, arcDropDeallocSym]

private theorem reaches_pure_4th_arc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_with_word_ent_arc {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {w : BitVec 32}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hw : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 w))
    (hcont : pc.toNat % 4 = 0 → (ctx ⊢ codeAt pc (leBytes32 w)) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans hw (sepConj_elim_left _ _)))
    (fun hal => hcont hal (Entails.trans hw (sepConj_elim_right _ _)))

private theorem isPow2Align16_of_8_or_16 {a : Nat} (h : a = 8 ∨ a = 16) :
    Pure.IsPow2Align16 a := by
  rcases h with rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem arc_reclaim_header_bupd (innerPtr strong weak : BitVec 64)
    (allocSize : Nat) (hge16 : 16 ≤ allocSize) (hlt : allocSize < 2 ^ 64) :
    (ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full weak ∗
      ptsToUninit (innerPtr + 16#64) (allocSize - 16)) ⊢
      |==> ptsToUninit innerPtr allocSize := by
  have h1 : ptsToU64 innerPtr .full strong ⊢ |==> ptsToUninit innerPtr 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full innerPtr (leBytes64 strong)
  have h2 : ptsToU64 (innerPtr + 8#64) .full weak ⊢ |==> ptsToUninit (innerPtr + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (innerPtr + 8#64) (leBytes64 weak)
  have h12 : (ptsToU64 innerPtr .full strong ∗ ptsToU64 (innerPtr + 8#64) .full weak) ⊢
      |==> ptsToUninit innerPtr 16 := by
    refine (sepConj_mono h1 h2).trans ((bupd_sepConj _ _).trans (bupd_mono ?_))
    exact ptsToUninit_coalesce_entails (addr1 := innerPtr) (addr2 := innerPtr + 8#64)
      (m := 8) (n := 8) rfl
  have h123 := (sepConj_mono h12 (bupd_intro (ptsToUninit (innerPtr + 16#64) (allocSize - 16)))).trans
    (bupd_sepConj _ _)
  refine (Entails.of_eq (by sep_perm)).trans (h123.trans (bupd_mono ?_))
  have hsum : 16 + (allocSize - 16) = allocSize := by omega
  have hgoal := ptsToUninit_coalesce_entails (addr1 := innerPtr) (addr2 := innerPtr + 16#64)
    (m := 16) (n := allocSize - 16) rfl
  rw [hsum] at hgoal
  exact hgoal

private theorem reaches_bupd_hdr_arc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S ctx regs LseRes Slot Block HeapB : SepProp}
    {innerPtr strong weak : BitVec 64} {allocSize : Nat} {post : BitVec 64 → SepProp}
    (hge16 : 16 ≤ allocSize) (hlt : allocSize < 2 ^ 64)
    (hk : Reaches onExit pc
      (ctx ∗ regs ∗ S ∗ Slot ∗ LseRes ∗ ptsToUninit innerPtr allocSize ∗ Block ∗ HeapB) post) :
    Reaches onExit pc
      (S ∗ ctx ∗ regs ∗ LseRes ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗ Slot ∗
        ptsToU64 innerPtr .full strong ∗ ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗
        Block ∗ HeapB) post :=
  Reaches.bupd_in_pre
    (Pre := ctx ∗ regs ∗ S ∗ Slot ∗ LseRes ∗ Block ∗ HeapB)
    (by sep_perm)
    (arc_reclaim_header_bupd innerPtr strong weak allocSize hge16 hlt)
    (Reaches.mono_pre (by sep_perm) hk)

private theorem reaches_bupd_hdr_drop_arc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S ctx regs LseRes Slot Block HeapB : SepProp}
    {innerPtr strong weak : BitVec 64} {allocSize : Nat} {post : BitVec 64 → SepProp}
    (hge16 : 16 ≤ allocSize) (hlt : allocSize < 2 ^ 64)
    (hk : Reaches onExit pc
      (ctx ∗ regs ∗ S ∗ Slot ∗ LseRes ∗ ptsToUninit innerPtr allocSize ∗ Block ∗ HeapB) post) :
    Reaches onExit pc
      (S ∗ ctx ∗ regs ∗ LseRes ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗
        ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗ HeapB ∗ Slot ∗
        ptsToU64 innerPtr .full strong ∗ Block) post :=
  Reaches.bupd_in_pre
    (Pre := ctx ∗ regs ∗ S ∗ Slot ∗ LseRes ∗ Block ∗ HeapB)
    (by sep_perm)
    (arc_reclaim_header_bupd innerPtr strong weak allocSize hge16 hlt)
    (Reaches.mono_pre (by sep_perm) hk)

private theorem reaches_bupd_hdr_bytes_arc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S ctx regs LseRes Slot1 Slot2 Block HeapB : SepProp}
    {innerPtr strong weak : BitVec 64} {allocSize : Nat} {post : BitVec 64 → SepProp}
    (hge16 : 16 ≤ allocSize) (hlt : allocSize < 2 ^ 64)
    (hk : Reaches onExit pc
      (ctx ∗ regs ∗ S ∗ Slot1 ∗ Slot2 ∗ LseRes ∗ ptsToUninit innerPtr allocSize ∗ Block ∗ HeapB) post) :
    Reaches onExit pc
      (S ∗ ctx ∗ regs ∗ LseRes ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗ Slot1 ∗ Slot2 ∗
        ptsToU64 innerPtr .full strong ∗ ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗
        Block ∗ HeapB) post :=
  Reaches.bupd_in_pre
    (Pre := ctx ∗ regs ∗ S ∗ Slot1 ∗ Slot2 ∗ LseRes ∗ Block ∗ HeapB)
    (by sep_perm)
    (arc_reclaim_header_bupd innerPtr strong weak allocSize hge16 hlt)
    (Reaches.mono_pre (by sep_perm) hk)

private theorem arc_merge_pad_payload (innerPtr : BitVec 64) (valOff allocSize : Nat)
    (h16 : 16 ≤ valOff) (hle : valOff ≤ allocSize) (hlt : allocSize < 2 ^ 64) :
    (ptsToUninit (innerPtr + 16#64) (valOff - 16) ∗
      ptsToUninit (innerPtr + BitVec.ofNat 64 valOff) (allocSize - valOff)) ⊢
      ptsToUninit (innerPtr + 16#64) (allocSize - 16) := by
  have haddr : innerPtr + 16#64 + BitVec.ofNat 64 (valOff - 16) =
      innerPtr + BitVec.ofNat 64 valOff := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : 16 % 2 ^ 64 = 16 := by decide
    have h2 : (valOff - 16) % 2 ^ 64 = valOff - 16 := Nat.mod_eq_of_lt (by omega)
    have h3 : valOff % 2 ^ 64 = valOff := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, h3]
    rw [show 16 + (valOff - 16) = valOff by omega, h3]
  have hsum : (valOff - 16) + (allocSize - valOff) = allocSize - 16 := by omega
  rw [← hsum]
  exact ptsToUninit_coalesce_entails haddr

private theorem arc_ptr_add8_aligned {innerPtr : BitVec 64} {allocSize : Nat}
    (hal : innerPtr.toNat % 8 = 0) (h16 : 16 ≤ allocSize)
    (hbnd : innerPtr.toNat + allocSize < 2 ^ 63) :
    (innerPtr + 8#64).toNat % 8 = 0 := by
  have htoNat : (innerPtr + 8#64).toNat = innerPtr.toNat + 8 := by
    rw [BitVec.toNat_add]
    have h8 : (8#64).toNat = 8 := rfl
    rw [h8]
    exact Nat.mod_eq_of_lt (by omega)
  rw [htoNat]; omega

private theorem arc_innerPtr_ne_allOnes_of_lt63 {innerPtr : BitVec 64} {allocSize : Nat}
    (hbnd : innerPtr.toNat + allocSize < 2 ^ 63) :
    innerPtr ≠ 0xffffffffffffffff#64 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  have hv : (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 := by decide
  rw [hv] at h
  omega

private theorem arc_cmn_ne_zero {innerPtr : BitVec 64}
    (hne : innerPtr ≠ 0xffffffffffffffff#64) :
    innerPtr + 1#64 ≠ 0#64 := by
  intro h
  apply hne
  bv_omega

private theorem arc_weak_add_neg1 (weak : BitVec 64) :
    weak + 0xffffffffffffffff#64 = weak - 1#64 := by
  bv_omega

private theorem writeReg64_x0_sp_arc (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromSPBits 0#5) v = { rb with x0 := v } := rfl
private theorem readReg64_x19_sp_arc (rb : MachineRegs) :
    rb.readReg64 (Reg.fromSPBits 19#5) = rb.x19 := rfl
private theorem writeReg64_x1_arc (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 1#5) v = { rb with x1 := v } := rfl
private theorem writeReg64_x2_arc (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 2#5) v = { rb with x2 := v } := rfl

private theorem word32OfBytesLE_wordsToBytes_arc (ws : List (BitVec 32)) (i : Nat)
    (hi : i < ws.length) :
    word32OfBytesLE (wordsToBytes ws) (4 * i) = ws[i]'hi := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      change word32OfBytesLE (Arm64.leBytes32 w ++ wordsToBytes rest) 0 = w
      exact word32OfBytesLE_append_leBytes32_zero w (wordsToBytes rest)
    | succ k =>
      change word32OfBytesLE (Arm64.leBytes32 w ++ wordsToBytes rest) (4 * (k + 1)) =
        rest[k]'(Nat.lt_of_succ_lt_succ hi)
      rw [show 4 * (k + 1) = 4 + 4 * k by omega,
          ← word32OfBytesLE_drop (Arm64.leBytes32 w ++ wordsToBytes rest) 4 (4 * k)]
      have hdrop : (Arm64.leBytes32 w ++ wordsToBytes rest).drop 4 = wordsToBytes rest := by
        simp [Arm64.leBytes32]
      rw [hdrop]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

/-- Build an `AbiSpec` for the `ldadd` call site in `Arc::drop_slow`. -/
@[expose] def arcLdadd8RelSpec (LseRes : SepProp) (old0 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x1.toNat % 8 = 0⌝ ∗ LseRes ∗ ptsToU64 rb.x1 .full old0
  post := fun rb rb' =>
    ⌜rb'.x0 = old0 ∧ CalleeSavedPreserved rb rb'⌝ ∗ LseRes ∗
    ptsToU64 rb.x1 .full (old0 + rb.x0)

theorem arcLdadd8RelSpec_frameX16 (LseRes : SepProp) (old0 : BitVec 64) :
    (arcLdadd8RelSpec LseRes old0).FrameX16 :=
  ⟨fun _ _ => rfl, fun rb rb' v => by
    dsimp only [arcLdadd8RelSpec]
    rw [show CalleeSavedPreserved { rb with x16 := v } rb' = CalleeSavedPreserved rb rb' from
      propext (calleeSavedPreservedFor_with_x16_left .sysv rb rb' v)]⟩

theorem arcLdadd8RelSpec_frameX30 (LseRes : SepProp) (old0 : BitVec 64) :
    (arcLdadd8RelSpec LseRes old0).FrameX30 :=
  ⟨fun _ _ => rfl, fun rb rb' v => by
    dsimp only [arcLdadd8RelSpec]
    rw [show CalleeSavedPreserved { rb with x30 := v } rb' = CalleeSavedPreserved rb rb' from
      propext (calleeSavedPreservedFor_with_x30_left .sysv rb rb' v)]⟩

attribute [local simp] arcLdadd8RelSpec_frameX16 arcLdadd8RelSpec_frameX30

/-! ## 3. Template 1: Sized, Non-`Drop` `Arc<T>::drop_slow` (`84` B, 21 insns) -/

/-- Monomorphization parameters `(allocSize, allocAlign)` for an 84-byte sized, non-`Drop`
    `alloc::sync::Arc<T>::drop_slow` atom. -/
structure ArcDropSlowSizedParams where
  allocSize : Nat
  allocAlign : Nat
  deriving DecidableEq, Repr

/-- Validity bounds ensuring `16 ≤ allocSize < 65536`, `allocAlign ∈ {8, 16}`, and
    `allocAlign ≤ allocSize`. -/
@[expose] def ArcDropSlowSizedParams.Valid (p : ArcDropSlowSizedParams) : Prop :=
  16 ≤ p.allocSize ∧ p.allocSize < 65536 ∧
  (p.allocAlign = 8 ∨ p.allocAlign = 16) ∧ p.allocAlign ≤ p.allocSize

/-- Canonical 21-word (`84` B) sized, non-`Drop` `Arc<T>::drop_slow` instruction template. -/
@[expose] def arcDropSlowSizedTemplateWords (p : ArcDropSlowSizedParams) : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xf9400013#32,
    0xb100067f#32, 0x540001a0#32, 0x91002261#32, 0x92800000#32,
    0x94000000#32, 0xf100041f#32, 0x54000101#32, 0xaa1303e0#32,
    movzWWord 1#5 p.allocSize, movzWWord 2#5 p.allocAlign,
    0xd50339bf#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32,
    0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]

/-- Byte representation of `arcDropSlowSizedTemplateWords p`. -/
@[expose] def arcDropSlowSizedTemplateBytes (p : ArcDropSlowSizedParams) : List (BitVec 8) :=
  wordsToBytes (arcDropSlowSizedTemplateWords p)

/-- Shape-matching predicate for a carved 84-byte sized, non-`Drop` `Arc<T>::drop_slow` atom. -/
structure ArcDropSlowSizedAtomOk (p : ArcDropSlowSizedParams)
    (ldaddTarget deallocTarget : TargetRef) (dropAtom : CodeAtom) : Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = arcDropSlowSizedTemplateBytes p := by decide
  relocs_ok : dropAtom.relocs =
    [ { offset := 0x20, kind := .call26, target := ldaddTarget, addend := 0 },
      { offset := 0x44, kind := .jump26, target := deallocTarget, addend := 0 } ] := by rfl

/-- Pool-polymorphic `AbiSpec` for sized, non-`Drop` `Arc<T>::drop_slow(&mut self)`:
    decrements `inner.weak` via `__aarch64_ldadd8_rel`, deallocating `innerPtr` when `weak = 1`
    and returning early with the decremented weak count when `weak ≠ 1`. -/
@[expose] def arcDropSlowSizedPoolSpec {B : Type}
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (allocSize : Nat) (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) : AbiSpec where
  stackNeed := Nat.max 32 deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = slotPtr ∧ innerPtr ≠ 0xffffffffffffffff#64 ∧
      innerPtr.toNat % 8 = 0 ∧ innerPtr.toNat + allocSize < 2 ^ 63⌝ ∗
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    ptsToU64 innerPtr .full strong ∗
    ptsToU64 (innerPtr + 8#64) .full weak ∗
    ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗
    Block innerPtr allocSize ∗
    Heap b
  post := fun _ _ =>
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    if weak = 1#64 then
      Heap (afterDealloc b allocSize)
    else
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full (weak - 1#64) ∗
      ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗
      Block innerPtr allocSize ∗
      Heap b

#derive_abi_frames arcDropSlowSizedPoolSpec

private def arcDropSizedTplAtom (p : ArcDropSlowSizedParams) : CodeAtom where
  id := arcDropSizedTplAtomId
  debugName := ".text.arc_drop_slow_sized_template"
  align := 4
  bytes := arcDropSlowSizedTemplateBytes p
  relocs :=
    [ { offset := 0x20, kind := .call26, target := .sym arcDropLdaddSym false, addend := 0 },
      { offset := 0x44, kind := .jump26, target := .sym arcDropDeallocSym false, addend := 0 } ]

private def arcDropSizedTplPreAtom : CodeAtom where
  id := arcDropSizedTplAtomId
  debugName := ".text.arc_drop_slow_sized_tpl_pre"
  align := 4
  bytes := wordsToBytes
    [ 0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xf9400013#32,
      0xb100067f#32, 0x540001a0#32, 0x91002261#32, 0x92800000#32,
      0x94000000#32, 0xf100041f#32, 0x54000101#32, 0xaa1303e0#32 ]
  relocs :=
    [ { offset := 0x20, kind := .call26, target := .sym arcDropLdaddSym false, addend := 0 } ]

private def arcDropSizedTplPostAtom : CodeAtom where
  id := arcDropSizedTplAtomId
  debugName := ".text.arc_drop_slow_sized_tpl_post"
  align := 4
  bytes := wordsToBytes
    [ 0xd50339bf#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32,
      0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]
  relocs :=
    [ { offset := 0x44, kind := .jump26, target := .sym arcDropDeallocSym false, addend := 0 } ]

private theorem arcDropSizedTpl_slice_pre (p : ArcDropSlowSizedParams) (pl : LinkPlacement) :
    CodeAtomLoaded (arcDropSizedTplAtom p) pl ⊢
      CodeAtomRangeLoaded arcDropSizedTplPreAtom pl 0x0 0x30 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := arcDropSizedTplAtom p)
    (sub := arcDropSizedTplPreAtom) (startOff := 0x0) (endOff := 0x30)
    rfl rfl (by decide) rfl (by
      simp only [arcDropSizedTplAtom, arcDropSizedTplPreAtom, arcDropSlowSizedTemplateBytes,
        arcDropSlowSizedTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem arcDropSizedTpl_slice_post (p : ArcDropSlowSizedParams) (pl : LinkPlacement) :
    CodeAtomLoaded (arcDropSizedTplAtom p) pl ⊢
      CodeAtomRangeLoaded arcDropSizedTplPostAtom pl 0x38 0x54 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := arcDropSizedTplAtom p)
    (sub := arcDropSizedTplPostAtom) (startOff := 0x38) (endOff := 0x54)
    rfl rfl (by decide) rfl (by
      simp only [arcDropSizedTplAtom, arcDropSizedTplPostAtom, arcDropSlowSizedTemplateBytes,
        arcDropSlowSizedTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem arcDropSizedTpl_word_at_44 (p : ArcDropSlowSizedParams) :
    word32OfBytesLE (arcDropSlowSizedTemplateBytes p) 0x44 = 0x14000000#32 := by
  have h := word32OfBytesLE_wordsToBytes_arc (arcDropSlowSizedTemplateWords p) 17
    (by simp [arcDropSlowSizedTemplateWords])
  exact h

private theorem arc_drop_slow_sized_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (p : ArcDropSlowSizedParams) (hp : p.Valid)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac) (innerPtr strong weak : BitVec 64)
    (hven : ∀ off, pl.veneerAt (arcDropSizedTplAtom p).id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded (arcDropSizedTplAtom p) pl)
    (hldadd : AbiCallOk onExit (pl.symAddr arcDropLdaddSym) ctx (arcLdadd8RelSpec LseRes weak))
    (hdealloc : AbiCallOk onExit (pl.symAddr arcDropDeallocSym) ctx
      (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b innerPtr
        p.allocSize p.allocAlign)) :
    AbiCallOk onExit (pl.atomAddr (arcDropSizedTplAtom p).id) ctx
      (arcDropSlowSizedPoolSpec Heap Block LseRes deallocStackNeed afterDealloc
        p.allocSize b slotPtr dqSlot innerPtr strong weak) := by
  rcases hp with ⟨hsz_ge16, hsz_lt, hal_8_16, hal_le⟩
  have hal_pow2 : Pure.IsPow2Align16 p.allocAlign := isPow2Align16_of_8_or_16 hal_8_16
  have hal_lt : p.allocAlign < 65536 := by rcases hal_8_16 with h | h <;> rw [h] <;> omega
  have hpre : ctx ⊢ CodeAtomRangeLoaded arcDropSizedTplPreAtom pl 0x0 0x30 :=
    hcode.trans (arcDropSizedTpl_slice_pre p pl)
  have hpost : ctx ⊢ CodeAtomRangeLoaded arcDropSizedTplPostAtom pl 0x38 0x54 :=
    hcode.trans (arcDropSizedTpl_slice_post p pl)
  have hw12 : ctx ⊢
      ⌜(pl.atomAddr (arcDropSizedTplAtom p).id + 0x30#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr (arcDropSizedTplAtom p).id + 0x30#64)
        (leBytes32 (movzWWord 1#5 p.allocSize)) :=
    hcode.trans (codeAtomLoaded_wordAt_wordsToBytes (atom := arcDropSizedTplAtom p) (pl := pl)
      (ws := arcDropSlowSizedTemplateWords p) (i := 12) rfl rfl
      (by simp [arcDropSlowSizedTemplateWords]) (by rfl))
  have hw13 : ctx ⊢
      ⌜(pl.atomAddr (arcDropSizedTplAtom p).id + 0x34#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr (arcDropSizedTplAtom p).id + 0x34#64)
        (leBytes32 (movzWWord 2#5 p.allocAlign)) :=
    hcode.trans (codeAtomLoaded_wordAt_wordsToBytes (atom := arcDropSizedTplAtom p) (pl := pl)
      (ws := arcDropSlowSizedTemplateWords p) (i := 13) rfl rfl
      (by simp [arcDropSlowSizedTemplateWords]) (by rfl))
  have hcode_fn : Unit → (ctx ⊢ CodeAtomLoaded (arcDropSizedTplAtom p) pl) := fun _ => hcode
  clear hcode
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [arcDropSlowSizedPoolSpec]
  apply reaches_pure_4th_arc; rintro ⟨hx0, hne_ff, hal_inner, hbnd_inner⟩
  subst hx0
  have hal_add8 : (innerPtr + 8#64).toNat % 8 = 0 :=
    arc_ptr_add8_aligned hal_inner hsz_ge16 hbnd_inner
  have hcmn_ne : innerPtr + 1#64 ≠ 0#64 := arc_cmn_ne_zero hne_ff
  have hven_20 : pl.veneerAt arcDropSizedTplPreAtom.id 0x20 = none := hven 0x20
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x14
  sym_branch hbr_ff
  · exact False.elim (hcmn_ne (beq_iff_eq.mp hbr_ff))
  · sym_steps to 0x20
    sym_call hldadd
    sym_open_inv as ⟨hx0_ld, hcs_ld⟩
    clear hcs_ld
    sym_steps to 0x28
    by_cases hweak : weak = 1#64
    · subst hweak
      simp only [↓reduceIte]
      sym_branch hbr_wk
      · exact False.elim ((bne_iff_ne.mp hbr_wk) hx0_ld)
      · sym_steps to 0x30
        clear hpre
        -- 0x30: mov w1, #p.allocSize
        refine reaches_with_word_ent_arc hw12 fun hal12 hcw12 => ?_
        refine step_movzW_in_ctx hsz_lt hcw12 hal12 ?_
        rw [writeReg64_x1_arc]
        have hpc34 :
            pl.atomAddr arcDropSizedTplPreAtom.id + 0x30#64 + 4#64 =
              pl.atomAddr (arcDropSizedTplAtom p).id + 0x34#64 := by
          change pl.atomAddr arcDropSizedTplAtomId + 0x30#64 + 4#64 =
            pl.atomAddr arcDropSizedTplAtomId + 0x34#64
          bv_omega
        rw [hpc34]
        -- 0x34: mov w2, #p.allocAlign
        refine reaches_with_word_ent_arc hw13 fun hal13 hcw13 => ?_
        refine step_movzW_in_ctx hal_lt hcw13 hal13 ?_
        rw [writeReg64_x2_arc]
        have hpc38 :
            pl.atomAddr (arcDropSizedTplAtom p).id + 0x34#64 + 4#64 =
              pl.atomAddr arcDropSizedTplPostAtom.id + 0x38#64 := by
          change pl.atomAddr arcDropSizedTplAtomId + 0x34#64 + 4#64 =
            pl.atomAddr arcDropSizedTplAtomId + 0x38#64
          bv_omega
        rw [hpc38]
        sym_steps to 0x44
        sym_stack_free
        norm_regs
        -- Reclaim [innerPtr .. +p.allocSize) into ptsToUninit innerPtr p.allocSize
        refine reaches_bupd_hdr_arc hsz_ge16 (by omega) ?_
        let R_keep : SepProp := ptsToU64 rb0.x0 dqSlot innerPtr ∗ LseRes
        have hok_framed :
            AbiCallOk onExit
              (pl.callTarget (arcDropSizedTplAtom p).id 0x44 (.sym arcDropDeallocSym false)) ctx
              ((rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b innerPtr
                p.allocSize p.allocAlign).frame R_keep) := by
          have hct :
              pl.callTarget (arcDropSizedTplAtom p).id 0x44 (.sym arcDropDeallocSym false) =
                pl.symAddr arcDropDeallocSym := by
            simp [LinkPlacement.callTarget, hven]
          rw [hct]
          exact AbiCallOk.frame R_keep hdealloc
        have hw0_44 :
            (word32OfBytesLE (arcDropSizedTplAtom p).bytes 0x44) &&& 0xfc000000#32 =
              0x14000000#32 := by
          change (word32OfBytesLE (arcDropSlowSizedTemplateBytes p) 0x44) &&& 0xfc000000#32 =
            0x14000000#32
          rw [arcDropSizedTpl_word_at_44]; decide
        let rbTail : MachineRegs :=
          { rb_ret with
            x0 := innerPtr
            x1 := BitVec.ofNat 64 p.allocSize
            x2 := BitVec.ofNat 64 p.allocAlign
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22
            x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26
            x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30
            sp := rb0.sp
            pstate := subPState rb_ret.x0 1#64 }
        have htail := step_atom_tail_jump26
          (atom := arcDropSizedTplAtom p) (pl := pl) (off := 0x44)
          (r := { offset := 0x44, kind := .jump26, target := .sym arcDropDeallocSym false,
                  addend := 0 })
          (rb := rbTail) (cap := Nat.max 32 deallocStackNeed)
          (spec := (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b innerPtr
            p.allocSize p.allocAlign).frame R_keep)
          (hcode_fn ()) (by rfl) (by decide) (by decide) (by rfl) hw0_44
          (by simp [arcDropSizedTplAtom]) hsp (Nat.le_max_right 32 deallocStackNeed) hok_framed
        refine Reaches.conseq ?_ ?_ htail
        · dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_keep, rbTail]
          have hp_de : innerPtr = innerPtr ∧
              BitVec.ofNat 64 p.allocSize = BitVec.ofNat 64 p.allocSize ∧
              BitVec.ofNat 64 p.allocAlign = BitVec.ofNat 64 p.allocAlign ∧
              0 < p.allocSize ∧ Pure.IsPow2Align16 p.allocAlign ∧
              p.allocAlign ≤ p.allocSize :=
            ⟨rfl, rfl, rfl, by omega, hal_pow2, hal_le⟩
          exact Entails.trans (pure_sepConj_intro_left hp_de Entails.rfl) (by sep_perm)
        · intro pc'
          dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_keep, rbTail]
          refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
          refine pure_sepConj_elim_left fun hcs' => ?_
          have hcs0 : CalleeSavedPreserved rb0 rb' := CalleeSavedPreserved.trans
            (b := rbTail)
            { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
              d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
            hcs'
          exact Entails.trans (pure_sepConj_intro_left hcs0 (by sep_perm))
            (sepExists_intro (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb0.sp (Nat.max 32 deallocStackNeed) ∗
              ptsToU64 rb0.x0 dqSlot innerPtr ∗ LseRes ∗
              Heap (afterDealloc b p.allocSize)) rb')
    · simp only [hweak, ite_false]
      sym_branch hbr_wk
      · clear hpre
        sym_steps to 0x50
        sym_stack_free
        rw [arc_weak_add_neg1]
        sym_ret
      · exact False.elim (hweak (by rw [← hx0_ld]; simpa using hbr_wk))

/-- Pool-polymorphic verification of ANY carved 84-byte sized, non-`Drop`
    `alloc::sync::Arc<T>::drop_slow` atom. -/
theorem arc_drop_slow_sized_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (p : ArcDropSlowSizedParams) (hp : p.Valid)
    (dropAtom : CodeAtom) (hok : ArcDropSlowSizedAtomOk p ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac) (innerPtr strong weak : BitVec 64)
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (arcDropSlowSizedPoolSpec ops.Heap ops.Block ldOps.LseRes ops.deallocStackNeed
        ops.afterDealloc p.allocSize b slotPtr dqSlot innerPtr strong weak) := by
  let pl' := arcDropTplPlacement pl arcDropSizedTplAtomId dropAtom.id
    ldOps.ldaddTarget ops.deallocTarget
  have hcode' : ctx ⊢ CodeAtomLoaded (arcDropSizedTplAtom p) pl' :=
    (arc_drop_2reloc_loaded_eq pl dropAtom (arcDropSizedTplAtom p)
      ldOps.ldaddTarget ops.deallocTarget 0x20 0x44 (by decide)
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl
      ldOps.ldadd_not_undef ops.dealloc_not_undef hven) ▸ hcode
  have hldadd' : AbiCallOk onExit (pl'.symAddr arcDropLdaddSym) ctx
      (arcLdadd8RelSpec ldOps.LseRes weak) := by
    have hsym : pl'.symAddr arcDropLdaddSym = pl.resolveTarget ldOps.ldaddTarget 0 := by
      simp [pl', arcDropTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hld_ctx (ldOps.ldadd_ok weak)
  have hdealloc' : AbiCallOk onExit (pl'.symAddr arcDropDeallocSym) ctx
      (rustDeallocPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc b innerPtr
        p.allocSize p.allocAlign) := by
    have hsym : pl'.symAddr arcDropDeallocSym = pl.resolveTarget ops.deallocTarget 0 := by
      simp [pl', arcDropTplPlacement, arcDropDeallocSym, arcDropLdaddSym]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx
      (ops.rust_dealloc_ok b innerPtr p.allocSize p.allocAlign
        (by have := hp.1; omega) (isPow2Align16_of_8_or_16 hp.2.2.1) hp.2.2.2)
  have haddr : pl'.atomAddr (arcDropSizedTplAtom p).id = pl.atomAddr dropAtom.id := by
    simp [pl', arcDropTplPlacement, arcDropSizedTplAtom]
  rw [← haddr]
  exact arc_drop_slow_sized_canon_ok ops.Heap ops.Block ldOps.LseRes ops.deallocStackNeed
    ops.afterDealloc p hp b slotPtr dqSlot innerPtr strong weak (fun _ => rfl)
    hcode' hldadd' hdealloc'

/-- Higher-order `RustArcInnerAt` specialization of `arcDropSlowSizedPoolSpec`. -/
@[expose] def arcDropSlowSizedInnerPoolSpec {B T : Type}
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (valOff allocSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := Nat.max 32 deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = slotPtr⌝ ∗
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    RustArcInnerAt Block valOff allocSize elemRep innerPtr strong weak x maxReq ∗
    Heap b
  post := fun _ _ =>
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    if weak = 1#64 then
      Heap (afterDealloc b allocSize)
    else
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full (weak - 1#64) ∗
      ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗
      Block innerPtr allocSize ∗
      Heap b

#derive_abi_frames arcDropSlowSizedInnerPoolSpec

/-- Corollary of `arc_drop_slow_sized_template_atom_ok` consuming `RustArcInnerAt` whenever the
    payload reclaims into uninitialized bytes via `|==>`. -/
theorem arc_drop_slow_sized_inner_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (p : ArcDropSlowSizedParams) (hp : p.Valid)
    (dropAtom : CodeAtom) (hok : ArcDropSlowSizedAtomOk p ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (valOff : Nat) (elemRep : BitVec 64 → T → SepProp)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hreclaim : elemRep (innerPtr + BitVec.ofNat 64 valOff) x ⊢
      |==> ptsToUninit (innerPtr + BitVec.ofNat 64 valOff) (p.allocSize - valOff))
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (arcDropSlowSizedInnerPoolSpec ops.Heap ops.Block ldOps.LseRes ops.deallocStackNeed
        ops.afterDealloc valOff p.allocSize elemRep b slotPtr dqSlot innerPtr strong weak x
        maxReq) := by
  have hbase := arc_drop_slow_sized_template_atom_ok ops ldOps p hp dropAtom hok hven
    b slotPtr dqSlot innerPtr strong weak hops_ctx hld_ctx hcode
  intro rb cap hsp hcap
  dsimp only [arcDropSlowSizedInnerPoolSpec]
  apply reaches_pure_4th_arc; intro hx0
  refine Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
    ⌜16 ≤ valOff ∧ valOff ≤ p.allocSize ∧ p.allocSize ≤ maxReq ∧
      innerPtr ≠ 0#64 ∧ innerPtr.toNat % 16 = 0 ∧ innerPtr.toNat + p.allocSize < 2 ^ 63⌝ ∗
    (ptsToU64 slotPtr dqSlot innerPtr ∗ ldOps.LseRes ∗
      ptsToU64 innerPtr .full strong ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗
      ptsToUninit (innerPtr + 16#64) (valOff - 16) ∗
      elemRep (innerPtr + BitVec.ofNat 64 valOff) x ∗
      ops.Block innerPtr p.allocSize ∗ ops.Heap b))
    (by unfold RustArcInnerAt; sep_perm) ?_
  apply reaches_pure_4th_arc; rintro ⟨h16, hval_le, _, _, hal16, hbnd⟩
  refine Reaches.bupd_in_pre
    (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 slotPtr dqSlot innerPtr ∗ ldOps.LseRes ∗
      ptsToU64 innerPtr .full strong ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗
      ptsToUninit (innerPtr + 16#64) (valOff - 16) ∗
      ops.Block innerPtr p.allocSize ∗ ops.Heap b)
    (by sep_perm) hreclaim ?_
  have hrun := hbase rb cap hsp hcap
  dsimp only [arcDropSlowSizedPoolSpec] at hrun
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) hrun
  have hmerge := arc_merge_pad_payload innerPtr valOff p.allocSize h16 hval_le (by have := hp.2.1; omega)
  have hpure : rb.x0 = slotPtr ∧ innerPtr ≠ 0xffffffffffffffff#64 ∧
      innerPtr.toNat % 8 = 0 ∧ innerPtr.toNat + p.allocSize < 2 ^ 63 :=
    ⟨hx0, arc_innerPtr_ne_allOnes_of_lt63 hbnd, by omega, hbnd⟩
  refine Entails.trans (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 slotPtr dqSlot innerPtr ∗ ldOps.LseRes ∗
      ptsToU64 innerPtr .full strong ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗
      ptsToUninit (innerPtr + 16#64) (valOff - 16) ∗
      ops.Block innerPtr p.allocSize ∗ ops.Heap b) ∗
      ptsToUninit (innerPtr + BitVec.ofNat 64 valOff) (p.allocSize - valOff) ⊢
    (ptsToUninit (innerPtr + 16#64) (valOff - 16) ∗
      ptsToUninit (innerPtr + BitVec.ofNat 64 valOff) (p.allocSize - valOff)) ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 slotPtr dqSlot innerPtr ∗ ldOps.LseRes ∗
      ptsToU64 innerPtr .full strong ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗
      ops.Block innerPtr p.allocSize ∗ ops.Heap b)) ?_
  exact (sepConj_mono_left _ hmerge).trans
    ((pure_sepConj_intro_left hpure Entails.rfl).trans (by sep_perm))

/-- Corollary of `arc_drop_slow_sized_inner_atom_ok` specialized to `RustArcUniqueAt`
    (`strong = 1`, `weak = 1`), unconditionally deallocating `innerPtr`. -/
theorem arc_drop_slow_sized_unique_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (p : ArcDropSlowSizedParams) (hp : p.Valid)
    (dropAtom : CodeAtom) (hok : ArcDropSlowSizedAtomOk p ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (valOff : Nat) (elemRep : BitVec 64 → T → SepProp)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac) (innerPtr : BitVec 64) (x : T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hreclaim : elemRep (innerPtr + BitVec.ofNat 64 valOff) x ⊢
      |==> ptsToUninit (innerPtr + BitVec.ofNat 64 valOff) (p.allocSize - valOff))
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      { stackNeed := Nat.max 32 ops.deallocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = slotPtr⌝ ∗
          ptsToU64 slotPtr dqSlot innerPtr ∗
          ldOps.LseRes ∗
          RustArcUniqueAt ops.Block valOff p.allocSize elemRep innerPtr x maxReq ∗
          ops.Heap b
        post := fun _ _ =>
          ptsToU64 slotPtr dqSlot innerPtr ∗
          ldOps.LseRes ∗
          ops.Heap (ops.afterDealloc b p.allocSize) } := by
  have hbase := arc_drop_slow_sized_inner_atom_ok ops ldOps p hp dropAtom hok hven
    valOff elemRep b slotPtr dqSlot innerPtr 1#64 1#64 x maxReq hreclaim hops_ctx hld_ctx hcode
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hbase
  · unfold RustArcUniqueAt; dsimp only [arcDropSlowSizedInnerPoolSpec]; exact Entails.rfl
  · dsimp only [arcDropSlowSizedInnerPoolSpec]; exact Entails.rfl

/-! ## 4. Template 2: Sized + Out-of-Line `drop_glue<T>` `Arc<T>::drop_slow` (`92` B, 23 insns) -/

/-- Monomorphization parameters `(dropOff, allocSize, allocAlign)` for a 92-byte sized
    `alloc::sync::Arc<T>::drop_slow` atom with an out-of-line `drop_in_place<T>` call at
    `innerPtr + dropOff`. -/
structure ArcDropSlowDropParams where
  dropOff : Nat
  allocSize : Nat
  allocAlign : Nat
  deriving DecidableEq, Repr

/-- Validity bounds ensuring `16 ≤ dropOff < 4096`, `dropOff ≤ allocSize < 65536`,
    `allocAlign ∈ {8, 16}`, and `allocAlign ≤ allocSize`. -/
@[expose] def ArcDropSlowDropParams.Valid (p : ArcDropSlowDropParams) : Prop :=
  16 ≤ p.dropOff ∧ p.dropOff < 4096 ∧ p.dropOff ≤ p.allocSize ∧ p.allocSize < 65536 ∧
  (p.allocAlign = 8 ∨ p.allocAlign = 16) ∧ p.allocAlign ≤ p.allocSize

/-- Canonical 23-word (`92` B) sized + out-of-line `drop_glue<T>` `Arc<T>::drop_slow`
    instruction template. -/
@[expose] def arcDropSlowDropTemplateWords (p : ArcDropSlowDropParams) : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xf9400013#32,
    addXImm12Word 0#5 19#5 p.dropOff, 0x94000000#32,
    0xb100067f#32, 0x540001a0#32, 0x91002261#32, 0x92800000#32,
    0x94000000#32, 0xf100041f#32, 0x54000101#32, 0xaa1303e0#32,
    movzWWord 1#5 p.allocSize, movzWWord 2#5 p.allocAlign,
    0xd50339bf#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32,
    0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]

/-- Byte representation of `arcDropSlowDropTemplateWords p`. -/
@[expose] def arcDropSlowDropTemplateBytes (p : ArcDropSlowDropParams) : List (BitVec 8) :=
  wordsToBytes (arcDropSlowDropTemplateWords p)

/-- Shape-matching predicate for a carved 92-byte sized + out-of-line `drop_glue<T>`
    `Arc<T>::drop_slow` atom. -/
structure ArcDropSlowDropAtomOk (p : ArcDropSlowDropParams)
    (dropTarget ldaddTarget deallocTarget : TargetRef) (dropAtom : CodeAtom) : Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = arcDropSlowDropTemplateBytes p := by decide
  relocs_ok : dropAtom.relocs =
    [ { offset := 0x14, kind := .call26, target := dropTarget, addend := 0 },
      { offset := 0x28, kind := .call26, target := ldaddTarget, addend := 0 },
      { offset := 0x4c, kind := .jump26, target := deallocTarget, addend := 0 } ] := by rfl

/-- Pool-polymorphic `AbiSpec` for sized + out-of-line `drop_glue<T>` `Arc<T>::drop_slow(&mut self)`:
    invokes `drop_glue<T>(innerPtr + dropOff)` (advancing heap budget `b → b'`), then decrements
    `inner.weak` via `__aarch64_ldadd8_rel` and conditionally deallocates `innerPtr`. -/
@[expose] def arcDropSlowDropPoolSpec {B T : Type}
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (dropStackNeed deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (dropOff allocSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (b b' : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T) : AbiSpec where
  stackNeed := Nat.max (32 + dropStackNeed) deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = slotPtr ∧ innerPtr ≠ 0xffffffffffffffff#64 ∧
      innerPtr.toNat % 8 = 0 ∧ innerPtr.toNat + allocSize < 2 ^ 63⌝ ∗
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    ptsToU64 innerPtr .full strong ∗
    ptsToU64 (innerPtr + 8#64) .full weak ∗
    ptsToUninit (innerPtr + 16#64) (dropOff - 16) ∗
    elemRep (innerPtr + BitVec.ofNat 64 dropOff) x ∗
    Block innerPtr allocSize ∗
    Heap b
  post := fun _ _ =>
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    if weak = 1#64 then
      Heap (afterDealloc b' allocSize)
    else
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full (weak - 1#64) ∗
      ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗
      Block innerPtr allocSize ∗
      Heap b'

#derive_abi_frames arcDropSlowDropPoolSpec

private def arcDropDropTplAtom (p : ArcDropSlowDropParams) : CodeAtom where
  id := arcDropDropTplAtomId
  debugName := ".text.arc_drop_slow_drop_template"
  align := 4
  bytes := arcDropSlowDropTemplateBytes p
  relocs :=
    [ { offset := 0x14, kind := .call26, target := .sym arcDropPayloadSym false, addend := 0 },
      { offset := 0x28, kind := .call26, target := .sym arcDropLdaddSym false, addend := 0 },
      { offset := 0x4c, kind := .jump26, target := .sym arcDropDeallocSym false, addend := 0 } ]

private def arcDropDropTplPreAtom : CodeAtom where
  id := arcDropDropTplAtomId
  debugName := ".text.arc_drop_slow_drop_tpl_pre"
  align := 4
  bytes := wordsToBytes [0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xf9400013#32]
  relocs := []

private def arcDropDropTplMidAtom : CodeAtom where
  id := arcDropDropTplAtomId
  debugName := ".text.arc_drop_slow_drop_tpl_mid"
  align := 4
  bytes := wordsToBytes
    [ 0xb100067f#32, 0x540001a0#32, 0x91002261#32, 0x92800000#32,
      0x94000000#32, 0xf100041f#32, 0x54000101#32, 0xaa1303e0#32 ]
  relocs :=
    [ { offset := 0x28, kind := .call26, target := .sym arcDropLdaddSym false, addend := 0 } ]

private def arcDropDropTplPostAtom : CodeAtom where
  id := arcDropDropTplAtomId
  debugName := ".text.arc_drop_slow_drop_tpl_post"
  align := 4
  bytes := wordsToBytes
    [ 0xd50339bf#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32,
      0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]
  relocs :=
    [ { offset := 0x4c, kind := .jump26, target := .sym arcDropDeallocSym false, addend := 0 } ]

private theorem arcDropDropTpl_slice_pre (p : ArcDropSlowDropParams) (pl : LinkPlacement) :
    CodeAtomLoaded (arcDropDropTplAtom p) pl ⊢
      CodeAtomRangeLoaded arcDropDropTplPreAtom pl 0x0 0x10 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := arcDropDropTplAtom p)
    (sub := arcDropDropTplPreAtom) (startOff := 0x0) (endOff := 0x10)
    rfl rfl (by decide) rfl (by
      simp only [arcDropDropTplAtom, arcDropDropTplPreAtom, arcDropSlowDropTemplateBytes,
        arcDropSlowDropTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem arcDropDropTpl_slice_mid (p : ArcDropSlowDropParams) (pl : LinkPlacement) :
    CodeAtomLoaded (arcDropDropTplAtom p) pl ⊢
      CodeAtomRangeLoaded arcDropDropTplMidAtom pl 0x18 0x38 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := arcDropDropTplAtom p)
    (sub := arcDropDropTplMidAtom) (startOff := 0x18) (endOff := 0x38)
    rfl rfl (by decide) rfl (by
      simp only [arcDropDropTplAtom, arcDropDropTplMidAtom, arcDropSlowDropTemplateBytes,
        arcDropSlowDropTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem arcDropDropTpl_slice_post (p : ArcDropSlowDropParams) (pl : LinkPlacement) :
    CodeAtomLoaded (arcDropDropTplAtom p) pl ⊢
      CodeAtomRangeLoaded arcDropDropTplPostAtom pl 0x40 0x5c :=
  CodeAtomLoaded.sliceRange_noReloc (parent := arcDropDropTplAtom p)
    (sub := arcDropDropTplPostAtom) (startOff := 0x40) (endOff := 0x5c)
    rfl rfl (by decide) rfl (by
      simp only [arcDropDropTplAtom, arcDropDropTplPostAtom, arcDropSlowDropTemplateBytes,
        arcDropSlowDropTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem arcDropDropTpl_word_at_14 (p : ArcDropSlowDropParams) :
    word32OfBytesLE (arcDropSlowDropTemplateBytes p) 0x14 = 0x94000000#32 :=
  word32OfBytesLE_wordsToBytes_arc (arcDropSlowDropTemplateWords p) 5
    (by simp [arcDropSlowDropTemplateWords])

private theorem arcDropDropTpl_word_at_4c (p : ArcDropSlowDropParams) :
    word32OfBytesLE (arcDropSlowDropTemplateBytes p) 0x4c = 0x14000000#32 :=
  word32OfBytesLE_wordsToBytes_arc (arcDropSlowDropTemplateWords p) 19
    (by simp [arcDropSlowDropTemplateWords])

private theorem arc_drop_slow_drop_canon_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (dropStackNeed deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (p : ArcDropSlowDropParams) (hp : p.Valid)
    (elemRep : BitVec 64 → T → SepProp)
    (b b' : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T)
    (hven : ∀ off, pl.veneerAt (arcDropDropTplAtom p).id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded (arcDropDropTplAtom p) pl)
    (hdrop : AbiCallOk onExit (pl.symAddr arcDropPayloadSym) ctx
      { stackNeed := dropStackNeed
        pre := fun rb =>
          ⌜rb.x0 = innerPtr + BitVec.ofNat 64 p.dropOff⌝ ∗
          elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
          LseRes ∗ Heap b
        post := fun _ _ =>
          ptsToUninit (innerPtr + BitVec.ofNat 64 p.dropOff) (p.allocSize - p.dropOff) ∗
          LseRes ∗ Heap b' })
    (hldadd : AbiCallOk onExit (pl.symAddr arcDropLdaddSym) ctx (arcLdadd8RelSpec LseRes weak))
    (hdealloc : AbiCallOk onExit (pl.symAddr arcDropDeallocSym) ctx
      (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b' innerPtr
        p.allocSize p.allocAlign)) :
    AbiCallOk onExit (pl.atomAddr (arcDropDropTplAtom p).id) ctx
      (arcDropSlowDropPoolSpec Heap Block LseRes dropStackNeed deallocStackNeed afterDealloc
        p.dropOff p.allocSize elemRep b b' slotPtr dqSlot innerPtr strong weak x) := by
  rcases hp with ⟨hdoff_ge16, hdoff_lt, hdoff_le, hsz_lt, hal_8_16, hal_le⟩
  have hsz_ge16 : 16 ≤ p.allocSize := Nat.le_trans hdoff_ge16 hdoff_le
  have hal_pow2 : Pure.IsPow2Align16 p.allocAlign := isPow2Align16_of_8_or_16 hal_8_16
  have hal_lt : p.allocAlign < 65536 := by rcases hal_8_16 with h | h <;> rw [h] <;> omega
  have hpre : ctx ⊢ CodeAtomRangeLoaded arcDropDropTplPreAtom pl 0x0 0x10 :=
    hcode.trans (arcDropDropTpl_slice_pre p pl)
  have hmid : ctx ⊢ CodeAtomRangeLoaded arcDropDropTplMidAtom pl 0x18 0x38 :=
    hcode.trans (arcDropDropTpl_slice_mid p pl)
  have hpost : ctx ⊢ CodeAtomRangeLoaded arcDropDropTplPostAtom pl 0x40 0x5c :=
    hcode.trans (arcDropDropTpl_slice_post p pl)
  have hw4 : ctx ⊢
      ⌜(pl.atomAddr (arcDropDropTplAtom p).id + 0x10#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr (arcDropDropTplAtom p).id + 0x10#64)
        (leBytes32 (addXImm12Word 0#5 19#5 p.dropOff)) :=
    hcode.trans (codeAtomLoaded_wordAt_wordsToBytes (atom := arcDropDropTplAtom p) (pl := pl)
      (ws := arcDropSlowDropTemplateWords p) (i := 4) rfl rfl
      (by simp [arcDropSlowDropTemplateWords]) (by rfl))
  have hw14 : ctx ⊢
      ⌜(pl.atomAddr (arcDropDropTplAtom p).id + 0x38#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr (arcDropDropTplAtom p).id + 0x38#64)
        (leBytes32 (movzWWord 1#5 p.allocSize)) :=
    hcode.trans (codeAtomLoaded_wordAt_wordsToBytes (atom := arcDropDropTplAtom p) (pl := pl)
      (ws := arcDropSlowDropTemplateWords p) (i := 14) rfl rfl
      (by simp [arcDropSlowDropTemplateWords]) (by rfl))
  have hw15 : ctx ⊢
      ⌜(pl.atomAddr (arcDropDropTplAtom p).id + 0x3c#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr (arcDropDropTplAtom p).id + 0x3c#64)
        (leBytes32 (movzWWord 2#5 p.allocAlign)) :=
    hcode.trans (codeAtomLoaded_wordAt_wordsToBytes (atom := arcDropDropTplAtom p) (pl := pl)
      (ws := arcDropSlowDropTemplateWords p) (i := 15) rfl rfl
      (by simp [arcDropSlowDropTemplateWords]) (by rfl))
  have hcode_fn : Unit → (ctx ⊢ CodeAtomLoaded (arcDropDropTplAtom p) pl) := fun _ => hcode
  clear hcode
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [arcDropSlowDropPoolSpec]
  apply reaches_pure_4th_arc; rintro ⟨hx0, hne_ff, hal_inner, hbnd_inner⟩
  subst hx0
  have hal_add8 : (innerPtr + 8#64).toNat % 8 = 0 :=
    arc_ptr_add8_aligned hal_inner hsz_ge16 hbnd_inner
  have hcmn_ne : innerPtr + 1#64 ≠ 0#64 := arc_cmn_ne_zero hne_ff
  have hven_28 : pl.veneerAt arcDropDropTplMidAtom.id 0x28 = none := hven 0x28
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x10
  clear hpre
  -- 0x10: add x0, x19, #p.dropOff
  refine reaches_with_word_ent_arc hw4 fun hal4 hcw4 => ?_
  refine step_addXImm12_in_ctx hdoff_lt hcw4 hal4 ?_
  rw [readReg64_x19_sp_arc, writeReg64_x0_sp_arc]
  have hpc14 :
      pl.atomAddr arcDropDropTplPreAtom.id + 0x10#64 + 4#64 =
        pl.atomAddr (arcDropDropTplAtom p).id + 0x14#64 := by
    change pl.atomAddr arcDropDropTplAtomId + 0x10#64 + 4#64 =
      pl.atomAddr arcDropDropTplAtomId + 0x14#64
    bv_omega
  rw [hpc14]
  norm_regs
  -- 0x14: bl dropTarget
  have hct_drop :
      pl.callTarget (arcDropDropTplAtom p).id 0x14 (.sym arcDropPayloadSym false) =
        pl.symAddr arcDropPayloadSym := by
    simp [LinkPlacement.callTarget, hven]
  have hw0_14 :
      (word32OfBytesLE (arcDropDropTplAtom p).bytes 0x14) &&& 0xfc000000#32 = 0x94000000#32 := by
    change (word32OfBytesLE (arcDropSlowDropTemplateBytes p) 0x14) &&& 0xfc000000#32 =
      0x94000000#32
    rw [arcDropDropTpl_word_at_14]; decide
  have hsp_sub32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
  have hcap_drop : dropStackNeed ≤ Nat.max (32 + dropStackNeed) deallocStackNeed - 32 := by
    have h1 : 32 + dropStackNeed ≤ Nat.max (32 + dropStackNeed) deallocStackNeed :=
      Nat.le_max_left (32 + dropStackNeed) deallocStackNeed
    omega
  let dropSpec : AbiSpec :=
    { stackNeed := dropStackNeed
      pre := fun rb =>
        ⌜rb.x0 = innerPtr + BitVec.ofNat 64 p.dropOff⌝ ∗
        elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
        LseRes ∗ Heap b
      post := fun _ _ =>
        ptsToUninit (innerPtr + BitVec.ofNat 64 p.dropOff) (p.allocSize - p.dropOff) ∗
        LseRes ∗ Heap b' }
  have hdrop_ct : AbiCallOk onExit
      (pl.callTarget (arcDropDropTplAtom p).id 0x14 (.sym arcDropPayloadSym false)) ctx
      dropSpec := by
    rw [hct_drop]; exact hdrop
  let rbBeforeDrop : MachineRegs :=
    { rb0 with
      x0 := innerPtr + BitVec.ofNat 64 p.dropOff
      x19 := innerPtr
      x29 := rb0.sp - 32#64
      sp := rb0.sp - 32#64 }
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rbBeforeDrop ∗
      StackBelow (rb0.sp - 32#64) (Nat.max (32 + dropStackNeed) deallocStackNeed - 32) ∗
      dropSpec.pre { rbBeforeDrop with x30 := pl.atomAddr (arcDropDropTplAtom p).id + 0x14#64 + 4#64 } ∗
      (ptsToU64 rb0.x0 dqSlot innerPtr ∗
        ptsToU64 innerPtr .full strong ∗
        ptsToU64 (innerPtr + 8#64) .full weak ∗
        ptsToUninit (innerPtr + 16#64) (p.dropOff - 16) ∗
        Block innerPtr p.allocSize ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
        ptsToUninit (rb0.sp - 32#64 + 16#64 + 8#64) 8 ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)))
    (by
      dsimp only [dropSpec, rbBeforeDrop]
      exact (pure_sepConj_intro_left
        (φ := innerPtr + BitVec.ofNat 64 p.dropOff = innerPtr + BitVec.ofNat 64 p.dropOff)
        rfl Entails.rfl).trans (by sep_perm)) ?_
  refine step_atom_call26
    (atom := arcDropDropTplAtom p) (pl := pl) (off := 0x14)
    (r := { offset := 0x14, kind := .call26, target := .sym arcDropPayloadSym false, addend := 0 })
    (rb := rbBeforeDrop) (cap := Nat.max (32 + dropStackNeed) deallocStackNeed - 32)
    (spec := dropSpec)
    (hcode_fn ()) (by rfl) (by decide) (by decide) (by rfl) hw0_14
    (by simp [arcDropDropTplAtom]) hsp_sub32 hcap_drop hdrop_ct ?_
  intro rb1 hcs1
  dsimp only [dropSpec]
  have hpc18 :
      pl.atomAddr (arcDropDropTplAtom p).id + 0x14#64 + 4#64 =
        pl.atomAddr arcDropDropTplMidAtom.id + 0x18#64 := by
    change pl.atomAddr arcDropDropTplAtomId + 0x14#64 + 4#64 =
      pl.atomAddr arcDropDropTplAtomId + 0x18#64
    bv_omega
  rw [hpc18]
  -- Merge padding [innerPtr + 16 .. +dropOff) and reclaimed payload [innerPtr + dropOff .. +allocSize)
  have hmerge := arc_merge_pad_payload innerPtr p.dropOff p.allocSize hdoff_ge16 hdoff_le (by omega)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hmerge) (by sep_perm))) ?_
  have hx19_1 : rb1.x19 = innerPtr := hcs1.x19_eq
  have hsp_1 : rb1.sp = rb0.sp - 32#64 := hcs1.sp_eq
  norm_regs
  rw [hx19_1, hsp_1]
  sym_steps to 0x1c
  sym_branch hbr_ff
  · exact False.elim (hcmn_ne (beq_iff_eq.mp hbr_ff))
  · sym_steps to 0x28
    sym_call hldadd
    sym_open_inv as ⟨hx0_ld, hcs_ld⟩
    clear hcs_ld
    sym_steps to 0x30
    by_cases hweak : weak = 1#64
    · subst hweak
      simp only [↓reduceIte]
      sym_branch hbr_wk
      · exact False.elim ((bne_iff_ne.mp hbr_wk) hx0_ld)
      · sym_steps to 0x38
        clear hmid
        -- 0x38: mov w1, #p.allocSize
        refine reaches_with_word_ent_arc hw14 fun hal14 hcw14 => ?_
        refine step_movzW_in_ctx hsz_lt hcw14 hal14 ?_
        rw [writeReg64_x1_arc]
        have hpc3c :
            pl.atomAddr arcDropDropTplMidAtom.id + 0x38#64 + 4#64 =
              pl.atomAddr (arcDropDropTplAtom p).id + 0x3c#64 := by
          change pl.atomAddr arcDropDropTplAtomId + 0x38#64 + 4#64 =
            pl.atomAddr arcDropDropTplAtomId + 0x3c#64
          bv_omega
        rw [hpc3c]
        -- 0x3c: mov w2, #p.allocAlign
        refine reaches_with_word_ent_arc hw15 fun hal15 hcw15 => ?_
        refine step_movzW_in_ctx hal_lt hcw15 hal15 ?_
        rw [writeReg64_x2_arc]
        have hpc40 :
            pl.atomAddr (arcDropDropTplAtom p).id + 0x3c#64 + 4#64 =
              pl.atomAddr arcDropDropTplPostAtom.id + 0x40#64 := by
          change pl.atomAddr arcDropDropTplAtomId + 0x3c#64 + 4#64 =
            pl.atomAddr arcDropDropTplAtomId + 0x40#64
          bv_omega
        rw [hpc40]
        sym_steps to 0x4c
        sym_stack_free
        norm_regs
        refine reaches_bupd_hdr_drop_arc hsz_ge16 (by omega) ?_
        let R_keep : SepProp := ptsToU64 rb0.x0 dqSlot innerPtr ∗ LseRes
        have hok_framed :
            AbiCallOk onExit
              (pl.callTarget (arcDropDropTplAtom p).id 0x4c (.sym arcDropDeallocSym false)) ctx
              ((rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b' innerPtr
                p.allocSize p.allocAlign).frame R_keep) := by
          have hct :
              pl.callTarget (arcDropDropTplAtom p).id 0x4c (.sym arcDropDeallocSym false) =
                pl.symAddr arcDropDeallocSym := by
            simp [LinkPlacement.callTarget, hven]
          rw [hct]
          exact AbiCallOk.frame R_keep hdealloc
        have hw0_4c :
            (word32OfBytesLE (arcDropDropTplAtom p).bytes 0x4c) &&& 0xfc000000#32 =
              0x14000000#32 := by
          change (word32OfBytesLE (arcDropSlowDropTemplateBytes p) 0x4c) &&& 0xfc000000#32 =
            0x14000000#32
          rw [arcDropDropTpl_word_at_4c]; decide
        let rbTail : MachineRegs :=
          { rb_ret with
            x0 := innerPtr
            x1 := BitVec.ofNat 64 p.allocSize
            x2 := BitVec.ofNat 64 p.allocAlign
            x19 := rb0.x19, x20 := rb1.x20, x21 := rb1.x21, x22 := rb1.x22
            x23 := rb1.x23, x24 := rb1.x24, x25 := rb1.x25, x26 := rb1.x26
            x27 := rb1.x27, x28 := rb1.x28, x29 := rb0.x29, x30 := rb0.x30
            sp := rb0.sp
            pstate := subPState rb_ret.x0 1#64 }
        have htail := step_atom_tail_jump26
          (atom := arcDropDropTplAtom p) (pl := pl) (off := 0x4c)
          (r := { offset := 0x4c, kind := .jump26, target := .sym arcDropDeallocSym false,
                  addend := 0 })
          (rb := rbTail) (cap := Nat.max (32 + dropStackNeed) deallocStackNeed)
          (spec := (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b' innerPtr
            p.allocSize p.allocAlign).frame R_keep)
          (hcode_fn ()) (by rfl) (by decide) (by decide) (by rfl) hw0_4c
          (by simp [arcDropDropTplAtom]) hsp
          (Nat.le_max_right (32 + dropStackNeed) deallocStackNeed) hok_framed
        refine Reaches.conseq ?_ ?_ htail
        · dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_keep, rbTail]
          have hp_de : innerPtr = innerPtr ∧
              BitVec.ofNat 64 p.allocSize = BitVec.ofNat 64 p.allocSize ∧
              BitVec.ofNat 64 p.allocAlign = BitVec.ofNat 64 p.allocAlign ∧
              0 < p.allocSize ∧ Pure.IsPow2Align16 p.allocAlign ∧
              p.allocAlign ≤ p.allocSize :=
            ⟨rfl, rfl, rfl, by omega, hal_pow2, hal_le⟩
          exact Entails.trans (pure_sepConj_intro_left hp_de Entails.rfl) (by sep_perm)
        · intro pc'
          dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_keep, rbTail]
          refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
          refine pure_sepConj_elim_left fun hcs' => ?_
          have hcs0 : CalleeSavedPreserved rb0 rb' := CalleeSavedPreserved.trans
            (b := rbTail)
            { x20_eq := hcs1.x20_eq, x21_eq := hcs1.x21_eq, x22_eq := hcs1.x22_eq,
              x23_eq := hcs1.x23_eq, x24_eq := hcs1.x24_eq, x25_eq := hcs1.x25_eq,
              x26_eq := hcs1.x26_eq, x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq,
              d8_eq := hcs.d8_eq.trans hcs1.d8_eq
              d9_eq := hcs.d9_eq.trans hcs1.d9_eq
              d10_eq := hcs.d10_eq.trans hcs1.d10_eq
              d11_eq := hcs.d11_eq.trans hcs1.d11_eq
              d12_eq := hcs.d12_eq.trans hcs1.d12_eq
              d13_eq := hcs.d13_eq.trans hcs1.d13_eq
              d14_eq := hcs.d14_eq.trans hcs1.d14_eq
              d15_eq := hcs.d15_eq.trans hcs1.d15_eq }
            hcs'
          exact Entails.trans (pure_sepConj_intro_left hcs0 (by sep_perm))
            (sepExists_intro (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb0.sp (Nat.max (32 + dropStackNeed) deallocStackNeed) ∗
              ptsToU64 rb0.x0 dqSlot innerPtr ∗ LseRes ∗
              Heap (afterDealloc b' p.allocSize)) rb')
    · simp only [hweak, ite_false]
      sym_branch hbr_wk
      · clear hmid
        sym_steps to 0x58
        sym_stack_free
        rw [arc_weak_add_neg1]
        sym_ret
      · exact False.elim (hweak (by rw [← hx0_ld]; simpa using hbr_wk))

/-- Pool-polymorphic verification of ANY carved 92-byte sized + out-of-line `drop_glue<T>`
    `alloc::sync::Arc<T>::drop_slow` atom with a general payload-drop `AbiCallOk` (`b → b'`). -/
theorem arc_drop_slow_drop_template_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (dropTarget : TargetRef) (hndef_drop : pl.isUndefWeakTarget dropTarget = false)
    (p : ArcDropSlowDropParams) (hp : p.Valid)
    (dropAtom : CodeAtom)
    (hok : ArcDropSlowDropAtomOk p dropTarget ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp) (dropStackNeed : Nat)
    (b b' : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T)
    (hdrop : AbiCallOk onExit (pl.resolveTarget dropTarget 0) ctx
      { stackNeed := dropStackNeed
        pre := fun rb =>
          ⌜rb.x0 = innerPtr + BitVec.ofNat 64 p.dropOff⌝ ∗
          elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
          ldOps.LseRes ∗ ops.Heap b
        post := fun _ _ =>
          ptsToUninit (innerPtr + BitVec.ofNat 64 p.dropOff) (p.allocSize - p.dropOff) ∗
          ldOps.LseRes ∗ ops.Heap b' })
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (arcDropSlowDropPoolSpec ops.Heap ops.Block ldOps.LseRes dropStackNeed ops.deallocStackNeed
        ops.afterDealloc p.dropOff p.allocSize elemRep b b' slotPtr dqSlot innerPtr strong weak
        x) := by
  let pl' := arcDropTplPlacement pl arcDropDropTplAtomId dropAtom.id
    ldOps.ldaddTarget ops.deallocTarget (some dropTarget)
  have hcode' : ctx ⊢ CodeAtomLoaded (arcDropDropTplAtom p) pl' :=
    (arc_drop_3reloc_loaded_eq pl dropAtom (arcDropDropTplAtom p)
      dropTarget ldOps.ldaddTarget ops.deallocTarget
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl
      hndef_drop ldOps.ldadd_not_undef ops.dealloc_not_undef hven) ▸ hcode
  have hdrop' : AbiCallOk onExit (pl'.symAddr arcDropPayloadSym) ctx
      { stackNeed := dropStackNeed
        pre := fun rb =>
          ⌜rb.x0 = innerPtr + BitVec.ofNat 64 p.dropOff⌝ ∗
          elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
          ldOps.LseRes ∗ ops.Heap b
        post := fun _ _ =>
          ptsToUninit (innerPtr + BitVec.ofNat 64 p.dropOff) (p.allocSize - p.dropOff) ∗
          ldOps.LseRes ∗ ops.Heap b' } := by
    have hsym : pl'.symAddr arcDropPayloadSym = pl.resolveTarget dropTarget 0 := by
      simp [pl', arcDropTplPlacement, arcDropPayloadSym, arcDropLdaddSym, arcDropDeallocSym]
    rw [hsym]; exact hdrop
  have hldadd' : AbiCallOk onExit (pl'.symAddr arcDropLdaddSym) ctx
      (arcLdadd8RelSpec ldOps.LseRes weak) := by
    have hsym : pl'.symAddr arcDropLdaddSym = pl.resolveTarget ldOps.ldaddTarget 0 := by
      simp [pl', arcDropTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hld_ctx (ldOps.ldadd_ok weak)
  have hdealloc' : AbiCallOk onExit (pl'.symAddr arcDropDeallocSym) ctx
      (rustDeallocPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc b' innerPtr
        p.allocSize p.allocAlign) := by
    have hsym : pl'.symAddr arcDropDeallocSym = pl.resolveTarget ops.deallocTarget 0 := by
      simp [pl', arcDropTplPlacement, arcDropDeallocSym, arcDropLdaddSym]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx
      (ops.rust_dealloc_ok b' innerPtr p.allocSize p.allocAlign
        (by have := hp.1; have := hp.2.2.1; omega)
        (isPow2Align16_of_8_or_16 hp.2.2.2.2.1) hp.2.2.2.2.2)
  have haddr : pl'.atomAddr (arcDropDropTplAtom p).id = pl.atomAddr dropAtom.id := by
    simp [pl', arcDropTplPlacement, arcDropDropTplAtom]
  rw [← haddr]
  exact arc_drop_slow_drop_canon_ok ops.Heap ops.Block ldOps.LseRes dropStackNeed
    ops.deallocStackNeed ops.afterDealloc p hp elemRep b b' slotPtr dqSlot innerPtr strong weak x
    (fun _ => rfl) hcode' hdrop' hldadd' hdealloc'

/-- Convenience adapter invoking `arc_drop_slow_drop_template_atom_ok` from a `DropAtomContract`
    (preserving `ops.Heap b` across the payload drop and automatically framing `ldOps.LseRes`). -/
theorem arc_drop_slow_drop_of_dropContract {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (dropTarget : TargetRef) (hndef_drop : pl.isUndefWeakTarget dropTarget = false)
    (p : ArcDropSlowDropParams) (hp : p.Valid)
    (dropAtom : CodeAtom)
    (hok : ArcDropSlowDropAtomOk p dropTarget ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp) (dropStackNeed : Nat)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T)
    (hcontract : DropAtomContract (p.allocSize - p.dropOff) elemRep onExit ctx
      (pl.resolveTarget dropTarget 0) (ops.Heap b) dropStackNeed)
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (arcDropSlowDropPoolSpec ops.Heap ops.Block ldOps.LseRes dropStackNeed ops.deallocStackNeed
        ops.afterDealloc p.dropOff p.allocSize elemRep b b slotPtr dqSlot innerPtr strong weak
        x) := by
  have hdrop : AbiCallOk onExit (pl.resolveTarget dropTarget 0) ctx
      { stackNeed := dropStackNeed
        pre := fun rb =>
          ⌜rb.x0 = innerPtr + BitVec.ofNat 64 p.dropOff⌝ ∗
          elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
          ldOps.LseRes ∗ ops.Heap b
        post := fun _ _ =>
          ptsToUninit (innerPtr + BitVec.ofNat 64 p.dropOff) (p.allocSize - p.dropOff) ∗
          ldOps.LseRes ∗ ops.Heap b } := by
    have hf := (hcontract.call_ok (innerPtr + BitVec.ofNat 64 p.dropOff) x).frame ldOps.LseRes
    refine AbiCallOk.conseq (by simp [AbiSpec.frame]) (fun _ => ?_) (fun _ _ => ?_) hf
    · dsimp only [AbiSpec.frame]; sep_perm
    · dsimp only [AbiSpec.frame]; sep_perm
  exact arc_drop_slow_drop_template_atom_ok ops ldOps dropTarget hndef_drop p hp dropAtom hok hven
    elemRep dropStackNeed b b slotPtr dqSlot innerPtr strong weak x hdrop hops_ctx hld_ctx hcode

/-- Higher-order `RustArcInnerAt` specialization of `arcDropSlowDropPoolSpec`. -/
@[expose] def arcDropSlowDropInnerPoolSpec {B T : Type}
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (dropStackNeed deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (dropOff allocSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (b b' : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := Nat.max (32 + dropStackNeed) deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = slotPtr⌝ ∗
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    RustArcInnerAt Block dropOff allocSize elemRep innerPtr strong weak x maxReq ∗
    Heap b
  post := fun _ _ =>
    ptsToU64 slotPtr dqSlot innerPtr ∗
    LseRes ∗
    if weak = 1#64 then
      Heap (afterDealloc b' allocSize)
    else
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full (weak - 1#64) ∗
      ptsToUninit (innerPtr + 16#64) (allocSize - 16) ∗
      Block innerPtr allocSize ∗
      Heap b'

#derive_abi_frames arcDropSlowDropInnerPoolSpec

/-- Corollary of `arc_drop_slow_drop_template_atom_ok` consuming `RustArcInnerAt`. -/
theorem arc_drop_slow_drop_inner_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (dropTarget : TargetRef) (hndef_drop : pl.isUndefWeakTarget dropTarget = false)
    (p : ArcDropSlowDropParams) (hp : p.Valid)
    (dropAtom : CodeAtom)
    (hok : ArcDropSlowDropAtomOk p dropTarget ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp) (dropStackNeed : Nat)
    (b b' : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (x : T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdrop : AbiCallOk onExit (pl.resolveTarget dropTarget 0) ctx
      { stackNeed := dropStackNeed
        pre := fun rb =>
          ⌜rb.x0 = innerPtr + BitVec.ofNat 64 p.dropOff⌝ ∗
          elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
          ldOps.LseRes ∗ ops.Heap b
        post := fun _ _ =>
          ptsToUninit (innerPtr + BitVec.ofNat 64 p.dropOff) (p.allocSize - p.dropOff) ∗
          ldOps.LseRes ∗ ops.Heap b' })
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (arcDropSlowDropInnerPoolSpec ops.Heap ops.Block ldOps.LseRes dropStackNeed
        ops.deallocStackNeed ops.afterDealloc p.dropOff p.allocSize elemRep b b' slotPtr dqSlot
        innerPtr strong weak x maxReq) := by
  have hbase := arc_drop_slow_drop_template_atom_ok ops ldOps dropTarget hndef_drop p hp
    dropAtom hok hven elemRep dropStackNeed b b' slotPtr dqSlot innerPtr strong weak x hdrop
    hops_ctx hld_ctx hcode
  refine AbiCallOk.conseq
    (spec := arcDropSlowDropPoolSpec ops.Heap ops.Block ldOps.LseRes dropStackNeed
      ops.deallocStackNeed ops.afterDealloc p.dropOff p.allocSize elemRep b b' slotPtr dqSlot
      innerPtr strong weak x)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hbase
  dsimp only [arcDropSlowDropInnerPoolSpec, arcDropSlowDropPoolSpec, RustArcInnerAt]
  refine pure_sepConj_elim_left fun hx0 => ?_
  refine Entails.trans
    (by sep_perm :
      (ptsToU64 slotPtr dqSlot innerPtr ∗ ldOps.LseRes ∗
        (⌜16 ≤ p.dropOff ∧ p.dropOff ≤ p.allocSize ∧ p.allocSize ≤ maxReq ∧
            innerPtr ≠ 0#64 ∧ innerPtr.toNat % 16 = 0 ∧ innerPtr.toNat + p.allocSize < 2 ^ 63⌝ ∗
          ptsToU64 innerPtr .full strong ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗
          ptsToUninit (innerPtr + 16#64) (p.dropOff - 16) ∗
          elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
          ops.Block innerPtr p.allocSize) ∗ ops.Heap b) ⊢
      ⌜16 ≤ p.dropOff ∧ p.dropOff ≤ p.allocSize ∧ p.allocSize ≤ maxReq ∧
        innerPtr ≠ 0#64 ∧ innerPtr.toNat % 16 = 0 ∧ innerPtr.toNat + p.allocSize < 2 ^ 63⌝ ∗
      (ptsToU64 slotPtr dqSlot innerPtr ∗ ldOps.LseRes ∗
        ptsToU64 innerPtr .full strong ∗ ptsToU64 (innerPtr + 8#64) .full weak ∗
        ptsToUninit (innerPtr + 16#64) (p.dropOff - 16) ∗
        elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
        ops.Block innerPtr p.allocSize ∗ ops.Heap b)) ?_
  refine pure_sepConj_elim_left fun ⟨_, _, _, _, hal16, hbnd⟩ => ?_
  have hpure : rb.x0 = slotPtr ∧ innerPtr ≠ 0xffffffffffffffff#64 ∧
      innerPtr.toNat % 8 = 0 ∧ innerPtr.toNat + p.allocSize < 2 ^ 63 :=
    ⟨hx0, arc_innerPtr_ne_allOnes_of_lt63 hbnd, by omega, hbnd⟩
  exact (pure_sepConj_intro_left hpure Entails.rfl).trans (by sep_perm)

/-- Corollary of `arc_drop_slow_drop_inner_atom_ok` specialized to `RustArcUniqueAt`
    (`strong = 1`, `weak = 1`), unconditionally deallocating `innerPtr`. -/
theorem arc_drop_slow_drop_unique_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (dropTarget : TargetRef) (hndef_drop : pl.isUndefWeakTarget dropTarget = false)
    (p : ArcDropSlowDropParams) (hp : p.Valid)
    (dropAtom : CodeAtom)
    (hok : ArcDropSlowDropAtomOk p dropTarget ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp) (dropStackNeed : Nat)
    (b b' : B) (slotPtr : BitVec 64) (dqSlot : Dfrac) (innerPtr : BitVec 64) (x : T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdrop : AbiCallOk onExit (pl.resolveTarget dropTarget 0) ctx
      { stackNeed := dropStackNeed
        pre := fun rb =>
          ⌜rb.x0 = innerPtr + BitVec.ofNat 64 p.dropOff⌝ ∗
          elemRep (innerPtr + BitVec.ofNat 64 p.dropOff) x ∗
          ldOps.LseRes ∗ ops.Heap b
        post := fun _ _ =>
          ptsToUninit (innerPtr + BitVec.ofNat 64 p.dropOff) (p.allocSize - p.dropOff) ∗
          ldOps.LseRes ∗ ops.Heap b' })
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      { stackNeed := Nat.max (32 + dropStackNeed) ops.deallocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = slotPtr⌝ ∗
          ptsToU64 slotPtr dqSlot innerPtr ∗
          ldOps.LseRes ∗
          RustArcUniqueAt ops.Block p.dropOff p.allocSize elemRep innerPtr x maxReq ∗
          ops.Heap b
        post := fun _ _ =>
          ptsToU64 slotPtr dqSlot innerPtr ∗
          ldOps.LseRes ∗
          ops.Heap (ops.afterDealloc b' p.allocSize) } := by
  have hbase := arc_drop_slow_drop_inner_atom_ok ops ldOps dropTarget hndef_drop p hp
    dropAtom hok hven elemRep dropStackNeed b b' slotPtr dqSlot innerPtr 1#64 1#64 x maxReq
    hdrop hops_ctx hld_ctx hcode
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hbase
  · unfold RustArcUniqueAt; dsimp only [arcDropSlowDropInnerPoolSpec]; exact Entails.rfl
  · dsimp only [arcDropSlowDropInnerPoolSpec]; exact Entails.rfl

/-! ## 5. Template 3: Unsized Byte-Slice `Arc<str>` / `Arc<[u8]>`, Non-`Drop` (`96` B, 24 insns) -/

/-- Allocation size in bytes for `ArcInner<str>` / `ArcInner<[u8]>` of byte length `len`:
    `(16 + len)` rounded up to an 8-byte multiple (`((len + 23) / 8) * 8`). -/
@[expose] def arcBytesAllocSize (len : Nat) : Nat := ((len + 23) / 8) * 8

theorem arcBytesAllocSize_ge_16 (len : Nat) : 16 ≤ arcBytesAllocSize len := by
  unfold arcBytesAllocSize; omega

theorem arcBytesAllocSize_ge_header_add_len (len : Nat) : 16 + len ≤ arcBytesAllocSize len := by
  unfold arcBytesAllocSize; omega

theorem arcBytesAllocSize_le_add_23 (len : Nat) : arcBytesAllocSize len ≤ len + 23 := by
  unfold arcBytesAllocSize; omega

theorem arcBytesAllocSize_mod_8 (len : Nat) : arcBytesAllocSize len % 8 = 0 := by
  unfold arcBytesAllocSize; omega

private theorem bv64_add23_and_neg8 (len : Nat) (hlt : len + 23 < 2 ^ 64) :
    (BitVec.ofNat 64 len + 23#64) &&& 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (arcBytesAllocSize len) := by
  have hadd : BitVec.ofNat 64 len + 23#64 = BitVec.ofNat 64 (len + 23) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h23 : 23 % 2 ^ 64 = 23 := by decide
    rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), h23, Nat.mod_eq_of_lt hlt]
  rw [hadd]
  unfold arcBytesAllocSize
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have hm : Nat.testBit 18446744073709551608 i = false :=
      (show ∀ j < 3, Nat.testBit 18446744073709551608 j = false by decide) i h3
    rw [hm, Bool.and_false]
    have hdiv : (((len + 23) / 8 * 8) / 2 ^ i) % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rfl
  · have hm : Nat.testBit 18446744073709551608 i = true :=
      (show ∀ j < 64, 3 ≤ j → Nat.testBit 18446744073709551608 j = true by decide) i hi (by omega)
    rw [hm, Bool.and_true]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      have h1 : i = 3 + (i - 3) := by omega
      conv => lhs; rw [h1, Nat.pow_add]
    have hdiv : ((len + 23) / 8 * 8) / 2 ^ i = (len + 23) / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide)]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

/-- Fixed 24-word (`96` B) unsized byte-slice `Arc<str>` / `Arc<[u8]>` `drop_slow` template. -/
@[expose] def arcDropSlowBytesTemplateWords : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xf9400013#32,
    0xb100067f#32, 0x54000200#32, 0xf9400414#32, 0x91002261#32,
    0x92800000#32, 0x94000000#32, 0xf100041f#32, 0x54000141#32,
    0x91005e88#32, 0xd50339bf#32, 0xf27df101#32, 0x540000c0#32,
    0xaa1303e0#32, 0x52800102#32, 0xa9414ff4#32, 0xa8c27bfd#32,
    0x14000000#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]

/-- Byte representation of `arcDropSlowBytesTemplateWords`. -/
@[expose] def arcDropSlowBytesTemplateBytes : List (BitVec 8) :=
  wordsToBytes arcDropSlowBytesTemplateWords

/-- Shape-matching predicate for a carved 96-byte unsized byte-slice `Arc<str>` / `Arc<[u8]>`
    `drop_slow` atom. -/
structure ArcDropSlowBytesAtomOk (ldaddTarget deallocTarget : TargetRef) (dropAtom : CodeAtom) :
    Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = arcDropSlowBytesTemplateBytes := by decide
  relocs_ok : dropAtom.relocs =
    [ { offset := 0x24, kind := .call26, target := ldaddTarget, addend := 0 },
      { offset := 0x50, kind := .jump26, target := deallocTarget, addend := 0 } ] := by rfl

/-- Pool-polymorphic `AbiSpec` for unsized byte-slice `Arc<str>` / `Arc<[u8]>` `drop_slow(&mut self)`:
    reads the fat pointer `(innerPtr, len)` from `[slotPtr]` / `[slotPtr + 8]`, decrements
    `inner.weak` via `__aarch64_ldadd8_rel`, and deallocates `arcBytesAllocSize len` bytes with
    alignment `8` when `weak = 1`. -/
@[expose] def arcDropSlowBytesPoolSpec {B : Type}
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (len : Nat) : AbiSpec where
  stackNeed := Nat.max 32 deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = slotPtr ∧ innerPtr ≠ 0xffffffffffffffff#64 ∧
      innerPtr.toNat % 8 = 0 ∧ len + 23 < 2 ^ 63 ∧
      innerPtr.toNat + arcBytesAllocSize len < 2 ^ 63⌝ ∗
    ptsToU64 slotPtr dqSlot innerPtr ∗
    ptsToU64 (slotPtr + 8#64) dqSlot (BitVec.ofNat 64 len) ∗
    LseRes ∗
    ptsToU64 innerPtr .full strong ∗
    ptsToU64 (innerPtr + 8#64) .full weak ∗
    ptsToUninit (innerPtr + 16#64) (arcBytesAllocSize len - 16) ∗
    Block innerPtr (arcBytesAllocSize len) ∗
    Heap b
  post := fun _ _ =>
    ptsToU64 slotPtr dqSlot innerPtr ∗
    ptsToU64 (slotPtr + 8#64) dqSlot (BitVec.ofNat 64 len) ∗
    LseRes ∗
    if weak = 1#64 then
      Heap (afterDealloc b (arcBytesAllocSize len))
    else
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full (weak - 1#64) ∗
      ptsToUninit (innerPtr + 16#64) (arcBytesAllocSize len - 16) ∗
      Block innerPtr (arcBytesAllocSize len) ∗
      Heap b

#derive_abi_frames arcDropSlowBytesPoolSpec

private def arcDropBytesCanonAtom : CodeAtom where
  id := arcDropBytesTplAtomId
  debugName := ".text.arc_drop_slow_bytes_template"
  align := 4
  bytes := arcDropSlowBytesTemplateBytes
  relocs :=
    [ { offset := 0x24, kind := .call26, target := .sym arcDropLdaddSym false, addend := 0 },
      { offset := 0x50, kind := .jump26, target := .sym arcDropDeallocSym false, addend := 0 } ]

private theorem arc_drop_slow_bytes_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (len : Nat)
    (hven : ∀ off, pl.veneerAt arcDropBytesCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded arcDropBytesCanonAtom pl)
    (hldadd : AbiCallOk onExit (pl.symAddr arcDropLdaddSym) ctx (arcLdadd8RelSpec LseRes weak))
    (hdealloc : AbiCallOk onExit (pl.symAddr arcDropDeallocSym) ctx
      (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b innerPtr
        (arcBytesAllocSize len) 8)) :
    AbiCallOk onExit (pl.atomAddr arcDropBytesCanonAtom.id) ctx
      (arcDropSlowBytesPoolSpec Heap Block LseRes deallocStackNeed afterDealloc
        b slotPtr dqSlot innerPtr strong weak len) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [arcDropSlowBytesPoolSpec]
  apply reaches_pure_4th_arc; rintro ⟨hx0, hne_ff, hal_inner, hlen23, hbnd_inner⟩
  subst hx0
  have hsz_ge16 : 16 ≤ arcBytesAllocSize len := arcBytesAllocSize_ge_16 len
  have hsz_le : arcBytesAllocSize len ≤ len + 23 := arcBytesAllocSize_le_add_23 len
  have hal_add8 : (innerPtr + 8#64).toNat % 8 = 0 :=
    arc_ptr_add8_aligned hal_inner hsz_ge16 hbnd_inner
  have hcmn_ne : innerPtr + 1#64 ≠ 0#64 := arc_cmn_ne_zero hne_ff
  have hven_24 : pl.veneerAt arcDropBytesCanonAtom.id 0x24 = none := hven 0x24
  sym_stack_alloc 32
  norm_regs
  sym_steps to 0x14
  sym_branch hbr_ff
  · exact False.elim (hcmn_ne (beq_iff_eq.mp hbr_ff))
  · sym_steps to 0x24
    sym_call hldadd
    sym_open_inv as ⟨hx0_ld, hcs_ld⟩
    clear hcs_ld
    sym_steps to 0x2c
    by_cases hweak : weak = 1#64
    · subst hweak
      simp only [↓reduceIte]
      sym_branch hbr_wk
      · exact False.elim ((bne_iff_ne.mp hbr_wk) hx0_ld)
      · sym_steps to 0x3c
        have hsz_bv : (BitVec.ofNat 64 len + 23#64) &&& 0xfffffffffffffff8#64 =
            BitVec.ofNat 64 (arcBytesAllocSize len) :=
          bv64_add23_and_neg8 len (by omega)
        have hsz_ne0 : BitVec.ofNat 64 (arcBytesAllocSize len) ≠ 0#64 := by
          intro heq
          have h := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : arcBytesAllocSize len < 2 ^ 64)] at h
          change arcBytesAllocSize len = 0 at h
          omega
        sym_branch hbr_sz
        · rw [hsz_bv] at hbr_sz
          exact False.elim (hsz_ne0 (beq_iff_eq.mp hbr_sz))
        · sym_steps to 0x50
          sym_stack_free
          norm_regs
          refine reaches_bupd_hdr_bytes_arc hsz_ge16 (by omega) ?_
          let R_keep : SepProp :=
            ptsToU64 rb0.x0 dqSlot innerPtr ∗
            ptsToU64 (rb0.x0 + 8#64) dqSlot (BitVec.ofNat 64 len) ∗ LseRes
          have hok_framed :
              AbiCallOk onExit
                (pl.callTarget arcDropBytesCanonAtom.id 0x50 (.sym arcDropDeallocSym false)) ctx
                ((rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b innerPtr
                  (arcBytesAllocSize len) 8).frame R_keep) := by
            have hct :
                pl.callTarget arcDropBytesCanonAtom.id 0x50 (.sym arcDropDeallocSym false) =
                  pl.symAddr arcDropDeallocSym := by
              simp [LinkPlacement.callTarget, hven]
            rw [hct]
            exact AbiCallOk.frame R_keep hdealloc
          let rbTail : MachineRegs :=
            { rb_ret with
              x0 := innerPtr
              x1 := (BitVec.ofNat 64 len + 23#64) &&& 0xfffffffffffffff8#64
              x2 := 8#64
              x8 := BitVec.ofNat 64 len + 23#64
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22
              x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26
              x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30
              sp := rb0.sp
              pstate := logicalPState ((BitVec.ofNat 64 len + 23#64) &&& 0xfffffffffffffff8#64) }
          have htail := step_atom_tail_jump26
            (atom := arcDropBytesCanonAtom) (pl := pl) (off := 0x50)
            (r := { offset := 0x50, kind := .jump26, target := .sym arcDropDeallocSym false,
                    addend := 0 })
            (rb := rbTail) (cap := Nat.max 32 deallocStackNeed)
            (spec := (rustDeallocPoolSpec Heap Block deallocStackNeed afterDealloc b innerPtr
              (arcBytesAllocSize len) 8).frame R_keep)
            hcode (by rfl) (by decide) (by decide) (by rfl) (by decide) (by decide)
            hsp (Nat.le_max_right 32 deallocStackNeed) hok_framed
          refine Reaches.conseq ?_ ?_ htail
          · dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_keep, rbTail]
            have hp_de : innerPtr = innerPtr ∧
                ((BitVec.ofNat 64 len + 23#64) &&& 0xfffffffffffffff8#64) =
                  BitVec.ofNat 64 (arcBytesAllocSize len) ∧
                8#64 = BitVec.ofNat 64 8 ∧
                0 < arcBytesAllocSize len ∧ Pure.IsPow2Align16 8 ∧
                8 ≤ arcBytesAllocSize len :=
              ⟨rfl, hsz_bv, rfl, by omega, isPow2Align16_of_8_or_16 (Or.inl rfl), by omega⟩
            exact Entails.trans (pure_sepConj_intro_left hp_de Entails.rfl) (by sep_perm)
          · intro pc'
            dsimp only [AbiSpec.frame, rustDeallocPoolSpec, R_keep, rbTail]
            refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
            refine pure_sepConj_elim_left fun hcs' => ?_
            have hcs0 : CalleeSavedPreserved rb0 rb' := CalleeSavedPreserved.trans
              (b := rbTail)
              { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
              hcs'
            exact Entails.trans (pure_sepConj_intro_left hcs0 (by sep_perm))
              (sepExists_intro (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
                StackBelow rb0.sp (Nat.max 32 deallocStackNeed) ∗
                ptsToU64 rb0.x0 dqSlot innerPtr ∗
                ptsToU64 (rb0.x0 + 8#64) dqSlot (BitVec.ofNat 64 len) ∗
                LseRes ∗ Heap (afterDealloc b (arcBytesAllocSize len))) rb')
    · simp only [hweak, ite_false]
      sym_branch hbr_wk
      · sym_steps to 0x5c
        sym_stack_free
        rw [arc_weak_add_neg1]
        sym_ret
      · exact False.elim (hweak (by rw [← hx0_ld]; simpa using hbr_wk))

/-- Pool-polymorphic verification of ANY carved 96-byte unsized byte-slice
    `Arc<str>` / `Arc<[u8]>` `drop_slow` atom. -/
theorem arc_drop_slow_bytes_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (dropAtom : CodeAtom)
    (hok : ArcDropSlowBytesAtomOk ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (len : Nat)
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (arcDropSlowBytesPoolSpec ops.Heap ops.Block ldOps.LseRes ops.deallocStackNeed
        ops.afterDealloc b slotPtr dqSlot innerPtr strong weak len) := by
  let pl' := arcDropTplPlacement pl arcDropBytesTplAtomId dropAtom.id
    ldOps.ldaddTarget ops.deallocTarget
  have hcode' : ctx ⊢ CodeAtomLoaded arcDropBytesCanonAtom pl' :=
    (arc_drop_2reloc_loaded_eq pl dropAtom arcDropBytesCanonAtom
      ldOps.ldaddTarget ops.deallocTarget 0x24 0x50 (by decide)
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl
      ldOps.ldadd_not_undef ops.dealloc_not_undef hven) ▸ hcode
  have hldadd' : AbiCallOk onExit (pl'.symAddr arcDropLdaddSym) ctx
      (arcLdadd8RelSpec ldOps.LseRes weak) := by
    have hsym : pl'.symAddr arcDropLdaddSym = pl.resolveTarget ldOps.ldaddTarget 0 := by
      simp [pl', arcDropTplPlacement]
    rw [hsym]
    exact AbiCallOk.mono_ctx hld_ctx (ldOps.ldadd_ok weak)
  have hdealloc' : AbiCallOk onExit (pl'.symAddr arcDropDeallocSym) ctx
      (rustDeallocPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc b innerPtr
        (arcBytesAllocSize len) 8) := by
    have hsym : pl'.symAddr arcDropDeallocSym = pl.resolveTarget ops.deallocTarget 0 := by
      simp [pl', arcDropTplPlacement, arcDropDeallocSym, arcDropLdaddSym]
    rw [hsym]
    exact AbiCallOk.mono_ctx hops_ctx
      (ops.rust_dealloc_ok b innerPtr (arcBytesAllocSize len) 8
        (by have := arcBytesAllocSize_ge_16 len; omega)
        (isPow2Align16_of_8_or_16 (Or.inl rfl))
        (by have := arcBytesAllocSize_ge_16 len; omega))
  have haddr : pl'.atomAddr arcDropBytesCanonAtom.id = pl.atomAddr dropAtom.id := by
    simp [pl', arcDropTplPlacement, arcDropBytesCanonAtom]
  rw [← haddr]
  exact arc_drop_slow_bytes_canon_ok ops.Heap ops.Block ldOps.LseRes ops.deallocStackNeed
    ops.afterDealloc b slotPtr dqSlot innerPtr strong weak len (fun _ => rfl)
    hcode' hldadd' hdealloc'

/-- Live-slice `AbiSpec` specialization of `arcDropSlowBytesPoolSpec` accepting initialized
    payload bytes `ptsTo (innerPtr + 16#64) .full bs` plus trailing alignment padding. -/
@[expose] def arcDropSlowBytesSlicePoolSpec {B : Type}
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (LseRes : SepProp) (deallocStackNeed : Nat) (afterDealloc : B → Nat → B)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := Nat.max 32 deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = slotPtr ∧ innerPtr ≠ 0xffffffffffffffff#64 ∧
      innerPtr.toNat % 8 = 0 ∧ bs.length + 23 < 2 ^ 63 ∧
      innerPtr.toNat + arcBytesAllocSize bs.length < 2 ^ 63⌝ ∗
    ptsToU64 slotPtr dqSlot innerPtr ∗
    ptsToU64 (slotPtr + 8#64) dqSlot (BitVec.ofNat 64 bs.length) ∗
    LseRes ∗
    ptsToU64 innerPtr .full strong ∗
    ptsToU64 (innerPtr + 8#64) .full weak ∗
    ptsTo (innerPtr + 16#64) .full bs ∗
    ptsToUninit (innerPtr + BitVec.ofNat 64 (16 + bs.length))
      (arcBytesAllocSize bs.length - (16 + bs.length)) ∗
    Block innerPtr (arcBytesAllocSize bs.length) ∗
    Heap b
  post := fun _ _ =>
    ptsToU64 slotPtr dqSlot innerPtr ∗
    ptsToU64 (slotPtr + 8#64) dqSlot (BitVec.ofNat 64 bs.length) ∗
    LseRes ∗
    if weak = 1#64 then
      Heap (afterDealloc b (arcBytesAllocSize bs.length))
    else
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full (weak - 1#64) ∗
      ptsToUninit (innerPtr + 16#64) (arcBytesAllocSize bs.length - 16) ∗
      Block innerPtr (arcBytesAllocSize bs.length) ∗
      Heap b

#derive_abi_frames arcDropSlowBytesSlicePoolSpec

/-- Corollary of `arc_drop_slow_bytes_atom_ok` reclaiming live payload bytes `bs` plus trailing
    8-byte alignment padding before running `Arc<str>` / `Arc<[u8]>` `drop_slow`. -/
theorem arc_drop_slow_bytes_slice_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (ldOps : ArcLdadd8RelOps onExit pl)
    (dropAtom : CodeAtom)
    (hok : ArcDropSlowBytesAtomOk ldOps.ldaddTarget ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (b : B) (slotPtr : BitVec 64) (dqSlot : Dfrac)
    (innerPtr strong weak : BitVec 64) (bs : List (BitVec 8))
    (hops_ctx : ctx ⊢ ops.Ctx) (hld_ctx : ctx ⊢ ldOps.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (arcDropSlowBytesSlicePoolSpec ops.Heap ops.Block ldOps.LseRes ops.deallocStackNeed
        ops.afterDealloc b slotPtr dqSlot innerPtr strong weak bs) := by
  have hbase := arc_drop_slow_bytes_atom_ok ops ldOps dropAtom hok hven
    b slotPtr dqSlot innerPtr strong weak bs.length hops_ctx hld_ctx hcode
  intro rb cap hsp hcap
  dsimp only [arcDropSlowBytesSlicePoolSpec]
  apply reaches_pure_4th_arc; rintro ⟨hx0, hne_ff, hal_inner, hlen23, hbnd_inner⟩
  refine Reaches.bupd_in_pre
    (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 slotPtr dqSlot innerPtr ∗
      ptsToU64 (slotPtr + 8#64) dqSlot (BitVec.ofNat 64 bs.length) ∗
      ldOps.LseRes ∗
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full weak ∗
      ptsToUninit (innerPtr + BitVec.ofNat 64 (16 + bs.length))
        (arcBytesAllocSize bs.length - (16 + bs.length)) ∗
      ops.Block innerPtr (arcBytesAllocSize bs.length) ∗ ops.Heap b)
    (by sep_perm)
    (ptsTo_uninit_of_full (innerPtr + 16#64) bs) ?_
  have hrun := hbase rb cap hsp hcap
  dsimp only [arcDropSlowBytesPoolSpec] at hrun
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) hrun
  have hge := arcBytesAllocSize_ge_header_add_len bs.length
  have hle := arcBytesAllocSize_le_add_23 bs.length
  have haddr : innerPtr + 16#64 + BitVec.ofNat 64 bs.length =
      innerPtr + BitVec.ofNat 64 (16 + bs.length) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h16 : 16 % 2 ^ 64 = 16 := by decide
    rw [h16, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 + bs.length < 2 ^ 64)]
  have hmerge :
      (ptsToUninit (innerPtr + 16#64) bs.length ∗
        ptsToUninit (innerPtr + BitVec.ofNat 64 (16 + bs.length))
          (arcBytesAllocSize bs.length - (16 + bs.length))) ⊢
        ptsToUninit (innerPtr + 16#64) (arcBytesAllocSize bs.length - 16) := by
    have hsum : bs.length + (arcBytesAllocSize bs.length - (16 + bs.length)) =
        arcBytesAllocSize bs.length - 16 := by omega
    rw [← hsum]
    exact ptsToUninit_coalesce_entails haddr
  have hpure : rb.x0 = slotPtr ∧ innerPtr ≠ 0xffffffffffffffff#64 ∧
      innerPtr.toNat % 8 = 0 ∧ bs.length + 23 < 2 ^ 63 ∧
      innerPtr.toNat + arcBytesAllocSize bs.length < 2 ^ 63 :=
    ⟨hx0, hne_ff, hal_inner, hlen23, hbnd_inner⟩
  refine Entails.trans (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 slotPtr dqSlot innerPtr ∗
      ptsToU64 (slotPtr + 8#64) dqSlot (BitVec.ofNat 64 bs.length) ∗
      ldOps.LseRes ∗
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full weak ∗
      ptsToUninit (innerPtr + BitVec.ofNat 64 (16 + bs.length))
        (arcBytesAllocSize bs.length - (16 + bs.length)) ∗
      ops.Block innerPtr (arcBytesAllocSize bs.length) ∗ ops.Heap b) ∗
      ptsToUninit (innerPtr + 16#64) bs.length ⊢
    (ptsToUninit (innerPtr + 16#64) bs.length ∗
      ptsToUninit (innerPtr + BitVec.ofNat 64 (16 + bs.length))
        (arcBytesAllocSize bs.length - (16 + bs.length))) ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 slotPtr dqSlot innerPtr ∗
      ptsToU64 (slotPtr + 8#64) dqSlot (BitVec.ofNat 64 bs.length) ∗
      ldOps.LseRes ∗
      ptsToU64 innerPtr .full strong ∗
      ptsToU64 (innerPtr + 8#64) .full weak ∗
      ops.Block innerPtr (arcBytesAllocSize bs.length) ∗ ops.Heap b)) ?_
  exact (sepConj_mono_left _ hmerge).trans
    ((pure_sepConj_intro_left hpure Entails.rfl).trans (by sep_perm))

end VerifiedLibraries.RustStd

end
