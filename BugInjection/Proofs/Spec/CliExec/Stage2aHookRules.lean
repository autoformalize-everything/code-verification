/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.GroundDefs
public import ProofLib.Logic.Core
public import ProofLib.Logic.ABI
public import ProofLib.Object.StaticTypes
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.StageHookBase
public import BugInjection.Proofs.Spec.CliExec.Stage2aEdwardsSeq -- proof-setup: allow-public-import

/-!
# Stage-2a `EdwardsBasepointTable::mul + EdwardsPoint::compress` `StepReaches` Hook Rules (`Stage2aHookRules`)

Concrete `Arm64.State`-level `StepReaches Program.pureMem` hook transition rules for the
4-instruction `bl mul; add x8, sp, #outOff; add x0, sp, #tmpOff; bl compress` sequence
(`stackNeed = 1696`), plus zero-boilerplate specializations for XEdDSA Site 1 and Site 2.
-/

public section

namespace Symbolic.BugInjection.Proofs.CliExec.Stage2aHookRules

open Arm64
open AtomSep (
  CalleeSavedPreserved Entails MachineRegs Reaches SepNoStop SepProp SigStateInvState StackBelow
  UserVaMappedMem bupd_frame_r bupd_mono codeAt memPool ptsTo ptsToUninit regsOwn sepConj_assoc
  sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono sepNoStop_ptsTo
  sepNoStop_ptsToUninit sepNoStop_sepConj sepNoStop_stackBelow tpidrOwn
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.Arm64.FastExec (
  NoSvcInMem groundHoldsAt_ptsTo_full_readBytes maskMem stepReaches_mono
)
open VerifiedLibraries.Common (edBasepoint edSmul encodeEd leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableInnerSym edwardsCompressSym edwardsScalarMulBasepointTableSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx EdwardsPlacement)
open Symbolic.BugInjection.Proofs.CliExec.StageHookBase (
  StageHookPost bupd_sep_pair ptsTo_stack_bupd_stackBelow ptsTo_uninit_of_readBytes
  reaches_slices_stepReaches readBytes_length roListSep rwListDom rwListSep
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2aEdwardsSeq (
  checkEdwardsMulCompressSeq16 encodeEd_length leBytesToNat_lt_two_pow_255_of_msb
  reaches_edwards_mul_base_compress_seq
)

/-! ## 1. Shared Predicates & `Stage2aHookPost` Re-exports -/

export Symbolic.BugInjection.Proofs.CliExec.StageHookBase (
  inRange stackRange WritableRange ReadableBytes
  inRange_eq_true_iff inRange_eq_false_iff inRange_one_iff inRange_iff_noWrap stackRange_iff
)

/-- Common `Arm64.State`-level post-state invariants guaranteed by Stage-2a sequence hooks
    landing at `nextPc` (typically `pc0 + 16#64`). -/
abbrev Stage2aHookPost (writableDom : BitVec 64 → Bool) (nextPc : BitVec 64)
    (s0 sf : State) : Prop :=
  StageHookPost writableDom nextPc s0 sf

/-! ## 2. Stage-2a Hook: `EdwardsBasepointTable::mul + EdwardsPoint::compress` Sequence -/

/-- Writable address footprint of the 4-instruction `mul_base + compress` sequence:
    `stack [sp - 1696, sp) ∪ [tmpPtr, tmpPtr + 160) ∪ [outPtr, outPtr + 32)`. -/
@[expose] def edwardsMulCompressWritableDom (sp tmpPtr outPtr : BitVec 64)
    (a : BitVec 64) : Bool :=
  stackRange sp 1696 a || inRange tmpPtr 160 a || inRange outPtr 32 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for any 4-instruction
    `bl mul; add x8, sp, #outOff; add x0, sp, #tmpOff; bl compress` sequence (`stackNeed = 1696`). -/
theorem hook_edwards_mul_base_compress_seq_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {pc0 scalarPtr : BitVec 64} {tmpOff outOff : Nat}
    {slice sBytes : List (BitVec 8)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pc0)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 1696 ≤ s0.sp.toNat)
    (hx8 : s0.readReg64 Reg.x8 = s0.sp + BitVec.ofNat 64 tmpOff)
    (hx0 : s0.readReg64 Reg.x0 = scalarPtr)
    (hx1 : s0.readReg64 Reg.x1 = pl.symAddr ed25519BasepointTableInnerSym)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym)
      pc0 tmpOff outOff slice = true)
    (hsLen : sBytes.length = 32)
    (hsLt : leBytesToNat sBytes < 2 ^ 255)
    (htmp_bnd : (s0.sp + BitVec.ofNat 64 tmpOff).toNat + 160 ≤ 2 ^ 64)
    (hout_bnd : (s0.sp + BitVec.ofNat 64 outOff).toNat + 32 ≤ 2 ^ 64)
    (hscalar_bnd : scalarPtr.toNat + 32 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1696#64) 1696)
    (htmp_rw : WritableRange s0.mem (s0.sp + BitVec.ofNat 64 tmpOff) 160)
    (hout_rw : WritableRange s0.mem (s0.sp + BitVec.ofNat 64 outOff) 32)
    (hscalar_rd : ReadableBytes s0.mem frozenDom scalarPtr sBytes)
    (hdisj_stack_tmp : ∀ a, stackRange s0.sp 1696 a = true →
      inRange (s0.sp + BitVec.ofNat 64 tmpOff) 160 a = false)
    (hdisj_stack_out : ∀ a, stackRange s0.sp 1696 a = true →
      inRange (s0.sp + BitVec.ofNat 64 outOff) 32 a = false)
    (hdisj_tmp_out : ∀ a, inRange (s0.sp + BitVec.ofNat 64 tmpOff) 160 a = true →
      inRange (s0.sp + BitVec.ofNat 64 outOff) 32 a = false)
    (hdisj_w_scalar : ∀ a,
      edwardsMulCompressWritableDom s0.sp (s0.sp + BitVec.ofNat 64 tmpOff)
        (s0.sp + BitVec.ofNat 64 outOff) a = true → inRange scalarPtr 32 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : EdwardsPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt pc0 slice)) :
    StepReaches Program.pureMem (fun sf =>
      Stage2aHookPost
        (edwardsMulCompressWritableDom s0.sp
          (s0.sp + BitVec.ofNat 64 tmpOff)
          (s0.sp + BitVec.ofNat 64 outOff))
        (pc0 + 16#64) s0 sf ∧
      sf.mem.readBytes (s0.sp + BitVec.ofNat 64 outOff) 32 =
        encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)) s0 := by
  let tmpPtr : BitVec 64 := s0.sp + BitVec.ofNat 64 tmpOff
  let outPtr : BitVec 64 := s0.sp + BitVec.ofNat 64 outOff
  let wDom := edwardsMulCompressWritableDom s0.sp tmpPtr outPtr
  let rwSlices : List (BitVec 64 × Nat) := [(s0.sp - 1696#64, 1696), (tmpPtr, 160), (outPtr, 32)]
  let roSlices : List (BitVec 64 × List (BitVec 8)) := [(scalarPtr, sBytes)]
  let P_pre : SepProp :=
    StackBelow s0.sp 1696 ∗ ptsToUninit tmpPtr 160 ∗ ptsToUninit outPtr 32 ∗
    ptsTo scalarPtr .discarded sBytes
  let R_post : MachineRegs → SepProp := fun _ =>
    StackBelow s0.sp 1696 ∗ ptsToUninit tmpPtr 160 ∗
    ptsTo outPtr .full (encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)) ∗
    ptsTo scalarPtr .discarded sBytes
  have : ∀ rb', SepNoStop (R_post rb') := fun _ =>
    @sepNoStop_sepConj _ _ (sepNoStop_stackBelow _ _)
      (@sepNoStop_sepConj _ _ (sepNoStop_ptsToUninit _ _)
        (@sepNoStop_sepConj _ _ (sepNoStop_ptsTo _ _ _) (sepNoStop_ptsTo _ _ _)))
  have hwDom : ∀ a, wDom a = rwListDom rwSlices a := fun a => by
    simp [wDom, edwardsMulCompressWritableDom, rwSlices, rwListDom, stackRange, Bool.or_assoc]
  have hrw : ∀ r ∈ rwSlices, WritableRange s0.mem r.1 r.2 ∧ r.2 ≤ 2 ^ 64 := by
    intro r hr; simp only [rwSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hstack_rw, by omega⟩
    · exact ⟨htmp_rw, by omega⟩
    · exact ⟨hout_rw, by omega⟩
  have hrw_disj : rwSlices.Pairwise
      (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro r hr a hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdisj_stack_tmp a hst
      · exact hdisj_stack_out a hst
    · intro r hr a ht; rcases List.mem_singleton.mp hr with rfl
      exact hdisj_tmp_out a ht
  have hbupd :
      ((rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
        |==> P_pre := by
    refine Entails.trans (sepConj_elim_left _ _) ?_
    dsimp only [rwSlices, roSlices, rwListSep, roListSep, P_pre]
    simp only [sepConj_emp]
    have hw := bupd_sep_pair
      (ptsTo_stack_bupd_stackBelow hsp_ge (readBytes_length s0.mem 1696 (s0.sp - 1696#64)))
      (bupd_sep_pair (ptsTo_uninit_of_readBytes s0.mem tmpPtr 160)
        (ptsTo_uninit_of_readBytes s0.mem outPtr 32))
    refine Entails.trans (sepConj_mono hw (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) ?_)
    exact bupd_mono (by simp only [sepConj_assoc]; exact Entails.refl _)
  have hreaches :
      Reaches (fun _ => False) pc0
        ((EdwardsLoadedCtx pl ∗ codeAt pc0 slice) ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = pc0 + 16#64 ∧ CalleeSavedPreserved (MachineRegs.ofState s0) rb'⌝ ∗
          regsOwn rb' ∗ R_post rb') := by
    have hraw := reaches_edwards_mul_base_compress_seq
      (onExit := fun _ => False) (pl := pl) (ctx := EdwardsLoadedCtx pl ∗ codeAt pc0 slice)
      (pc0 := pc0) (scalarPtr := scalarPtr) (tmpOff := tmpOff) (outOff := outOff)
      (cap := 1696) (dqScalar := .discarded) (slice := slice) (sBytes := sBytes)
      (rb0 := MachineRegs.ofState s0) hpl (sepConj_elim_left _ _) (sepConj_elim_right _ _)
      hseq hsp16 (Nat.le_refl 1696) hx8 hx0 hx1 hsLen hsLt htmp_bnd hout_bnd hscalar_bnd
    have hsp_rb : (MachineRegs.ofState s0).sp = s0.sp := rfl
    rw [hsp_rb] at hraw
    simpa only [P_pre, R_post, tmpPtr, outPtr, sepConj_assoc] using hraw
  have hreach := reaches_slices_stepReaches hwDom hrun hpc hva hsig hfrozen hns_svc
    hrw hrw_disj
    (by intro r hr; rcases List.mem_singleton.mp hr with rfl; exact ⟨hscalar_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; rcases List.mem_singleton.mp hr with rfl
        exact hsLen.symm ▸ hdisj_w_scalar a hw)
    hctx hbupd hreaches
    (fun _ r hr => by
      rcases List.mem_singleton.mp hr with rfl
      exact Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
  refine stepReaches_mono ?_ hreach
  intro sf ⟨hpost, _, _, _, hrel, hpost_at⟩
  have hpost_out := hpost_at.entails (Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hr := groundHoldsAt_ptsTo_full_readBytes hrel hpost_out
  exact ⟨hpost, by rwa [encodeEd_length] at hr⟩

/-! ## 3. Zero-Boilerplate Specializations for `calculate_signature_for_multipart_message` -/

private theorem sp_off_toNat {sp : BitVec 64} {off len : Nat}
    (hlen : 0 < len) (hbnd : sp.toNat + (off + len) ≤ 2 ^ 64) :
    (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
  have hsp := sp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem disjoint_stack_above {sp : BitVec 64} {cap off len : Nat}
    (hsp_ge : cap ≤ sp.toNat) (hlen : 0 < len) (hbnd : sp.toNat + (off + len) ≤ 2 ^ 64) :
    ∀ a, stackRange sp cap a = true → inRange (sp + BitVec.ofNat 64 off) len a = false := by
  intro a hst
  rw [stackRange_iff hsp_ge] at hst
  have hoff := sp_off_toNat hlen hbnd
  cases hin : inRange (sp + BitVec.ofNat 64 off) len a with
  | false => rfl
  | true => rw [inRange_iff_noWrap (by omega)] at hin; omega

private theorem disjoint_sp_ranges {sp : BitVec 64} {off1 len1 off2 len2 : Nat}
    (hl1 : 0 < len1) (hl2 : 0 < len2)
    (hb1 : sp.toNat + (off1 + len1) ≤ 2 ^ 64) (hb2 : sp.toNat + (off2 + len2) ≤ 2 ^ 64)
    (hdisj : off1 + len1 ≤ off2 ∨ off2 + len2 ≤ off1) :
    ∀ a, inRange (sp + BitVec.ofNat 64 off1) len1 a = true →
      inRange (sp + BitVec.ofNat 64 off2) len2 a = false := by
  intro a h1
  have ho1 := sp_off_toNat hl1 hb1
  have ho2 := sp_off_toNat hl2 hb2
  rw [inRange_iff_noWrap (by omega)] at h1
  cases h2 : inRange (sp + BitVec.ofNat 64 off2) len2 a with
  | false => rfl
  | true => rw [inRange_iff_noWrap (by omega)] at h2; omega

private theorem hook_xeddsa_site_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {pc0 : BitVec 64} {scOff tmpOff outOff : Nat} {slice sBytes : List (BitVec 8)}
    (hrun : s0.status = .Running) (hpc : s0.pc = pc0)
    (hsp16 : s0.sp.toNat % 16 = 0) (hsp_ge : 1696 ≤ s0.sp.toNat)
    (hb_sc : s0.sp.toNat + (scOff + 32) ≤ 2 ^ 64)
    (hb_tmp : s0.sp.toNat + (tmpOff + 160) ≤ 2 ^ 64)
    (hb_out : s0.sp.toNat + (outOff + 32) ≤ 2 ^ 64)
    (hd_tmp_out : tmpOff + 160 ≤ outOff ∨ outOff + 32 ≤ tmpOff)
    (hd_tmp_sc : tmpOff + 160 ≤ scOff ∨ scOff + 32 ≤ tmpOff)
    (hd_out_sc : outOff + 32 ≤ scOff ∨ scOff + 32 ≤ outOff)
    (hx8 : s0.readReg64 Reg.x8 = s0.sp + BitVec.ofNat 64 tmpOff)
    (hx0 : s0.readReg64 Reg.x0 = s0.sp + BitVec.ofNat 64 scOff)
    (hx1 : s0.readReg64 Reg.x1 = pl.symAddr ed25519BasepointTableInnerSym)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) pc0 tmpOff outOff slice = true)
    (hsLen : sBytes.length = 32) (hsMsb : (sBytes.getD 31 0#8).toNat < 128)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1696#64) 1696)
    (htmp_rw : WritableRange s0.mem (s0.sp + BitVec.ofNat 64 tmpOff) 160)
    (hout_rw : WritableRange s0.mem (s0.sp + BitVec.ofNat 64 outOff) 32)
    (hscalar_rd : ReadableBytes s0.mem frozenDom (s0.sp + BitVec.ofNat 64 scOff) sBytes)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : EdwardsPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt pc0 slice)) :
    StepReaches Program.pureMem (fun sf =>
      Stage2aHookPost
        (edwardsMulCompressWritableDom s0.sp
          (s0.sp + BitVec.ofNat 64 tmpOff) (s0.sp + BitVec.ofNat 64 outOff))
        (pc0 + 16#64) s0 sf ∧
      sf.mem.readBytes (s0.sp + BitVec.ofNat 64 outOff) 32 =
        encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)) s0 :=
  hook_edwards_mul_base_compress_seq_stepReaches
    (tmpOff := tmpOff) (outOff := outOff) (scalarPtr := s0.sp + BitVec.ofNat 64 scOff)
    hrun hpc hsp16 hsp_ge hx8 hx0 hx1 hseq hsLen
    (leBytesToNat_lt_two_pow_255_of_msb hsLen hsMsb)
    (by rw [sp_off_toNat (by decide) hb_tmp]; omega)
    (by rw [sp_off_toNat (by decide) hb_out]; omega)
    (by rw [sp_off_toNat (by decide) hb_sc]; omega)
    hstack_rw htmp_rw hout_rw hscalar_rd
    (disjoint_stack_above hsp_ge (by decide) hb_tmp)
    (disjoint_stack_above hsp_ge (by decide) hb_out)
    (disjoint_sp_ranges (by decide) (by decide) hb_tmp hb_out hd_tmp_out)
    (fun a hw => by
      simp only [edwardsMulCompressWritableDom, Bool.or_eq_true] at hw
      rcases hw with (hst | htmp) | hout
      · exact disjoint_stack_above hsp_ge (by decide) hb_sc a hst
      · exact disjoint_sp_ranges (by decide) (by decide) hb_tmp hb_sc hd_tmp_sc a htmp
      · exact disjoint_sp_ranges (by decide) (by decide) hb_out hb_sc hd_out_sc a hout)
    hva hsig hfrozen hns_svc hpl hctx

/-- Specialization of `hook_edwards_mul_base_compress_seq_stepReaches` to **Site 1** (`+0x098 → +0x0a8`). -/
theorem hook_xeddsa_site1_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {pc0 : BitVec 64} {slice sBytes : List (BitVec 8)}
    (hrun : s0.status = .Running) (hpc : s0.pc = pc0)
    (hsp16 : s0.sp.toNat % 16 = 0) (hsp_ge : 1696 ≤ s0.sp.toNat)
    (hsp_hi : s0.sp.toNat + 0x180 ≤ 2 ^ 64)
    (hx8 : s0.readReg64 Reg.x8 = s0.sp + 0xc0#64)
    (hx0 : s0.readReg64 Reg.x0 = s0.sp + 0xa0#64)
    (hx1 : s0.readReg64 Reg.x1 = pl.symAddr ed25519BasepointTableInnerSym)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) pc0 0xc0 0x160 slice = true)
    (hsLen : sBytes.length = 32) (hsMsb : (sBytes.getD 31 0#8).toNat < 128)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1696#64) 1696)
    (htmp_rw : WritableRange s0.mem (s0.sp + 0xc0#64) 160)
    (hout_rw : WritableRange s0.mem (s0.sp + 0x160#64) 32)
    (hscalar_rd : ReadableBytes s0.mem frozenDom (s0.sp + 0xa0#64) sBytes)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : EdwardsPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt pc0 slice)) :
    StepReaches Program.pureMem (fun sf =>
      Stage2aHookPost
        (edwardsMulCompressWritableDom s0.sp (s0.sp + 0xc0#64) (s0.sp + 0x160#64))
        (pc0 + 16#64) s0 sf ∧
      sf.mem.readBytes (s0.sp + 0x160#64) 32 =
        encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)) s0 :=
  hook_xeddsa_site_stepReaches hrun hpc hsp16 hsp_ge
    (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    hx8 hx0 hx1 hseq hsLen hsMsb hstack_rw htmp_rw hout_rw hscalar_rd
    hva hsig hfrozen hns_svc hpl hctx

/-- Specialization of `hook_edwards_mul_base_compress_seq_stepReaches` to **Site 2** (`+0x298 → +0x2a8`). -/
theorem hook_xeddsa_site2_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {pc0 : BitVec 64} {slice sBytes : List (BitVec 8)}
    (hrun : s0.status = .Running) (hpc : s0.pc = pc0)
    (hsp16 : s0.sp.toNat % 16 = 0) (hsp_ge : 1696 ≤ s0.sp.toNat)
    (hsp_hi : s0.sp.toNat + 0x420 ≤ 2 ^ 64)
    (hx8 : s0.readReg64 Reg.x8 = s0.sp + 0x380#64)
    (hx0 : s0.readReg64 Reg.x0 = s0.sp + 0x250#64)
    (hx1 : s0.readReg64 Reg.x1 = pl.symAddr ed25519BasepointTableInnerSym)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) pc0 0x380 0x270 slice = true)
    (hsLen : sBytes.length = 32) (hsMsb : (sBytes.getD 31 0#8).toNat < 128)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1696#64) 1696)
    (htmp_rw : WritableRange s0.mem (s0.sp + 0x380#64) 160)
    (hout_rw : WritableRange s0.mem (s0.sp + 0x270#64) 32)
    (hscalar_rd : ReadableBytes s0.mem frozenDom (s0.sp + 0x250#64) sBytes)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : EdwardsPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt pc0 slice)) :
    StepReaches Program.pureMem (fun sf =>
      Stage2aHookPost
        (edwardsMulCompressWritableDom s0.sp (s0.sp + 0x380#64) (s0.sp + 0x270#64))
        (pc0 + 16#64) s0 sf ∧
      sf.mem.readBytes (s0.sp + 0x270#64) 32 =
        encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)) s0 :=
  hook_xeddsa_site_stepReaches hrun hpc hsp16 hsp_ge
    (by omega) (by omega) (by omega)
    (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    hx8 hx0 hx1 hseq hsLen hsMsb hstack_rw htmp_rw hout_rw hscalar_rd
    hva hsig hfrozen hns_svc hpl hctx

end Symbolic.BugInjection.Proofs.CliExec.Stage2aHookRules

end
