/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Logic.Core
public import ProofLib.Object.StaticTypes
public import ProofLib.Core.FastExec.FastMem
public import ProofLib.Core.FastExec.PartialOverlay
public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1PartialBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2aEdwardsSeq -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2aHookRules -- proof-setup: allow-public-import

/-!
# Stage-2a `Arm64PartialFastState`-to-`Arm64PartialFastState` Hoare Hook Bridge (`Stage2aPartialBridge`)

Connects `Stage2aHookRules.hook_edwards_mul_base_compress_seq_stepReaches` with upstream
`ProofLib.Arm64.FastExec.Arm64PartialFastState` and `Stage1PartialBridge.PartialExecInv`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage2aPartialBridge

open Arm64 Arm64.Mem Arm64.Process
open AtomSep (Entails SepProp codeAt memPool)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.Core.FastExec (ResolvedAddr)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FrozenRange GuardedPreserved GuardedStaticMapped NoSvcInMem
  inFrozenRanges maskMem overlapsGuarded stepReaches_mono
)
open VerifiedLibraries.Common (edBasepoint edSmul encodeEd leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableInnerSym edwardsCompressSym edwardsScalarMulBasepointTableSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx EdwardsPlacement)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullSpecPlaced MkPartialCkpt
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge (
  PartialExecInv StaticMappedIfStatic checkShadowPermRw checkShadowPermRw_mapped
  checkShadowPermRw_sound checkShadowReadableBytes checkShadowReadableBytes_mapped
  checkShadowReadableBytes_sound execStatus_eq_running_of_beq guarded_not_in_range
  partialExecInv_step_of_guardedPreserved perm_rw_of_inRange_resolved resolveRegPtr
  resolveRegPtr_sound resolvedDisjoint resolvedDisjoint_sound resolvedOverlapsGuarded_static
  resolved_realEa_noWrap runElfHookLHS shadowMapsTo_inRange_real_imp_shadow
  stack_resolvedAddrValid static_resolvedAddrValid writableDom_false_of_gap
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2aEdwardsSeq (
  checkEdwardsMulCompressSeq16 leBytesToNat_lt_two_pow_255_of_msb
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2aHookRules (
  edwardsMulCompressWritableDom hook_edwards_mul_base_compress_seq_stepReaches inRange stackRange
)

/-! ## 1. Boolean Precondition Checker & Post-State Transformer -/

@[expose] def checkHookPre_edwardsMulCompress (ps : Arm64PartialFastState)
    (entryPc tableInnerVa : BitVec 64) (tmpOff outOff : Nat)
    (frozenRanges : List FrozenRange) (scalarBs expectedOut : List (BitVec 8)) : Bool :=
  (ps.fs.status == .Running) &&
  ps.fs.exclFails.isEmpty &&
  (ps.fs.pc == entryPc) &&
  decide (ps.fs.sp.toNat % 16 = 0) &&
  decide (1696 ≤ ps.fs.sp.toNat) &&
  decide (ps.fs.sp.toNat + tmpOff + 160 ≤ USER_VA_LIMIT) &&
  decide (ps.fs.sp.toNat + outOff + 32 ≤ USER_VA_LIMIT) &&
  (ps.getGprTag Reg.x8 == .conc) &&
  (ps.fs.readReg64 Reg.x8 == ps.fs.sp + BitVec.ofNat 64 tmpOff) &&
  (ps.getGprTag Reg.x1 == .conc) &&
  (ps.fs.readReg64 Reg.x1 == tableInnerVa) &&
  (scalarBs.length == 32) &&
  (expectedOut.length == 32) &&
  decide ((scalarBs.getD 31 0#8).toNat < 128) &&
  match resolveRegPtr ps Reg.x0 32 with
  | some scalarRa =>
    let stackAddr := ps.fs.sp - 1696#64
    let tmpAddr := ps.fs.sp + BitVec.ofNat 64 tmpOff
    let outAddr := ps.fs.sp + BitVec.ofNat 64 outOff
    let stackRa : ResolvedAddr := .static stackAddr
    let tmpRa : ResolvedAddr := .static tmpAddr
    let outRa : ResolvedAddr := .static outAddr
    checkShadowPermRw ps.fs.mem stackRa 1696 &&
    checkShadowPermRw ps.fs.mem tmpRa 160 &&
    checkShadowPermRw ps.fs.mem outRa 32 &&
    checkShadowReadableBytes ps frozenRanges scalarRa scalarBs &&
    resolvedDisjoint stackRa 1696 tmpRa 160 &&
    resolvedDisjoint stackRa 1696 outRa 32 &&
    resolvedDisjoint tmpRa 160 outRa 32 &&
    resolvedDisjoint stackRa 1696 scalarRa 32 &&
    resolvedDisjoint tmpRa 160 scalarRa 32 &&
    resolvedDisjoint outRa 32 scalarRa 32 &&
    !overlapsGuarded ps.guardedStatic stackAddr 1696 &&
    !overlapsGuarded ps.guardedStatic tmpAddr 160 &&
    !overlapsGuarded ps.guardedStatic outAddr 32
  | none => false

@[expose] def applyEdwardsMulCompressHook (ps : Arm64PartialFastState)
    (entryPc : BitVec 64) (tmpOff outOff : Nat) (expectedOut : List (BitVec 8)) :
    Arm64PartialFastState :=
  ps.applyHookReturn (entryPc + 16#64)
    []
    [{ shadowAddr := ps.fs.sp + BitVec.ofNat 64 outOff, bytes := expectedOut }]
    [(ps.fs.sp - 1696#64, 1696), (ps.fs.sp + BitVec.ofNat 64 tmpOff, 160)]

@[expose] def runElfHookEdwardsMulCompressLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc tableInnerVa : BitVec 64) (tmpOff outOff : Nat)
    (frozenRanges : List FrozenRange) (scalarBs expectedOut : List (BitVec 8)) :
    Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_edwardsMulCompress ps1 entryPc tableInnerVa tmpOff outOff
      frozenRanges scalarBs expectedOut)
    (fun ps1 => some (applyEdwardsMulCompressHook ps1 entryPc tmpOff outOff expectedOut))

/-! ## 2. Turnkey Transition Theorems -/

theorem partial_hook_edwards_mul_compress
    {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc tableInnerVa : BitVec 64} {tmpOff outOff : Nat}
    {slice scalarBs expectedOut : List (BitVec 8)}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_edwardsMulCompress ps1 entryPc tableInnerVa tmpOff outOff
      frozenRanges scalarBs expectedOut = true)
    (hspec : encodeEd (edSmul (leBytesToNat scalarBs) edBasepoint) = expectedOut)
    (htable : pl.symAddr ed25519BasepointTableInnerSym = tableInnerVa)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) entryPc tmpOff outOff slice = true)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : EdwardsPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt entryPc slice)) :
    let ps2 := applyEdwardsMulCompressHook ps1 entryPc tmpOff outOff expectedOut
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkHookPre_edwardsMulCompress at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrun, hexcl_b⟩, hpc_sh⟩, hsp16⟩, hsp_ge⟩, htmp_lim⟩, hout_lim⟩,
    hx8_c⟩, hx8_eq⟩, hx1_c⟩, hx1_eq⟩, hsc_len⟩, hout_len⟩, hmsb⟩, hrest⟩ := hpre
  cases hsc : resolveRegPtr ps1 Reg.x0 32 with
  | none => rw [hsc] at hrest; cases hrest
  | some scalarRa =>
    rw [hsc] at hrest; dsimp only at hrest
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstack_rw_b, htmp_rw_b⟩, hout_rw_b⟩, hsc_rd_b⟩,
      hd_st_tmp⟩, hd_st_out⟩, hd_tmp_out⟩, hd_st_sc⟩, hd_tmp_sc⟩, hd_out_sc⟩,
      hng_st⟩, hng_tmp⟩, hng_out⟩ := hrest
    have hrunEq := execStatus_eq_running_of_beq hrun
    have hexcl := List.isEmpty_iff.mp hexcl_b
    obtain ⟨_, hsc_re, hsc_v⟩ := resolveRegPtr_sound hag hsc
    have htmp_add : (ps1.fs.sp + BitVec.ofNat 64 tmpOff).toNat = ps1.fs.sp.toNat + tmpOff := by
      unfold USER_VA_LIMIT at htmp_lim
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hout_add : (ps1.fs.sp + BitVec.ofNat 64 outOff).toNat = ps1.fs.sp.toNat + outOff := by
      unfold USER_VA_LIMIT at hout_lim
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hstack_v := stack_resolvedAddrValid (ps := ps1) (cap := 1696) (by omega) hsp_ge (by omega)
    have htmp_v := static_resolvedAddrValid (ps := ps1) (a := ps1.fs.sp + BitVec.ofNat 64 tmpOff) (len := 160) (by omega) (by omega)
    have hout_v := static_resolvedAddrValid (ps := ps1) (a := ps1.fs.sp + BitVec.ofNat 64 outOff) (len := 32) (by omega) (by omega)
    have hstack_map := checkShadowPermRw_mapped hag.permSound hstack_rw_b
    have htmp_map := checkShadowPermRw_mapped hag.permSound htmp_rw_b
    have hout_map := checkShadowPermRw_mapped hag.permSound hout_rw_b
    have hsc_map : StaticMappedIfStatic ps1 scalarRa 32 :=
      hsc_len ▸ checkShadowReadableBytes_mapped hag.permSound hsc_rd_b
    have hstack_rw := checkShadowPermRw_sound hag hstack_v hstack_rw_b
    have htmp_rw := checkShadowPermRw_sound hag htmp_v htmp_rw_b
    have hout_rw := checkShadowPermRw_sound hag hout_v hout_rw_b
    have hreach := hook_edwards_mul_base_compress_seq_stepReaches
      (s0 := s) (pl := pl) (frozenDom := inFrozenRanges frozenRanges)
      (pc0 := entryPc) (scalarPtr := scalarRa.realEa ρ)
      (tmpOff := tmpOff) (outOff := outOff) (slice := slice) (sBytes := scalarBs)
      (hag.status.trans hrunEq) (hag.pc.trans hpc_sh)
      (by rw [hag.sp]; exact hsp16) (by rw [hag.sp]; exact hsp_ge)
      (by rw [hag.readReg64_eq_of_conc hx8_c, hx8_eq, hag.sp])
      hsc_re.symm
      (by rw [hag.readReg64_eq_of_conc hx1_c, hx1_eq, htable])
      hseq hsc_len (leBytesToNat_lt_two_pow_255_of_msb hsc_len hmsb)
      (by rw [hag.sp]; exact resolved_realEa_noWrap hag htmp_v)
      (by rw [hag.sp]; exact resolved_realEa_noWrap hag hout_v)
      (resolved_realEa_noWrap hag hsc_v)
      (by rw [hag.sp]; exact hstack_rw) (by rw [hag.sp]; exact htmp_rw) (by rw [hag.sp]; exact hout_rw)
      (checkShadowReadableBytes_sound hag (hsc_len.symm ▸ hsc_v) hsc_rd_b)
      (fun a ha => by rw [hag.sp] at ha ⊢; exact resolvedDisjoint_sound hag hstack_v htmp_v hstack_map htmp_map hd_st_tmp a ha)
      (fun a ha => by rw [hag.sp] at ha ⊢; exact resolvedDisjoint_sound hag hstack_v hout_v hstack_map hout_map hd_st_out a ha)
      (fun a ha => by rw [hag.sp] at ha ⊢; exact resolvedDisjoint_sound hag htmp_v hout_v htmp_map hout_map hd_tmp_out a ha)
      (fun a hw => by
        simp only [edwardsMulCompressWritableDom, Bool.or_eq_true] at hw
        rcases hw with (hst | htmp) | hout
        · rw [hag.sp] at hst; exact resolvedDisjoint_sound hag hstack_v hsc_v hstack_map hsc_map hd_st_sc a hst
        · rw [hag.sp] at htmp; exact resolvedDisjoint_sound hag htmp_v hsc_v htmp_map hsc_map hd_tmp_sc a htmp
        · rw [hag.sp] at hout; exact resolvedDisjoint_sound hag hout_v hsc_v hout_map hsc_map hd_out_sc a hout)
      hag.userVa hag.sigInv hfrozen hns_svc hpl hctx
    refine stepReaches_mono ?_ hreach
    intro sf ⟨hpost, hrb⟩
    rw [hspec] at hrb
    have hw_rw : ∀ a, edwardsMulCompressWritableDom s.sp (s.sp + BitVec.ofNat 64 tmpOff)
        (s.sp + BitVec.ofNat 64 outOff) a = true → s.mem.perm a = some Perm.rw := by
      intro a hw
      simp only [edwardsMulCompressWritableDom, Bool.or_eq_true] at hw
      rcases hw with (hst | htmp) | hout
      · rw [hag.sp] at hst; exact perm_rw_of_inRange_resolved hag hstack_v hstack_rw hst
      · rw [hag.sp] at htmp; exact perm_rw_of_inRange_resolved hag htmp_v htmp_rw htmp
      · rw [hag.sp] at hout; exact perm_rw_of_inRange_resolved hag hout_v hout_rw hout
    have hag' : (applyEdwardsMulCompressHook ps1 entryPc tmpOff outOff expectedOut).Agrees ρ sf :=
      Arm64PartialFastState.applyHookReturn_agrees_of_maskedPostRel hag hpost.toMaskedPostRel
        (hpost.status_eq.trans (hag.status.trans hrunEq).symm)
        hpost.pc_eq hpost.calleeSaved hpost.tpidrEl0_eq hexcl
        (writableDom_false_of_gap hag hw_rw) (fun _ hm _ => nomatch hm)
        (fun w hw => by
          rcases List.mem_singleton.mp hw with rfl
          refine ⟨.static (ps1.fs.sp + BitVec.ofNat 64 outOff), rfl, hout_len ▸ hout_v, hout_len ▸ hout_map, ?_⟩
          dsimp only [ResolvedAddr.realEa]; rw [hout_len, ← hag.sp]; exact hrb)
        (fun sa ra hsm hun hmw => by
          cases hw : edwardsMulCompressWritableDom s.sp (s.sp + BitVec.ofNat 64 tmpOff)
              (s.sp + BitVec.ofNat 64 outOff) ra with
          | false => rfl
          | true =>
            exfalso
            simp only [edwardsMulCompressWritableDom, Bool.or_eq_true] at hw
            rcases hw with (hst | htmp) | hout
            · rw [hag.sp] at hst
              have hin := shadowMapsTo_inRange_real_imp_shadow hag hstack_v hstack_map hsm hst
              dsimp only [ResolvedAddr.shadowEa] at hin; simp [hin] at hun
            · rw [hag.sp] at htmp
              have hin := shadowMapsTo_inRange_real_imp_shadow hag htmp_v htmp_map hsm htmp
              dsimp only [ResolvedAddr.shadowEa] at hin; simp [hin] at hun
            · rw [hag.sp] at hout
              have hin := shadowMapsTo_inRange_real_imp_shadow hag hout_v hout_map hsm hout
              dsimp only [ResolvedAddr.shadowEa] at hin; simp [hout_len, hin] at hmw)
    have hgm' := Arm64PartialFastState.applyHookReturn_guardedStaticMapped (entryPc + 16#64) []
      [{ shadowAddr := ps1.fs.sp + BitVec.ofNat 64 outOff, bytes := expectedOut }]
      [(ps1.fs.sp - 1696#64, 1696), (ps1.fs.sp + BitVec.ofNat 64 tmpOff, 160)] hgm
    have hgp : GuardedPreserved ps1.guardedStatic s.mem sf.mem := by
      intro p hp a ha
      apply hpost.mem_outside a
      have hst_f : stackRange s.sp 1696 a = false := by
        rw [hag.sp]; exact guarded_not_in_range hag hgm hstack_v ((resolvedOverlapsGuarded_static ps1 _ _).trans hng_st) hp ha
      have htmp_f : inRange (s.sp + BitVec.ofNat 64 tmpOff) 160 a = false := by
        rw [hag.sp]; exact guarded_not_in_range hag hgm htmp_v ((resolvedOverlapsGuarded_static ps1 _ _).trans hng_tmp) hp ha
      have hout_f : inRange (s.sp + BitVec.ofNat 64 outOff) 32 a = false := by
        rw [hag.sp]; exact guarded_not_in_range hag hgm hout_v ((resolvedOverlapsGuarded_static ps1 _ _).trans hng_out) hp ha
      simp [edwardsMulCompressWritableDom, hst_f, htmp_f, hout_f]
    exact ⟨hag', hgm', hpost.keepsFrozen, hgp⟩

theorem partialExecInv_step_edwardsMulCompress
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc tableInnerVa : BitVec 64} {tmpOff outOff : Nat}
    {slice scalarBs expectedOut : List (BitVec 8)}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_edwardsMulCompress ps1 entryPc tableInnerVa tmpOff outOff
      frozenRanges scalarBs expectedOut = true)
    (happly : applyEdwardsMulCompressHook ps1 entryPc tmpOff outOff expectedOut = ps2)
    (hspec : encodeEd (edSmul (leBytesToNat scalarBs) edBasepoint) = expectedOut)
    (htable : pl.symAddr ed25519BasepointTableInnerSym = tableInnerVa)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) entryPc tmpOff outOff slice = true)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt entryPc slice)))
    (hpl : EdwardsPlacement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 := by
  subst happly
  exact partialExecInv_step_of_guardedPreserved hinv
    (Arm64PartialFastState.applyHookReturn_guardedStatic ..) fun hag hgm hkf =>
      let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
      partial_hook_edwards_mul_compress hag hgm hpre hspec htable hseq hfrozen hns hpl hctx

end Symbolic.BugInjection.Proofs.CliExec.Stage2aPartialBridge

end
