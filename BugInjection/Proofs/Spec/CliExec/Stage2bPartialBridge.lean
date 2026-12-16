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
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1PartialBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2bHookRules -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastMlKem -- proof-setup: allow-public-import

/-!
# Stage-2b `Arm64PartialFastState`-to-`Arm64PartialFastState` Post-Quantum Hoare Hook Bridge (`Stage2bPartialBridge`)

Connects all 6 verified Stage-2b post-quantum KEM Hoare-hook rules (`Stage2bHookRules`) and
closure-free kernel evaluators (`FastCrypto.FastMlKem`) with upstream
`ProofLib.Arm64.FastExec.Arm64PartialFastState` and `Stage1PartialBridge`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage2bPartialBridge

open Arm64 Arm64.Mem Arm64.Process
open AtomSep (Entails SepProp memPool)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.Core.FastExec (ResolvedAddr inAddrRange)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FrozenRange GuardedPreserved GuardedStaticMapped NoSvcInMem inFrozenRanges
  maskMem overlapsGuarded stepReaches_mono
)
open LibsignalBinary.Proofs.Crypto.Spec (
  kyberDecapsSym kyberEncapsSym kyberKeyGenSym mlkemDecapsSym mlkemEncaps1Sym mlkemFromSeedSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (KyberKeyGenLoadedCtx KyberKeyGenPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx Kyber1024Placement)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (FromSeedLoadedCtx FromSeedPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (Encaps1LoadedCtx Encaps1Placement)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (Decaps768LoadedCtx Decaps768Placement)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced MkPartialCkpt)
open Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge (
  PartialExecInv StaticMappedIfStatic applySretHook applySretHook_guardedStatic
  checkShadowPermRw checkShadowPermRw_mapped checkShadowPermRw_sound checkShadowReadableBytes
  checkShadowReadableBytes_mapped checkShadowReadableBytes_sound checkSretHookPre1
  checkSretHookPre2 checkSretHookPre3 execStatus_eq_running_of_beq guarded_not_in_range
  partialExecInv_step_of_guardedPreserved partial_sret_hook_1 partial_sret_hook_2
  partial_sret_hook_3 perm_rw_of_inRange_resolved resolveRegPtr resolveRegPtr_sound
  resolvedDisjoint resolvedDisjoint_sound resolvedOverlapsGuarded_static resolved_realEa_noWrap
  runElfHookLHS shadowMapsTo_inRange_real_imp_shadow stack_resolvedAddrValid
  writableDom_false_of_gap
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2bHookRules (
  Mlkem768Encaps1MemPost Stage2bHookPost hook_kyber1024_decaps_stepReaches
  hook_kyber1024_encaps_stepReaches hook_kyber1024_keygen_stepReaches
  hook_mlkem768_decaps_stepReaches hook_mlkem768_encaps1_stepReaches
  hook_mlkem768_from_seed_stepReaches mlkem768Encaps1WritableDom
)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastMlKem (
  fastKyber1024Decaps fastKyber1024Decaps_sound fastKyber1024Encaps fastKyber1024Encaps_sound
  fastKyber1024KeyPair fastKyber1024KeyPair_vec_sound fastMlkem768Decaps fastMlkem768Decaps_sound
  fastMlkem768Encaps1 fastMlkem768Encaps1_none_sound fastMlkem768Encaps1_some_sound
  fastMlkem768FromSeed fastMlkem768FromSeed_sound
)

/-! ## 1. Boolean Precondition Checkers (`rfl_kernel`-Checkable) -/

@[expose] def checkHookPre_kyber1024Keygen (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (seedBs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPre1 ps entryPc 26736 64 4736 frozenRanges seedBs expectedOut

@[expose] def checkHookPre_kyber1024Encaps (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (pkBs coinsBs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPre2 ps entryPc 34288 1568 32 1600 frozenRanges pkBs coinsBs expectedOut

@[expose] def checkHookPre_kyber1024Decaps (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (dkBs ctBs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPre2 ps entryPc 36096 3168 1568 32 frozenRanges dkBs ctBs expectedOut

@[expose] def checkHookPre_mlkem768FromSeed (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (seedBs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPre1 ps entryPc 33712 64 2400 frozenRanges seedBs expectedOut

@[expose] def checkHookPre_mlkem768Encaps1 (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (hdrBs randBs : List (BitVec 8))
    (expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))) : Bool :=
  (ps.fs.status == .Running) &&
  ps.fs.exclFails.isEmpty &&
  (ps.fs.pc == entryPc) &&
  (ps.getGprTag Reg.x30 == .conc) &&
  (ps.getGprTag Reg.x1 == .conc) &&
  (ps.getGprTag Reg.x4 == .conc) &&
  (ps.getGprTag Reg.x6 == .conc) &&
  (ps.fs.readReg64 Reg.x1 == BitVec.ofNat 64 hdrBs.length) &&
  (ps.fs.readReg64 Reg.x4 == 2080#64) &&
  (ps.fs.readReg64 Reg.x6 == 32#64) &&
  decide (ps.fs.sp.toNat % 16 = 0) &&
  decide (18336 ≤ ps.fs.sp.toNat) &&
  decide (ps.fs.sp.toNat ≤ USER_VA_LIMIT) &&
  decide (hdrBs.length < 2 ^ 64) &&
  (randBs.length == 32) &&
  (match expectedRes with
   | some (ct1Bs, esBs, ssBs) =>
     (ct1Bs.length == 960) && (esBs.length == 2080) && (ssBs.length == 32)
   | none => true) &&
  match resolveRegPtr ps Reg.x0 hdrBs.length, resolveRegPtr ps Reg.x2 32,
        resolveRegPtr ps Reg.x3 2080, resolveRegPtr ps Reg.x5 32,
        resolveRegPtr ps Reg.x8 961 with
  | some hdrRa, some randRa, some esRa, some ssRa, some sretRa =>
    let stackAddr := ps.fs.sp - 18336#64
    let stackRa : ResolvedAddr := .static stackAddr
    checkShadowPermRw ps.fs.mem stackRa 18336 &&
    checkShadowPermRw ps.fs.mem esRa 2080 &&
    checkShadowPermRw ps.fs.mem ssRa 32 &&
    checkShadowPermRw ps.fs.mem sretRa 961 &&
    checkShadowReadableBytes ps frozenRanges hdrRa hdrBs &&
    checkShadowReadableBytes ps frozenRanges randRa randBs &&
    resolvedDisjoint stackRa 18336 esRa 2080 &&
    resolvedDisjoint stackRa 18336 ssRa 32 &&
    resolvedDisjoint stackRa 18336 sretRa 961 &&
    resolvedDisjoint esRa 2080 ssRa 32 &&
    resolvedDisjoint esRa 2080 sretRa 961 &&
    resolvedDisjoint ssRa 32 sretRa 961 &&
    resolvedDisjoint stackRa 18336 hdrRa hdrBs.length &&
    resolvedDisjoint esRa 2080 hdrRa hdrBs.length &&
    resolvedDisjoint ssRa 32 hdrRa hdrBs.length &&
    resolvedDisjoint sretRa 961 hdrRa hdrBs.length &&
    resolvedDisjoint stackRa 18336 randRa 32 &&
    resolvedDisjoint esRa 2080 randRa 32 &&
    resolvedDisjoint ssRa 32 randRa 32 &&
    resolvedDisjoint sretRa 961 randRa 32 &&
    !overlapsGuarded ps.guardedStatic stackAddr 18336 &&
    !ps.resolvedOverlapsGuarded esRa 2080 &&
    !ps.resolvedOverlapsGuarded ssRa 32 &&
    !ps.resolvedOverlapsGuarded sretRa 961
  | _, _, _, _, _ => false

@[expose] def checkHookPre_mlkem768Decaps (ps : Arm64PartialFastState) (entryPc : BitVec 64)
    (frozenRanges : List FrozenRange) (dkBs ct1Bs ct2Bs expectedOut : List (BitVec 8)) : Bool :=
  checkSretHookPre3 ps entryPc 27088 2400 960 128 32 frozenRanges dkBs ct1Bs ct2Bs expectedOut

/-! ## 2. Post-State Transformers (`apply*Hook`) & `runElfHook*LHS` (`rfl_kernel`) -/

@[expose] def applyKyber1024KeygenHook (ps : Arm64PartialFastState)
    (expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  applySretHook ps 26736 4736 expectedOut

@[expose] def applyKyber1024EncapsHook (ps : Arm64PartialFastState)
    (expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  applySretHook ps 34288 1600 expectedOut

@[expose] def applyKyber1024DecapsHook (ps : Arm64PartialFastState)
    (expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  applySretHook ps 36096 32 expectedOut

@[expose] def applyMlkem768FromSeedHook (ps : Arm64PartialFastState)
    (expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  applySretHook ps 33712 2400 expectedOut

@[expose] def applyMlkem768Encaps1Hook (ps : Arm64PartialFastState)
    (expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))) :
    Option Arm64PartialFastState :=
  match resolveRegPtr ps Reg.x3 2080, resolveRegPtr ps Reg.x5 32, resolveRegPtr ps Reg.x8 961 with
  | some esRa, some ssRa, some sretRa =>
    match expectedRes with
    | some (ct1Bs, esBs, ssBs) =>
      some (ps.applyHookReturn (ps.fs.readReg64 Reg.x30) []
        [{ shadowAddr := sretRa.shadowEa, bytes := 0#8 :: ct1Bs },
         { shadowAddr := esRa.shadowEa, bytes := esBs },
         { shadowAddr := ssRa.shadowEa, bytes := ssBs }]
        [(ps.fs.sp - 18336#64, 18336)])
    | none =>
      some (ps.applyHookReturn (ps.fs.readReg64 Reg.x30) []
        [{ shadowAddr := sretRa.shadowEa, bytes := [1#8] }]
        [(ps.fs.sp - 18336#64, 18336),
         (sretRa.shadowEa + 1#64, 960), (esRa.shadowEa, 2080), (ssRa.shadowEa, 32)])
  | _, _, _ => none

@[expose] def applyMlkem768DecapsHook (ps : Arm64PartialFastState)
    (expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  applySretHook ps 27088 32 expectedOut

@[expose] def runElfHookKyber1024KeygenLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (seedBs expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_kyber1024Keygen ps1 entryPc frozenRanges seedBs expectedOut)
    (fun ps1 => applyKyber1024KeygenHook ps1 expectedOut)

@[expose] def runElfHookKyber1024EncapsLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (pkBs coinsBs expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_kyber1024Encaps ps1 entryPc frozenRanges pkBs coinsBs expectedOut)
    (fun ps1 => applyKyber1024EncapsHook ps1 expectedOut)

@[expose] def runElfHookKyber1024DecapsLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (dkBs ctBs expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_kyber1024Decaps ps1 entryPc frozenRanges dkBs ctBs expectedOut)
    (fun ps1 => applyKyber1024DecapsHook ps1 expectedOut)

@[expose] def runElfHookMlkem768FromSeedLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (seedBs expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_mlkem768FromSeed ps1 entryPc frozenRanges seedBs expectedOut)
    (fun ps1 => applyMlkem768FromSeedHook ps1 expectedOut)

@[expose] def runElfHookMlkem768Encaps1LHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (hdrBs randBs : List (BitVec 8))
    (expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))) :
    Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_mlkem768Encaps1 ps1 entryPc frozenRanges hdrBs randBs expectedRes)
    (fun ps1 => applyMlkem768Encaps1Hook ps1 expectedRes)

@[expose] def runElfHookMlkem768DecapsLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) (entryPc : BitVec 64) (frozenRanges : List FrozenRange)
    (dkBs ct1Bs ct2Bs expectedOut : List (BitVec 8)) : Option Arm64PartialFastState :=
  runElfHookLHS fs pinputs src
    (fun ps1 => checkHookPre_mlkem768Decaps ps1 entryPc frozenRanges dkBs ct1Bs ct2Bs expectedOut)
    (fun ps1 => applyMlkem768DecapsHook ps1 expectedOut)

/-! ## 3. Local Helpers for Multi-Output `mlkem768_encaps1` -/

private theorem inAddrRange_tail_of_ne {base a : BitVec 64} {n : Nat}
    (hin : inAddrRange base (n + 1) a = true) (hne : a ≠ base) :
    inAddrRange (base + 1#64) n a = true := by
  simp only [inAddrRange, decide_eq_true_eq] at hin ⊢
  have hnz : (a - base).toNat ≠ 0 := fun h0 => hne (by
    have hsub : a - base = 0#64 := BitVec.eq_of_toNat_eq h0
    have := congrArg (· + base) hsub
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this)
  have hge : (1#64).toNat ≤ (a - base).toNat := by change 1 ≤ (a - base).toNat; omega
  have hsub_eq : a - (base + 1#64) = (a - base) - 1#64 := by bv_omega
  rw [hsub_eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)]
  change (a - base).toNat - 1 < n; omega

private theorem resolvedAddrValid_mono {ps : Arm64PartialFastState} {ra : ResolvedAddr}
    {n1 n2 : Nat} (hle : n1 ≤ n2) (hv : ps.ResolvedAddrValid n2 ra) :
    ps.ResolvedAddrValid n1 ra := by
  cases ra with
  | static _ => exact ⟨hv.1, by have := hv.2; omega⟩
  | rel _ _ _ => rcases hv with ⟨hsa, r, hlu, hact, hlen⟩; exact ⟨hsa, r, hlu, hact, by omega⟩

private theorem encaps1_disj_w {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState} {s : State}
    {esRa ssRa sretRa ra : ResolvedAddr} {len : Nat}
    (hag : ps1.Agrees ρ s)
    (hstack_v : ps1.ResolvedAddrValid 18336 (.static (ps1.fs.sp - 18336#64)))
    (hes_v : ps1.ResolvedAddrValid 2080 esRa) (hss_v : ps1.ResolvedAddrValid 32 ssRa)
    (hsret_v : ps1.ResolvedAddrValid 961 sretRa) (hra_v : ps1.ResolvedAddrValid len ra)
    (hstack_map : StaticMappedIfStatic ps1 (.static (ps1.fs.sp - 18336#64)) 18336)
    (hes_map : StaticMappedIfStatic ps1 esRa 2080) (hss_map : StaticMappedIfStatic ps1 ssRa 32)
    (hsret_map : StaticMappedIfStatic ps1 sretRa 961) (hra_map : StaticMappedIfStatic ps1 ra len)
    (hd1 : resolvedDisjoint (.static (ps1.fs.sp - 18336#64)) 18336 ra len = true)
    (hd2 : resolvedDisjoint esRa 2080 ra len = true)
    (hd3 : resolvedDisjoint ssRa 32 ra len = true)
    (hd4 : resolvedDisjoint sretRa 961 ra len = true) :
    ∀ a, mlkem768Encaps1WritableDom s.sp (esRa.realEa ρ) (ssRa.realEa ρ) (sretRa.realEa ρ) a = true →
      Stage2bHookRules.inRange (ra.realEa ρ) len a = false := by
  intro a hw
  simp only [mlkem768Encaps1WritableDom, Bool.or_eq_true] at hw
  rcases hw with ((hst | hes') | hss') | hsr
  · rw [hag.sp] at hst; exact resolvedDisjoint_sound hag hstack_v hra_v hstack_map hra_map hd1 a hst
  · exact resolvedDisjoint_sound hag hes_v hra_v hes_map hra_map hd2 a hes'
  · exact resolvedDisjoint_sound hag hss_v hra_v hss_map hra_map hd3 a hss'
  · exact resolvedDisjoint_sound hag hsret_v hra_v hsret_map hra_map hd4 a hsr

private theorem encaps1_post_agrees {ρ : Nat → BitVec 64} {ps1 : Arm64PartialFastState}
    {s sf : State} {esRa ssRa sretRa : ResolvedAddr}
    {expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    {hdrBs : List (BitVec 8)} {randVec : List.Vector (BitVec 8) 32} {maxBlocks : Nat}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hrunEq : ps1.fs.status = .Running) (hexcl : ps1.fs.exclFails = [])
    (hlr : ps1.getGprTag Reg.x30 = .conc)
    (hstack_v : ps1.ResolvedAddrValid 18336 (.static (ps1.fs.sp - 18336#64)))
    (hes_v : ps1.ResolvedAddrValid 2080 esRa) (hss_v : ps1.ResolvedAddrValid 32 ssRa)
    (hsret_v : ps1.ResolvedAddrValid 961 sretRa)
    (hstack_rw_b : checkShadowPermRw ps1.fs.mem (.static (ps1.fs.sp - 18336#64)) 18336 = true)
    (hes_rw_b : checkShadowPermRw ps1.fs.mem esRa 2080 = true)
    (hss_rw_b : checkShadowPermRw ps1.fs.mem ssRa 32 = true)
    (hsret_rw_b : checkShadowPermRw ps1.fs.mem sretRa 961 = true)
    (hng_st : overlapsGuarded ps1.guardedStatic (ps1.fs.sp - 18336#64) 18336 = false)
    (hng_es : ps1.resolvedOverlapsGuarded esRa 2080 = false)
    (hng_ss : ps1.resolvedOverlapsGuarded ssRa 32 = false)
    (hng_sr : ps1.resolvedOverlapsGuarded sretRa 961 = false)
    (hfast : fastMlkem768Encaps1 hdrBs randVec.toList maxBlocks = some expectedRes)
    (hpost : Stage2bHookPost (mlkem768Encaps1WritableDom s.sp (esRa.realEa ρ) (ssRa.realEa ρ) (sretRa.realEa ρ)) s sf)
    (hmem_post : Mlkem768Encaps1MemPost sf.mem (esRa.realEa ρ) (ssRa.realEa ρ) (sretRa.realEa ρ)
      (CryptoGames.MLKEM.mlkem768Incremental.encaps1 hdrBs randVec))
    {ps2 : Arm64PartialFastState}
    (hes : resolveRegPtr ps1 Reg.x3 2080 = some esRa)
    (hss : resolveRegPtr ps1 Reg.x5 32 = some ssRa)
    (hsret : resolveRegPtr ps1 Reg.x8 961 = some sretRa)
    (happly : applyMlkem768Encaps1Hook ps1 expectedRes = some ps2) :
    ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
    s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem := by
  unfold applyMlkem768Encaps1Hook at happly
  rw [hes, hss, hsret] at happly; dsimp only at happly
  have hstack_map := checkShadowPermRw_mapped hag.permSound hstack_rw_b
  have hes_map := checkShadowPermRw_mapped hag.permSound hes_rw_b
  have hss_map := checkShadowPermRw_mapped hag.permSound hss_rw_b
  have hsret_map := checkShadowPermRw_mapped hag.permSound hsret_rw_b
  have hstack_rw := checkShadowPermRw_sound hag hstack_v hstack_rw_b
  have hes_rw := checkShadowPermRw_sound hag hes_v hes_rw_b
  have hss_rw := checkShadowPermRw_sound hag hss_v hss_rw_b
  have hsret_rw := checkShadowPermRw_sound hag hsret_v hsret_rw_b
  have hw_rw : ∀ a, mlkem768Encaps1WritableDom s.sp (esRa.realEa ρ) (ssRa.realEa ρ) (sretRa.realEa ρ) a = true →
      s.mem.perm a = some Perm.rw := by
    intro a hw; simp only [mlkem768Encaps1WritableDom, Bool.or_eq_true] at hw
    rcases hw with ((hst | hes') | hss') | hsr
    · rw [hag.sp] at hst; exact perm_rw_of_inRange_resolved hag hstack_v hstack_rw hst
    · exact perm_rw_of_inRange_resolved hag hes_v hes_rw hes'
    · exact perm_rw_of_inRange_resolved hag hss_v hss_rw hss'
    · exact perm_rw_of_inRange_resolved hag hsret_v hsret_rw hsr
  have hgp : GuardedPreserved ps1.guardedStatic s.mem sf.mem := by
    intro p hp a ha; apply hpost.mem_outside a
    have hst_f : Stage2bHookRules.stackRange s.sp 18336 a = false := by
      rw [hag.sp]; exact guarded_not_in_range hag hgm hstack_v ((resolvedOverlapsGuarded_static ps1 _ _).trans hng_st) hp ha
    have hes_f := guarded_not_in_range hag hgm hes_v hng_es hp ha
    have hss_f := guarded_not_in_range hag hgm hss_v hng_ss hp ha
    have hsr_f := guarded_not_in_range hag hgm hsret_v hng_sr hp ha
    simp [mlkem768Encaps1WritableDom, hst_f, hes_f, hss_f, hsr_f]
  cases expectedRes with
  | some t =>
    rcases t with ⟨ct1Bs, esBs, ssBs⟩
    dsimp only at happly; injection happly with hps2_eq; subst hps2_eq
    obtain ⟨_, hct1_len, hes_len, hss_len, henc_eq⟩ := fastMlkem768Encaps1_some_sound (rand := randVec) hfast
    have hsret_len : (0#8 :: ct1Bs).length = 961 := by simp [hct1_len]
    rw [henc_eq] at hmem_post; obtain ⟨hrb_sret, hrb_es, hrb_ss⟩ := hmem_post
    refine ⟨Arm64PartialFastState.applyHookReturn_agrees_of_maskedPostRel hag hpost.toMaskedPostRel
        (hpost.status_eq.trans (hag.status.trans hrunEq).symm)
        (hpost.pc_eq.trans (hag.readReg64_eq_of_conc hlr))
        hpost.calleeSaved hpost.tpidrEl0_eq hexcl (writableDom_false_of_gap hag hw_rw)
        (fun _ hm _ => nomatch hm)
        (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw1
          · exact ⟨sretRa, rfl, hsret_len ▸ hsret_v, hsret_len ▸ hsret_map, hsret_len ▸ hrb_sret⟩
          · rcases List.mem_cons.mp hw1 with rfl | hw2
            · exact ⟨esRa, rfl, hes_len ▸ hes_v, hes_len ▸ hes_map, hes_len ▸ hrb_es⟩
            · rcases List.mem_singleton.mp hw2 with rfl
              exact ⟨ssRa, rfl, hss_len ▸ hss_v, hss_len ▸ hss_map, hss_len ▸ hrb_ss⟩)
        (fun sa ra hsm hun hmw => by
          cases hw : mlkem768Encaps1WritableDom s.sp (esRa.realEa ρ) (ssRa.realEa ρ) (sretRa.realEa ρ) ra with
          | false => rfl
          | true =>
            exfalso; simp only [mlkem768Encaps1WritableDom, Bool.or_eq_true] at hw
            rcases hw with ((hst | hes') | hss') | hsr
            · rw [hag.sp] at hst
              have hin := shadowMapsTo_inRange_real_imp_shadow hag hstack_v hstack_map hsm hst
              dsimp only [ResolvedAddr.shadowEa] at hin; simp [hin] at hun
            · have hin := shadowMapsTo_inRange_real_imp_shadow hag hes_v hes_map hsm hes'; simp [hes_len, hin] at hmw
            · have hin := shadowMapsTo_inRange_real_imp_shadow hag hss_v hss_map hsm hss'; simp [hss_len, hin] at hmw
            · have hin := shadowMapsTo_inRange_real_imp_shadow hag hsret_v hsret_map hsm hsr; simp [hsret_len, hin] at hmw),
      Arm64PartialFastState.applyHookReturn_guardedStaticMapped _ _ _ _ hgm, hpost.keepsFrozen, hgp⟩
  | none =>
    dsimp only at happly; injection happly with hps2_eq; subst hps2_eq
    obtain ⟨_, henc_eq⟩ := fastMlkem768Encaps1_none_sound (rand := randVec) hfast
    rw [henc_eq] at hmem_post
    dsimp only [Mlkem768Encaps1MemPost] at hmem_post
    have hrb_tag : sf.mem.readBytes (sretRa.realEa ρ) 1 = [1#8] := by simp [Mem.readBytes, hmem_post]
    refine ⟨Arm64PartialFastState.applyHookReturn_agrees_of_maskedPostRel hag hpost.toMaskedPostRel
        (hpost.status_eq.trans (hag.status.trans hrunEq).symm)
        (hpost.pc_eq.trans (hag.readReg64_eq_of_conc hlr))
        hpost.calleeSaved hpost.tpidrEl0_eq hexcl (writableDom_false_of_gap hag hw_rw)
        (fun _ hm _ => nomatch hm)
        (fun w hw => by
          rcases List.mem_singleton.mp hw with rfl
          exact ⟨sretRa, rfl, resolvedAddrValid_mono (by dsimp; omega) hsret_v,
            fun hs k hk => hsret_map hs k (by dsimp at hk; omega), hrb_tag⟩)
        (fun sa ra hsm hun hmw => by
          cases hw : mlkem768Encaps1WritableDom s.sp (esRa.realEa ρ) (ssRa.realEa ρ) (sretRa.realEa ρ) ra with
          | false => rfl
          | true =>
            exfalso; simp only [mlkem768Encaps1WritableDom, Bool.or_eq_true] at hw
            rcases hw with ((hst | hes') | hss') | hsr
            · rw [hag.sp] at hst
              have hin := shadowMapsTo_inRange_real_imp_shadow hag hstack_v hstack_map hsm hst
              dsimp only [ResolvedAddr.shadowEa] at hin; simp [hin] at hun
            · have hin := shadowMapsTo_inRange_real_imp_shadow hag hes_v hes_map hsm hes'; simp [hin] at hun
            · have hin := shadowMapsTo_inRange_real_imp_shadow hag hss_v hss_map hsm hss'; simp [hin] at hun
            · have hin := shadowMapsTo_inRange_real_imp_shadow hag hsret_v hsret_map hsm hsr
              by_cases h0 : sa = sretRa.shadowEa
              · subst h0
                simp only [List.any_cons, List.any_nil, Bool.or_false, inAddrRange,
                  BitVec.sub_self, BitVec.toNat_zero, List.length_cons, List.length_nil] at hmw
                cases hmw
              · simp [inAddrRange_tail_of_ne hin h0] at hun),
      Arm64PartialFastState.applyHookReturn_guardedStaticMapped _ _ _ _ hgm, hpost.keepsFrozen, hgp⟩

/-! ## 4. Turnkey `Arm64PartialFastState`-to-`Arm64PartialFastState` Stage-2b Hook Transitions -/

theorem partial_hook_kyber1024_keygen
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs pkBs skBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_kyber1024Keygen ps1 entryPc frozenRanges seedBs expectedOut = true)
    (happly : applyKyber1024KeygenHook ps1 expectedOut = some ps2)
    (hfast : fastKyber1024KeyPair seedBs maxBlocks = some (pkBs, skBs))
    (hout : skBs ++ pkBs = expectedOut)
    (hentry : pl.symAddr kyberKeyGenSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : KyberKeyGenPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> KyberKeyGenLoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s :=
  partial_sret_hook_1 (by omega) hag hgm hpre happly fun
      seedPtr sretPtr hrun hpc hsp16 hsp_ge hx0 hx8 hseed_len hseed_nw hsret_nw
      hstack_rw hsret_rw hseed_rd hd_st_sr hd_w_sd => by
    let seedVec : List.Vector (BitVec 8) 64 := ⟨seedBs, hseed_len⟩
    obtain ⟨hterm, hkp_eq, _, _⟩ := fastKyber1024KeyPair_vec_sound (seed := seedVec) hfast
    refine stepReaches_mono (fun sf hsf => ?_)
      (hook_kyber1024_keygen_stepReaches hrun (hpc.trans hentry.symm) hsp16 hsp_ge hx0 hx8 hterm
        hseed_nw hsret_nw hstack_rw hsret_rw hseed_rd hd_st_sr hd_w_sd
        hag.userVa hag.sigInv hfrozen hns_svc hpl hctx)
    rw [hkp_eq] at hsf; dsimp only at hsf; rwa [hout] at hsf

theorem partial_hook_kyber1024_encaps
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {pkBs coinsBs ctBs ssBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_kyber1024Encaps ps1 entryPc frozenRanges pkBs coinsBs expectedOut = true)
    (happly : applyKyber1024EncapsHook ps1 expectedOut = some ps2)
    (hfast : fastKyber1024Encaps pkBs coinsBs maxBlocks = some (ctBs, ssBs))
    (hout : ctBs ++ ssBs = expectedOut)
    (hentry : pl.symAddr kyberEncapsSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s :=
  partial_sret_hook_2 (by omega) hag hgm hpre happly fun
      pkPtr coinsPtr sretPtr hrun hpc hsp16 hsp_ge hx0 hx1 hx8 hpk_len hcoins_len
      hpk_nw hcoins_nw hsret_nw hstack_rw hsret_rw hpk_rd hcoins_rd hd_st_sr hd_w_pk hd_w_co => by
    obtain ⟨hterm, henc_eq, _, _⟩ := fastKyber1024Encaps_sound hfast
    refine stepReaches_mono (fun sf hsf => ?_)
      (hook_kyber1024_encaps_stepReaches hrun (hpc.trans hentry.symm) hsp16 hsp_ge hx0 hx1 hx8
        hpk_len hcoins_len hterm hpk_nw hcoins_nw hsret_nw hstack_rw hsret_rw hpk_rd hcoins_rd
        hd_st_sr hd_w_pk hd_w_co hag.userVa hag.sigInv hfrozen hns_svc hpl hkeccak hctx)
    rw [henc_eq] at hsf; dsimp only at hsf; rwa [hout] at hsf

theorem partial_hook_kyber1024_decaps
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ctBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_kyber1024Decaps ps1 entryPc frozenRanges dkBs ctBs expectedOut = true)
    (happly : applyKyber1024DecapsHook ps1 expectedOut = some ps2)
    (hfast : fastKyber1024Decaps dkBs ctBs maxBlocks = some expectedOut)
    (hentry : pl.symAddr kyberDecapsSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s :=
  partial_sret_hook_2 (by omega) hag hgm hpre happly fun
      dkPtr ctPtr sretPtr hrun hpc hsp16 hsp_ge hx0 hx1 hx8 hdk_len hct_len
      hdk_nw hct_nw hsret_nw hstack_rw hsret_rw hdk_rd hct_rd hd_st_sr hd_w_dk hd_w_ct => by
    obtain ⟨hterm, hdec_eq, _⟩ := fastKyber1024Decaps_sound hfast
    rw [← hdec_eq]
    exact hook_kyber1024_decaps_stepReaches hrun (hpc.trans hentry.symm) hsp16 hsp_ge hx0 hx1 hx8
      hdk_len hct_len hterm hdk_nw hct_nw hsret_nw hstack_rw hsret_rw hdk_rd hct_rd
      hd_st_sr hd_w_dk hd_w_ct hag.userVa hag.sigInv hfrozen hns_svc hpl hkeccak hctx

theorem partial_hook_mlkem768_from_seed
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_mlkem768FromSeed ps1 entryPc frozenRanges seedBs expectedOut = true)
    (happly : applyMlkem768FromSeedHook ps1 expectedOut = some ps2)
    (hfast : fastMlkem768FromSeed seedBs maxBlocks = some expectedOut)
    (hentry : pl.symAddr mlkemFromSeedSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : FromSeedPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> FromSeedLoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s :=
  partial_sret_hook_1 (by omega) hag hgm hpre happly fun
      seedPtr sretPtr hrun hpc hsp16 hsp_ge hx0 hx8 hseed_len hseed_nw hsret_nw
      hstack_rw hsret_rw hseed_rd hd_st_sr hd_w_sd => by
    let seedVec : List.Vector (BitVec 8) 64 := ⟨seedBs, hseed_len⟩
    obtain ⟨hterm, hkp_eq, _⟩ := fastMlkem768FromSeed_sound (seed := seedVec) hfast
    rw [← hkp_eq]
    exact hook_mlkem768_from_seed_stepReaches hrun (hpc.trans hentry.symm) hsp16 hsp_ge hx0 hx8 hterm
      hseed_nw hsret_nw hstack_rw hsret_rw hseed_rd hd_st_sr hd_w_sd
      hag.userVa hag.sigInv hfrozen hns_svc hpl hctx

theorem partial_hook_mlkem768_encaps1
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {hdrBs randBs : List (BitVec 8)}
    {expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    {maxBlocks : Nat}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_mlkem768Encaps1 ps1 entryPc frozenRanges hdrBs randBs expectedRes = true)
    (happly : applyMlkem768Encaps1Hook ps1 expectedRes = some ps2)
    (hfast : fastMlkem768Encaps1 hdrBs randBs maxBlocks = some expectedRes)
    (hentry : pl.symAddr mlkemEncaps1Sym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : Encaps1Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> Encaps1LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s := by
  unfold checkHookPre_mlkem768Encaps1 at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrun, hexcl_b⟩, hpc_sh⟩, hlr⟩, hx1_c⟩, hx4_c⟩, hx6_c⟩,
    hx1_val⟩, hx4_val⟩, hx6_val⟩, hsp16⟩, hsp_ge⟩, hsp_lim⟩, hhdr_lt⟩, hrand_len⟩,
    _⟩, hrest⟩ := hpre
  cases hhdr : resolveRegPtr ps1 Reg.x0 hdrBs.length with
  | none => rw [hhdr] at hrest; cases hrest
  | some hdrRa =>
    cases hrand : resolveRegPtr ps1 Reg.x2 32 with
    | none => rw [hhdr, hrand] at hrest; cases hrest
    | some randRa =>
      cases hes : resolveRegPtr ps1 Reg.x3 2080 with
      | none => rw [hhdr, hrand, hes] at hrest; cases hrest
      | some esRa =>
        cases hss : resolveRegPtr ps1 Reg.x5 32 with
        | none => rw [hhdr, hrand, hes, hss] at hrest; cases hrest
        | some ssRa =>
          cases hsret : resolveRegPtr ps1 Reg.x8 961 with
          | none => rw [hhdr, hrand, hes, hss, hsret] at hrest; cases hrest
          | some sretRa =>
            rw [hhdr, hrand, hes, hss, hsret] at hrest; dsimp only at hrest
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstack_rw_b, hes_rw_b⟩, hss_rw_b⟩, hsret_rw_b⟩,
              hhdr_rd_b⟩, hrand_rd_b⟩, hd_st_es⟩, hd_st_ss⟩, hd_st_sr⟩, hd_es_ss⟩, hd_es_sr⟩,
              hd_ss_sr⟩, hd_st_hdr⟩, hd_es_hdr⟩, hd_ss_hdr⟩, hd_sr_hdr⟩, hd_st_rnd⟩, hd_es_rnd⟩,
              hd_ss_rnd⟩, hd_sr_rnd⟩, hng_st⟩, hng_es⟩, hng_ss⟩, hng_sr⟩ := hrest
            have hrunEq := execStatus_eq_running_of_beq hrun
            have hexcl := List.isEmpty_iff.mp hexcl_b
            obtain ⟨_, hhdr_re, hhdr_v⟩ := resolveRegPtr_sound hag hhdr
            obtain ⟨_, hrand_re, hrand_v⟩ := resolveRegPtr_sound hag hrand
            obtain ⟨_, hes_re, hes_v⟩ := resolveRegPtr_sound hag hes
            obtain ⟨_, hss_re, hss_v⟩ := resolveRegPtr_sound hag hss
            obtain ⟨_, hsret_re, hsret_v⟩ := resolveRegPtr_sound hag hsret
            have hstack_v := stack_resolvedAddrValid (by omega) hsp_ge hsp_lim
            have hstack_map := checkShadowPermRw_mapped hag.permSound hstack_rw_b
            have hes_map := checkShadowPermRw_mapped hag.permSound hes_rw_b
            have hss_map := checkShadowPermRw_mapped hag.permSound hss_rw_b
            have hsret_map := checkShadowPermRw_mapped hag.permSound hsret_rw_b
            have hhdr_map := checkShadowReadableBytes_mapped hag.permSound hhdr_rd_b
            have hrand_map : StaticMappedIfStatic ps1 randRa 32 :=
              hrand_len ▸ checkShadowReadableBytes_mapped hag.permSound hrand_rd_b
            let randVec : List.Vector (BitVec 8) 32 := ⟨randBs, hrand_len⟩
            have hterm : CryptoGames.MLKEM.Mlkem768Encaps1Terminates hdrBs := by
              cases expectedRes with
              | none => exact (fastMlkem768Encaps1_none_sound (rand := randVec) hfast).1
              | some t => rcases t with ⟨_, _, _⟩; exact (fastMlkem768Encaps1_some_sound (rand := randVec) hfast).1
            have hreach := hook_mlkem768_encaps1_stepReaches
              (s0 := s) (pl := pl) (frozenDom := inFrozenRanges frozenRanges)
              (hdrPtr := hdrRa.realEa ρ) (randPtr := randRa.realEa ρ)
              (esPtr := esRa.realEa ρ) (ssPtr := ssRa.realEa ρ) (sretPtr := sretRa.realEa ρ)
              (hdr := hdrBs) (rand := randVec)
              (hag.status.trans hrunEq) (hag.pc.trans (hpc_sh.trans hentry.symm))
              (by rw [hag.sp]; exact hsp16) (by rw [hag.sp]; exact hsp_ge)
              hhdr_re.symm (by rw [hag.readReg64_eq_of_conc hx1_c, hx1_val])
              hrand_re.symm hes_re.symm (by rw [hag.readReg64_eq_of_conc hx4_c, hx4_val])
              hss_re.symm (by rw [hag.readReg64_eq_of_conc hx6_c, hx6_val]) hsret_re.symm
              hterm hhdr_lt (resolved_realEa_noWrap hag hhdr_v) (resolved_realEa_noWrap hag hrand_v)
              (resolved_realEa_noWrap hag hes_v) (resolved_realEa_noWrap hag hss_v)
              (resolved_realEa_noWrap hag hsret_v)
              (by rw [hag.sp]; exact checkShadowPermRw_sound hag hstack_v hstack_rw_b)
              (checkShadowPermRw_sound hag hes_v hes_rw_b)
              (checkShadowPermRw_sound hag hss_v hss_rw_b)
              (checkShadowPermRw_sound hag hsret_v hsret_rw_b)
              (checkShadowReadableBytes_sound hag hhdr_v hhdr_rd_b)
              (checkShadowReadableBytes_sound hag (hrand_len.symm ▸ hrand_v) hrand_rd_b)
              (fun a ha => by rw [hag.sp] at ha; exact resolvedDisjoint_sound hag hstack_v hes_v hstack_map hes_map hd_st_es a ha)
              (fun a ha => by rw [hag.sp] at ha; exact resolvedDisjoint_sound hag hstack_v hss_v hstack_map hss_map hd_st_ss a ha)
              (fun a ha => by rw [hag.sp] at ha; exact resolvedDisjoint_sound hag hstack_v hsret_v hstack_map hsret_map hd_st_sr a ha)
              (resolvedDisjoint_sound hag hes_v hss_v hes_map hss_map hd_es_ss)
              (resolvedDisjoint_sound hag hes_v hsret_v hes_map hsret_map hd_es_sr)
              (resolvedDisjoint_sound hag hss_v hsret_v hss_map hsret_map hd_ss_sr)
              (encaps1_disj_w hag hstack_v hes_v hss_v hsret_v hhdr_v hstack_map hes_map hss_map hsret_map hhdr_map hd_st_hdr hd_es_hdr hd_ss_hdr hd_sr_hdr)
              (encaps1_disj_w hag hstack_v hes_v hss_v hsret_v hrand_v hstack_map hes_map hss_map hsret_map hrand_map hd_st_rnd hd_es_rnd hd_ss_rnd hd_sr_rnd)
              hag.userVa hag.sigInv hfrozen hns_svc hpl hctx
            refine stepReaches_mono ?_ hreach
            intro sf ⟨hpost, hmem_post⟩
            exact encaps1_post_agrees hag hgm hrunEq hexcl hlr hstack_v hes_v hss_v hsret_v
              hstack_rw_b hes_rw_b hss_rw_b hsret_rw_b hng_st hng_es hng_ss hng_sr hfast hpost hmem_post
              hes hss hsret happly

theorem partial_hook_mlkem768_decaps
    {ρ : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s : State}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ct1Bs ct2Bs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hag : ps1.Agrees ρ s) (hgm : GuardedStaticMapped ps1)
    (hpre : checkHookPre_mlkem768Decaps ps1 entryPc frozenRanges dkBs ct1Bs ct2Bs expectedOut = true)
    (happly : applyMlkem768DecapsHook ps1 expectedOut = some ps2)
    (hfast : fastMlkem768Decaps dkBs ct1Bs ct2Bs maxBlocks = some expectedOut)
    (hentry : pl.symAddr mlkemDecapsSym = entryPc)
    (hfrozen : ∀ a, inFrozenRanges frozenRanges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)))
    (hpl : Decaps768Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges frozenRanges) ⊢ |==> Decaps768LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      ps2.Agrees ρ sf ∧ GuardedStaticMapped ps2 ∧
      s.mem.KeepsFrozen sf.mem ∧ GuardedPreserved ps1.guardedStatic s.mem sf.mem) s :=
  partial_sret_hook_3 (by omega) hag hgm hpre happly fun
      dkPtr ct1Ptr ct2Ptr sretPtr hrun hpc hsp16 hsp_ge hx0 hx1 hx2 hx8
      hdk_len hct1_len hct2_len hdk_nw hct1_nw hct2_nw hsret_nw
      hstack_rw hsret_rw hdk_rd hct1_rd hct2_rd hd_st_sr hd_w_dk hd_w_ct1 hd_w_ct2 => by
    let dkVec : List.Vector (BitVec 8) 2400 := ⟨dkBs, hdk_len⟩
    let ct1Vec : List.Vector (BitVec 8) 960 := ⟨ct1Bs, hct1_len⟩
    let ct2Vec : List.Vector (BitVec 8) 128 := ⟨ct2Bs, hct2_len⟩
    obtain ⟨hterm, hdec_eq, _⟩ := fastMlkem768Decaps_sound (dk := dkVec) (ct1 := ct1Vec) (ct2 := ct2Vec) hfast
    rw [← hdec_eq]
    exact hook_mlkem768_decaps_stepReaches hrun (hpc.trans hentry.symm) hsp16 hsp_ge
      hx0 hx1 hx2 hx8 hterm hdk_nw hct1_nw hct2_nw hsret_nw hstack_rw hsret_rw
      hdk_rd hct1_rd hct2_rd hd_st_sr hd_w_dk hd_w_ct1 hd_w_ct2
      hag.userVa hag.sigInv hfrozen hns_svc hpl hctx

/-! ## 5. Unified `PartialExecInv` Step Combinators for All 6 Stage-2b Hooks -/

theorem partialExecInv_step_kyber1024Keygen
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs pkBs skBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_kyber1024Keygen ps1 entryPc frozenRanges seedBs expectedOut = true)
    (happly : applyKyber1024KeygenHook ps1 expectedOut = some ps2)
    (hfast : fastKyber1024KeyPair seedBs maxBlocks = some (pkBs, skBs))
    (hout : skBs ++ pkBs = expectedOut)
    (hentry : pl.symAddr kyberKeyGenSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> KyberKeyGenLoadedCtx pl))
    (hpl : KyberKeyGenPlacement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_of_guardedPreserved hinv (applySretHook_guardedStatic happly) fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_kyber1024_keygen hag hgm hpre happly hfast hout hentry hfrozen hns hpl hctx

theorem partialExecInv_step_kyber1024Encaps
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {pkBs coinsBs ctBs ssBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_kyber1024Encaps ps1 entryPc frozenRanges pkBs coinsBs expectedOut = true)
    (happly : applyKyber1024EncapsHook ps1 expectedOut = some ps2)
    (hfast : fastKyber1024Encaps pkBs coinsBs maxBlocks = some (ctBs, ssBs))
    (hout : ctBs ++ ssBs = expectedOut)
    (hentry : pl.symAddr kyberEncapsSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_of_guardedPreserved hinv (applySretHook_guardedStatic happly) fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_kyber1024_encaps hag hgm hpre happly hfast hout hentry hfrozen hns hpl hkeccak hctx

theorem partialExecInv_step_kyber1024Decaps
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ctBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_kyber1024Decaps ps1 entryPc frozenRanges dkBs ctBs expectedOut = true)
    (happly : applyKyber1024DecapsHook ps1 expectedOut = some ps2)
    (hfast : fastKyber1024Decaps dkBs ctBs maxBlocks = some expectedOut)
    (hentry : pl.symAddr kyberDecapsSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_of_guardedPreserved hinv (applySretHook_guardedStatic happly) fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_kyber1024_decaps hag hgm hpre happly hfast hentry hfrozen hns hpl hkeccak hctx

theorem partialExecInv_step_mlkem768FromSeed
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_mlkem768FromSeed ps1 entryPc frozenRanges seedBs expectedOut = true)
    (happly : applyMlkem768FromSeedHook ps1 expectedOut = some ps2)
    (hfast : fastMlkem768FromSeed seedBs maxBlocks = some expectedOut)
    (hentry : pl.symAddr mlkemFromSeedSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> FromSeedLoadedCtx pl))
    (hpl : FromSeedPlacement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_of_guardedPreserved hinv (applySretHook_guardedStatic happly) fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_mlkem768_from_seed hag hgm hpre happly hfast hentry hfrozen hns hpl hctx

theorem partialExecInv_step_mlkem768Encaps1
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {hdrBs randBs : List (BitVec 8)}
    {expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    {maxBlocks : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_mlkem768Encaps1 ps1 entryPc frozenRanges hdrBs randBs expectedRes = true)
    (happly : applyMlkem768Encaps1Hook ps1 expectedRes = some ps2)
    (hfast : fastMlkem768Encaps1 hdrBs randBs maxBlocks = some expectedRes)
    (hentry : pl.symAddr mlkemEncaps1Sym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Encaps1LoadedCtx pl))
    (hpl : Encaps1Placement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 := by
  have hgs_eq : ps2.guardedStatic = ps1.guardedStatic := by
    unfold applyMlkem768Encaps1Hook at happly
    cases hes : resolveRegPtr ps1 Reg.x3 2080 with
    | none => rw [hes] at happly; nomatch happly
    | some _ =>
      cases hss : resolveRegPtr ps1 Reg.x5 32 with
      | none => rw [hes, hss] at happly; nomatch happly
      | some _ =>
        cases hsret : resolveRegPtr ps1 Reg.x8 961 with
        | none => rw [hes, hss, hsret] at happly; nomatch happly
        | some _ =>
          rw [hes, hss, hsret] at happly
          cases expectedRes with
          | none =>
            dsimp only at happly; injection happly with h; subst h
            exact Arm64PartialFastState.applyHookReturn_guardedStatic ..
          | some t =>
            rcases t with ⟨_, _, _⟩
            dsimp only at happly; injection happly with h; subst h
            exact Arm64PartialFastState.applyHookReturn_guardedStatic ..
  exact partialExecInv_step_of_guardedPreserved hinv hgs_eq fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_mlkem768_encaps1 hag hgm hpre happly hfast hentry hfrozen hns hpl hctx

theorem partialExecInv_step_mlkem768Decaps
    {s0 s1 : State} {storageAddr? : Option (BitVec 64)}
    {ps1 ps2 : Arm64PartialFastState} {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ct1Bs ct2Bs expectedOut : List (BitVec 8)} {maxBlocks : Nat}
    (hinv : PartialExecInv s0 storageAddr? ps1 s1)
    (hpre : checkHookPre_mlkem768Decaps ps1 entryPc frozenRanges dkBs ct1Bs ct2Bs expectedOut = true)
    (happly : applyMlkem768DecapsHook ps1 expectedOut = some ps2)
    (hfast : fastMlkem768Decaps dkBs ct1Bs ct2Bs maxBlocks = some expectedOut)
    (hentry : pl.symAddr mlkemDecapsSym = entryPc)
    (hcarve : s0.mem.KeepsFrozen s1.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
        s1.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s1.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s1.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Decaps768LoadedCtx pl))
    (hpl : Decaps768Placement pl) :
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? ps2) s1 :=
  partialExecInv_step_of_guardedPreserved hinv (applySretHook_guardedStatic happly) fun hag hgm hkf =>
    let ⟨hfrozen, hns, hctx⟩ := hcarve hkf
    partial_hook_mlkem768_decaps hag hgm hpre happly hfast hentry hfrozen hns hpl hctx

end Symbolic.BugInjection.Proofs.CliExec.Stage2bPartialBridge

end
