/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import CaseStudies.Hashbrown.Proofs.V2.SimdStep
public import CaseStudies.Hashbrown.Proofs.V2.RustMain
public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.VDec.V2
import CaseStudies.Hashbrown.Generated.RustMainDecomp

/-!
# VDec V2 + IPM Machine-Code Proof of `hashbrown_cli::main` (`CaseStudies.Hashbrown.Proofs.RustMainTop`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) verification of `rustMainAtom` (`896` B,
`224` insns, `57` blocks) directly over `RustMainDecomp.cliRustMainIR` via `ProofLib.VDec.V2` +
`ProofLib.IPM`, proving `rust_main_atom_ok` and `@[fn_spec] rust_main_sym_ok`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Generated.RustMainDecomp
open VDec.IR VDec.V2

/-! ## 1. Dead-Block Live-Veneer Bridge, Alloca Geometry, & Spatial Helpers -/

private abbrev cliRustMainDeadBlocks : List VDec.IR.BlockId := [3, 38, 55]
private abbrev cliRustMainLiveCFG : VDec.Lift.FnMachCFG :=
  cliRustMainMachCFG.markDeadBlocks cliRustMainDeadBlocks
private def cliRustMainDeadBlk (b : VDec.IR.BasicBlock) : VDec.IR.BasicBlock :=
  { params := b.params, ops := [], term := .unreachable }
private def cliRustMainLiveIR : VDec.IR.IRFn :=
  { cliRustMainIR with
    blocks :=
      [cliRustMain_ir_0, cliRustMain_ir_1, cliRustMain_ir_2, cliRustMainDeadBlk cliRustMain_ir_3,
       cliRustMain_ir_4, cliRustMain_ir_5, cliRustMain_ir_6, cliRustMain_ir_7,
       cliRustMain_ir_8, cliRustMain_ir_9, cliRustMain_ir_10, cliRustMain_ir_11,
       cliRustMain_ir_12, cliRustMain_ir_13, cliRustMain_ir_14, cliRustMain_ir_15,
       cliRustMain_ir_16, cliRustMain_ir_17, cliRustMain_ir_18, cliRustMain_ir_19,
       cliRustMain_ir_20, cliRustMain_ir_21, cliRustMain_ir_22, cliRustMain_ir_23,
       cliRustMain_ir_24, cliRustMain_ir_25, cliRustMain_ir_26, cliRustMain_ir_27,
       cliRustMain_ir_28, cliRustMain_ir_29, cliRustMain_ir_30, cliRustMain_ir_31,
       cliRustMain_ir_32, cliRustMain_ir_33, cliRustMain_ir_34, cliRustMain_ir_35,
       cliRustMain_ir_36, cliRustMain_ir_37, cliRustMainDeadBlk cliRustMain_ir_38, cliRustMain_ir_39,
       cliRustMain_ir_40, cliRustMain_ir_41, cliRustMain_ir_42, cliRustMain_ir_43,
       cliRustMain_ir_44, cliRustMain_ir_45, cliRustMain_ir_46, cliRustMain_ir_47,
       cliRustMain_ir_48, cliRustMain_ir_49, cliRustMain_ir_50, cliRustMain_ir_51,
       cliRustMain_ir_52, cliRustMain_ir_53, cliRustMain_ir_54, cliRustMainDeadBlk cliRustMain_ir_55,
       cliRustMain_ir_56] }

private theorem cliRustMainLiveIR_eq :
    cliRustMainLiveIR = cliRustMainIR.markDeadBlocks cliRustMainDeadBlocks := rfl

private theorem cliRustMain_allocaOffs_eq :
    cliRustMainHints.layout.allocaOffs = [8, 152] := rfl

private theorem cliRustMain_allocaSizes_eq :
    cliRustMainHints.layout.allocaSizes = [120, 8] := rfl

/-- VDec V2 + Mod-16 alloca bridge for `rustMainAtom` requiring `veneerAt = none` only on the
    21 live call sites in `RustMainPlacement pl`, excluding unreachable error-drop blocks
    `3` (`0x70`), `38` (`0x25c`), and `55` (`0x374`). -/
private theorem lift_rustMain_v2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RustMainPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (mcs : Nat) (spec : CallSpec)
    (hspec_sig : spec.sig = CallSig.c 0 1 (224 + mcs) .sysv)
    (hok : VDec.V2.FnV2OkMod16 cliRustMainHints.layout.allocaOffs onExit
      (VDec.V2.CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints mcs .sysv)
      ctx cliRustMainLiveIR spec) :
    AbiCallOk onExit (pl.atomAddr rustMainAtom.id) ctx spec.toAbiSpec .sysv := by
  let hints' : VDec.Lift.FnHints :=
    { cliRustMainHints with layout := { cliRustMainHints.layout with maxCalleeStack := mcs } }
  let cfg := VDec.V2.CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints mcs .sysv
  let pl' : LinkPlacement :=
    { pl with veneerAt := fun id off =>
        if id == rustMainAtom.id && (off == 0x70 || off == 0x25c || off == 0x374) then none
        else pl.veneerAt id off }
  have hven' : ctx ⊢ AtomVeneersLoaded rustMainAtom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    rw [show rustMainAtom = rNvCsgSBH4q8JdHO_13hashbrown_cli4mainAtom from rfl,
      cliRustMain_relocs_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpl.ven_rm_stdin
    · exact hpl.ven_rm_read_to_end
    · simp [pl']
    · exact hpl.ven_rm_dealloc
    · exact hpl.ven_rm_new
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · exact hpl.ven_rm_remove
    · exact hpl.ven_rm_parse_cmd
    · exact hpl.ven_rm_is_empty
    · exact hpl.ven_rm_print_bool1
    · exact hpl.ven_rm_err_inv
    · simp [pl']
    · exact hpl.ven_rm_get
    · exact hpl.ven_rm_contains
    · exact hpl.ven_rm_print_bool2
    · exact hpl.ven_rm_len
    · exact hpl.ven_rm_print_u64
    · exact hpl.ven_rm_insert
    · exact hpl.ven_rm_clear
    · exact hpl.ven_rm_drop_wc
    · exact hpl.ven_rm_with_cap
    · exact hpl.ven_rm_print_none
    · exact hpl.ven_rm_drop_exit
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · rcases hkind with h | h <;> cases h
    · exact hpl.ven_rm_err_long
    · simp [pl']
  have hlive_ne : ∀ off ∈ cliRustMainLiveCFG.liveCallOffsets,
      off ≠ 0x70 ∧ off ≠ 0x25c ∧ off ≠ 0x374 :=
    fun off hoff => by
      have hall : (cliRustMainLiveCFG.liveCallOffsets.all fun o =>
          (o != 0x70) && (o != 0x25c) && (o != 0x374)) = true := by decide +kernel
      simpa [Bool.and_eq_true, bne_iff_ne, and_assoc] using List.all_eq_true.mp hall off hoff
  have hcallees : ∀ sp0 : BitVec 64,
      VDec.Lift.CalleeAbiEnvTailSpOn onExit rustMainAtom pl ctx mcs
        (hints'.layout.frameSize + mcs) (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
        cliRustMainLiveCFG.symSigs (VDec.V2.v2CalleeEnv onExit cfg)
        (· ∈ cliRustMainLiveCFG.liveCallOffsets) cliRustMainLiveCFG.sretSyms .sysv := fun sp0 => by
    have hpl' := VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn (onExit := onExit)
      (atom := rustMainAtom) (m := cliRustMainLiveCFG) (hints := hints') (pl := pl')
      (ctx := ctx) (mcs := mcs) (flavor := .sysv) hven'
      (VDec.V2.allSigsStrong_ok (by decide +kernel)) sp0
    refine { call26_ok := ?_, jump26_ok := ?_, symAddr_ok := hpl'.symAddr_ok,
             selfCall_ok := hpl'.selfCall_ok, selfTailCall_ok := hpl'.selfTailCall_ok }
    · intro off symId sigTarget target addend argCount retCount irSpec hlive hhas hsig heff hva hr hleA hleR
      have ⟨hne1, hne2, hne3⟩ := hlive_ne off hlive
      have hok' := hpl'.call26_ok off symId sigTarget target addend argCount retCount irSpec
        hlive hhas hsig heff hva hr hleA hleR
      have hct : pl'.callTargetAddend rustMainAtom.id off target addend =
          pl.callTargetAddend rustMainAtom.id off target addend := by
        cases target <;> simp [pl', LinkPlacement.callTargetAddend, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase, hne1, hne2, hne3]
      have huw : pl'.isUndefWeakTarget target = pl.isUndefWeakTarget target := by
        cases target <;> rfl
      rwa [hct, huw] at hok'
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨r, hreloc, hrk, _, _⟩ _ _
      have hmem := (relocSiteAt_some hreloc).1
      rw [show rustMainAtom = rNvCsgSBH4q8JdHO_13hashbrown_cli4mainAtom from rfl,
        cliRustMain_relocs_eq] at hmem
      have hno : (rNvCsgSBH4q8JdHO_13hashbrown_cli4mainAtom.relocs.all fun r => r.kind != .jump26) = true := by
        rw [cliRustMain_relocs_eq]; decide
      rw [cliRustMain_relocs_eq] at hno
      have hne := List.all_eq_true.mp hno r hmem
      rw [hrk] at hne; simp at hne
  let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
    { pre := fun args => ⌜VDec.V2.ArgsMatchSig spec.sig args⌝ ∗ ctx ∗
        spec.pre (VDec.V2.abiValsOfVals args)
      post := fun args rv =>
        if cfg.validRets rv then spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv)
        else ∃ₛ R : SepProp, R }
  let bridgeAbi : AbiSpec :=
    { stackNeed := spec.sig.stackNeed
      pre := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
      post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
  have hdec' : VDec.Lift.checkFnDecompiledGotAt rustMainAtom cliRustMainLiveCFG hints'
      cliRustMainLiveIR .sysv = true := by
    rw [cliRustMainLiveIR_eq]
    exact VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
      (VDec.Lift.checkFnDecompiled_markDeadBlocks cliRustMainDeadBlocks
        (by simpa [hints'] using VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs cliRustMain_decompiled)) rfl
  have hread : ∀ rb0 : MachineRegs, VDec.V2.abiValsOfVals [] = spec.sig.readArgs rb0 := fun _ => by
    rw [hspec_sig]; rfl
  have hrets : ∀ rb' : MachineRegs,
      VDec.V2.abiValsOfVals [.i64 rb'.x0] = spec.sig.readRets rb' := fun _ => by
    rw [hspec_sig]; rfl
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' cliRustMainHints.blockIns[0] irSpec bridgeAbi .sysv :=
    { stackEq := by rw [show bridgeAbi.stackNeed = spec.sig.stackNeed from rfl, hspec_sig]; rfl
      pre_ok := fun rb0 =>
        Entails.trans
          (pure_sepConj_intro_left (trivial :
              VDec.Lift.valsMatchEntryLocs rb0 cliRustMainHints.blockIns[0].ssaLocs []) <| by
            simp only [bridgeAbi, irSpec, hread rb0]
            exact pure_sepConj_intro_left (by rw [hspec_sig]; exact trivial) Entails.rfl)
          (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0
            cliRustMainHints.blockIns[0].ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a) [])
      post_ok := fun rb0 rb' args retVals _ hvm hret => by
        rcases args with _ | ⟨_, _⟩
        · cases retVals with
          | nil => cases hret
          | cons v0 rest =>
            cases rest with
            | cons _ _ =>
              cases v0 <;> simp [VDec.Lift.valsMatchRetLocs, VDec.Lift.valsMatchRetRegs,
                hints', cliRustMainHints] at hret
            | nil =>
              cases v0 with
              | i64 x0 =>
                simp only [VDec.Lift.valsMatchRetLocs, VDec.Lift.valsMatchRetRegs, hints',
                  cliRustMainHints, MachineRegs.readReg64] at hret
                rcases hret with ⟨rfl, _⟩
                have hv : cfg.validRets [.i64 rb'.x0] = true := rfl
                have hx0 : rb'.readGpr 0#5 = rb'.x0 := rfl
                simp only [irSpec, bridgeAbi, hx0, hv, ↓reduceIte, hread rb0, hrets rb']
                exact Entails.rfl
              | _ =>
                simp [VDec.Lift.valsMatchRetLocs, VDec.Lift.valsMatchRetRegs,
                  hints', cliRustMainHints] at hret
        · cases hvm }
  have hnn : hints'.layout.allAllocasNonNull = true :=
    VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
  have hinv : ∀ sp0 : BitVec 64, hints'.layout.checkValid = true →
      hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
        (VDec.Lift.allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      VDec.IR.AllocaBaseBoundsMod16Ok cliRustMainLiveIR.allocas cliRustMainHints.layout.allocaOffs
        (VDec.Lift.allocaBaseOf hints'.layout sp0) := by
    intro sp0 hvalid hcap hsp_al hva
    refine ⟨fun i sz hi => ?_,
      VDec.Lift.allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp_al⟩
    have hi' : hints'.layout.allocaSizes[i]? = some sz := hi
    let ⟨_, hnn'⟩ := VDec.Lift.allocaBaseOf_nonNull hvalid hnn hcap hi'
    exact ⟨hnn', hva i sz hi'⟩
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith
        (VDec.IR.AllocaBaseBoundsMod16Ok cliRustMainLiveIR.allocas cliRustMainHints.layout.allocaOffs)
        cliRustMainLiveIR (VDec.V2.v2CalleeEnv onExit cfg) (irSpec sp0) := fun _ allocaBase args hab => by
    simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
    refine VDec.IR.IRReaches.pure_left fun hmatch =>
      VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl)
        (VDec.V2.wpBlock_sound (hok allocaBase args hab hmatch))
    have hne : cliRustMainLiveIR.allocas.isEmpty = false := rfl
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases cfg.validRets rv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
    · simp only [↓reduceIte]; exact Entails.rfl
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => VDec.IR.AllocaBaseBoundsMod16Ok cliRustMainLiveIR.allocas cliRustMainHints.layout.allocaOffs)
    rustMainAtom cliRustMainLiveCFG hints' cliRustMainLiveIR
    (fun _ => VDec.V2.v2CalleeEnv onExit cfg) irSpec bridgeAbi cliRustMainHints.blockIns[0]
    hcode (fun _ ht => by cases ht) hdec' cliRustMain_all64 rfl hcallees hbridge
    hinv hirOk (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [show cliRustMainLiveCFG.entryOff = 0 from rfl,
    show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
  rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
  exact Entails.rfl

private theorem bv64_ofNat_add_mod (a b : Nat) :
    BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 ((a + b) % 2 ^ 64) :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem fnSpecAt_addr_eq {onExit : ProcessOutcome → Prop} {addr addr' : BitVec 64}
    {ctx : SepProp} {spec : CallSpec} (heq : addr = addr')
    (h : ctx ⊢ FnSpecAt onExit addr spec) :
    ctx ⊢ FnSpecAt onExit addr' spec := heq ▸ h

/-- Concrete alloca alignment, non-null, and `2^64`-bound invariants derived once from
    `AllocaBaseBoundsMod16Ok` at entry to `rustMainAtom`. -/
private structure RustMainAllocaInvs (ab : AllocaId → BitVec 64) : Prop where
  vec_al8 : (ab 0).toNat % 8 = 0
  vec_bnd : (ab 0).toNat + 24 ≤ 2 ^ 64
  map_ne  : ab 0 + 24#64 ≠ 0#64
  map_al8 : (ab 0 + 24#64).toNat % 8 = 0
  map_bnd : (ab 0 + 24#64).toNat + 32 ≤ 2 ^ 64
  cmd_al8 : (ab 0 + 64#64).toNat % 8 = 0
  cmd_bnd : (ab 0 + 64#64).toNat + 24 ≤ 2 ^ 64
  tmp_ne  : ab 0 + 88#64 ≠ 0#64
  tmp_al8 : (ab 0 + 88#64).toNat % 8 = 0
  tmp_bnd : (ab 0 + 88#64).toNat + 32 ≤ 2 ^ 64
  err_al8 : (ab 1).toNat % 8 = 0

private theorem rustMainAllocaInvs_of_mod16 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliRustMainLiveIR.allocas cliRustMainHints.layout.allocaOffs ab) :
    RustMainAllocaInvs ab := by
  have h0_nn : ab 0 ≠ 0#64 := hab.nonNull (i := 0) (sz := 120) (by decide)
  have h0_va : (ab 0).toNat + 120 ≤ USER_VA_LIMIT := hab.vaBound (i := 0) (sz := 120) (by decide)
  have h0_al8 : (ab 0).toNat % 8 = 0 :=
    hab.align8 (i := 0) (off := 8) (by decide) (by decide)
  have h1_al8 : (ab 1).toNat % 8 = 0 :=
    hab.align8 (i := 1) (off := 152) (by decide) (by decide)
  have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have h0_pos : 0 < (ab 0).toNat := Nat.pos_of_ne_zero fun hz => h0_nn (BitVec.eq_of_toNat_eq hz)
  have hadd : ∀ (k : Nat), k ≤ 120 → (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h24 := hadd 24 (by decide)
  have h64 := hadd 64 (by decide)
  have h88 := hadd 88 (by decide)
  have hm_ne : ab 0 + 24#64 ≠ 0#64 := fun he => by
    have h0 : (ab 0 + 24#64).toNat = 0 := by rw [he]; rfl
    omega
  have ht_ne : ab 0 + 88#64 ≠ 0#64 := fun he => by
    have h0 : (ab 0 + 88#64).toNat = 0 := by rw [he]; rfl
    omega
  exact ⟨h0_al8, by omega, hm_ne, by omega, by omega, by omega, by omega, ht_ne, by omega, by omega, h1_al8⟩

private theorem symAddr_19 (pl : LinkPlacement) :
    symAddrOfSigs pl cliRustMainMachCFG.symSigs 19 =
      pl.symAddr "_RNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCE" := rfl
private theorem symAddr_20 (pl : LinkPlacement) :
    symAddrOfSigs pl cliRustMainMachCFG.symSigs 20 = pl.atomAddr invalidCmdMsgAtom.id := by
  change pl.atomAddr invalidCmdMsgAtom.id + 0#64 = _; exact BitVec.add_zero _
private theorem symAddr_21 (pl : LinkPlacement) :
    symAddrOfSigs pl cliRustMainMachCFG.symSigs 21 = pl.atomAddr noneLitAtom.id := by
  change pl.atomAddr noneLitAtom.id + 0#64 = _; exact BitVec.add_zero _
private theorem symAddr_22 (pl : LinkPlacement) :
    symAddrOfSigs pl cliRustMainMachCFG.symSigs 22 = pl.atomAddr lineTooLongMsgAtom.id := by
  change pl.atomAddr lineTooLongMsgAtom.id + 0#64 = _; exact BitVec.add_zero _

/-! ## 2. Shared Epilogue (`Blocks 5, 6, 7`), Line-Too-Long Exit (`Blocks 52, 56`), & Pre-Scan (`Blocks 10..17`) -/

private abbrev RustMainExitRes {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) : SepProp :=
  StdinInstanceReady pl m ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
  StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗
  ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
  stdinStream [] ∗
  stderrStream (errInit ++ cliFinalErr origStdin) ∗
  m.Heap (Pure.hashbrownNetBudget origStdin.length) 64

private abbrev rustMainRetPost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8))
    (allocaBase : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rv =>
    (⌜(match CallSpec.listGetD (List.map abiValOfVal rv) 0 (AbiVal.gpr 0#64) with
        | AbiVal.gpr v => v
        | AbiVal.simd v => BitVec.truncate 64 v) =
        (cliExitByte origStdin).zeroExtend 64⌝ ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit) ∗
    allocasUninit allocaBase cliRustMainLiveIR.allocas 0

/-- Block 7 (`ret [exitCode]`): returns `(cliExitByte origStdin).zeroExtend 64`. -/
private theorem rust_main_ret_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)}
    {cfg : CallCfg} {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {exitVal : BitVec 64}
    (hexit : exitVal = (cliExitByte origStdin).zeroExtend 64) :
    (RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ∗
      ptsToUninit (allocaBase 0) 120 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      wpBlock onExit cfg cliRustMainLiveIR allocaBase
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
        7 [.i64 exitVal] tailPost := by
  ipm enter as [hres, ha0, ha1]
  wp_steps
  wp_ret_raw
  dsimp only [rustMainRetPost, cliRustMainLiveIR, cliRustMainIR, allocasUninit]
  ipm goal split left [hres]
  · ipm goal split
    · exact hexit
    · ipm goal exact hres
  · ipm frame!

/-- Block 6 (`dealloc(vec)` → Block 7): deallocates non-empty `Vec<u8>` buffer and returns exit byte. -/
private theorem rust_main_dealloc_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {finalCap : Nat} {finalPtr exitCode : BitVec 64}
    (hrs : ctx ⊢ rs.Ctx)
    (hexit : (exitCode.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hptr_ne : finalPtr ≠ 0#64)
    (hle_cap : origStdin.length ≤ finalCap)
    (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (ctx ∗
      ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
      ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (allocaBase 0 + 24#64) 96 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
        6 [.i64 (BitVec.ofNat 64 finalCap), .i64 exitCode] tailPost := by
  ipm enter as [pers hctx, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hres]
  ipm ctx unfold [ptsToU64]
  wp_steps
  have hcap_le64 : finalCap ≤ 2 ^ 64 := by
    dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
  ipm update [hbuf_uninit, hblk'] consuming [hbuf, htail, hblk] by
    m.reclaim_vec_prefix (ptr := finalPtr) (bs := origStdin) (req := finalCap) hle_cap hcap_le64
  ipm have [hstdin, henv, hout, herrBss, hpanic, hsin, hserr, hheap] from hyp hres
  let netB := Pure.hashbrownNetBudget origStdin.length
  have hdealloc := rs.rust_dealloc_block_ok_in_ctx hrs finalPtr finalCap netB 64
  ipm have pers hdeallocSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 3 0 hdealloc
  wp_call
  · exact le_callMax_dealloc m ta rs
  dsimp only [freeBlockBudgetSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, hptr_ne⟩
  ipm intro hCallPost
  ipm have hheap' consuming hCallPost by
    m.Heap_mono (Nat.le_add_right netB (Mallocng.Pure.freePhysRefund finalCap)) (Nat.le_refl 64)
  wp_steps
  wp_jump
  ipm update ha0 consuming [hcap, hptr, hlen, h96] by
    vec_and_rest_to_uninit120 (allocaBase 0) (BitVec.ofNat 64 finalCap) finalPtr (BitVec.ofNat 64 origStdin.length)
  ipm goal apply by rust_main_ret_wp hexit
  ipm ctx unfold [RustMainExitRes, ptsToU64]
  ipm frame!

/-- Block 5 (`epilogue`): branches on `finalCap = 0` vs `finalCap ≠ 0` and exits cleanly. -/
private theorem rust_main_epilogue_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)}
    {oldPtr finalPtr exitCode : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (hrs : ctx ⊢ rs.Ctx)
    (hexit : (exitCode.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal) :
    (ctx ∗
      ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
      ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (allocaBase 0 + 24#64) 96 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
        5 [.i64 exitCode] tailPost := by
  have ⟨hle_cap, hcap_max, _, hcap_zero, hcap_nz, _, _, _, _⟩ := hvec
  by_cases hcap0 : finalCap = 0
  · have ⟨horig_nil, _, _, _⟩ := hcap_zero hcap0
    subst hcap0; subst horig_nil
    simp only [↓reduceIte, List.length_nil, Nat.sub_self, ptsTo_nil, ptsToUninit_zero]
    ipm enter as [pers hctx, hcap, hptr, hlen, h96, ha1, _hbuf, _htail, _hblk, hres]
    ipm ctx unfold [ptsToU64]
    wp_steps
    wp_branch hbr
    · ipm update ha0 consuming [hcap, hptr, hlen, h96] by
        vec_and_rest_to_uninit120 (allocaBase 0) 0#64 finalPtr 0#64
      ipm goal apply by rust_main_ret_wp hexit
      ipm ctx unfold [RustMainExitRes, ptsToU64]
      ipm frame!
    · exfalso; simp at hbr
  · have ⟨_, hptr_ne, _, _⟩ := hcap_nz hcap0
    have hcap_lt64 : finalCap < 2 ^ 64 := by
      dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
    have hcap_bv_ne : BitVec.ofNat 64 finalCap ≠ 0#64 := fun he => by
      have h0 : (BitVec.ofNat 64 finalCap).toNat = 0 := by rw [he]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64] at h0; omega
    simp only [hcap0, ↓reduceIte]
    ipm enter as [pers hctx, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hres]
    ipm ctx unfold [ptsToU64]
    wp_steps
    wp_branch hbr
    · exfalso; simp [hcap_bv_ne] at hbr
    · ipm goal apply by rust_main_dealloc_wp hrs hexit hptr_ne hle_cap hcap_max
      ipm ctx unfold [ptsToU64]
      ipm frame!

/-- Block 52 → Block 56 → Block 5: handles `(splitLines origStdin).any (·.length > MaxLineLen) = true`. -/
private theorem rust_main_line_too_long_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {oldPtr finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (hpl : RustMainPlacement pl) (hpl_err : StderrPlacement pl)
    (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_err : ctx ⊢ StderrCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hab_invs : RustMainAllocaInvs allocaBase)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal)
    (hany : ((splitLines origStdin).any (fun l => decide (l.length > MaxLineLen))) = true) :
    (ctx ∗
      ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
      ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (allocaBase 0 + 24#64) 96 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
        52 [] tailPost := by
  ipm enter as [pers hctx, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hstdin, henv, hout, herrBss, hpanic, hsin, hserr, hih]
  rw [split96_alloca0_head8 (allocaBase 0)]
  ipm have [h24, h32] from hyp h96
  wp_steps
  ipm ctx unfold [StdoutCliEnv]
  ipm have [hcap_e, htp_e, htid_e, hlse_e] from hyp henv
  dsimp only [cliRustMainMachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [BitVec.add_zero, hpl.sym_stderr_instance]
  have h24eq : ptsTo (allocaBase 0 + 24#64) .full (leBytes64 (pl.atomAddr stderrInstanceDataAtom.id)) =
      ptsToU64 (allocaBase 0 + 24#64) .full (pl.atomAddr stderrInstanceDataAtom.id) := rfl
  rw [h24eq]
  have herr_ok := stderr_write_all_ro_ok (onExit := onExit) lineTooLongMsgAtom
    (allocaBase 0 + 24#64) tp tid .full dqTp dqTid dqLse lseFlag errInit hpl_err hctx_err hro_long
  ipm have pers herrSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 3 1 herr_ok
  wp_call
  · exact le_callMax_256 m ta rs (Nat.le_refl 256)
  dsimp only [stderrWriteAllRoSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, rfl, by decide, hab_invs.map_al8, hstdout_invs⟩
  ipm intro r0, hCallPost
  ipm have [pure hr0, h24', htp', htid', hlse', herrBss', hserr'] from hyp hCallPost
  wp_branch hbr
  · wp_steps
    wp_jump
    ipm update h24u consuming h24' by
      ptsToU64_to_uninit (allocaBase 0 + 24#64) (pl.atomAddr stderrInstanceDataAtom.id)
    ipm have h96' := combine [h24u, h32]
    rw [← split96_alloca0_head8 (allocaBase 0)]
    have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
    have hpa_ge : Pure.hashbrownNetBudget origStdin.length ≤ physFinal :=
      ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).2
    have hsa_ge : 64 ≤ slotsFinal :=
      ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).2
    ipm have hheap consuming hih by initHeap_to_heap m ta (k := 2) hpa_ge hsa_ge
    have hout_eq : cliFinalOut origStdin = [] := by simp [cliFinalOut, hany]
    have hsc_eq : cliFinalSc origStdin = true := by simp [cliFinalSc, hout_eq]
    have herr_eq : cliFinalErr origStdin = lineTooLongMsgAtom.bytes := by
      simp only [cliFinalErr, hany, ↓reduceIte]; decide
    have hexit_eq : cliExitByte origStdin = 1#8 := by simp [cliExitByte, hany]
    ipm goal apply by rust_main_epilogue_wp hrs (by rw [hexit_eq]; rfl) hvec
    ipm ctx unfold [RustMainExitRes, StdoutCliEnv]
    rw [hout_eq, hsc_eq, herr_eq, List.append_nil]
    ipm frame!
  · exfalso; simp [hr0] at hbr

/-- Inner byte scan (`Block 14` → `Block 11`) of the `line.len() > 4096` pre-scan loop. -/
private theorem rust_main_prescan_byte_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : CallCfg} {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {dq : Dfrac} {rem : List (BitVec 8)} {remPtr origPtr origBodyLen : BitVec 64}
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64)
    {R : SepProp} :
    ∀ (fuel idx : Nat),
      rem.length - idx ≤ fuel →
      (hidx : idx < rem.length) →
      (∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8) →
      (∀ (lineLen done nextRemLen nextRemPtr : BitVec 64),
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            lineLen = BitVec.ofNat 64 k ∧ done = 0#64 ∧
            nextRemLen = BitVec.ofNat 64 (rem.drop (k + 1)).length ∧
            nextRemPtr = remPtr + BitVec.ofNat 64 (k + 1)) ∨
          (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            lineLen = BitVec.ofNat 64 rem.length ∧ done = 1#64)) →
        (ptsTo remPtr dq rem ∗ R) ⊢
          wpBlock onExit cfg cliRustMainLiveIR allocaBase post 11
            [.i64 lineLen, .i64 done, .i64 origPtr, .i64 nextRemLen, .i64 origBodyLen, .i64 nextRemPtr]
            tailPost) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        wpBlock onExit cfg cliRustMainLiveIR allocaBase post 14
          [.i64 remPtr, .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 rem.length),
           .i64 origPtr, .i64 origBodyLen] tailPost
  | 0, idx, hfuel, hidx, _, _ => by exfalso; omega
  | fuel + 1, idx, hfuel, hidx, hno, hk => by
    ipm enter as [hrem, hR]
    ipm have [hbyte, hback] consuming hrem by ptsTo_byte_ro idx hidx
    wp_steps
    ipm have hrem from hyp hback with [hyp hbyte]
    wp_branch hbr
    · -- Found `0x0a` at `idx` → Block 17 → Block 11
      have hnl : rem[idx]'hidx = 0x0a#8 := by
        rw [conditionHolds_EQ_subPState, beq_iff_eq] at hbr
        exact (zext32_eq_0a_iff _).mp hbr
      wp_steps
      wp_jump
      have hsplit := splitOnByte_of_first_sep hidx hnl hno
      have hrem_len :
          ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 rem.length =
            BitVec.ofNat 64 (rem.drop (idx + 1)).length := by
        rw [List.length_drop, not_add_ofNat_eq_sub hidx hlt64]
      ipm goal apply by hk (BitVec.ofNat 64 idx) 0#64 _ (remPtr + BitVec.ofNat 64 (idx + 1))
        (Or.inl ⟨idx, hidx, hsplit, rfl, rfl, hrem_len, rfl⟩)
      ipm frame!
    · -- Not `0x0a` at `idx` → Block 15
      have hne : rem[idx]'hidx ≠ 0x0a#8 := by
        rw [conditionHolds_EQ_subPState] at hbr
        intro heq; simp [heq] at hbr
      have hno' : ∀ j (hj : j < idx + 1), rem[j]'(by omega) ≠ 0x0a#8 := by
        intro j hj
        by_cases hje : j = idx
        · subst hje; exact hne
        · exact hno j (by omega)
      have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        rw [← BitVec.ofNat_add]
      wp_steps
      wp_branch hne_end
      · -- `idx + 1 ≠ rem.length` → loop back to Block 14
        rw [conditionHolds_NE_subPState, bne_iff_ne] at hne_end
        have hlt_next : idx + 1 < rem.length := by
          apply Classical.byContradiction; intro hge
          have heq : idx + 1 = rem.length := by omega
          apply hne_end
          rw [hidx1, heq]
        rw [hidx1]
        ipm goal apply by rust_main_prescan_byte_loop_wp hbnd hlt64 fuel (idx + 1) (by omega) hlt_next hno' hk
        ipm frame!
      · -- `idx + 1 = rem.length` → Block 16 → Block 11 (`done = 1`)
        rw [conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne_end
        have heq_len : idx + 1 = rem.length := by
          have ht := congrArg BitVec.toNat (by simpa [hidx1] using hne_end :
            BitVec.ofNat 64 rem.length = BitVec.ofNat 64 (idx + 1))
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          omega
        have hsplit : Pure.splitOnByte 0x0a#8 rem = [rem] :=
          splitOnByte_of_no_sep fun j hj => hno' j (by omega)
        wp_steps
        wp_jump
        ipm goal apply by hk (BitVec.ofNat 64 rem.length) 1#64 _ _ (Or.inr ⟨hsplit, rfl, rfl⟩)
        ipm frame!

/-- Outer pre-scan loop (`Block 12` → `Block 19` on pass, `Block 52` on fail). -/
private theorem rust_main_prescan_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : CallCfg} {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {dq : Dfrac} {origPtr origBodyLen : BitVec 64} :
    ∀ (fuel : Nat) (rem : List (BitVec 8)) (remPtr : BitVec 64) (R : SepProp),
      rem.length < fuel →
      remPtr.toNat + rem.length ≤ 2 ^ 64 →
      rem.length < 2 ^ 64 →
      (((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = false →
        (ptsTo remPtr dq rem ∗ R) ⊢
          wpBlock onExit cfg cliRustMainLiveIR allocaBase post 19
            [.i64 origPtr, .i64 origBodyLen] tailPost) →
      (((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true →
        (ptsTo remPtr dq rem ∗ R) ⊢
          wpBlock onExit cfg cliRustMainLiveIR allocaBase post 52 [] tailPost) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        wpBlock onExit cfg cliRustMainLiveIR allocaBase post 12
          [.i64 0#64, .i64 origPtr, .i64 (BitVec.ofNat 64 rem.length), .i64 origBodyLen, .i64 remPtr]
          tailPost
  | 0, _, _, _, hfuel, _, _, _, _ => by exfalso; omega
  | fuel + 1, rem, remPtr, R, hfuel, hbnd, hlt64, hpass, hfail => by
    ipm enter as [hrem, hR]
    wp_steps
    wp_branch hdone
    · exfalso; simp at hdone
    · wp_steps
      wp_branch hempty
      · -- `rem.length = 0`: Block 10 → Block 11 → Block 12 (`done = 1`) → Block 19
        have hlen0 : rem.length = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; exact ht
        rcases List.eq_nil_of_length_eq_zero hlen0 with rfl
        wp_steps
        wp_jump
        wp_steps
        wp_branch hhi
        · exfalso; simp [conditionHolds_HI_subPState] at hhi
        · wp_steps
          wp_branch hdone2
          · ipm goal apply by hpass (by decide)
            ipm frame!
          · exfalso; simp at hdone2
      · -- `rem.length > 0`: Block 14 → Block 11
        have hpos : 0 < rem.length := by
          apply Classical.byContradiction; intro hle0
          have hz : rem.length = 0 := by omega
          simp [hz] at hempty
        have hbl := rust_main_prescan_byte_loop_wp (onExit := onExit) (cfg := cfg)
          (allocaBase := allocaBase) (post := post) (tailPost := tailPost) (dq := dq)
          (origPtr := origPtr) (origBodyLen := origBodyLen) (R := R)
          hbnd hlt64 rem.length 0 (by omega) hpos (fun _ hj => by omega)
          (fun lineLen done nextRemLen nextRemPtr hres => by
            rcases hres with ⟨k, hk_lt, hsplit, rfl, rfl, rfl, rfl⟩ | ⟨hsplit, rfl, rfl⟩
            · -- Found newline at `k`: check `k > 4096`
              ipm enter as [hrem, hR]
              wp_steps
              wp_branch hhi
              · have hk_gt : 4096 < k := by
                  simp only [conditionHolds_HI_subPState, decide_eq_true_eq,
                    BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hhi
                  omega
                have hany_true :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true := by
                  rw [hsplit, List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt)]
                  simp [hk_gt]
                ipm goal apply by hfail hany_true; ipm frame!
              · have hk_le : k ≤ 4096 := by
                  simp only [conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.not_lt,
                    BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hhi
                  omega
                have hany_rec :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) =
                      ((Pure.splitOnByte 0x0a#8 (rem.drop (k + 1))).any (fun l => decide (l.length > 4096))) := by
                  rw [hsplit, List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt)]
                  simp [show ¬ (4096 < k) by omega]
                have hpts_split : ptsTo remPtr dq rem =
                    (ptsTo remPtr dq (rem.take (k + 1)) ∗
                      ptsTo (remPtr + BitVec.ofNat 64 (k + 1)) dq (rem.drop (k + 1))) := by
                  have htake_len : (rem.take (k + 1)).length = k + 1 :=
                    List.length_take_of_le (Nat.succ_le_of_lt hk_lt)
                  conv => lhs; rw [← List.take_append_drop (k + 1) rem]
                  rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
                have hbnd_drop :
                    (remPtr + BitVec.ofNat 64 (k + 1)).toNat + (rem.drop (k + 1)).length ≤ 2 ^ 64 := by
                  rw [List.length_drop]
                  by_cases hlt_w : remPtr.toNat + (k + 1) < 2 ^ 64
                  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt hlt_w]; omega
                  · have hzero : rem.length - (k + 1) = 0 := by omega
                    rw [hzero]; have := (remPtr + BitVec.ofNat 64 (k + 1)).isLt; omega
                rw [hpts_split]
                ipm have [hpfx, hdrop] from hyp hrem
                ipm goal apply by rust_main_prescan_loop_wp (onExit := onExit) (cfg := cfg)
                  (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
                  (dq := dq) (origPtr := origPtr) (origBodyLen := origBodyLen)
                  fuel (rem.drop (k + 1))
                  (remPtr + BitVec.ofNat 64 (k + 1)) (ptsTo remPtr dq (rem.take (k + 1)) ∗ R)
                  (by rw [List.length_drop]; omega) hbnd_drop (by rw [List.length_drop]; omega)
                  (fun hf => by
                    ipm enter as [hdrop', [hpfx', hR']]
                    ipm goal apply by hpass (by rw [hany_rec]; exact hf)
                    rw [hpts_split]; ipm frame!)
                  (fun ht => by
                    ipm enter as [hdrop', [hpfx', hR']]
                    ipm goal apply by hfail (by rw [hany_rec]; exact ht)
                    rw [hpts_split]; ipm frame!)
                ipm frame!
            · -- No newline in `rem` (`done = 1`): check `rem.length > 4096`
              ipm enter as [hrem, hR]
              wp_steps
              wp_branch hhi
              · have hk_gt : 4096 < rem.length := by
                  simp only [conditionHolds_HI_subPState, decide_eq_true_eq,
                    BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hhi
                  omega
                have hany_true :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true := by
                  rw [hsplit, List.any_cons, List.any_nil]; simp [hk_gt]
                ipm goal apply by hfail hany_true; ipm frame!
              · have hk_le : rem.length ≤ 4096 := by
                  simp only [conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.not_lt,
                    BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hhi
                  omega
                have hany_false :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = false := by
                  rw [hsplit, List.any_cons, List.any_nil]; simp [show ¬ (4096 < rem.length) by omega]
                wp_steps
                wp_branch hdone2
                · ipm goal apply by hpass hany_false; ipm frame!
                · exfalso; simp at hdone2)
        ipm goal apply by hbl
        ipm frame!

/-! ## 3. Command Byte Scanner (`Blocks 22..27`), 9 Command Arms, & Single-Line Dispatch (`Block 28`) -/

private abbrev blk21Args (pl : LinkPlacement) (nextPtr done nextLen : BitVec 64) : List Val :=
  [.i64 nextPtr, .i64 done, .i64 nextLen,
   .i64 (pl.atomAddr invalidCmdMsgAtom.id),
   .i64 (pl.atomAddr stderrInstanceDataAtom.id),
   .i64 (pl.atomAddr noneLitAtom.id),
   .i64 3#64]

private abbrev RustMainLoopRes {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ab : AllocaId → BitVec 64) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac)
    (lseFlag : BitVec 8) (L : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (sc : Bool) (outInit outAcc errInit errAcc : List (BitVec 8)) : SepProp :=
  U64MapOwn m.Block (ab 0 + 24#64) entries mapM ∗
  ptsToUninit (ab 0 + 56#64) 8 ∗
  ptsToUninit (ab 0 + 64#64) 24 ∗
  ptsToUninit (ab 0 + 88#64) 32 ∗
  ptsToUninit (ab 1) 8 ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
  StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗
  stderrStream (errInit ++ errAcc) ∗
  ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc

private abbrev LoopCont {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (allocaBase : AllocaId → BitVec 64) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (L consumedNext : Nat) (outInit outNext errInit errNext : List (BitVec 8)) (mapNext : CliMap)
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (nextPtr done nextLen : BitVec 64) (ctx R : SepProp) (post tailPost : List Val → SepProp) : Prop :=
  ∀ (entries' : List Pure.BucketEntry) (sc' : Bool),
    CliLoopPureInv L consumedNext entries' mapNext outNext sc' →
    (ctx ∗ ptsTo linePtr dqLine line ∗
      RustMainLoopRes pl m ta allocaBase tp tid dqCap dqTp dqTid dqLse lseFlag L
        entries' mapNext sc' outInit outNext errInit errNext ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost

/-- Inner byte scan (`Block 23` → `Block 28`) of the command loop. -/
private theorem rust_main_cmd_byte_loop_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : CallCfg} {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {dq : Dfrac} {rem : List (BitVec 8)} {remPtr : BitVec 64}
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64)
    {R : SepProp} :
    ∀ (fuel idx : Nat),
      rem.length - idx ≤ fuel →
      (hidx : idx < rem.length) →
      (∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8) →
      (∀ (lineLen nextPtr done nextLen : BitVec 64),
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            lineLen = BitVec.ofNat 64 k ∧ done = 0#64 ∧
            nextPtr = remPtr + BitVec.ofNat 64 (k + 1) ∧
            nextLen = BitVec.ofNat 64 (rem.drop (k + 1)).length) ∨
          (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            lineLen = BitVec.ofNat 64 rem.length ∧ done = 1#64)) →
        (ptsTo remPtr dq rem ∗ R) ⊢
          wpBlock onExit cfg cliRustMainLiveIR allocaBase post 28
            [.i64 remPtr, .i64 lineLen,
             .i64 (pl.atomAddr invalidCmdMsgAtom.id),
             .i64 (pl.atomAddr stderrInstanceDataAtom.id),
             .i64 nextPtr, .i64 done,
             .i64 (pl.atomAddr noneLitAtom.id),
             .i64 nextLen, .i64 3#64] tailPost) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        wpBlock onExit cfg cliRustMainLiveIR allocaBase post 23
          [.i64 remPtr, .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 rem.length),
           .i64 (pl.atomAddr invalidCmdMsgAtom.id),
           .i64 (pl.atomAddr stderrInstanceDataAtom.id),
           .i64 (pl.atomAddr noneLitAtom.id),
           .i64 3#64] tailPost
  | 0, idx, hfuel, hidx, _, _ => by exfalso; omega
  | fuel + 1, idx, hfuel, hidx, hno, hk => by
    ipm enter as [hrem, hR]
    ipm have [hbyte, hback] consuming hrem by ptsTo_byte_ro idx hidx
    wp_steps
    ipm have hrem from hyp hback with [hyp hbyte]
    wp_branch hbr
    · -- Found `0x0a` at `idx` → Block 27 → Block 28
      have hnl : rem[idx]'hidx = 0x0a#8 := by
        rw [conditionHolds_EQ_subPState, beq_iff_eq] at hbr
        exact (zext32_eq_0a_iff _).mp hbr
      wp_steps
      wp_jump
      have hsplit := splitOnByte_of_first_sep hidx hnl hno
      have hrem_len :
          ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 rem.length =
            BitVec.ofNat 64 (rem.drop (idx + 1)).length := by
        rw [List.length_drop, not_add_ofNat_eq_sub hidx hlt64]
      ipm goal apply by hk (BitVec.ofNat 64 idx) (remPtr + BitVec.ofNat 64 (idx + 1)) 0#64 _
        (Or.inl ⟨idx, hidx, hsplit, rfl, rfl, rfl, hrem_len⟩)
      ipm frame!
    · -- Not `0x0a` at `idx` → Block 24
      have hne : rem[idx]'hidx ≠ 0x0a#8 := by
        rw [conditionHolds_EQ_subPState] at hbr
        intro heq; simp [heq] at hbr
      have hno' : ∀ j (hj : j < idx + 1), rem[j]'(by omega) ≠ 0x0a#8 := by
        intro j hj
        by_cases hje : j = idx
        · subst hje; exact hne
        · exact hno j (by omega)
      have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        rw [← BitVec.ofNat_add]
      wp_steps
      wp_branch hne_end
      · rw [conditionHolds_NE_subPState, bne_iff_ne] at hne_end
        have hlt_next : idx + 1 < rem.length := by
          apply Classical.byContradiction; intro hge
          have heq : idx + 1 = rem.length := by omega
          apply hne_end; rw [hidx1, heq]
        rw [hidx1]
        ipm goal apply by rust_main_cmd_byte_loop_wp (pl := pl) hbnd hlt64 fuel (idx + 1) (by omega) hlt_next hno' hk
        ipm frame!
      · rw [conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne_end
        have heq_len : idx + 1 = rem.length := by
          have ht := congrArg BitVec.toNat (by simpa [hidx1] using hne_end :
            BitVec.ofNat 64 rem.length = BitVec.ofNat 64 (idx + 1))
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          omega
        have hsplit : Pure.splitOnByte 0x0a#8 rem = [rem] :=
          splitOnByte_of_no_sep fun j hj => hno' j (by omega)
        wp_steps
        wp_jump
        ipm goal apply by hk (BitVec.ofNat 64 rem.length) remPtr 1#64 _ (Or.inr ⟨hsplit, rfl, rfl⟩)
        ipm frame!

/-- Command scanner entry (`Block 22` → `Block 28`). -/
private theorem rust_main_cmd_scan_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : CallCfg} {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {dq : Dfrac} {rem : List (BitVec 8)} {remPtr : BitVec 64}
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64)
    {R : SepProp}
    (hk : ∀ (lineLen nextPtr done nextLen : BitVec 64),
      ((∃ k : Nat, k < rem.length ∧
          Pure.splitOnByte 0x0a#8 rem =
            rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
          lineLen = BitVec.ofNat 64 k ∧ done = 0#64 ∧
          nextPtr = remPtr + BitVec.ofNat 64 (k + 1) ∧
          nextLen = BitVec.ofNat 64 (rem.drop (k + 1)).length) ∨
        (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
          lineLen = BitVec.ofNat 64 rem.length ∧ done = 1#64)) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        wpBlock onExit cfg cliRustMainLiveIR allocaBase post 28
          [.i64 remPtr, .i64 lineLen,
           .i64 (pl.atomAddr invalidCmdMsgAtom.id),
           .i64 (pl.atomAddr stderrInstanceDataAtom.id),
           .i64 nextPtr, .i64 done,
           .i64 (pl.atomAddr noneLitAtom.id),
           .i64 nextLen, .i64 3#64] tailPost) :
    (ptsTo remPtr dq rem ∗ R) ⊢
      wpBlock onExit cfg cliRustMainLiveIR allocaBase post 22
        [.i64 (BitVec.ofNat 64 rem.length), .i64 remPtr,
         .i64 (pl.atomAddr invalidCmdMsgAtom.id),
         .i64 (pl.atomAddr stderrInstanceDataAtom.id),
         .i64 (pl.atomAddr noneLitAtom.id),
         .i64 3#64] tailPost := by
  ipm enter as [hrem, hR]
  wp_steps
  wp_branch hempty
  · have hlen0 : rem.length = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; exact ht
    rcases List.eq_nil_of_length_eq_zero hlen0 with rfl
    wp_steps
    wp_jump
    ipm goal apply by hk 0#64 remPtr 1#64 0#64 (Or.inr ⟨rfl, rfl, rfl⟩)
    ipm frame!
  · have hpos : 0 < rem.length := by
      apply Classical.byContradiction; intro hle0
      have hz : rem.length = 0 := by omega
      simp [hz] at hempty
    ipm goal apply by rust_main_cmd_byte_loop_wp (pl := pl) hbnd hlt64 rem.length 0 (by omega) hpos
      (fun _ hj => by omega) hk
    ipm frame!

section CmdArms

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
  {rs : RustStdIface onExit pl m}
  {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse : Dfrac} {lseFlag : BitVec 8}
  {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}

/-- Shared `print_u64` tail (`Block 45` → `Block 21`) used by `get` (`Some v`) and `len`. -/
private theorem rust_main_print_u64_wp [SepPersistent ctx]
    {net live cnt : Nat} {sc : Bool} {outPre : List (BitVec 8)}
    {v nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hk : (ctx ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outPre ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
        ta.Pool net live cnt false ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outPre ∗ ta.Pool net live cnt sc ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 45
        (.i64 v :: blk21Args pl nextPtr done nextLen) tailPost := by
  ipm enter as [pers hctx, henv, houtOwn, hpool, hR]
  wp_steps
  have hp_ok := hpl_cli.sym_print_u64 ▸
    print_u64_sym_ok m ta rs v tp tid dqCap dqTp dqTid dqLse lseFlag
      net live cnt sc outPre hpl_cli hctx_cli hrs
  ipm have pers hpSpec borrowing hctx by
    fnSpecAt_addr_eq (addr' := pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64AtomId + 0#64)
      (by rw [BitVec.add_zero]; rfl) (fnSpecAt_of_abiCallOk_c 1 0 hp_ok)
  wp_call
  · exact le_callMax_print m ta rs (Nat.le_refl _)
  dsimp only [printU64CliSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, hstdout_invs⟩
  ipm intro hCallPost
  ipm have [henv', houtOwn', hpool'] from hyp hCallPost
  wp_jump
  ipm goal apply by hk
  ipm frame!

/-- `insert k v` arm (`Block 46` → `Block 21`). -/
private theorem rust_main_cmd_insert_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k v nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hcmd : Pure.parseCliCommand line = some (.insert k v))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : ∀ entries', CliLoopPureInv L (consumed + (line.length + 1)) entries' (cliMapInsert k v mapM) outAcc sc →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries' (cliMapInsert k v mapM) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries') (liveTableCount entries') sc ∗
        ptsToUninit (allocaBase 0 + 72#64) 8 ∗ ptsToUninit (allocaBase 0 + 80#64) 8 ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (allocaBase 0 + 72#64) .full k ∗ ptsToU64 (allocaBase 0 + 80#64) .full v ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 46 (blk21Args pl nextPtr done nextLen) tailPost := by
  ipm enter as [pers hctx, hmap, hpool, hkSlot, hvSlot, hR]
  ipm have pure hmapInvs borrowing hmap by u64MapOwn_invs_entails
  rcases hmapInvs with ⟨gl, items, hst, href⟩
  have hb_ok := insertBudgetOk_of_loopInv k hinv hcons hmax hst href
  ipm ctx unfold [ptsToU64]
  wp_steps
  rw [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  have h80 : allocaBase 0 + 80#64 = (allocaBase 0 + 72#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [h80]
  ipm goal apply by VDec.V2.wpOps_loadPair64 (length_leBytes64 k) (length_leBytes64 v)
  ipm frame [hkSlot, hvSlot]
  ipm intro [hkSlot, hvSlot]
  rw [← h80]
  simp only [AtomSep.Pure.word64OfBytesLE_leBytes64]
  wp_steps
  have hins_ok := ops.insert_ok (allocaBase 0 + 24#64) k v entries mapM
    (Pure.hashbrownNetBudget L) (liveTableCost entries) sc
  ipm have pers hinsSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 3 2 hins_ok
  wp_call
  · exact le_callMax_ops m ta rs (Nat.le_refl _)
  dsimp only [hbInsertSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, rfl, rfl, hb_ok⟩
  ipm intro r0, r1, hCallPost
  ipm have ⟨entries', [pure hpost, hmap', hpool']⟩ from hyp hCallPost
  rcases hpost with ⟨hdel', hlive', _⟩
  rw [Nat.sub_self, Nat.zero_add] at hlive' ⊢
  wp_jump
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (allocaBase 0 + 72#64) k
  ipm update hvU consuming hvSlot by ptsToU64_to_uninit (allocaBase 0 + 80#64) v
  ipm goal apply by hk entries'
    ⟨by rw [← pure_assocInsert_eq]; exact Pure.nodup_keys_assocInsert hinv.nodup, hlive',
     by rw [← pure_assocInsert_eq]; exact Pure.weightInv_step_insert hinv.weight hcmd hdel',
     hinv.sc_eq⟩
  ipm frame!

/-- `remove k` arm (`Block 20` → `Block 21`). -/
private theorem rust_main_cmd_remove_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hcmd : Pure.parseCliCommand line = some (.remove k))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', entries'.length = entries.length →
      CliLoopPureInv L (consumed + (line.length + 1)) entries' (cliMapErase k mapM) outAcc sc →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries' (cliMapErase k mapM) ∗
        ptsToUninit (allocaBase 0 + 72#64) 8 ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
      ptsToU64 (allocaBase 0 + 72#64) .full k ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 20 (blk21Args pl nextPtr done nextLen) tailPost := by
  ipm enter as [pers hctx, hmap, hkSlot, hR]
  ipm ctx unfold [ptsToU64]
  wp_steps
  rw [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  wp_steps
  have hrem_ok := ops.remove_ok (allocaBase 0 + 24#64) k entries mapM
  ipm have pers hremSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 2 2 hrem_ok
  wp_call
  dsimp only [hbRemoveSpec]
  ipm frame!
  ipm intro r0, r1, hCallPost
  ipm have ⟨entries', [pure hpost, hmap']⟩ from hyp hCallPost
  rcases hpost with ⟨hlen', hdel', _⟩
  wp_jump
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (allocaBase 0 + 72#64) k
  ipm goal apply by hk entries' hlen'
    ⟨by rw [← pure_assocErase_eq]; exact Pure.nodup_keys_assocErase hinv.nodup,
     by rw [liveTableCost_of_length_eq hlen']; exact hinv.live,
     by rw [← pure_assocErase_eq]; rw [← pure_assocLookup_eq] at hdel'
        exact Pure.weightInv_step_remove hinv.nodup hinv.weight hcmd hdel',
     hinv.sc_eq⟩
  ipm frame!

/-- `get k` arm (`Block 40` → `Block 49` or `Block 41` → `Block 45` → `Block 21`). -/
private theorem rust_main_cmd_get_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM)) false →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM))) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗
        ptsToUninit (allocaBase 0 + 72#64) 8 ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (allocaBase 0 + 72#64) .full k ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 40
        [.i64 (pl.atomAddr noneLitAtom.id), .i64 nextPtr, .i64 done, .i64 nextLen,
         .i64 (pl.atomAddr invalidCmdMsgAtom.id), .i64 (pl.atomAddr stderrInstanceDataAtom.id),
         .i64 3#64] tailPost := by
  ipm enter as [pers hctx, hmap, henv, houtOwn, hpool, hkSlot, hR]
  ipm ctx unfold [ptsToU64]
  wp_steps
  rw [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  wp_steps
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (allocaBase 0 + 72#64) k
  have hget_ok := ops.get_ok (allocaBase 0 + 24#64) k entries mapM
  ipm have pers hgetSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 2 2 hget_ok
  wp_call
  dsimp only [hbGetSpec]
  ipm frame!
  ipm intro r0, r1, hCallPost
  ipm have [pure hget, hmap'] from hyp hCallPost
  cases hlk : cliMapLookup k mapM with
  | none =>
    rw [hlk] at hget
    wp_branch hbr
    · wp_steps
      have hro_none : ctx ⊢ RODataAtomLoaded noneLitAtom pl :=
        Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
      have hnone_ok := stdio_print_none_cli_ok m ta rs tp tid dqCap dqTp dqTid dqLse lseFlag
        (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc
        (outInit ++ outAcc) hro_none hrs (hfwd (outInit ++ outAcc))
      ipm have pers hnoneSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 2 0 hnone_ok
      wp_call
      · exact le_callMax_print m ta rs (Nat.le_add_left _ _)
      dsimp only [stdioPrintLitCliSpec]
      ipm frame!
      ipm goal split
      · exact ⟨rfl, by decide, hstdout_invs⟩
      ipm intro hCallPost
      ipm have [henv', houtOwn', hpool'] from hyp hCallPost
      wp_jump
      have hout_eq : outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM) =
          outAcc ++ bytesOfString "none\n" := by rw [pure_assocLookup_eq, hlk]; rfl
      ipm goal apply by hk ⟨hinv.nodup, hinv.live,
        Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
        by rw [hout_eq]; exact (isEmpty_append_nonempty none_lit_ne_nil).symm⟩
      rw [hout_eq, List.append_assoc]
      ipm frame!
    · exfalso; simp [hget] at hbr
  | some v =>
    rw [hlk] at hget
    rcases hget with ⟨hr0, hr1⟩
    wp_branch hbr
    · exfalso; simp [hr0] at hbr
    · wp_steps
      wp_jump
      rw [hr1]
      have hout_eq : outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM) =
          outAcc ++ (formatDecimalNat v.toNat ++ bytesOfString "\n") := by
        rw [pure_assocLookup_eq, hlk]; rfl
      ipm goal apply by rust_main_print_u64_wp
        (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
        (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
        (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
        (sc := sc) (outPre := outInit ++ outAcc) (v := v) (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
        (R := U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
          ptsToUninit (allocaBase 0 + 72#64) 8 ∗ R)
        hpl_cli hctx_cli hrs hstdout_invs (by
          ipm enter as [pers hc, he, ho, hp, [hm, hku, hR']]
          ipm goal apply by hk ⟨hinv.nodup, hinv.live,
            Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
            by rw [hout_eq]; exact (isEmpty_append_nonempty (formatDecimal_nl_ne_nil v.toNat)).symm⟩
          rw [hout_eq, List.append_assoc]
          ipm frame!)
      ipm frame!

/-- `contains k` arm (`Block 43` → `Block 21`). -/
private theorem rust_main_cmd_contains_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome) false →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome)) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗
        ptsToUninit (allocaBase 0 + 72#64) 8 ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (allocaBase 0 + 72#64) .full k ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 43 (blk21Args pl nextPtr done nextLen) tailPost := by
  ipm enter as [pers hctx, hmap, henv, houtOwn, hpool, hkSlot, hR]
  ipm ctx unfold [ptsToU64]
  wp_steps
  rw [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  wp_steps
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (allocaBase 0 + 72#64) k
  have hc_ok := ops.contains_key_ok (allocaBase 0 + 24#64) k entries mapM
  ipm have pers hcSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 2 1 hc_ok
  wp_call
  dsimp only [hbContainsKeySpec]
  ipm frame!
  ipm intro r0, hCallPost
  ipm have [pure hr0, hmap'] from hyp hCallPost
  have hb_ok := hpl_cli.sym_print_bool ▸
    print_bool_sym_ok m ta rs (cliMapLookup k mapM).isSome tp tid dqCap dqTp dqTid dqLse lseFlag
      (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc
      (outInit ++ outAcc) hpl_cli hctx_cli hrs (hfwd (outInit ++ outAcc))
  ipm have pers hbSpec borrowing hctx by
    fnSpecAt_addr_eq (addr' := pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli10print_boolAtomId + 0#64)
      (by rw [BitVec.add_zero]; rfl) (fnSpecAt_of_abiCallOk_c 1 0 hb_ok)
  wp_call
  · exact le_callMax_print m ta rs (Nat.le_add_left _ _)
  dsimp only [printBoolCliSpec]
  ipm frame!
  ipm goal split
  · exact ⟨hr0, hstdout_invs⟩
  ipm intro hCallPost
  ipm have [henv', houtOwn', hpool'] from hyp hCallPost
  wp_jump
  ipm goal apply by hk ⟨hinv.nodup, hinv.live,
    Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
    (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩
  rw [pure_assocLookup_eq, List.append_assoc]
  ipm frame!

/-- `with_capacity cap` arm (`Block 48` → `Block 21`). -/
private theorem rust_main_cmd_with_cap_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {cap nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hab_invs : RustMainAllocaInvs allocaBase)
    (hcmd : Pure.parseCliCommand line = some (.withCapacity cap))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', CliLoopPureInv L (consumed + (line.length + 1)) entries' [] outAcc sc →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries' [] ∗
        ptsToUninit (allocaBase 0 + 88#64) 32 ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries') (liveTableCount entries') sc ∗
        ptsToUninit (allocaBase 0 + 72#64) 8 ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
      ptsToUninit (allocaBase 0 + 88#64) 32 ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (allocaBase 0 + 72#64) .full cap ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 48 (blk21Args pl nextPtr done nextLen) tailPost := by
  have hcap_le := parseCliCommand_withCapacity_le hcmd
  have hnew_live :
      liveTableCost (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty) ≤
        Pure.hashbrownNetBudget L := by
    rw [liveTableCost_eq_pure]; exact Pure.withCapacity_cost_le_netBudget hcap_le L
  ipm enter as [pers hctx, hmap, h88, hpool, hcapSlot, hR]
  ipm have ⟨h, [pure hinvMap, hq0, hq1, hback]⟩ consuming hmap by u64MapOwn_open_hdrQ
  rcases hinvMap with ⟨hst, href⟩
  ipm ctx unfold [ptsToU64]
  wp_steps
  ipm goal apply by VDec.V2.wpOps_loadPairQ (length_leBytes128 (rawMapHdrQ0 h)) (length_leBytes128 (rawMapHdrQ1 h))
  have h40 : (allocaBase 0 + 24#64) + 16#64 = allocaBase 0 + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, List.getD, List.getElem?_cons_zero, Option.getD]
  rw [h40]
  ipm frame [hq0, hq1]
  ipm intro [hq0, hq1]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  wp_steps
  simp only [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  wp_steps
  simp only [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  wp_steps
  ipm update h24u consuming [hq0, hq1] by
    hdrQ_to_uninit_off (allocaBase 0) 24 (rawMapHdrQ0 h) (rawMapHdrQ1 h)
  ipm update hcapU consuming hcapSlot by ptsToU64_to_uninit (allocaBase 0 + 72#64) cap
  have hdrop_ok := drop_ok_hdrQ ops 88 h entries mapM
    (Pure.hashbrownNetBudget L) (liveTableCost entries) sc
    hab_invs.tmp_ne hab_invs.tmp_al8 hab_invs.tmp_bnd hst href
  ipm have pers hdropSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 1 0 hdrop_ok
  wp_call
  · exact le_callMax_ops m ta rs (Nat.add_le_add (by decide : 64 ≤ 256) (Nat.le_max_right _ _))
  dsimp only [hbDropHdrQSpec]
  have h104_drop : (allocaBase 0 + 88#64) + 16#64 = allocaBase 0 + 104#64 := by rw [BitVec.add_assoc]; rfl
  try rw [h104_drop]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, Nat.le_refl _, hinv.live⟩
  ipm intro hCallPost
  ipm have [h88u, hpool0] from hyp hCallPost
  rw [Nat.sub_self]
  wp_steps
  have hwc_ok := ops.with_capacity_ok (allocaBase 0 + 88#64) cap (Pure.hashbrownNetBudget L) 0 sc
  ipm have pers hwcSpec borrowing hctx by fnSpecAt_of_abiCallOk_sret 1 hwc_ok
  wp_call
  · exact le_callMax_ops m ta rs (Nat.add_le_add (by decide : 128 ≤ 256) (Nat.le_max_left _ _))
  dsimp only [hbWithCapacitySpec]
  ipm goal split left [h88u, hpool0]
  · ipm goal split
    · exact ⟨rfl, rfl, hcap_le, hab_invs.tmp_ne, hab_invs.tmp_al8, hab_invs.tmp_bnd,
        by rw [Nat.zero_add]; exact hnew_live⟩
    · ipm frame!
  · ipm intro [htmpMap', hpool']
    rw [Nat.zero_add]
    ipm have ⟨h', [pure hinvMap', hq0', hq1', hback']⟩ consuming htmpMap' by u64MapOwn_open_hdrQ
    rcases hinvMap' with ⟨hst', href'⟩
    wp_steps
    simp only [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
    ipm goal apply by VDec.V2.wpOps_loadPairQ (length_leBytes128 (rawMapHdrQ0 h')) (length_leBytes128 (rawMapHdrQ1 h'))
    have h104 : (allocaBase 0 + 88#64) + 16#64 = allocaBase 0 + 104#64 := by
      rw [BitVec.add_assoc]; rfl
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, List.getD, List.getElem?_cons_zero, Option.getD]
    rw [h104]
    ipm frame [hq0', hq1']
    ipm intro [hq0', hq1']
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    wp_steps
    wp_jump
    ipm update h88u' consuming [hq0', hq1'] by
      hdrQ_to_uninit_off (allocaBase 0) 88 (rawMapHdrQ0 h') (rawMapHdrQ1 h')
    ipm goal apply by hk _ ⟨List.nodup_nil, hnew_live,
      by rw [Pure.countP_isDeleted_replicate_empty]; exact Pure.weightInv_step_withCapacity consumed line.length,
      hinv.sc_eq⟩
    ipm frame
    try rw [h40]
    ipm goal apply by pack_u64MapOwn_hdrQ_off (block := m.Block) (off := 24) h'
      hab_invs.map_ne hab_invs.map_al8 hab_invs.map_bnd hst' href'
    ipm frame!

/-- `len` arm (`Block 44` → `Block 45` → `Block 21`). -/
private theorem rust_main_cmd_len_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n") false →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n")) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 44 (blk21Args pl nextPtr done nextLen) tailPost := by
  ipm enter as [pers hctx, hmap, henv, houtOwn, hpool, hR]
  wp_steps
  have hlen_ok := ops.len_ok (allocaBase 0 + 24#64) entries mapM
  ipm have pers hlenSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 1 1 hlen_ok
  wp_call
  dsimp only [hbLenSpec]
  ipm frame!
  ipm intro r0, hCallPost
  ipm have [pure hr0, hmap'] from hyp hCallPost
  wp_jump
  rw [hr0]
  have hout_eq : outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n" =
      outAcc ++ (formatDecimalNat (BitVec.ofNat 64 mapM.length).toNat ++ bytesOfString "\n") := by
    rw [map_length_toNat_of_inv hinv hcons hmax, List.append_assoc]
  ipm goal apply by rust_main_print_u64_wp
    (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
    (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
    (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
    (sc := sc) (outPre := outInit ++ outAcc) (v := BitVec.ofNat 64 mapM.length)
    (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
    (R := U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗ R)
    hpl_cli hctx_cli hrs hstdout_invs (by
      ipm enter as [pers hc, he, ho, hp, [hm, hR']]
      ipm goal apply by hk ⟨hinv.nodup, hinv.live,
        Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
        by rw [hout_eq]; exact (isEmpty_append_nonempty (formatDecimal_nl_ne_nil _)).symm⟩
      rw [hout_eq, List.append_assoc]
      ipm frame!)
  ipm frame!

/-- `is_empty` arm (`Block 32` → `Block 21`). -/
private theorem rust_main_cmd_is_empty_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatBoolOut mapM.isEmpty) false →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatBoolOut mapM.isEmpty)) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 32 (blk21Args pl nextPtr done nextLen) tailPost := by
  ipm enter as [pers hctx, hmap, henv, houtOwn, hpool, hR]
  wp_steps
  have he_ok := ops.is_empty_ok (allocaBase 0 + 24#64) entries mapM
  ipm have pers heSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 1 1 he_ok
  wp_call
  dsimp only [hbIsEmptySpec]
  ipm frame!
  ipm intro r0, hCallPost
  ipm have [pure hr0, hmap'] from hyp hCallPost
  have hb_ok := hpl_cli.sym_print_bool ▸
    print_bool_sym_ok m ta rs mapM.isEmpty tp tid dqCap dqTp dqTid dqLse lseFlag
      (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc
      (outInit ++ outAcc) hpl_cli hctx_cli hrs (hfwd (outInit ++ outAcc))
  ipm have pers hbSpec borrowing hctx by
    fnSpecAt_addr_eq (addr' := pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli10print_boolAtomId + 0#64)
      (by rw [BitVec.add_zero]; rfl) (fnSpecAt_of_abiCallOk_c 1 0 hb_ok)
  wp_call
  · exact le_callMax_print m ta rs (Nat.le_add_left _ _)
  dsimp only [printBoolCliSpec]
  ipm frame!
  ipm goal split
  · exact ⟨hr0, hstdout_invs⟩
  ipm intro hCallPost
  ipm have [henv', houtOwn', hpool'] from hyp hCallPost
  wp_jump
  ipm goal apply by hk ⟨hinv.nodup, hinv.live,
    Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
    (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩
  rw [List.append_assoc]
  ipm frame!

/-- `clear` arm (`Block 47` → `Block 21`). -/
private theorem rust_main_cmd_clear_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', entries'.length = entries.length →
      CliLoopPureInv L (consumed + (line.length + 1)) entries' [] outAcc sc →
      (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries' [] ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 47 (blk21Args pl nextPtr done nextLen) tailPost := by
  ipm enter as [pers hctx, hmap, hR]
  wp_steps
  have hclr_ok := ops.clear_ok (allocaBase 0 + 24#64) entries mapM
  ipm have pers hclrSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 1 0 hclr_ok
  wp_call
  · exact le_callMax_ops m ta rs (Nat.le_trans (by decide : 64 ≤ 256) (Nat.le_add_right _ _))
  dsimp only [hbClearSpec]
  ipm frame!
  ipm intro hCallPost
  ipm have ⟨entries', [pure hclr, hmap']⟩ from hyp hCallPost
  rcases hclr with ⟨hlen', hdel'⟩
  wp_jump
  ipm goal apply by hk entries' hlen' ⟨List.nodup_nil,
    by rw [liveTableCost_of_length_eq hlen']; exact hinv.live,
    Pure.weightInv_step_clear hinv.weight hdel' line.length, hinv.sc_eq⟩
  ipm frame!

/-- Invalid command arm (`Block 35` → `Block 21`). -/
private theorem rust_main_cmd_invalid_wp [SepPersistent ctx]
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc errInit errAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs allocaBase)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM outAcc sc →
      (ctx ∗ ptsToUninit (allocaBase 1) 8 ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        stderrStream (errInit ++ (errAcc ++ bytesOfString "error: invalid command\n")) ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 21 (blk21Args pl nextPtr done nextLen) tailPost) :
    (ctx ∗ ptsToUninit (allocaBase 1) 8 ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream (errInit ++ errAcc) ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 35
        [.i64 (pl.atomAddr invalidCmdMsgAtom.id), .i64 (pl.atomAddr stderrInstanceDataAtom.id),
         .i64 nextPtr, .i64 done, .i64 nextLen, .i64 3#64, .i64 (pl.atomAddr noneLitAtom.id)]
        tailPost := by
  ipm enter as [pers hctx, ha1, henv, herrBss, hserr, hR]
  wp_steps
  ipm ctx unfold [StdoutCliEnv]
  ipm have [hcap_e, htp_e, htid_e, hlse_e] from hyp henv
  have ha1eq : ptsTo (allocaBase 1) .full (leBytes64 (pl.atomAddr stderrInstanceDataAtom.id)) =
      ptsToU64 (allocaBase 1) .full (pl.atomAddr stderrInstanceDataAtom.id) := rfl
  rw [ha1eq]
  have hro_inv : ctx ⊢ RODataAtomLoaded invalidCmdMsgAtom pl :=
    Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
  have herr_ok := stderr_write_all_ro_ok (onExit := onExit) invalidCmdMsgAtom
    (allocaBase 1) tp tid .full dqTp dqTid dqLse lseFlag (errInit ++ errAcc) hpl_err hctx_err hro_inv
  ipm have pers herrSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 3 1 herr_ok
  wp_call
  · exact le_callMax_256 m ta rs (Nat.le_refl 256)
  dsimp only [stderrWriteAllRoSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, rfl, by decide, hab_invs.err_al8, hstdout_invs⟩
  ipm intro r0, hCallPost
  ipm have [pure hr0, ha1', htp', htid', hlse', herrBss', hserr'] from hyp hCallPost
  wp_branch hbr
  · ipm update ha1u consuming ha1' by
      ptsToU64_to_uninit (allocaBase 1) (pl.atomAddr stderrInstanceDataAtom.id)
    ipm goal apply by hk ⟨hinv.nodup, hinv.live,
      Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length, hinv.sc_eq⟩
    ipm ctx unfold [StdoutCliEnv]
    rw [(by decide : invalidCmdMsgAtom.bytes = bytesOfString "error: invalid command\n"),
      List.append_assoc]
    ipm frame!
  · exfalso; simp [hr0] at hbr

/-- Single-line `parse_command` and 9-way tag dispatch (`Block 28` → `Block 21`). -/
private theorem rust_main_exec_line_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc errInit errAcc : List (BitVec 8)}
    {linePtr : BitVec 64} {dqLine : Dfrac} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs allocaBase)
    (hline_ne0 : linePtr ≠ 0#64) (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : LoopCont pl m ta rs allocaBase tp tid dqCap dqTp dqTid dqLse lseFlag
      L (consumed + (line.length + 1)) outInit
      (Pure.evalCliStep (mapM, outAcc, errAcc) line).2.1 errInit
      (Pure.evalCliStep (mapM, outAcc, errAcc) line).2.2
      (Pure.evalCliStep (mapM, outAcc, errAcc) line).1
      linePtr dqLine line nextPtr done nextLen ctx R post tailPost) :
    (ctx ∗ ptsTo linePtr dqLine line ∗
      RustMainLoopRes pl m ta allocaBase tp tid dqCap dqTp dqTid dqLse lseFlag
        L entries mapM sc outInit outAcc errInit errAcc ∗ R) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase post 28
        [.i64 linePtr, .i64 (BitVec.ofNat 64 line.length),
         .i64 (pl.atomAddr invalidCmdMsgAtom.id),
         .i64 (pl.atomAddr stderrInstanceDataAtom.id),
         .i64 nextPtr, .i64 done,
         .i64 (pl.atomAddr noneLitAtom.id),
         .i64 nextLen, .i64 3#64] tailPost := by
  ipm enter as [pers hctx, hline, hloop, hR]
  ipm have [hmap, h56, h64, h88, ha1, henv, houtOwn, herrBss, hserr, hpool] from hyp hloop
  wp_steps
  have hp_ok := parse_command_atom_ok (onExit := onExit) (allocaBase 0 + 64#64)
    linePtr dqLine line hpl_cli hctx_cli
  ipm have pers hpSpec borrowing hctx by
    fnSpecAt_addr_eq (addr' := pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli13parse_commandAtomId + 0#64)
      (by rw [BitVec.add_zero]; rfl) (fnSpecAt_of_abiCallOk_sret 2 hp_ok)
  wp_call
  · exact le_callMax_256 m ta rs (by dsimp only [parseCommandSpec]; decide)
  dsimp only [parseCommandSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, rfl, rfl, hline_ne0, hline_bnd, hab_invs.cmd_al8, hab_invs.cmd_bnd⟩
  ipm intro hCallPost
  ipm have [hline', hcmdSlot] from hyp hCallPost
  rw [cliCmdSlotOwn_split]
  ipm have [htag, htail] from hyp hcmdSlot
  ipm ctx unfold [ptsToU64]
  wp_steps
  rw [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  wp_steps
  ipm update h64_0 consuming htag by
    ptsToU64_to_uninit (allocaBase 0 + 64#64) (cliCmdTag (Pure.parseCliCommand line))
  unfold Pure.evalCliStep at hk
  wp_branch h1
  · rw [conditionHolds_LE_subPState] at h1
    wp_steps
    wp_branch h2
    · rw [conditionHolds_GT_subPState] at h2
      wp_steps
      wp_branch h3
      · rw [conditionHolds_NE_subPState, bne_iff_ne] at h3
        rcases cliCmd_of_remove h1 h2 h3 with ⟨k, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk; rw [pure_assocErase_eq] at hk
        dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rust_main_cmd_remove_wp (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
            ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit (allocaBase 0 + 80#64) 8 ∗
            ptsToUninit (allocaBase 0 + 88#64) 32 ∗ ptsToUninit (allocaBase 1) 8 ∗
            StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
            stderrStream (errInit ++ errAcc) ∗
            ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
          ops hcmd hinv (fun entries' hlen' hinv' => by
            ipm enter as [pers hc, hm, hkU, [hl, h56', h640, h80, h88', ha1', he', ho', hb', hs', hp', hR']]
            ipm goal apply by hk entries' sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [uninit24_of_8_8_8, ab0_64_8, ab0_64_16,
              liveTableCost_of_length_eq hlen', liveTableCount_of_length_eq hlen']
            ipm frame!)
        ipm frame!
      · rw [conditionHolds_NE_subPState] at h3
        rcases cliCmd_of_get h1 h2 h3 with ⟨k, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rust_main_cmd_get_wp
            (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
            (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
            (outInit := outInit) (line := line) (k := k)
            (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
            ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit (allocaBase 0 + 80#64) 8 ∗
            ptsToUninit (allocaBase 0 + 88#64) 32 ∗ ptsToUninit (allocaBase 1) 8 ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
          ops hpl_cli hctx_cli hrs hfwd hstdout_invs hinv (fun hinv' => by
            ipm enter as [pers hc, hm, he', ho', hp', hkU, [hl, h56', h640, h80, h88', ha1', hb', hs', hR']]
            ipm goal apply by hk entries false hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [uninit24_of_8_8_8, ab0_64_8, ab0_64_16]
            ipm frame!)
        ipm frame!
    · rw [conditionHolds_GT_subPState] at h2
      wp_steps
      wp_branch h3
      · rw [conditionHolds_NE_addPState, bne_iff_ne] at h3
        rcases cliCmd_of_insert h1 h2 h3 with ⟨k, v, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk; rw [pure_assocInsert_eq] at hk
        dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rust_main_cmd_insert_wp (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
            ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit (allocaBase 0 + 88#64) 32 ∗
            ptsToUninit (allocaBase 1) 8 ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
            stderrStream (errInit ++ errAcc) ∗ R)
          ops hcmd hinv hcons hmax (fun entries' hinv' => by
            ipm enter as [pers hc, hm, hp', hkU, hvU, [hl, h56', h640, h88', ha1', he', ho', hb', hs', hR']]
            ipm goal apply by hk entries' sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [uninit24_of_8_8_8, ab0_64_8, ab0_64_16]
            ipm frame!)
        ipm frame!
      · rw [conditionHolds_NE_addPState] at h3
        have hcmd := cliCmd_of_none h1 h2 h3
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]
        ipm goal apply by rust_main_cmd_invalid_wp
            (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
            (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
            (errInit := errInit) (errAcc := errAcc) (line := line)
            (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := ptsTo linePtr dqLine line ∗
            U64MapOwn m.Block (allocaBase 0 + 24#64) entries mapM ∗
            ptsToUninit (allocaBase 0 + 56#64) 8 ∗ ptsToUninit (allocaBase 0 + 64#64) 8 ∗
            ptsToUninit ((allocaBase 0 + 64#64) + 8#64) 16 ∗ ptsToUninit (allocaBase 0 + 88#64) 32 ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
            ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
          hpl_err hctx_cli hctx_err hstdout_invs hab_invs hinv (fun hinv' => by
            ipm enter as [pers hc, ha1', he', hb', hs', [hl, hm, h56', h640, h641, h88', ho', hp', hR']]
            ipm goal apply by hk entries sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [uninit24_of_8_16]
            ipm frame!)
        ipm frame!
  · rw [conditionHolds_LE_subPState] at h1
    wp_steps
    wp_branch h2
    · rw [conditionHolds_LE_subPState] at h2
      wp_steps
      wp_branch h3
      · rw [conditionHolds_NE_subPState, bne_iff_ne] at h3
        rcases cliCmd_of_withCap h1 h2 h3 with ⟨cap, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        ipm have [hcapSlot, hvSlot] from hyp htail
        ipm goal apply by rust_main_cmd_with_cap_wp (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
            ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit (allocaBase 0 + 80#64) 8 ∗
            ptsToUninit (allocaBase 1) 8 ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
            stderrStream (errInit ++ errAcc) ∗ R)
          ops hab_invs hcmd hinv (fun entries' hinv' => by
            ipm enter as [pers hc, hm, h88', hp', hcapU, [hl, h56', h640, h80, ha1', he', ho', hb', hs', hR']]
            ipm goal apply by hk entries' sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [uninit24_of_8_8_8, ab0_64_8, ab0_64_16]
            ipm frame!)
        ipm frame!
      · rw [conditionHolds_NE_subPState] at h3
        rcases cliCmd_of_contains h1 h2 h3 with ⟨k, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rust_main_cmd_contains_wp
            (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
            (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
            (outInit := outInit) (line := line) (k := k)
            (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
            ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit (allocaBase 0 + 80#64) 8 ∗
            ptsToUninit (allocaBase 0 + 88#64) 32 ∗ ptsToUninit (allocaBase 1) 8 ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
          ops hpl_cli hctx_cli hrs hfwd hstdout_invs hinv (fun hinv' => by
            ipm enter as [pers hc, hm, he', ho', hp', hkU, [hl, h56', h640, h80, h88', ha1', hb', hs', hR']]
            ipm goal apply by hk entries false hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [uninit24_of_8_8_8, ab0_64_8, ab0_64_16]
            ipm frame!)
        ipm frame!
    · rw [conditionHolds_LE_subPState] at h2
      wp_steps
      wp_branch h3
      · rw [conditionHolds_EQ_subPState, beq_iff_eq] at h3
        have hcmd := cliCmd_of_len h1 h2 h3
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]
        ipm goal apply by rust_main_cmd_len_wp
            (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
            (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
            (outInit := outInit) (line := line)
            (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
            ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit ((allocaBase 0 + 64#64) + 8#64) 16 ∗
            ptsToUninit (allocaBase 0 + 88#64) 32 ∗ ptsToUninit (allocaBase 1) 8 ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
          ops hpl_cli hctx_cli hrs hstdout_invs hinv hcons hmax (fun hinv' => by
            ipm enter as [pers hc, hm, he', ho', hp', [hl, h56', h640, h641, h88', ha1', hb', hs', hR']]
            ipm goal apply by hk entries false hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [uninit24_of_8_16]
            ipm frame!)
        ipm frame!
      · rw [conditionHolds_EQ_subPState] at h3
        wp_steps
        wp_branch h4
        · rw [conditionHolds_NE_subPState, bne_iff_ne] at h4
          have hcmd := cliCmd_of_clear h1 h2 h3 h4
          rw [hcmd] at hk ⊢; simp only [] at hk
          dsimp only [cliCmdTail]
          ipm goal apply by rust_main_cmd_clear_wp (line := line)
              (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
              (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
              ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit ((allocaBase 0 + 64#64) + 8#64) 16 ∗
              ptsToUninit (allocaBase 0 + 88#64) 32 ∗ ptsToUninit (allocaBase 1) 8 ∗
              StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
              StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
              stderrStream (errInit ++ errAcc) ∗
              ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
            ops hinv (fun entries' hlen' hinv' => by
              ipm enter as [pers hc, hm, [hl, h56', h640, h641, h88', ha1', he', ho', hb', hs', hp', hR']]
              ipm goal apply by hk entries' sc hinv'
              ipm ctx unfold [RustMainLoopRes]
              rw [uninit24_of_8_16,
                liveTableCost_of_length_eq hlen', liveTableCount_of_length_eq hlen']
              ipm frame!)
          ipm frame!
        · rw [conditionHolds_NE_subPState] at h4
          have hcmd := cliCmd_of_isEmpty h1 h2 h3 h4
          rw [hcmd] at hk ⊢; simp only [] at hk
          dsimp only [cliCmdTail]
          ipm goal apply by rust_main_cmd_is_empty_wp
              (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
              (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
              (outInit := outInit) (line := line)
              (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
              (R := ptsTo linePtr dqLine line ∗ ptsToUninit (allocaBase 0 + 56#64) 8 ∗
              ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit ((allocaBase 0 + 64#64) + 8#64) 16 ∗
              ptsToUninit (allocaBase 0 + 88#64) 32 ∗ ptsToUninit (allocaBase 1) 8 ∗
              BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
            ops hpl_cli hctx_cli hrs hfwd hstdout_invs hinv (fun hinv' => by
              ipm enter as [pers hc, hm, he', ho', hp', [hl, h56', h640, h641, h88', ha1', hb', hs', hR']]
              ipm goal apply by hk entries false hinv'
              ipm ctx unfold [RustMainLoopRes]
              rw [uninit24_of_8_16]
              ipm frame!)
          ipm frame!

/-! ## 4. Full Command Loop (`Block 22` → `Block 50`), Drivers, & Top-Level `rust_main_sym_ok` -/

/-- Full command-processing loop (`Block 22` → `Block 50`) by plain structural recursion on `fuel`. -/
private theorem rust_main_cmd_loop_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    (L : Nat) (outInit errInit : List (BitVec 8)) (dq : Dfrac)
    (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs allocaBase)
    (hmax : L ≤ HashbrownCliMaxStdin) :
    ∀ (fuel : Nat) (rem : List (BitVec 8)) (remPtr : BitVec 64) (consumed : Nat)
      (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool)
      (outAcc errAcc : List (BitVec 8)) (R : SepProp),
      rem.length < fuel →
      remPtr ≠ 0#64 →
      remPtr.toNat + rem.length < 2 ^ 64 →
      consumed + rem.length ≤ L →
      CliLoopPureInv L consumed entries mapM outAcc sc →
      (∀ (entries_fin : List Pure.BucketEntry) (sc_fin : Bool),
        let fin := (Pure.splitOnByte 0x0a#8 rem).foldl Pure.evalCliStep (mapM, outAcc, errAcc)
        CliLoopPureInv L (consumed + (rem.length + 1)) entries_fin fin.1 fin.2.1 sc_fin →
        (ctx ∗ ptsTo remPtr dq rem ∗
          RustMainLoopRes pl m ta allocaBase tp tid dqCap dqTp dqTid dqLse lseFlag L
            entries_fin fin.1 sc_fin outInit fin.2.1 errInit fin.2.2 ∗ R) ⊢
          wpBlock onExit
            (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
            cliRustMainLiveIR allocaBase post 50 [] tailPost) →
      (ctx ∗ ptsTo remPtr dq rem ∗
        RustMainLoopRes pl m ta allocaBase tp tid dqCap dqTp dqTid dqLse lseFlag L
          entries mapM sc outInit outAcc errInit errAcc ∗ R) ⊢
        wpBlock onExit
          (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
          cliRustMainLiveIR allocaBase post 22
          [.i64 (BitVec.ofNat 64 rem.length), .i64 remPtr,
           .i64 (pl.atomAddr invalidCmdMsgAtom.id),
           .i64 (pl.atomAddr stderrInstanceDataAtom.id),
           .i64 (pl.atomAddr noneLitAtom.id),
           .i64 3#64] tailPost
  | 0, _, _, _, _, _, _, _, _, _, hlt, _, _, _, _, _ => by exfalso; omega
  | fuel + 1, rem, remPtr, consumed, entries, mapM, sc, outAcc, errAcc, R,
      hfuel, hrem_ne0, hrem_bnd, hcons, hinv, hk_exit => by
    ipm enter as [pers hctx, hrem, hloop, hR]
    have hscan := rust_main_cmd_scan_wp (onExit := onExit) (pl := pl)
      (cfg := CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
      (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
      (dq := dq) (rem := rem) (remPtr := remPtr)
      (Nat.le_of_lt hrem_bnd) (by omega)
      (R := ctx ∗ RustMainLoopRes pl m ta allocaBase tp tid dqCap dqTp dqTid dqLse lseFlag L
        entries mapM sc outInit outAcc errInit errAcc ∗ R)
      (fun lineLen nextPtr done nextLen hres => by
        rcases hres with ⟨k, hk_lt, hsplit, rfl, rfl, rfl, rfl⟩ | ⟨hsplit, rfl, rfl⟩
        · -- Newline found at `k`
          have htake_len : (rem.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk_lt)
          have hdrop_len : (rem.drop (k + 1)).length = rem.length - (k + 1) := List.length_drop
          have hptr_pos : 0 < remPtr.toNat :=
            Nat.pos_of_ne_zero fun hz => hrem_ne0 (BitVec.eq_of_toNat_eq hz)
          have hptr_next_toNat : (remPtr + BitVec.ofNat 64 (k + 1)).toNat = remPtr.toNat + (k + 1) := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          ipm enter as [hrem', [pers hctx', hloop', hR']]
          rw [ptsTo_focus_byte hk_lt (Nat.le_of_lt hrem_bnd)]
          ipm have [hpreLine, [hnlByte, hdropRem]] from hyp hrem'
          have hexec := rust_main_exec_line_wp (allocaBase := allocaBase) (post := post)
            (tailPost := tailPost) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
            (dqLse := dqLse) (lseFlag := lseFlag) ops
            (outInit := outInit) (errInit := errInit) (errAcc := errAcc)
            (line := rem.take k) (linePtr := remPtr) (dqLine := dq)
            (nextPtr := remPtr + BitVec.ofNat 64 (k + 1)) (done := 0#64)
            (nextLen := BitVec.ofNat 64 (rem.drop (k + 1)).length)
            (R := ptsTo (remPtr + BitVec.ofNat 64 k) dq [rem[k]'hk_lt] ∗
              ptsTo (remPtr + BitVec.ofNat 64 (k + 1)) dq (rem.drop (k + 1)) ∗ R)
            hpl_cli hpl_err hctx_cli hctx_err hrs hfwd hstdout_invs hab_invs
            hrem_ne0 (by rw [htake_len]; omega) hinv (by omega) hmax
            (fun entries1 sc1 hinv1 => by
              rw [htake_len] at hinv1
              ipm enter as [pers hctx1, hpre1, hloop1, [hnl1, hdrop1, hR1]]
              wp_steps
              wp_branch hdone
              · exfalso; simp at hdone
              · have hih := rust_main_cmd_loop_wp
                  ops L outInit errInit dq hpl_cli hpl_err hctx_cli hctx_err hrs hfwd
                  hstdout_invs hab_invs hmax
                  fuel (rem.drop (k + 1)) (remPtr + BitVec.ofNat 64 (k + 1)) (consumed + (k + 1))
                  entries1 (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).1 sc1
                  (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).2.1
                  (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).2.2
                  (ptsTo remPtr dq (rem.take k) ∗ ptsTo (remPtr + BitVec.ofNat 64 k) dq [rem[k]'hk_lt] ∗ R)
                  (by omega)
                  (fun hz => by have ht := congrArg BitVec.toNat hz; rw [hptr_next_toNat, BitVec.toNat_ofNat] at ht; omega)
                  (by rw [hptr_next_toNat]; omega) (by omega) hinv1
                  (fun entries_fin sc_fin hinv_fin => by
                    have hcons_eq : consumed + (k + 1) + ((rem.drop (k + 1)).length + 1) =
                        consumed + (rem.length + 1) := by omega
                    rw [hcons_eq] at hinv_fin
                    ipm enter as [pers hctx_f, hdrop_f, hloop_f, [hpre_f, hnl_f, hR_f]]
                    ipm goal apply by hk_exit entries_fin sc_fin (by rw [hsplit]; exact hinv_fin)
                    rw [ptsTo_focus_byte hk_lt (Nat.le_of_lt hrem_bnd), hsplit]
                    dsimp only [List.foldl]
                    ipm frame!)
                ipm goal apply by hih
                ipm frame!)
          rw [htake_len] at hexec
          ipm goal apply by hexec
          ipm frame!
        · -- Final line (no newline in `rem`, `done = 1`)
          ipm enter as [hrem', [pers hctx', hloop', hR']]
          have hexec := rust_main_exec_line_wp (allocaBase := allocaBase) (post := post)
            (tailPost := tailPost) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
            (dqLse := dqLse) (lseFlag := lseFlag) ops
            (outInit := outInit) (errInit := errInit) (errAcc := errAcc)
            (line := rem) (linePtr := remPtr) (dqLine := dq)
            (nextPtr := nextPtr) (done := 1#64) (nextLen := nextLen) (R := R)
            hpl_cli hpl_err hctx_cli hctx_err hrs hfwd hstdout_invs hab_invs
            hrem_ne0 hrem_bnd hinv (by omega) hmax
            (fun entries1 sc1 hinv1 => by
              ipm enter as [pers hctx1, hrem1, hloop1, hR1]
              wp_steps
              wp_branch hdone
              · ipm goal apply by hk_exit entries1 sc1 (by rw [hsplit]; exact hinv1)
                rw [hsplit]; dsimp only [List.foldl]
                ipm frame!
              · exfalso; simp at hdone)
          ipm goal apply by hexec
          ipm frame!)
    ipm goal apply by hscan
    ipm frame!

/-- Loop exit (`Block 50` → `Block 6`): drops `RawTable`, converts `ta.Pool` to `m.Heap`, and deallocates `Vec<u8>`. -/
private theorem rust_main_loop_exit_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta) {dqPanic : Dfrac}
    {origStdin outInit outFin errInit errFin : List (BitVec 8)}
    {consumedFin finalCap : Nat} {finalPtr : BitVec 64}
    {entriesFin : List Pure.BucketEntry} {mapFin : CliMap} {scFin : Bool}
    (hrs : ctx ⊢ rs.Ctx) (hab_invs : RustMainAllocaInvs allocaBase)
    (hinv : CliLoopPureInv origStdin.length consumedFin entriesFin mapFin outFin scFin)
    (hout_eq : outFin = cliFinalOut origStdin) (herr_eq : errFin = cliFinalErr origStdin)
    (hexit_eq : cliExitByte origStdin = 0#8)
    (hptr_ne : finalPtr ≠ 0#64) (hcap_pos : 0 < finalCap)
    (hle_cap : origStdin.length ≤ finalCap) (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (ctx ∗
      RustMainLoopRes pl m ta allocaBase tp tid dqCap dqTp dqTid dqLse lseFlag
        origStdin.length entriesFin mapFin scFin outInit outFin errInit errFin ∗
      ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
      ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗
      StdinInstanceReady pl m ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream []) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
        50 [] tailPost := by
  ipm enter as [pers hctx, hloop, hcap, hptr, hlen, hbuf, htail, hblk, hstdin, hpanic, hsin]
  ipm have [hmap, h56, h64, h88, ha1, henv, houtOwn, herrBss, hserr, hpool] from hyp hloop
  ipm have ⟨h, [pure hinvMap, hq0, hq1, hback]⟩ consuming hmap by u64MapOwn_open_hdrQ
  rcases hinvMap with ⟨hst, href⟩
  wp_steps
  ipm goal apply by VDec.V2.wpOps_loadPairQ (length_leBytes128 (rawMapHdrQ0 h)) (length_leBytes128 (rawMapHdrQ1 h))
  have h40 : (allocaBase 0 + 24#64) + 16#64 = allocaBase 0 + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, List.getD, List.getElem?_cons_zero, Option.getD]
  rw [h40]
  ipm frame [hq0, hq1]
  ipm intro [hq0, hq1]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  wp_steps
  simp only [bv64_ofNat_add_mod]; simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
  wp_steps
  ipm update h24u consuming [hq0, hq1] by
    hdrQ_to_uninit_off (allocaBase 0) 24 (rawMapHdrQ0 h) (rawMapHdrQ1 h)
  have hdrop_ok := drop_ok_hdrQ ops 88 h entriesFin mapFin
    (Pure.hashbrownNetBudget origStdin.length) (liveTableCost entriesFin) scFin
    hab_invs.tmp_ne hab_invs.tmp_al8 hab_invs.tmp_bnd hst href
  ipm have pers hdropSpec borrowing hctx by fnSpecAt_of_abiCallOk_c 1 0 hdrop_ok
  wp_call
  · exact le_callMax_ops m ta rs (Nat.add_le_add (by decide : 64 ≤ 256) (Nat.le_max_right _ _))
  dsimp only [hbDropHdrQSpec]
  have h104_drop : (allocaBase 0 + 88#64) + 16#64 = allocaBase 0 + 104#64 := by rw [BitVec.add_assoc]; rfl
  try rw [h104_drop]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, Nat.le_refl _, hinv.live⟩
  ipm intro hCallPost
  ipm have [h88u, hpool0] from hyp hCallPost
  rw [Nat.sub_self]
  ipm update hheap consuming hpool0 by pool_to_heap m ta (Pure.hashbrownNetBudget origStdin.length) scFin
  ipm ctx unfold [ptsToU64]
  wp_steps
  wp_branch hnz
  · have hsc_eq : scFin = cliFinalSc origStdin := by rw [hinv.sc_eq, hout_eq]; rfl
    ipm goal apply by rust_main_dealloc_wp hrs (by rw [hexit_eq]; rfl) hptr_ne hle_cap hcap_max
    rw [split96_alloca0_loop (allocaBase 0), hout_eq, herr_eq, hsc_eq]
    ipm ctx unfold [RustMainExitRes, ptsToU64]
    ipm frame!
  · exfalso
    have hcap_ne0 : BitVec.ofNat 64 finalCap ≠ 0#64 := fun he => by
      have ht := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega)] at ht
      omega
    simp [hcap_ne0] at hnz

/-- Valid-input driver (`Block 19` → `Block 22` → `Block 50`). -/
private theorem rust_main_run_valid_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta) {dqPanic : Dfrac}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit bodyLen : Nat}
    {oldPtr finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs allocaBase)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal)
    (hne : origStdin ≠ []) (hbody_le : bodyLen ≤ origStdin.length)
    (hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen))
    (hany : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = false) :
    (ctx ∗
      ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
      ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (allocaBase 0 + 24#64) 96 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
        19 [.i64 finalPtr, .i64 (BitVec.ofNat 64 bodyLen)] tailPost := by
  have hlen_pos : 0 < origStdin.length := List.length_pos_iff.mpr hne
  have ⟨hle_cap, hcap_max, hbnd_cap, _, hcap_nz, hpf_lo, _, hsf_lo, _⟩ := hvec
  have hcap_pos : 0 < finalCap := by omega
  have hcap_ne0 : finalCap ≠ 0 := by omega
  have ⟨_, hptr_ne, _, hva_lim⟩ := hcap_nz hcap_ne0
  have hnb := hashbrownNetBudget_le hlen_max
  have hpa := ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).1
  have hsa := ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).1
  simp only [hcap_ne0, ↓reduceIte]
  ipm enter as [pers hctx, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hstdin, henv, houtOwn, herrBss, hpanic, hsin, hserr, hih]
  rw [split96_alloca0_loop (allocaBase 0)]
  ipm have [h24, [h56, [h64, h88]]] from hyp h96
  ipm update hpool consuming hih by initHeap2_to_pool m ta hnb hpa hsa
  wp_steps
  have hnew_ok := ops.new_ok (allocaBase 0 + 24#64)
  ipm have pers hnewSpec borrowing hctx by fnSpecAt_of_abiCallOk_sret 0 hnew_ok
  wp_call
  dsimp only [hbNewSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, hab_invs.map_ne, hab_invs.map_al8, hab_invs.map_bnd⟩
  ipm intro hCallPost
  ipm have hmap from hyp hCallPost
  wp_steps
  wp_jump
  dsimp only [cliRustMainMachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [BitVec.add_zero, BitVec.add_zero, hpl.sym_stderr_instance]
  have htake_len : (origStdin.take bodyLen).length = bodyLen := List.length_take_of_le hbody_le
  have hsplit_pts : ptsTo finalPtr .full origStdin =
      (ptsTo finalPtr .full (origStdin.take bodyLen) ∗
        ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen)) := by
    conv => lhs; rw [← List.take_append_drop bodyLen origStdin]
    rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
  have hany_spec : ((splitLines origStdin).any (·.length > MaxLineLen)) = false := by
    rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany
  have heval_eq : Pure.evalCliLines (Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)) =
      evalLines (splitLines origStdin) := by
    rw [← hsplit_lines, pure_splitCliLines_eq, pure_evalCliLines_eq]
  rw [hsplit_pts]
  ipm have [hbody, hrestBuf] from hyp hbuf
  have hloop := rust_main_cmd_loop_wp (allocaBase := allocaBase)
    (post := rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
    (tailPost := tailPost) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
    (dqLse := dqLse) (lseFlag := lseFlag)
    ops origStdin.length outInit errInit .full hpl_cli hpl_err hctx_cli hctx_err hrs hfwd
    hstdout_invs hab_invs hlen_max
    ((origStdin.take bodyLen).length + 1) (origStdin.take bodyLen) finalPtr 0 [] [] true [] []
    (ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen) ∗
      ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
      ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗
      StdinInstanceReady pl m ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [])
    (Nat.lt_succ_self _) hptr_ne (by dsimp only [USER_VA_LIMIT] at hva_lim; omega)
    (by omega) (CliLoopPureInv_init origStdin.length)
    (fun entriesFin scFin hinv_fin => by
      ipm enter as [pers hctx_f, hbody_f, hloop_f, [hrest_f, hcap_f, hptr_f, hlen_f, htail_f, hblk_f, hstdin_f, hpanic_f, hsin_f]]
      ipm goal apply by rust_main_loop_exit_wp ops hrs hab_invs hinv_fin
        (by simp only [cliFinalOut, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
        (by simp only [cliFinalErr, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
        (by simp only [cliExitByte, hany_spec, Bool.false_eq_true, ↓reduceIte])
        hptr_ne hcap_pos hle_cap hcap_max
      rw [hsplit_pts]
      ipm frame!)
  rw [htake_len] at hloop
  ipm goal apply by hloop
  ipm ctx unfold [RustMainLoopRes]
  rw [List.append_nil, List.append_nil]
  ipm frame!

/-- Post-read driver (`Block 8` → `Block 18` on empty stdin, or `Block 9` → `Block 12` pre-scan). -/
private theorem rust_main_post_read_wp [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta) {dqPanic : Dfrac}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs allocaBase)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps 1#64 finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal) :
    (ctx ∗
      ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
      ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (allocaBase 0 + 24#64) 96 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
        cliRustMainLiveIR allocaBase
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
        8 [] tailPost := by
  ipm enter as [pers hctx, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hstdin, henv, houtOwn, herrBss, hpanic, hsin, hserr, hih]
  ipm ctx unfold [ptsToU64]
  wp_steps
  wp_branch hempty
  · -- Empty stdin: Block 18 → Block 5 (`exitCode = 0#64`)
    have hlen0 : origStdin.length = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega)] at ht
      exact ht
    rcases List.eq_nil_of_length_eq_zero hlen0 with rfl
    wp_steps
    wp_jump
    have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
    ipm have hheap consuming hih by initHeap_to_heap m ta (k := 2)
      ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).2
      ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).2
    have hsplit_nil : splitLines [] = [] := by rw [← pure_splitCliLines_eq]; rfl
    have hout_nil : cliFinalOut [] = [] := by simp [cliFinalOut, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have herr_nil : cliFinalErr [] = [] := by simp [cliFinalErr, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have hsc_nil : cliFinalSc [] = true := by simp [cliFinalSc, hout_nil]
    have hexit_nil : cliExitByte [] = 0#8 := by simp [cliExitByte, hsplit_nil]
    ipm goal apply by rust_main_epilogue_wp hrs (by rw [hexit_nil]; rfl) hvec
    ipm ctx unfold [RustMainExitRes, ptsToU64]
    rw [hout_nil, herr_nil, hsc_nil, List.append_nil, List.append_nil]
    ipm frame!
  · -- Non-empty stdin: Block 9 (strip trailing `\n`) → Block 12 (pre-scan)
    have hlen_pos : 0 < origStdin.length := by
      apply Classical.byContradiction; intro hle0
      have hz : origStdin.length = 0 := by omega
      simp [hz] at hempty
    have hne : origStdin ≠ [] := List.length_pos_iff.mp hlen_pos
    have hlt_last : origStdin.length - 1 < origStdin.length := Nat.sub_lt hlen_pos (by decide)
    let bodyLen := if origStdin[origStdin.length - 1]'hlt_last == 0x0a#8 then origStdin.length - 1 else origStdin.length
    have hbody_le : bodyLen ≤ origStdin.length := by dsimp only [bodyLen]; split <;> omega
    have hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen) :=
      splitCliLines_of_nonempty hne
    have hlt64 : origStdin.length < 2 ^ 64 := by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega
    have hbnd_orig : finalPtr.toNat + origStdin.length ≤ 2 ^ 64 := by
      have := hvec.1; have := hvec.2.2.1; omega
    have hsub1 : BitVec.ofNat 64 origStdin.length - 1#64 = BitVec.ofNat 64 (origStdin.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega))]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
        Nat.mod_eq_of_lt (show origStdin.length - 1 < 2 ^ 64 by omega)]
    wp_steps
    rw [hsub1]
    ipm have [hlast_byte, hlast_back] consuming hbuf by ptsTo_byte_ro (origStdin.length - 1) hlt_last
    wp_steps
    ipm have hbuf from hyp hlast_back with [hyp hlast_byte]
    wp_jump
    have hbody_bv :
        (if BitVec.zeroExtend 32 origStdin[origStdin.length - 1] = 10#32
          then BitVec.ofNat 64 (origStdin.length - 1)
          else BitVec.ofNat 64 origStdin.length) = BitVec.ofNat 64 bodyLen := by
      dsimp only [bodyLen]
      by_cases hnl : origStdin[origStdin.length - 1]'hlt_last = 0x0a#8
      · simp [hnl]
      · have h32 : ¬(BitVec.zeroExtend 32 (origStdin[origStdin.length - 1]'hlt_last) = 10#32) :=
          fun heq => hnl ((zext32_eq_0a_iff _).mp heq)
        have h8 : (origStdin[origStdin.length - 1]'hlt_last == 0x0a#8) = false :=
          beq_eq_false_iff_ne.mpr hnl
        simp [h32, h8]
    rw [conditionHolds_EQ_subPState]
    simp only [beq_iff_eq]
    rw [hbody_bv]
    have htake_len : (origStdin.take bodyLen).length = bodyLen := List.length_take_of_le hbody_le
    have hsplit_pts : ptsTo finalPtr .full origStdin =
        (ptsTo finalPtr .full (origStdin.take bodyLen) ∗
          ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen)) := by
      conv => lhs; rw [← List.take_append_drop bodyLen origStdin]
      rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
    rw [hsplit_pts]
    ipm have [hbody, hrestBuf] from hyp hbuf
    have hpre := rust_main_prescan_loop_wp (onExit := onExit)
      (cfg := CallCfg.ofFn pl cliRustMainMachCFG cliRustMainHints (rustMainCallStackMax m ta rs) .sysv)
      (allocaBase := allocaBase)
      (post := rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit allocaBase)
      (tailPost := tailPost) (dq := .full)
      (origPtr := finalPtr) (origBodyLen := BitVec.ofNat 64 bodyLen)
      (bodyLen + 1) (origStdin.take bodyLen) finalPtr
      (ctx ∗
        ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen) ∗
        ptsToU64 (allocaBase 0) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (allocaBase 0 + 8#64) .full finalPtr ∗
        ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsToUninit (allocaBase 0 + 24#64) 96 ∗
        ptsToUninit (allocaBase 1) 8 ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        StdinInstanceReady pl m ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m true outInit ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        stdinStream [] ∗
        stderrStream errInit ∗
        ta.InitHeap 2 physFinal slotsFinal)
      (by rw [htake_len]; exact Nat.lt_succ_self _)
      (by rw [htake_len]; omega)
      (by rw [htake_len]; omega)
      (fun hany_f => by
        ipm enter as [hbody', [pers hctx', hrest', hcap', hptr', hlen', h96', ha1', htail', hblk', hstdin', henv', hout', herrBss', hpanic', hsin', hserr', hih']]
        ipm goal apply by rust_main_run_valid_wp ops hpl hpl_cli hpl_err hctx_cli hctx_err hrs hfwd
          hstdout_invs hab_invs hlen_max hphys_init hslots_init hphys1 hslots1 hvec
          hne hbody_le hsplit_lines hany_f
        rw [hsplit_pts]; ipm frame!)
      (fun hany_t => by
        ipm enter as [hbody', [pers hctx', hrest', hcap', hptr', hlen', h96', ha1', htail', hblk', hstdin', henv', hout', herrBss', hpanic', hsin', hserr', hih']]
        ipm goal apply by rust_main_line_too_long_wp hpl hpl_err hro_long hctx_err hrs
          hstdout_invs hab_invs hphys_init hslots_init hphys1 hslots1 hvec
          (by rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany_t)
        rw [hsplit_pts]; ipm frame!)
    rw [htake_len] at hpre
    ipm goal apply by hpre
    ipm ctx unfold [ptsToU64]
    ipm frame!

end CmdArms

private def rustMainCallSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat) : CallSpec :=
  CallSpec.fn0 (rustMainStackNeed m ta rs) .sysv
    (pre :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        StdoutCliInvs pl tp tid ∧
        origStdin.length ≤ HashbrownCliMaxStdin ∧
        hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
        hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
      RWDataAtomInit stdinInstanceAtom pl ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream origStdin ∗
      stderrStream errInit ∗
      ta.InitHeap 0 physInit slotsInit)
    (post := fun r0 =>
      ⌜r0 = (cliExitByte origStdin).zeroExtend 64⌝ ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit)

theorem rust_main_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.atomAddr rustMainAtom.id) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  have hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_cli : ctx ⊢ CliHelpersCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_err : ctx ⊢ StderrCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl := Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
  refine lift_rustMain_v2 hpl hcode (rustMainCallStackMax m ta rs)
    (rustMainCallSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit)
    rfl ?_
  dsimp only [rustMainCallSpec]
  v2_start as [#hctx [[%hpre hstdinRw henv houtOwn herrBss hpanic hsin hserr hih0] [ha0 ha1]]]
  rcases hpre with ⟨hstdin_ne, hstdout_invs, hlen_max, hphys_init, hslots_init⟩
  have hab_invs := rustMainAllocaInvs_of_mod16 hab
  ipm have [hv01, [hv2, [h24, h32]]] consuming ha0 by split120_entry_entails (allocaBase 0)
  wp_steps
  ipm ctx unfold [StdoutCliEnv]
  ipm have [hcap_e, htp_e, htid_e, hlse_e] from hyp henv
  have hs1_ok := AbiCallOk.mono_ctx hta_stdin (ta.stdin_first_init_ok dqLse lseFlag physInit slotsInit)
  ipm have pers hs1Spec borrowing hctx by fnSpecAt_of_abiCallOk_c 0 1 hs1_ok
  wp_call
  · exact le_callMax_stdinFirst m ta rs
  dsimp only [stdinFirstPoolInitSpec]
  ipm frame!
  ipm goal split
  · exact ⟨hstdin_ne, (phys_need_all (phys1 := 0) (fin := 0) hphys_init).1,
      (slots_need_all (slots1 := 0) (fin := 0) hslots_init).1⟩
  ipm intro r0, hCallPost
  ipm have [pure hx0_s1, hlse', hstdinReady, hih1] from hyp hCallPost
  wp_steps
  rw [hx0_s1]
  have h24eq : ptsTo (allocaBase 0 + 24#64) .full (leBytes64 (stdinInstanceAddr pl)) =
      ptsToU64 (allocaBase 0 + 24#64) .full (stdinInstanceAddr pl) := rfl
  have hv0eq : ptsTo (allocaBase 0) .full (leBytes64 0#64) =
      ptsToU64 (allocaBase 0) .full 0#64 := rfl
  have hv1eq : ptsTo (allocaBase 0 + 8#64) .full (leBytes64 (BitVec.zeroExtend 64 1#32)) =
      ptsToU64 (allocaBase 0 + 8#64) .full 1#64 := rfl
  have hv2eq : ptsTo (allocaBase 0 + 16#64) .full (leBytes64 0#64) =
      ptsToU64 (allocaBase 0 + 16#64) .full 0#64 := rfl
  rw [h24eq, hv0eq, hv1eq, hv2eq]
  have hs2_ok := AbiCallOk.mono_ctx hta_stdin
    (ta.stdin_read_init_ok (allocaBase 0 + 24#64) (allocaBase 0) 1#64 .full dqLse dqPanic lseFlag
      origStdin (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
      (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP))
  ipm have pers hs2Spec borrowing hctx by fnSpecAt_of_abiCallOk_c 2 2 hs2_ok
  wp_call
  · exact le_callMax_stdinRead m ta rs
  dsimp only [stdinReadPoolInitSpec]
  ipm frame!
  ipm goal split
  · exact ⟨rfl, rfl, hab_invs.vec_bnd, hlen_max,
      (phys_need_all (phys1 := 0) (fin := 0) hphys_init).2.1,
      (slots_need_all (slots1 := 0) (fin := 0) hslots_init).2.1⟩
  ipm intro r0_1, r1_1, hCallPost
  ipm have ⟨finalCap, finalPtr, physFinal, slotsFinal,
    [pure hs2, h24', hlse'', hpanic', hstdinReady', hcap', hptr', hlen', hbuf', htail', hblk', hsin', hih2]⟩ from hyp hCallPost
  rcases hs2 with ⟨hx0_s2, _, hvec⟩
  ipm update h24u consuming h24' by ptsToU64_to_uninit (allocaBase 0 + 24#64) (stdinInstanceAddr pl)
  ipm have h96 := combine [h24u, h32]
  rw [← split96_alloca0_head8 (allocaBase 0)]
  wp_branch hbr
  · ipm goal apply by rust_main_post_read_wp ops hpl hpl_cli hpl_err hro_long hctx_cli hctx_err hrs hfwd
      hstdout_invs hab_invs hlen_max hphys_init hslots_init rfl rfl hvec
    ipm ctx unfold [StdoutCliEnv]
    ipm frame!
  · exfalso; simp [hx0_s2] at hbr

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli4main"]
theorem rust_main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.symAddr rustMainSym) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  rw [hpl.sym_rust_main]
  exact rust_main_atom_ok m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit hpl hpl_cli hpl_err hctx hta_stdin hrs hfwd

end CaseStudies.Hashbrown.Proofs.V2

end
