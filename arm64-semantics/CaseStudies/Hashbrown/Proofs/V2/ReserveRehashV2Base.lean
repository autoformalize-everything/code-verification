/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import CaseStudies.Hashbrown.Proofs.V2.SimdStep
public import CaseStudies.Hashbrown.Proofs.V2.ReserveRehash
public import CaseStudies.Hashbrown.Proofs.MapSpecs
public import ProofLib.VDec.V2
public import CaseStudies.Hashbrown.Generated.ReserveRehashDecomp

/-!
# Shared VDec V2 Base for `RawTable::reserve_rehash` (`CaseStudies.Hashbrown.Proofs.ReserveRehashV2Base`)

Shared VDec V2 call specs, SIMD/list bridge lemmas, symbol-address facts, and the live-veneer
decompilation bridge (`lift_hbReserveRehash_v2`) used by `ReserveRehashInPlace`,
`ReserveRehashResize`, and `ReserveRehashTop`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Generated.ReserveRehashDecomp
open VDec.IR VDec.V2

/-! ## 1. V2 Call Specs, SIMD Bridges, & Live-Veneer Bridge (`lift_hbReserveRehash_v2`) -/

theorem rr_evalCmltZero8b_eq_pure (vn : BitVec 128) :
    VDec.IR.evalCmltZero8b vn = Pure.pureCmltZero8b vn := rfl

theorem rr_evalCmgeZero8b_eq_pure (vn vd : BitVec 128) :
    VDec.IR.evalSimdTwoRegMiscVal false true 0#2 8#5 vn vd = Pure.pureCmgeZero8b vn := rfl

theorem rr_asmWord64_take_drop {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    AsmCore.word64OfBytesLE ((bs.drop off).take 8) 0 = Pure.leWord64 bs off :=
  rr_word64OfBytesLE_take_drop hbnd

theorem rr_list_take_cons_drop_eq_set {α : Type _} (xs : List α) {i : Nat} (a : α)
    (hi : i < xs.length) :
    xs.take i ++ [a] ++ xs.drop (i + 1) = xs.set i a := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      congr 1
      exact ih (by simp at hi; omega)

theorem rr_list_take1_drop_headD (xs : List (BitVec 8)) {i : Nat} (hi : i < xs.length) :
    ((xs.drop i).take 1).headD 0#8 = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp at hi; omega)

theorem rr_slot_addr_not_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    ctrl + (~~~BitVec.ofNat 64 idx <<< 4) = bucketSlotAddr ctrl idx := by
  have h := rr_slot_addr_orn_eq ctrl hidx
  rwa [BitVec.zero_or] at h

theorem rr_mul_fxSeed_shr57_trunc8 (key : BitVec 64) :
    ((key * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag key := by
  rw [show key * Pure.FX_SEED = Pure.fxState key from rfl, ← Pure.fxHash_ushiftRight_57_eq,
      Pure.fxHash_ushiftRight_57_truncate8]

theorem rr_fullCapacity_le (n : Nat) : Pure.fullCapacity n ≤ n := by
  unfold Pure.fullCapacity; split <;> (try split) <;> omega

@[expose] def rrNoAllocShimCallSpec : CallSpec :=
  CallSpec.fn0_void 0 (pre := emp) (post := emp)

@[expose] def rrAllocTableCallSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat) : CallSpec :=
  CallSpec.fn2 stackNeed
    (pre := fun size align =>
      ⌜IsSwissTableReq size.toNat ∧ align.toNat ≤ 16 ∧ liveTables < 2 ∧
        liveUsed + Pure.tableAllocCost size.toNat ≤ netBudget⌝ ∗
      pool netBudget liveUsed liveTables sc)
    (post := fun size _ ptr =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + size.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + size.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr size.toNat ∗ block ptr size.toNat ∗
      pool netBudget (liveUsed + Pure.tableAllocCost size.toNat) (liveTables + 1) sc)

@[expose] def rrDeallocTableCallSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool)
    (stackNeed : Nat) : CallSpec :=
  CallSpec.fn3_void stackNeed
    (pre := fun x0 _ _ =>
      ⌜x0 = ptr ∧
        ptr ≠ 0#64 ∧
        IsSwissTableReq req ∧
        1 ≤ liveTables ∧
        Pure.tableAllocCost req ≤ liveUsed ∧
        liveUsed ≤ netBudget⌝ ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      pool netBudget liveUsed liveTables sc)
    (post := fun _ _ _ =>
      pool netBudget (liveUsed - Pure.tableAllocCost req) (liveTables - 1) sc)

@[expose] def rrMemsetUninitCallSpec : CallSpec :=
  CallSpec.fn3 0
    (pre := fun dst _ n => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat)
    (post := fun dst c n ret =>
      ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝)

@[expose] def rrMemmoveCallSpec (dstBs srcBs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3 0
    (pre := fun dst src n =>
      ⌜dstBs.length = n.toNat ∧
        srcBs.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧
        src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗
      ptsTo src .full srcBs)
    (post := fun dst src _ ret =>
      ptsTo dst .full srcBs ∗
      ptsTo src .full srcBs ∗
      ⌜ret = dst⌝)

abbrev reserveRehashOneCallSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed freeStackNeed : Nat) : CallSpec :=
  CallSpec.fn4 (192 + Nat.max mallocStackNeed freeStackNeed)
    (pre := fun x0 x1 _ x3 =>
      ⌜x0 = mapPtr ∧
        x1 = 1#64 ∧
        x3 = 1#64 ∧
        (entries = [] ∨
          entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
            Pure.fullCapacity entries.length) ∧
        InsertBudgetOk entries k m netBudget liveUsed⌝ ∗
      U64MapOwn block mapPtr entries m ∗
      pool netBudget liveUsed (liveTableCount entries) sc)
    (post := fun _ _ _ _ _ =>
      ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
        ⌜entries₁ ≠ [] ∧
          0 < h₁.growthLeft.toNat ∧
          entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
          liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
          mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
          Pure.RefinesAssocMap entries₁ m⌝ ∗
        rawMapHdrOwn mapPtr .full h₁ ∗
        TableBackingOwn block h₁ entries₁ ∗
        pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc)

theorem hbReserveRehash_entryLocs_eq :
    hbReserveRehashHints.blockIns[0].ssaLocs =
      [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)] := rfl

theorem hbReserveRehash_retRegs_eq :
    hbReserveRehashHints.retRegs = [(.gpr 0#5, .i64)] := rfl

theorem hbReserveRehash_symAddr_0 (pl : LinkPlacement) (mcs : Nat) :
    (VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv).symAddr 0 =
      pl.symAddr rustAllocSym := rfl

theorem hbReserveRehash_symAddr_1 (pl : LinkPlacement) (mcs : Nat) :
    (VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv).symAddr 1 =
      pl.symAddr rustDeallocSym := rfl

theorem hbReserveRehash_symAddr_2 (pl : LinkPlacement) (mcs : Nat) :
    (VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv).symAddr 2 =
      pl.symAddr rustNoAllocShimSym := rfl

theorem hbReserveRehash_symAddr_3 (pl : LinkPlacement) (mcs : Nat) :
    (VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv).symAddr 3 =
      pl.symAddr "memmove" := rfl

theorem hbReserveRehash_symAddr_4 (pl : LinkPlacement) (mcs : Nat) :
    (VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv).symAddr 4 =
      pl.symAddr "memset" := rfl

/-- VDec V2 bridge for `reserveRehashAtom` requiring `veneerAt = none` only on the 5 live call
    sites (`0x29c`, `0x2a8`, `0x2d8`, `0x420`, `0x464`), excluding unreachable cold-panic blocks
    `45` (`0x3f4`) and `48` (`0x434`). -/
theorem lift_hbReserveRehash_v2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl_app : HashbrownAppPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (mcs : Nat) (spec : CallSpec) (hspec_sig : spec.sig = CallSig.c 4 1 (96 + mcs) .sysv)
    (hok : VDec.V2.FnV2Ok onExit
      (VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv)
      ctx hbReserveRehashIR spec) :
    AbiCallOk onExit (pl.atomAddr reserveRehashAtom.id) ctx spec.toAbiSpec .sysv := by
  let hints' : VDec.Lift.FnHints :=
    { hbReserveRehashHints with layout := { hbReserveRehashHints.layout with maxCalleeStack := mcs } }
  let cfg := VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv
  let pl' : LinkPlacement :=
    { pl with veneerAt := fun id off =>
        if id == reserveRehashAtom.id && (off == 0x3f4 || off == 0x434) then none
        else pl.veneerAt id off }
  have hven' : ctx ⊢ AtomVeneersLoaded reserveRehashAtom pl' := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    rw [show reserveRehashAtom = rINvMs6_NtCs89ugn4b1LpI_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCshFcXHcRlu86_18hashbrown_verified13FxBuildHasherE0EB1FAtom from rfl,
      hbReserveRehash_relocs_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpl_app.ven_rehash_shim
    · exact hpl_app.ven_rehash_alloc
    · exact hpl_app.ven_rehash_memset
    · simp [pl']
    · exact hpl_app.ven_rehash_dealloc
    · simp [pl']
    · exact hpl_app.ven_rehash_memmove
  have hlive_ne : ∀ off ∈ hbReserveRehashMachCFG.liveCallOffsets, off ≠ 0x3f4 ∧ off ≠ 0x434 :=
    fun off hoff => by
      have hall : (hbReserveRehashMachCFG.liveCallOffsets.all fun o =>
          (o != 0x3f4) && (o != 0x434)) = true := by decide +kernel
      simpa [Bool.and_eq_true, bne_iff_ne] using List.all_eq_true.mp hall off hoff
  have hcallees : ∀ sp0 : BitVec 64,
      VDec.Lift.CalleeAbiEnvTailSpOn onExit reserveRehashAtom pl ctx mcs
        (hints'.layout.frameSize + mcs) (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
        hbReserveRehashMachCFG.symSigs (VDec.V2.v2CalleeEnv onExit cfg)
        (· ∈ hbReserveRehashMachCFG.liveCallOffsets) hbReserveRehashMachCFG.sretSyms .sysv := fun sp0 => by
    have hpl' := VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn (onExit := onExit)
      (atom := reserveRehashAtom) (m := hbReserveRehashMachCFG) (hints := hints') (pl := pl')
      (ctx := ctx) (mcs := mcs) (flavor := .sysv) hven' (VDec.V2.allSigsStrong_ok (by decide +kernel)) sp0
    refine { call26_ok := ?_, jump26_ok := ?_, symAddr_ok := hpl'.symAddr_ok,
             selfCall_ok := hpl'.selfCall_ok, selfTailCall_ok := hpl'.selfTailCall_ok }
    · intro off symId sigTarget target addend argCount retCount irSpec hlive hhas hsig heff hva hr hleA hleR
      have ⟨hne1, hne2⟩ := hlive_ne off hlive
      have hok' := hpl'.call26_ok off symId sigTarget target addend argCount retCount irSpec
        hlive hhas hsig heff hva hr hleA hleR
      have hct : pl'.callTargetAddend reserveRehashAtom.id off target addend =
          pl.callTargetAddend reserveRehashAtom.id off target addend := by
        cases target <;> simp [pl', LinkPlacement.callTargetAddend, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase, hne1, hne2]
      have huw : pl'.isUndefWeakTarget target = pl.isUndefWeakTarget target := by cases target <;> rfl
      rwa [hct, huw] at hok'
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨r, hreloc, hrk, _, _⟩ _ _
      have hmem := (relocSiteAt_some hreloc).1
      rw [show reserveRehashAtom = rINvMs6_NtCs89ugn4b1LpI_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCshFcXHcRlu86_18hashbrown_verified13FxBuildHasherE0EB1FAtom from rfl,
        hbReserveRehash_relocs_eq] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hrk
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
  have hdec' : VDec.Lift.checkFnDecompiledGotAt reserveRehashAtom hbReserveRehashMachCFG hints'
      hbReserveRehashIR .sysv = true :=
    VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
      (by simpa [hints'] using VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs hbReserveRehash_decompiled) rfl
  have hread : ∀ rb0 : MachineRegs,
      VDec.V2.abiValsOfVals [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3] =
        spec.sig.readArgs rb0 := fun _ => by
    rw [hspec_sig]; rfl
  have hrets : ∀ rb' : MachineRegs,
      VDec.V2.abiValsOfVals [.i64 rb'.x0] = spec.sig.readRets rb' := fun _ => by
    rw [hspec_sig]; rfl
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' hbReserveRehashHints.blockIns[0] irSpec bridgeAbi .sysv :=
    { stackEq := by rw [show bridgeAbi.stackNeed = spec.sig.stackNeed from rfl, hspec_sig]; rfl
      pre_ok := fun rb0 =>
        Entails.trans
          (pure_sepConj_intro_left (⟨rfl, rfl, rfl, rfl, trivial⟩ :
              VDec.Lift.valsMatchEntryLocs rb0 hbReserveRehashHints.blockIns[0].ssaLocs
                [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3]) <| by
            simp only [bridgeAbi, irSpec, hread rb0]
            exact pure_sepConj_intro_left (by rw [hspec_sig]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩) Entails.rfl)
          (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0
            hbReserveRehashHints.blockIns[0].ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a)
            [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3])
      post_ok := fun rb0 rb' args retVals _ hvm hret => by
        rw [hbReserveRehash_entryLocs_eq] at hvm
        rw [show hints'.retRegs = [(.gpr 0#5, .i64)] from hbReserveRehash_retRegs_eq] at hret
        rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
        · cases hvm
        · cases v0 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
        · cases v0 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v1 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
        · cases v0 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v1 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v2 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
        · cases v0 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v1 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v2 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v3 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          rcases hvm with ⟨rfl, rfl, rfl, rfl⟩
          rcases retVals with _ | ⟨rv0, _ | _⟩
          · exact False.elim hret
          · cases rv0 with
            | i64 _ =>
              rcases hret with ⟨rfl, _⟩
              have hv : cfg.validRets [.i64 (rb'.readReg64 (.gpr 0#5))] = true := rfl
              dsimp only [irSpec, bridgeAbi]; rw [hv]; simp only [↓reduceIte]
              rw [show rb0.readReg64 (.gpr 0#5) = rb0.x0 from rfl,
                show rb0.readReg64 (.gpr 1#5) = rb0.x1 from rfl,
                show rb0.readReg64 (.gpr 2#5) = rb0.x2 from rfl,
                show rb0.readReg64 (.gpr 3#5) = rb0.x3 from rfl,
                show rb'.readReg64 (.gpr 0#5) = rb'.x0 from rfl,
                hread rb0, hrets rb']
              exact Entails.rfl
            | i32 _ => exact False.elim hret
            | v128 _ => exact False.elim hret
            | flags _ => exact False.elim hret
          · cases rv0 with
            | i64 _ => exact False.elim hret.2
            | i32 _ => exact False.elim hret
            | v128 _ => exact False.elim hret
            | flags _ => exact False.elim hret
        · cases v0 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v1 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v2 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm
          cases v3 <;> simp [VDec.Lift.valsMatchEntryLocs] at hvm }
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith (VDec.IR.AllocaBaseBoundsOk []) hbReserveRehashIR
        (VDec.V2.v2CalleeEnv onExit cfg) (irSpec sp0) := fun _ allocaBase args hab => by
    simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
    refine VDec.IR.IRReaches.pure_left fun hmatch =>
      VDec.IR.IRReaches.mono_posts (fun rv => ?_)
        (fun _ => by simp only [hbReserveRehashIR, VDec.IR.allocasUninit, sepConj_emp]; exact Entails.rfl)
        (VDec.V2.wpBlock_sound (hok allocaBase args hab hmatch))
    simp only [hbReserveRehashIR, VDec.IR.allocasUninit, sepConj_emp]
    cases cfg.validRets rv
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact sepExists_intro (fun R : SepProp => R) _
    · simp only [↓reduceIte]; exact Entails.rfl
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => VDec.IR.AllocaBaseBoundsOk [])
    reserveRehashAtom hbReserveRehashMachCFG hints' hbReserveRehashIR
    (fun _ => VDec.V2.v2CalleeEnv onExit cfg) irSpec bridgeAbi hbReserveRehashHints.blockIns[0]
    hcode (fun _ ht => by cases ht) hdec' hbReserveRehash_all64 rfl hcallees hbridge
    (fun _ _ _ _ _ _ _ hi => by cases hi) hirOk (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [show hbReserveRehashMachCFG.entryOff = 0 from rfl,
    show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
  rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
  exact Entails.rfl

end CaseStudies.Hashbrown.Proofs.V2

end
