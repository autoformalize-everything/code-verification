/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.Core.V4.L1.IslandCheck
public import ProofLib.Core.V4.L1.Sim
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.Testing.V4.CiscFixture

/-!
# ProofLib V4 Synthetic CISC `L0Machine`, `IslandMachineBridge`, & Cert 1 Checker (`ProofLib.Core.Testing.V4.L1CiscMachine`)

- **Layer / Role**: ISA-agnostic regression fixture (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Purpose**: Instantiates the generic `ProofLib.Core.V4.L1` interfaces (`L0Machine`,
  `IslandMachineBridge`, `L1BlockChecker`) directly on `CiscFixture.CiscState`, `ciscRawTable`,
  `ciscRawRel`, `ciscCallConvTable`, `ciscSyscallContract`, and `ciscArch` polymorphically over
  any `AtomSep.IPM.IpmLogic Prop_` carrier across both `LeakModel.erased` and `LeakModel.traced`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.L1CiscMachine

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.Testing.V4.CiscFixture

/-! ## 1. `CiscState` Location-Type & Cross-Module Kernel-Reducible `DecidableEq` -/

/-- Bijective natural index for `CiscReg` (kernel-reducible across modules). -/
@[expose] def ciscRegIdx : CiscReg → Nat
  | .rax => 0 | .rbx => 1 | .rcx => 2 | .rdx => 3 | .rsi => 4 | .rdi => 5
  | .rbp => 6 | .rsp => 7 | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .xmm0 => 12 | .xmm1 => 13

/-- Bijective natural index for `CiscFlag` (kernel-reducible across modules). -/
@[expose] def ciscFlagIdx : CiscFlag → Nat
  | .cf => 0 | .zf => 1 | .sf => 2 | .of => 3 | .pf => 4

/-- Bijective natural index for `CiscLoc` (kernel-reducible across modules). -/
@[expose] def ciscLocIdx : CiscLoc → Nat
  | .reg r => ciscRegIdx r
  | .flag f => 16 + ciscFlagIdx f
  | .pc => 24
  | .df => 25
  | .mxcsr => 26

theorem ciscLocIdx_inj {a b : CiscLoc} (h : ciscLocIdx a = ciscLocIdx b) : a = b := by
  have hr : ∀ r : CiscReg, ciscRegIdx r < 14 := fun r => by cases r <;> decide
  have hf : ∀ f : CiscFlag, ciscFlagIdx f < 5 := fun f => by cases f <;> decide
  cases a <;> cases b
  · rename_i r1 r2; cases r1 <;> cases r2 <;> simp_all [ciscLocIdx, ciscRegIdx]
  · rename_i r f; have := hr r; have := hf f; simp [ciscLocIdx] at h; omega
  · rename_i r; have := hr r; simp [ciscLocIdx] at h; omega
  · rename_i r; have := hr r; simp [ciscLocIdx] at h; omega
  · rename_i r; have := hr r; simp [ciscLocIdx] at h; omega
  · rename_i f r; have := hr r; have := hf f; simp [ciscLocIdx] at h; omega
  · rename_i f1 f2; cases f1 <;> cases f2 <;> simp_all [ciscLocIdx, ciscFlagIdx]
  · rename_i f; have := hf f; simp [ciscLocIdx] at h; omega
  · rename_i f; have := hf f; simp [ciscLocIdx] at h; omega
  · rename_i f; have := hf f; simp [ciscLocIdx] at h; omega
  · rename_i r; have := hr r; simp [ciscLocIdx] at h; omega
  · rename_i f; have := hf f; simp [ciscLocIdx] at h; omega
  · rfl
  · simp [ciscLocIdx] at h
  · simp [ciscLocIdx] at h
  · rename_i r; have := hr r; simp [ciscLocIdx] at h; omega
  · rename_i f; have := hf f; simp [ciscLocIdx] at h; omega
  · simp [ciscLocIdx] at h
  · rfl
  · simp [ciscLocIdx] at h
  · rename_i r; have := hr r; simp [ciscLocIdx] at h; omega
  · rename_i f; have := hf f; simp [ciscLocIdx] at h; omega
  · simp [ciscLocIdx] at h
  · simp [ciscLocIdx] at h
  · rfl

/-- Exposed kernel-reducible `DecidableEq CiscLoc` (avoids non-exposed `deriving DecidableEq`
    across `module` boundaries). -/
@[expose] def ciscLocDecEq (a b : CiscLoc) : Decidable (a = b) :=
  if h : ciscLocIdx a = ciscLocIdx b then isTrue (ciscLocIdx_inj h)
  else isFalse fun heq => h (congrArg ciscLocIdx heq)

/-- Static V4 type of every `CiscLoc` in `CiscFixture.CiscState`. -/
@[expose] def ciscLocTy : CiscLoc → Ty
  | .reg r => if ciscIsXmm r then .v128 else .int .w64
  | .flag _ => .bool
  | .pc => .int .w64
  | .df => .bool
  | .mxcsr => .int .w32

/-- `DecidableEq`-backed single-location writer on `CiscFixture.CiscState` (kernel-reducible
    across module boundaries without depending on non-exposed `deriving BEq`). -/
@[expose] def ciscWriteOneLocDec (s : CiscState) (loc : CiscLoc) (v : Val) : CiscState :=
  match loc with
  | .reg r =>
      if ciscIsXmm r then
        { s with xmm := fun r' => if r' = r then v.as128 else s.xmm r' }
      else
        { s with gpr := fun r' => if r' = r then v.as64 else s.gpr r' }
  | .flag f =>
      { s with flags := fun f' => if f' = f then v.asBool else s.flags f' }
  | .pc => { s with pc := v.as64 }
  | .df => { s with df := v.asBool }
  | .mxcsr => { s with mxcsr := v.asInt .w32 }

/-- Apply an ordered list of architectural location updates to `CiscState`. -/
@[expose] def ciscWriteLocsDec (s : CiscState) (updates : List (CiscLoc × Val)) : CiscState :=
  updates.foldl (fun st (l, v) => ciscWriteOneLocDec st l v) s

theorem ciscReadLoc_ty (s : CiscState) (l : CiscLoc) :
    (ciscReadLoc s l).ty = ciscLocTy l := by
  cases l with
  | reg r => cases r <;> rfl
  | flag _ => rfl
  | pc => rfl
  | df => rfl
  | mxcsr => rfl

theorem ciscReadLoc_writeOneLocDec_eq (s : CiscState) (l : CiscLoc) (v : Val)
    (hty : v.ty = ciscLocTy l) :
    ciscReadLoc (ciscWriteOneLocDec s l v) l = v := by
  cases l with
  | reg r =>
      cases r <;> cases v <;> simp_all [ciscLocTy, ciscIsXmm, ciscWriteOneLocDec, ciscReadLoc, Val.ty]
      all_goals (rename_i w bv; cases w <;> simp_all)
  | flag f =>
      cases f <;> cases v <;> simp_all [ciscLocTy, ciscWriteOneLocDec, ciscReadLoc, Val.ty]
  | pc =>
      cases v <;> simp_all [ciscLocTy, ciscWriteOneLocDec, ciscReadLoc, Val.ty]
      rename_i w bv; cases w <;> simp_all
  | df =>
      cases v <;> simp_all [ciscLocTy, ciscWriteOneLocDec, ciscReadLoc, Val.ty]
  | mxcsr =>
      cases v <;> simp_all [ciscLocTy, ciscWriteOneLocDec, ciscReadLoc, Val.ty]
      rename_i w bv; cases w <;> simp_all [Val.asInt_int]

theorem ciscReadLoc_writeOneLocDec_ne (s : CiscState) (l l' : CiscLoc) (v : Val) (hne : l' ≠ l) :
    ciscReadLoc (ciscWriteOneLocDec s l v) l' = ciscReadLoc s l' := by
  cases l with
  | reg r =>
      cases l' with
      | reg r' =>
          have hrr' : r' ≠ r := fun h => hne (congrArg CiscLoc.reg h)
          cases r <;> cases r' <;> simp_all [ciscWriteOneLocDec, ciscReadLoc, ciscIsXmm]
      | flag _ | pc | df | mxcsr =>
          cases r <;> simp [ciscWriteOneLocDec, ciscReadLoc, ciscIsXmm]
  | flag f =>
      cases l' with
      | flag f' =>
          have hff' : f' ≠ f := fun h => hne (congrArg CiscLoc.flag h)
          simp [ciscWriteOneLocDec, ciscReadLoc, hff']
      | reg r' => cases r' <;> simp [ciscWriteOneLocDec, ciscReadLoc, ciscIsXmm]
      | pc | df | mxcsr => simp [ciscWriteOneLocDec, ciscReadLoc]
  | pc =>
      cases l' with
      | pc => exact False.elim (hne rfl)
      | reg r' => cases r' <;> simp [ciscWriteOneLocDec, ciscReadLoc, ciscIsXmm]
      | flag _ | df | mxcsr => simp [ciscWriteOneLocDec, ciscReadLoc]
  | df =>
      cases l' with
      | df => exact False.elim (hne rfl)
      | reg r' => cases r' <;> simp [ciscWriteOneLocDec, ciscReadLoc, ciscIsXmm]
      | flag _ | pc | mxcsr => simp [ciscWriteOneLocDec, ciscReadLoc]
  | mxcsr =>
      cases l' with
      | mxcsr => exact False.elim (hne rfl)
      | reg r' => cases r' <;> simp [ciscWriteOneLocDec, ciscReadLoc, ciscIsXmm]
      | flag _ | pc | df => simp [ciscWriteOneLocDec, ciscReadLoc]

theorem ciscWriteOneLocDec_preserves_sp (s : CiscState) (l : CiscLoc) (v : Val)
    (hElig : ciscEligibleLoc l = true) :
    (ciscWriteOneLocDec s l v).gpr .rsp = s.gpr .rsp := by
  cases l with
  | reg r => cases r <;> simp_all [ciscEligibleLoc, ciscWriteOneLocDec, ciscIsXmm]
  | flag _ => rfl
  | pc | df | mxcsr => simp [ciscEligibleLoc] at hElig

theorem ciscWriteOneLocDec_preserves_tls (s : CiscState) (l : CiscLoc) (v : Val) :
    (ciscWriteOneLocDec s l v).tlsBase = s.tlsBase := by
  cases l with
  | reg r => cases r <;> rfl
  | flag _ | pc | df | mxcsr => rfl

theorem ciscWriteLocsDec_eligible_preserves_sp (s : CiscState)
    (outLocs : List CiscLoc) (outs : List Val)
    (hElig : ciscEligibleLocs outLocs = true) :
    (ciscWriteLocsDec s (outLocs.zip outs)).gpr .rsp = s.gpr .rsp := by
  induction outLocs generalizing s outs with
  | nil => rfl
  | cons l rest ih =>
      cases outs with
      | nil => rfl
      | cons v vs =>
          simp only [ciscEligibleLocs, List.all_cons, Bool.and_eq_true] at hElig
          change (ciscWriteLocsDec (ciscWriteOneLocDec s l v) (rest.zip vs)).gpr .rsp = s.gpr .rsp
          rw [ih (ciscWriteOneLocDec s l v) vs hElig.2,
            ciscWriteOneLocDec_preserves_sp s l v hElig.1]

theorem ciscWriteLocsDec_preserves_tls (s : CiscState) (ups : List (CiscLoc × Val)) :
    (ciscWriteLocsDec s ups).tlsBase = s.tlsBase := by
  induction ups generalizing s with
  | nil => rfl
  | cons p rest ih =>
      change (ciscWriteLocsDec (ciscWriteOneLocDec s p.1 p.2) rest).tlsBase = s.tlsBase
      rw [ih (ciscWriteOneLocDec s p.1 p.2), ciscWriteOneLocDec_preserves_tls]

/-! ## 2. Cross-Module Decidable Island Classifier & `CiscMachInsn` -/

/-- Cross-module kernel-reducible pure-island classifier matching `CiscFixture.ciscClassify`
    (using `DecidableEq` instead of non-exposed `deriving BEq`). -/
@[expose] def ciscClassifyDec : CiscInsn → Option (RawId × List CiscLoc × List CiscLoc)
  | .aesRound dst src =>
      if ciscIsXmm dst && ciscIsXmm src then
        some (rawAesRound, [.reg dst, .reg src], [.reg dst])
      else none
  | .div128Step divisor =>
      if (ciscRegIdx divisor != ciscRegIdx .rsp) && !ciscIsXmm divisor then
        some (rawDiv128Step, [.reg .rdx, .reg .rax, .reg divisor], [.reg .rax, .reg .rdx])
      else none
  | .fpAdd dst src =>
      if ciscIsXmm dst && ciscIsXmm src then
        some (rawFpAdd, [.reg dst, .reg src], [.reg dst])
      else none
  | .bsfUndef dst src =>
      if (ciscRegIdx dst != ciscRegIdx .rsp) && (ciscRegIdx src != ciscRegIdx .rsp) &&
          !ciscIsXmm dst && !ciscIsXmm src then
        some (rawBsfUndef, [.reg src], [.reg dst])
      else none
  | .nop => none

/-- Single-step relation for `CiscInsn` using `ciscWriteLocsDec` (matching `CiscFixture.ciscStep`). -/
@[expose] def ciscStepDec (cfg : CiscCallCfg) (insn : CiscInsn) (s s' : CiscState)
    (effs : List (AsmCore.Effect CiscDivW)) : Prop :=
  match insn with
  | .aesRound dst src =>
      ciscIsXmm dst = true ∧ ciscIsXmm src = true ∧
      ∃ outs,
        ciscRawRel cfg rawAesRound ([.reg dst, .reg src].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocsDec s ([.reg dst].zip outs) ∧
        effs = [.pc s.pc]
  | .div128Step divisor =>
      divisor ≠ .rsp ∧ ciscIsXmm divisor = false ∧
      ∃ outs,
        ciscRawRel cfg rawDiv128Step
          ([.reg .rdx, .reg .rax, .reg divisor].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocsDec s ([.reg .rax, .reg .rdx].zip outs) ∧
        effs = [.pc s.pc, .divOp .w128 false (s.gpr .rdx) (s.gpr divisor)]
  | .fpAdd dst src =>
      ciscIsXmm dst = true ∧ ciscIsXmm src = true ∧
      ∃ outs,
        ciscRawRel cfg rawFpAdd ([.reg dst, .reg src].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocsDec s ([.reg dst].zip outs) ∧
        effs = [.pc s.pc, .varTime]
  | .bsfUndef dst src =>
      dst ≠ .rsp ∧ src ≠ .rsp ∧ ciscIsXmm dst = false ∧ ciscIsXmm src = false ∧
      ∃ outs,
        ciscRawRel cfg rawBsfUndef ([.reg src].map (ciscReadLoc s)) outs ∧
        s' = ciscWriteLocsDec s ([.reg dst].zip outs) ∧
        effs = [.pc s.pc]
  | .nop =>
      s' = s ∧ effs = [.pc s.pc]

theorem ciscClassifyDec_outTys (insn : CiscInsn) (r : RawId) (inLocs outLocs : List CiscLoc)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hCls : ciscClassifyDec insn = some (r, inLocs, outLocs))
    (hTbl : ciscRawTable r = some (eff, timing, retTys)) :
    outLocs.map ciscLocTy = retTys := by
  cases insn with
  | aesRound dst src =>
      simp only [ciscClassifyDec] at hCls
      split at hCls
      · rename_i hCond
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        simp only [ciscRawTable, rawAesRound, Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, _, rfl⟩
        cases dst <;> simp_all [ciscIsXmm, ciscLocTy]
      · cases hCls
  | div128Step divisor =>
      simp only [ciscClassifyDec] at hCls
      split at hCls
      · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        simp only [ciscRawTable, rawDiv128Step, Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, _, rfl⟩
        rfl
      · cases hCls
  | fpAdd dst src =>
      simp only [ciscClassifyDec] at hCls
      split at hCls
      · rename_i hCond
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        simp only [ciscRawTable, rawFpAdd, Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, _, rfl⟩
        cases dst <;> simp_all [ciscIsXmm, ciscLocTy]
      · cases hCls
  | bsfUndef dst src =>
      simp only [ciscClassifyDec] at hCls
      split at hCls
      · rename_i hCond
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        simp only [ciscRawTable, rawBsfUndef, Option.some.injEq, Prod.mk.injEq] at hTbl
        rcases hTbl with ⟨_, _, rfl⟩
        cases dst <;> simp_all [ciscIsXmm, ciscLocTy]
      · cases hCls
  | nop =>
      simp only [ciscClassifyDec] at hCls
      cases hCls

theorem ciscRawRel_tys (cfg : CiscCallCfg) (r : RawId) (ins outs : List Val)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hTbl : ciscRawTable r = some (eff, timing, retTys))
    (hRel : ciscRawRel cfg r ins outs) :
    outs.map Val.ty = retTys := by
  match r with
  | 0 =>
      simp only [ciscRawTable, Option.some.injEq, Prod.mk.injEq] at hTbl
      rcases hTbl with ⟨_, _, rfl⟩
      simp only [ciscRawRel] at hRel
      subst hRel; rfl
  | 1 =>
      simp only [ciscRawTable, Option.some.injEq, Prod.mk.injEq] at hTbl
      rcases hTbl with ⟨_, _, rfl⟩
      simp only [ciscRawRel] at hRel
      subst hRel; rfl
  | 2 =>
      simp only [ciscRawTable, Option.some.injEq, Prod.mk.injEq] at hTbl
      rcases hTbl with ⟨_, _, rfl⟩
      simp only [ciscRawRel] at hRel
      subst hRel; rfl
  | 3 =>
      simp only [ciscRawTable, Option.some.injEq, Prod.mk.injEq] at hTbl
      rcases hTbl with ⟨_, _, rfl⟩
      simp only [ciscRawRel] at hRel
      split at hRel
      · obtain ⟨_, rfl⟩ := hRel; rfl
      · subst hRel; rfl
  | _ + 4 =>
      simp only [ciscRawTable] at hTbl
      cases hTbl

/-- Map V4 scalar width `W` to `CiscDivW`. -/
@[expose] def ciscDivWOf : W → CiscDivW
  | .w8 => .w8
  | .w16 => .w16
  | .w32 => .w32
  | .w64 => .w64

/-- Dynamic concrete effects for `.leakInputs` CISC islands (`rawDiv128Step` emits `.divOp .w128`). -/
@[expose] def ciscRawInputsEffs (id : RawId) (ins : List Val) : List (AsmCore.Effect CiscDivW) :=
  if id == rawDiv128Step then
    [.divOp .w128 false (argAt ins 0).as64 (argAt ins 2).as64]
  else
    []

theorem ciscRawInputsEffs_ctSafe (id : RawId) (ins : List Val) :
    CtSafeEffects (ciscRawInputsEffs id ins) := by
  unfold ciscRawInputsEffs
  split
  · intro e he
    simp only [List.mem_singleton] at he
    subst he; rfl
  · intro e he; cases he

/-- Concrete `LeakEvent` → `List (AsmCore.Effect CiscDivW)` translator for the CISC fixture. -/
@[expose] def ciscTranslateLeak : LeakEvent → List (AsmCore.Effect CiscDivW) :=
  defaultTranslateLeakEvent ciscDivWOf ciscRawInputsEffs

/-! ## 3. Synthetic CISC Machine Instruction Set & `L0Machine` Instance -/

/-- Decoded L0 instruction set covering both `CiscFixture.CiscInsn` pure islands and the
    adversarial CISC fixture shapes (`shape1`..`shape8` + bonus `switch`/`storeExcl`). -/
inductive CiscMachInsn where
  | island (i : CiscInsn)
  | shapeBlock (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

instance : BEq CiscMachInsn where
  beq a b := decide (a = b)

/-- Minimal architectural separation-logic hooks supplying concrete `execAtEff`, `stateOwn`,
    `ctTraceOwn`, and `ditOwn` over any `IpmLogic Prop_` carrier. -/
structure CiscMachineHooks (Prop_ : Type) (L : IpmLogic Prop_) where
  execAtEff :
    (AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop) →
      BitVec 64 → Prop_
  execAtEff_mono : ∀ {onExit1 onExit2} (pc : BitVec 64),
    (∀ o tr, onExit1 o tr → onExit2 o tr) →
    L.Entails (execAtEff onExit1 pc) (execAtEff onExit2 pc)
  execAtEff_bupd : ∀ onExit (pc : BitVec 64),
    L.Entails (L.bupd (execAtEff onExit pc)) (execAtEff onExit pc)
  stateOwn : CiscState → Prop_
  ctTraceOwn : List (AsmCore.Effect CiscDivW) → Prop_
  ditOwn : AtomSep.Dfrac → Bool → Prop_
  ditOwn_discarded_pers : ∀ b, L.Persistent (ditOwn .discarded b)

/-- Instantiate `L0Machine` directly on `CiscFixture.CiscState` and `ciscArch L`, maintaining
    real fail-closed `AsmCore.ctTrace? tr = some tr` in `leakInv` under `LeakModel.traced`,
    with optional link-register location `lrLoc?` (`none` for implicit-stack CISC, `some lr`
    for link-register conventions). -/
@[expose] def ciscL0Machine {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (lrLoc? : Option CiscLoc := none) :
    L0Machine Prop_ (ciscArch L) CiscMachInsn where
  State := CiscState
  locDecEq := ciscLocDecEq
  execAtEff := H.execAtEff
  execAtEff_mono := H.execAtEff_mono
  execAtEff_bupd := H.execAtEff_bupd
  stateOwn := H.stateOwn
  locTy := ciscLocTy
  readLoc := ciscReadLoc
  readLoc_ty := ciscReadLoc_ty
  writeLoc := ciscWriteOneLocDec
  readLoc_writeLoc_eq := ciscReadLoc_writeOneLocDec_eq
  readLoc_writeLoc_ne := ciscReadLoc_writeOneLocDec_ne
  spLoc := .reg .rsp
  lrLoc? := lrLoc?
  readSp := fun s => s.gpr .rsp
  readLoc_sp := fun _ => rfl
  readTls := fun s => s.tlsBase
  ctTraceOwn := H.ctTraceOwn
  ditOwn := H.ditOwn
  ditOwn_discarded_pers := H.ditOwn_discarded_pers
  leakInv := fun tr => L.pure (AsmCore.ctTrace? tr = some tr)
  divWOf := ciscDivWOf
  translateLeak := ciscTranslateLeak
  leakInv_pc := fun pc tr => by
    letI : IpmLogic Prop_ := L
    change L.Entails
      (L.sepConj (H.ditOwn .discarded true) (L.pure (AsmCore.ctTrace? tr = some tr)))
      (L.bupd (L.pure (AsmCore.ctTrace? (tr ++ [.pc pc]) = some (tr ++ [.pc pc]))))
    rw [L.sepConj_comm (H.ditOwn .discarded true) (L.pure _)]
    apply L.pure_sepConj_elim_left
    intro hTr
    exact L.entails_trans (IpmLogic.affine_elim _)
      (L.entails_trans (L.pure_intro (ctTrace?_append hTr (ctTrace?_pc pc))) (L.bupd_intro _))
  leakInv_event := fun ev tr => by
    letI : IpmLogic Prop_ := L
    dsimp only [ciscArch] at tr ⊢
    change L.Entails
      (L.sepConj (L.pure ev.preservesCT) (L.pure (AsmCore.ctTrace? tr = some tr)))
      (L.bupd (L.pure (AsmCore.ctTrace? (tr ++ ciscTranslateLeak ev) =
        some (tr ++ ciscTranslateLeak ev))))
    apply L.pure_sepConj_elim_left
    intro hCt
    apply L.pure_elim
    intro hTr
    have hEv := ctTrace?_defaultTranslateLeakEvent ciscDivWOf ciscRawInputsEffs
      ciscRawInputsEffs_ctSafe hCt
    exact L.entails_trans (L.pure_intro (ctTrace?_append hTr hEv)) (L.bupd_intro _)

/-- Cross-module kernel-reducible `IsaIslandSpec` for `CiscMachInsn`, sharing `CiscFixture`'s
    `ciscRawTable`, `ciscRawRel`, `ciscEligibleLocs`, and `ciscReadLoc`. -/
@[expose] def ciscMachIslandSpec :
    IsaIslandSpec CiscMachInsn CiscState CiscCallCfg CiscLoc CiscDivW where
  table := ciscRawTable
  classify
    | .island i => ciscClassifyDec i
    | .shapeBlock _ => none
  rawRel := ciscRawRel
  rawRel_len := ciscIslandSpec.rawRel_len
  eligibleLocs := ciscEligibleLocs
  readLoc := ciscReadLoc
  writeLocs := ciscWriteLocsDec
  step cfg insn s s' effs :=
    match insn with
    | .island i => ciscStepDec cfg i s s' effs
    | .shapeBlock _ => False
  classify_eligible := by
    intro insn r inLocs outLocs hCls
    cases insn with
    | shapeBlock _ => cases hCls
    | island i =>
        cases i with
        | aesRound dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · rename_i hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              cases dst <;> cases src <;> simp_all [ciscIsXmm, ciscEligibleLocs, ciscEligibleLoc]
            · cases hCls
        | div128Step divisor =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · rename_i hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              cases divisor <;> revert hCond <;> decide
            · cases hCls
        | fpAdd dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · rename_i hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              cases dst <;> cases src <;> simp_all [ciscIsXmm, ciscEligibleLocs, ciscEligibleLoc]
            · cases hCls
        | bsfUndef dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · rename_i hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              cases dst <;> cases src <;> revert hCond <;> decide
            · cases hCls
        | nop => simp [ciscClassifyDec] at hCls
  classify_table := by
    intro insn r inLocs outLocs hCls
    cases insn with
    | shapeBlock _ => cases hCls
    | island i =>
        cases i with
        | aesRound dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              exact ⟨.pureDet, .ditSafe, [.v128], rfl, rfl⟩
            · cases hCls
        | div128Step divisor =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              exact ⟨.pureDet, .leakInputs, [.int .w64, .int .w64], rfl, rfl⟩
            · cases hCls
        | fpAdd dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              exact ⟨.pureDet, .varTime, [.v128], rfl, rfl⟩
            · cases hCls
        | bsfUndef dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              exact ⟨.pureUndef, .ditSafe, [.int .w64], rfl, rfl⟩
            · cases hCls
        | nop => simp [ciscClassifyDec] at hCls
  classify_sound := by
    intro cfg insn r inLocs outLocs s s' effs hCls hStep
    cases insn with
    | shapeBlock _ => cases hCls
    | island i =>
        cases i with
        | aesRound dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              rcases hStep with ⟨_, _, outs, hRel, hState, rfl⟩
              refine ⟨outs, hRel, hState, fun _ e he => ?_⟩
              simp only [List.mem_singleton] at he; subst he; trivial
            · cases hCls
        | div128Step divisor =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              rcases hStep with ⟨_, _, outs, hRel, hState, rfl⟩
              refine ⟨outs, hRel, hState, fun hDit => ?_⟩
              simp [rawTiming?, ciscRawTable, rawDiv128Step] at hDit
            · cases hCls
        | fpAdd dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              rcases hStep with ⟨_, _, outs, hRel, hState, rfl⟩
              refine ⟨outs, hRel, hState, fun hDit => ?_⟩
              simp [rawTiming?, ciscRawTable, rawFpAdd] at hDit
            · cases hCls
        | bsfUndef dst src =>
            simp only [ciscClassifyDec] at hCls
            split at hCls
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
              rcases hCls with ⟨rfl, rfl, rfl⟩
              rcases hStep with ⟨_, _, _, _, outs, hRel, hState, rfl⟩
              refine ⟨outs, hRel, hState, fun _ e he => ?_⟩
              simp only [List.mem_singleton] at he; subst he; trivial
            · cases hCls
        | nop => simp [ciscClassifyDec] at hCls

/-- Build `IslandMachineBridge` for `ciscL0Machine` and `ciscMachIslandSpec` from a single
    per-island `step_wp` hook, discharging every structural, typing, SP/TLS-preservation, and
    table-agreement obligation once and for all. -/
@[expose] def ciscIslandBridge {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L)
    (step_wp :
      ∀ (lm : LeakModel) (ctx : Prop_) (cfg : CiscCallCfg)
        (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
        (pc nextPc : BitVec 64) (insn : CiscMachInsn) (r : RawId) (inLocs outLocs : List CiscLoc)
        (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
        (s : CiscState) (tr : List (AsmCore.Effect CiscDivW)),
        ciscMachIslandSpec.classify insn = some (r, inLocs, outLocs) →
        ciscMachIslandSpec.table r = some (eff, timing, retTys) →
        (lm = .traced → timing ≠ .varTime) →
        L.Entails
          (L.sepConj (l1Ctx (ciscL0Machine L H) lm ctx)
            (L.sepConj (H.stateOwn s) (ctTraceMode (ciscL0Machine L H) lm tr)))
          ((ciscL0Machine L H).wpAtEffAt onExit pc nextPc
            (L.sepExistsT fun s' : CiscState =>
              L.sepExistsT fun effs : List (AsmCore.Effect CiscDivW) =>
                L.sepConj
                  (L.pure (
                    ciscMachIslandSpec.step cfg insn s s' effs ∧
                    (timing = .ditSafe → effs = [.pc pc]) ∧
                    (timing = .leakInputs →
                      effs = .pc pc :: ciscTranslateLeak (.rawInputs r (inLocs.map (ciscReadLoc s))))))
                  (L.sepConj (H.stateOwn s')
                    (ctTraceMode (ciscL0Machine L H) lm (tr ++ effs)))))) :
    IslandMachineBridge (ciscL0Machine L H) ciscMachIslandSpec where
  rawTable_eq := rfl
  rawRel_eq := rfl
  readLoc_eq := rfl
  writeLocs_eq := rfl
  classify_outTys := by
    intro insn r inLocs outLocs eff timing retTys hCls hTbl
    cases insn with
    | island i => exact ciscClassifyDec_outTys i r inLocs outLocs eff timing retTys hCls hTbl
    | shapeBlock _ => cases hCls
  rawRel_tys := ciscRawRel_tys
  eligible_preserves_sp := ciscWriteLocsDec_eligible_preserves_sp
  eligible_preserves_tls := fun s outLocs outs _ =>
    ciscWriteLocsDec_preserves_tls s (outLocs.zip outs)
  stepCond := fun _ _ _ _ _ _ _ => True
  step_wp := fun lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr
      hCls hTbl hNotVarTime _ =>
    step_wp lm ctx cfg onExit pc nextPc insn r inLocs outLocs eff timing retTys s tr
      hCls hTbl hNotVarTime

/-! ## 4. Decidable Cert 1 Block Checker for CISC Fixture Shapes -/

/-- Decidable `Nodup` helper for `CiscLoc` lists (cross-module kernel-reducible via `ciscLocIdx`). -/
@[expose] def ciscLocsNodup : List CiscLoc → Bool
  | [] => true
  | l :: rest => !rest.any (fun x => ciscLocIdx x == ciscLocIdx l) && ciscLocsNodup rest

theorem ciscLocsNodup_sound : ∀ ls : List CiscLoc, ciscLocsNodup ls = true → ls.Nodup
  | [], _ => .nil
  | l :: rest, h => by
      simp only [ciscLocsNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq] at h
      refine List.nodup_cons.mpr ⟨?_, ciscLocsNodup_sound rest h.2⟩
      intro hmem
      exact h.1 l hmem rfl

/-- Check whether `op` is admissible under `lm` (in `.traced` mode, `.isaRaw` with `.varTime`
    fails closed). -/
@[expose] def ciscOpLeakOk (lm : LeakModel) (op : Op) : Bool :=
  match lm, op with
  | .traced, .isaRaw r _ =>
      match rawTiming? ciscRawTable r with
      | some .varTime => false
      | some _ => true
      | none => false
  | _, _ => true

/-- Check that every op in `blk.ops` is leak-admissible under `lm` and `mb.staticPcs.length ==
    mb.insns.length` and `mb` carries a non-empty static PC skeleton. -/
@[expose] def ciscCheckBlockCore (lm : LeakModel) (mb : MachBlock CiscMachInsn)
    (blk : V4Block) : Bool :=
  (mb.staticPcs.length == mb.insns.length) &&
    !mb.staticPcs.isEmpty &&
    blk.ops.all (ciscOpLeakOk lm)

/-- Check entry invariants for `(mcfg, fn)` against `ciscCallConvTable`. -/
@[expose] def ciscCheckEntry (mcfg : MachCFG CiscMachInsn) (fn : V4Fn) : Bool :=
  match ciscCallConvTable.lookup fn.cc with
  | none => false
  | some cc =>
      (mcfg.entry == fn.entry) &&
      (mcfg.blocks.length == fn.blocks.length) &&
      ciscLocsNodup cc.argLocs &&
      ciscFnWf fn

/-- Per-block entry location map for the CISC fixture checker:
    entry block uses `LocMap.ofParams cc.argLocs`; auxiliary blocks use their standard parameter
    locations (matching `shape4_repMovsq` and `shape_switch_and_storeExcl`). -/
@[expose] def ciscEntryLocs (_mcfg : MachCFG CiscMachInsn) (fn : V4Fn) (blkId : BlockId) :
    LocMap CiscLoc :=
  letI : DecidableEq CiscLoc := ciscLocDecEq
  if blkId == fn.entry then
    match ciscCallConvTable.lookup fn.cc with
    | some cc => LocMap.ofParams cc.argLocs
    | none => []
  else
    match fn.blocks[blkId]? with
    | some blk =>
        match blk.params.length with
        | 0 => []
        | 1 => LocMap.ofParams [.reg .rdi]
        | 2 => LocMap.ofParams [.reg .rdi, .reg .rsi]
        | 3 => LocMap.ofParams [.reg .rdi, .reg .rsi, .reg .rcx]
        | _ => []
    | none => []

/-- Per-block callee-saved tracking map for the CISC fixture checker (all non-SP preserved
    locations remain `.inReg`). -/
@[expose] def ciscBlkSaved (_mcfg : MachCFG CiscMachInsn) (fn : V4Fn) (_blkId : BlockId) :
    PreservedMap CiscLoc :=
  letI : DecidableEq CiscLoc := ciscLocDecEq
  match ciscCallConvTable.lookup fn.cc with
  | some cc => PreservedMap.allInReg (.reg .rsp) cc
  | none => []

/-- Pure computable Cert 1 check data for `ciscL0Machine` (zero `Prop_`/`L`/`H`/`ctx`
    dependencies so `checkL0L1` and `checkL0L1Slice` reduce cleanly by `decide +kernel`). -/
@[expose] def ciscCheckData (lm : LeakModel) : L1CheckData CiscMachInsn where
  checkEntry := ciscCheckEntry
  checkBlock := fun _ _ _ mb blk => ciscCheckBlockCore lm mb blk

/-- Construct a concrete decidable `L1BlockChecker` for the CISC fixture from a per-block
    simulation witness, so `checkL0L1 (ciscCheckData lm)` and sharded
    `checkL0L1Slice (ciscCheckData lm)` reduce via `decide +kernel` and compose directly through
    `l0ToL1_sound_of_blocks_{fuel,acyclic}` and `l0ToL1_sound_of_check_{fuel,acyclic}`. -/
@[expose] def mkCiscCert1Checker {Prop_ : Type} (L : IpmLogic Prop_)
    (H : CiscMachineHooks Prop_ L) (lm : LeakModel) (ctx : Prop_)
    (hBlockSim : ∀ (mcfg : MachCFG CiscMachInsn) (fn : V4Fn) (cc : CallConv CiscLoc)
      (blkId : BlockId) (mb : MachBlock CiscMachInsn) (blk : V4Block),
      ciscCallConvTable.lookup fn.cc = some cc →
      ciscCheckBlockCore lm mb blk = true →
      BlockSimOk (ciscL0Machine L H) lm ctx cc mcfg (ciscEntryLocs mcfg fn) (fun _ => 0)
        (ciscBlkSaved mcfg fn) (fun _ => .inReg) blkId mb blk) :
    L1BlockChecker Prop_ (ciscArch L) CiscMachInsn (ciscL0Machine L H) lm ctx where
  data := ciscCheckData lm
  ccTable := ciscCallConvTable
  entryLocs := ciscEntryLocs
  blkSpOff := fun _ _ _ => 0
  blkSaved := ciscBlkSaved
  blkRetState := fun _ _ _ => .inReg
  checkEntry_sound := by
    intro mcfg fn h
    simp only [ciscCheckData, ciscCheckEntry] at h
    cases hcc : ciscCallConvTable.lookup fn.cc with
    | none => rw [hcc] at h; cases h
    | some cc =>
        rw [hcc] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨cc, rfl, h.1.1.1, ?_, rfl, ?_, rfl, ciscLocsNodup_sound cc.argLocs h.1.2, h.1.1.2⟩
        · simp only [ciscEntryLocs, beq_self_eq_true, ↓reduceIte, hcc]
          rfl
        · simp only [ciscBlkSaved, hcc]
          rfl
  checkBlock_sound := hBlockSim

end ProofLib.Core.Testing.V4.L1CiscMachine
