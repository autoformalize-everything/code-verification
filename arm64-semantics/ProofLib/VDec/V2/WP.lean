/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import ProofLib.ABI.V2.CAbiArch
public import ProofLib.IPM.Arm64
public import ProofLib.Specs.Allocator
public import ProofLib.VDec.IR.WP
public import ProofLib.VDec.V2.WPGeneric

/-!
# AArch64 IPM-Native Weakest Precondition Instantiation (`ProofLib.VDec.V2.WP`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**: Re-exports the architecture-neutral `ProofLib.VDec.V2.WPGeneric` core and
  instantiates `arm64V2Arch` / `arm64CAbiArch` together with zero-cost AArch64 abbreviations
  (`ClosedWP`, `wpModal`, `wpOp`, `wpOps`, `wpSwitch`, `wpTerm`, `wpBlock`, `FnV2Ok`).
-/

public section

set_option autoImplicit false

namespace VDec.V2

open Arm64 Arm64.Process AtomSep AtomSep.IPM AtomSep.ABI.V2 VDec.IR

/-- AArch64 `AtomSep.SepProp` specialization of `ClosedWPG`. -/
abbrev ClosedWP (R : SepProp) : Prop := ClosedWPG R

/-- AArch64 `AtomSep.SepProp` specialization of `wpModalG`. -/
abbrev wpModal (Q : SepProp) : SepProp := wpModalG Q

theorem wpModal_intro (Q : SepProp) : Q ⊢ wpModal Q := wpModalG_intro (L := instIpmLogicAtomSep) Q
theorem wpModal_mono {Q1 Q2 : SepProp} (h : Q1 ⊢ Q2) : wpModal Q1 ⊢ wpModal Q2 :=
  wpModalG_mono (L := instIpmLogicAtomSep) h
theorem wpModal_frame (Q R : SepProp) : (wpModal Q ∗ R) ⊢ wpModal (Q ∗ R) :=
  wpModalG_frame (L := instIpmLogicAtomSep) Q R
theorem wpModal_bind (Q1 Q2 : SepProp) : (wpModal Q1 ∗ (Q1 -∗ wpModal Q2)) ⊢ wpModal Q2 :=
  wpModalG_bind (L := instIpmLogicAtomSep) Q1 Q2
theorem wpModal_idem (Q : SepProp) : wpModal (wpModal Q) ⊢ wpModal Q :=
  wpModalG_idem (L := instIpmLogicAtomSep) Q
theorem wpModal_bupd (Q : SepProp) : (|==> wpModal Q) ⊢ wpModal Q :=
  wpModalG_bupd (L := instIpmLogicAtomSep) Q
theorem wpModal_uninit {Q : SepProp} (addr : BitVec 64) (len : Nat) (P : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ P) ⊢ wpModal Q) :
    (ptsToUninit addr len ∗ P) ⊢ wpModal Q :=
  wpModalG_uninit (L := instIpmLogicAtomSep) addr len P h


/-! ## 7. AArch64 (`AtomSep.SepProp`) Instantiation & Backwards-Compatible Aliases -/

/-- Check whether `sig` matches a compiled AArch64 VDec call site (`isSret`, GPR/SIMD arg counts,
    GPR/SIMD return counts, maximum callee stack budget, and ABI flavor). -/
@[expose] def _root_.AtomSep.ABI.V2.CallSig.fitsCall (sig : CallSig) (isSret : Bool)
    (nGprArgs retCount maxStack : Nat) (flavor : AbiFlavor)
    (nSimdArgs nSimdRets : Nat := 0) : Bool :=
  nGprArgs ≤ 8 &&
  nSimdArgs ≤ 8 &&
  retCount ≤ 2 &&
  nSimdRets ≤ 8 &&
  (sig.argLocs ==
    (if isSret then .sret :: RegLoc.gprs nGprArgs else RegLoc.gprs nGprArgs) ++
      RegLoc.simds nSimdArgs) &&
  (sig.retLocs == RegLoc.gprs retCount ++ RegLoc.simds nSimdRets) &&
  decide (sig.stackNeed ≤ maxStack) &&
  (sig.flavor == flavor)

/-- Per-function ABI & symbol-resolution configuration for AArch64 VDec V2 weakest preconditions. -/
structure CallCfg where
  symAddr        : SymId → BitVec 64
  symSig?        : SymId → Option (Nat × Nat) := fun _ => none
  maxCalleeStack : Nat := 0
  maxTailStack   : Nat := maxCalleeStack
  sretSyms       : List SymId := []
  flavor         : AbiFlavor := .sysv
  retCount       : Nat := 0
  symSimdSig     : SymId → Nat × Nat := fun _ => (0, 0)
  vretCount      : Nat := 0

/-- Single-entry value well-formedness matching an AArch64 `RegLoc`. -/
@[expose, reducible] def _root_.AtomSep.ABI.V2.RegLoc.matchesVal : RegLoc → Val → Prop
  | .x _,  .i64 _  => True
  | .sret, .i64 _  => True
  | .v _,  .v128 _ => True
  | _,     _       => False

/-- Entry argument list well-typedness against `List RegLoc`. -/
@[expose] def ArgsMatchLocs : List RegLoc → List Val → Prop
  | [], [] => True
  | l :: ls, v :: vs => l.matchesVal v ∧ ArgsMatchLocs ls vs
  | _, _ => False

/-- Entry argument list well-typedness against `sig.argLocs`. -/
@[expose, reducible] def ArgsMatchSig (sig : CallSig) (args : List Val) : Prop :=
  ArgsMatchLocs sig.argLocs args

/-- Effective expected GPR return count for a direct `tailCall`/`callNoRet` symbol. -/
@[expose, reducible] def CallCfg.symRetCount (cfg : CallCfg) (sym : SymId)
    (fallback : Nat) : Nat :=
  match cfg.symSig? sym with
  | some (_, rc) => rc
  | none => fallback

/-- Decide whether `sig` agrees with the call configuration at a direct (`some sym`) or
    indirect (`none`) call site (including FP/SIMD `v0..v7` argument and return counts). -/
@[expose, reducible] def CallCfg.checkCall (cfg : CallCfg)
    (sym? : Option SymId) (nIrArgs retCount : Nat) (sig : CallSig)
    (isSretInd : Bool := false) (nSimdArgs nSimdRets : Nat := 0) : Bool :=
  match sym? with
  | some sym =>
      let isSret := cfg.sretSyms.contains sym
      let (vargSig, vretSig) := cfg.symSimdSig sym
      let sretOff := if isSret then 1 else 0
      let nGprArgs := nIrArgs - sretOff - vargSig
      decide (sretOff + vargSig ≤ nIrArgs) &&
      (vargSig == nSimdArgs) &&
      (vretSig == nSimdRets) &&
      symSigMatches cfg.symSig? sym nGprArgs retCount &&
      sig.fitsCall isSret nGprArgs retCount cfg.maxCalleeStack cfg.flavor vargSig vretSig
  | none =>
      let sretOff := if isSretInd then 1 else 0
      let nGprArgs := nIrArgs - sretOff - nSimdArgs
      decide (sretOff + nSimdArgs ≤ nIrArgs) &&
      sig.fitsCall isSretInd nGprArgs retCount cfg.maxCalleeStack cfg.flavor nSimdArgs nSimdRets

/-- Decide whether `sig` agrees with the call configuration at a direct tail-call site
    (using `max cfg.maxCalleeStack cfg.maxTailStack`, which includes the caller's popped `frameSize`). -/
@[expose, reducible] def CallCfg.checkTailCall (cfg : CallCfg)
    (sym : SymId) (nIrArgs retCount : Nat) (sig : CallSig)
    (nSimdArgs nSimdRets : Nat := 0) : Bool :=
  let isSret := cfg.sretSyms.contains sym
  let (vargSig, vretSig) := cfg.symSimdSig sym
  let sretOff := if isSret then 1 else 0
  let nGprArgs := nIrArgs - sretOff - vargSig
  decide (sretOff + vargSig ≤ nIrArgs) &&
  (vargSig == nSimdArgs) &&
  (vretSig == nSimdRets) &&
  symSigMatches cfg.symSig? sym nGprArgs retCount &&
  sig.fitsCall isSret nGprArgs retCount (max cfg.maxCalleeStack cfg.maxTailStack) cfg.flavor vargSig vretSig

/-- Any valid non-tail `checkCall` automatically satisfies `checkTailCall`. -/
theorem CallCfg.checkTailCall_of_checkCall {cfg : CallCfg} {sym : SymId}
    {nIrArgs retCount nSimdArgs nSimdRets : Nat} {sig : CallSig}
    (h : cfg.checkCall (some sym) nIrArgs retCount sig false nSimdArgs nSimdRets = true) :
    cfg.checkTailCall sym nIrArgs retCount sig nSimdArgs nSimdRets = true := by
  unfold CallCfg.checkCall at h
  unfold CallCfg.checkTailCall
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hfits := h.2
  unfold CallSig.fitsCall at hfits ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfits ⊢
  exact ⟨⟨hfits.1.1, Nat.le_trans hfits.1.2 (Nat.le_max_left _ _)⟩, hfits.2⟩

/-- Canonical AArch64 `V2Arch` instance backed by `arm64VDecWorld` and `instIpmLogicAtomSep`. -/
@[expose, reducible] def arm64V2Arch : V2Arch SepProp where
  fp := arm64FpSemantics
  logic             := instIpmLogicAtomSep
  EnvCtx            := ProcessOutcome → Prop
  CallSig           := CallSig
  CallCfg           := CallCfg
  FnSpecAt          := FnSpecAt
  symAddr           := CallCfg.symAddr
  retCount          := CallCfg.retCount
  vretCount         := CallCfg.vretCount
  sigRetCount       := fun sig => sig.retLocs.length
  symRetCount       := CallCfg.symRetCount
  symSimdSig        := CallCfg.symSimdSig
  checkCall         := fun cfg sym? nIrArgs retCount sig isSret nSimdArgs nSimdRets =>
    cfg.checkCall sym? nIrArgs retCount sig isSret nSimdArgs nSimdRets
  checkTailCall     := fun cfg sym nIrArgs retCount sig nSimdArgs nSimdRets =>
    cfg.checkTailCall sym nIrArgs retCount sig nSimdArgs nSimdRets
  checkCall_to_tail := fun _ _ _ _ _ _ _ h => CallCfg.checkTailCall_of_checkCall h
  argsMatchSig      := ArgsMatchSig
  allocaBaseOk      := AllocaBaseBoundsOk
  allocasUninit     := allocasUninit
  exclFuel          := AtomSep.exclFuel
  ptsTo_to_uninit   := AtomSep.ptsTo_uninit_of_full

private theorem arm64ArgsMatchLocs_gprs :
    ∀ (ls : List RegLoc) (args : List Val),
      (∀ l ∈ ls, ∃ i, l = RegLoc.x i) →
      ArgsMatchLocs ls args →
      args.length = ls.length ∧ ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x
  | [], [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | l :: ls, v :: vs, hls, ⟨hm, hrest⟩ => by
    obtain ⟨i, rfl⟩ := hls l (List.mem_cons_self ..)
    have hv : ∃ x : BitVec 64, v = .i64 x := by
      cases v with
      | i64 x => exact ⟨x, rfl⟩
      | i32 _ | v128 _ | flags _ => cases hm
    obtain ⟨hlen, hvs⟩ := arm64ArgsMatchLocs_gprs ls vs
      (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')) hrest
    refine ⟨by simp [hlen], fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hv
    · exact hvs u hu'

/-- Canonical AArch64 `CAbiArch` instance extending `arm64V2Arch`. -/
@[expose, reducible] def arm64CAbiArch : CAbiArch SepProp where
  toV2Arch := arm64V2Arch
  maxRegArgs := 8
  cSig := fun nArgs nRets stackNeed => CallSig.c nArgs nRets stackNeed .sysv
  fnSpecAt_pers := fun onExit addr spec =>
    AtomSep.ABI.V2.instSepPersistentFnSpecAt onExit addr spec
  allocasUninit_nil := fun _ _ => rfl
  argsMatchSig_cSig_i64 := fun {nArgs nRets stackNeed args} hle hmatch => by
    have hmem : ∀ l ∈ RegLoc.gprs nArgs, ∃ i, l = RegLoc.x i := by
      intro l hl
      unfold RegLoc.gprs at hl
      rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    have hlen : (RegLoc.gprs nArgs).length = nArgs := by
      simp [RegLoc.gprs, Nat.min_eq_left hle]
    obtain ⟨h1, h2⟩ := arm64ArgsMatchLocs_gprs (RegLoc.gprs nArgs) args hmem hmatch
    exact ⟨h1.trans hlen, h2⟩
  fnSpecAt_cSig_mono := fun hstack hpre hpost =>
    AtomSep.ABI.V2.fnSpecAt_mono hpre hpost hstack rfl rfl rfl
  fnSpecAt_cSig_conseq := fun hstack hpre =>
    AtomSep.ABI.V2.fnSpecAt_conseq hpre hstack rfl rfl rfl
  fnSpecAt_frame := fun onExit entry spec R =>
    AtomSep.ABI.V2.fnSpecAt_frame (onExit := onExit) (entry := entry) spec R

/-- Lift a V1 AAPCS64 `AtomSep.Specs.AllocIface` into the architecture-neutral V2 `CAbiArch`
    allocator interface `AtomSep.Specs.AllocIfaceG arm64CAbiArch onExit`. -/
@[expose] def _root_.AtomSep.Specs.AllocIface.toCAbi (a : AtomSep.Specs.AllocIface)
    (onExit : ProcessOutcome → Prop) : AtomSep.Specs.AllocIfaceG arm64CAbiArch onExit where
  Ctx := a.Ctx
  isPers := ⟨a.isPers⟩
  HeapInv := a.HeapInv
  AllocBlock := a.AllocBlock
  mallocAddr := a.mallocAddr
  freeAddr := a.freeAddr
  mallocStackNeed := a.mallocStackNeed
  freeStackNeed := a.freeStackNeed
  malloc_ok :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (a.malloc_ok onExit)
  free_ok :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (a.free_ok onExit)


/-- AArch64 `wpOpBody` specialization of `wpOpBodyG`. -/
abbrev wpOpBody (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → SepProp) : SepProp :=
  wpOpBodyG arm64V2Arch onExit cfg allocaBase op env K

/-- AArch64 `wpOp` specialization of `wpOpG`. -/
abbrev wpOp (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (env : List Val)
    (K : List Val → SepProp) : SepProp :=
  wpOpG arm64V2Arch onExit cfg allocaBase op env K

/-- AArch64 `wpOps` specialization of `wpOpsG`. -/
abbrev wpOps (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64)
    (ops : List Op) (env : List Val) (K : List Val → SepProp) : SepProp :=
  wpOpsG arm64V2Arch onExit cfg allocaBase ops env K

/-- AArch64 `wpSwitch` specialization of `wpSwitchG`. -/
abbrev wpSwitch (onJump : BlockId → List Val → SepProp)
    (env : List Val) (v : BitVec 64) (cases : List (BitVec 64 × BlockId × List Nat)) : SepProp :=
  wpSwitchG onJump env v cases

/-- AArch64 `wpTermBody` specialization of `wpTermBodyG`. -/
abbrev wpTermBody (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (onJump : BlockId → List Val → SepProp)
    (onRet : List Val → SepProp)
    (t : Term) (env : List Val)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → SepProp := onRet) : SepProp :=
  wpTermBodyG arm64V2Arch onExit cfg onJump onRet t env allocas allocaBase onTailRet

/-- AArch64 `wpTerm` specialization of `wpTermG`. -/
abbrev wpTerm (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (onJump : BlockId → List Val → SepProp)
    (onRet : List Val → SepProp)
    (t : Term) (env : List Val)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → SepProp := onRet) : SepProp :=
  wpTermG arm64V2Arch onExit cfg onJump onRet t env allocas allocaBase onTailRet

/-- AArch64 `wpBlockStep` specialization of `wpBlockStepG`. -/
abbrev wpBlockStep (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (K : BlockId → List Val → SepProp)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockStepG arm64V2Arch onExit cfg fn allocaBase post tailPost K bid args

/-- AArch64 `wpBlock` specialization of `wpBlockG`. -/
abbrev wpBlock (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val)
    (tailPost : List Val → SepProp := post) : SepProp :=
  wpBlockG arm64V2Arch onExit cfg fn allocaBase post bid args tailPost

/-- Parameterized AArch64 whole-function V2 correctness predicate with an explicit alloca-base
    invariant `allocaInv` (e.g. `AllocaBaseBoundsOk` or `AllocaBaseBoundsMod16Ok`). -/
@[expose] def FnV2OkWith (allocaInv : (AllocaId → BitVec 64) → Prop)
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  ∀ (allocaBase : AllocaId → BitVec 64) (args : List Val),
    allocaInv allocaBase →
    ArgsMatchSig spec.sig args →
    (ctx ∗ (spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn.allocas 0)) ⊢
      wpBlock onExit cfg fn allocaBase
        (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
          allocasUninit allocaBase fn.allocas 0)
        fn.entry args
        (tailPost := fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv))

/-- Whole-function AArch64 V2 correctness assuming `AllocaBaseBoundsMod16Ok` (non-null,
    `USER_VA_LIMIT` bounds, and exact per-alloca mod-16 alignment from `allocaOffs`). -/
abbrev FnV2OkMod16 (allocaOffs : List Nat) (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  FnV2OkWith (AllocaBaseBoundsMod16Ok fn.allocas allocaOffs) onExit cfg ctx fn spec

/-- AArch64 `FnV2Ok` specialization of `FnV2OkG`, stated directly in terms of concrete
    `AtomSep.Entails` (`⊢`) and `AtomSep.sepConj` (`∗`) so direct instantiation never leaks raw
    `IpmLogic.*` projections while remaining definitionally equal (`rfl`) to `FnV2OkG arm64V2Arch`
    and `FnV2OkWith (AllocaBaseBoundsOk fn.allocas)`. -/
@[expose] def FnV2Ok (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  FnV2OkWith (AllocaBaseBoundsOk fn.allocas) onExit cfg ctx fn spec

theorem fnV2Ok_eq_fnV2OkG (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) :
    FnV2Ok onExit cfg ctx fn spec = FnV2OkG arm64V2Arch onExit cfg ctx fn spec :=
  rfl

theorem wpBlock_closed (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val)
    (tailPost : List Val → SepProp := post) :
    ClosedWP (wpBlock onExit cfg fn allocaBase post bid args tailPost) :=
  wpBlockG_closed arm64V2Arch onExit cfg fn allocaBase post bid args tailPost

theorem wpOp_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {op : Op} {env : List Val} {K1 K2 : List Val → SepProp}
    (h : ∀ env', K1 env' ⊢ K2 env') :
    wpOp onExit cfg allocaBase op env K1 ⊢ wpOp onExit cfg allocaBase op env K2 :=
  wpOpG_mono (A := arm64V2Arch) h

theorem wpOp_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {op : Op} {env : List Val}
    {K : List Val → SepProp} (R : SepProp) :
    (wpOp onExit cfg allocaBase op env K ∗ R) ⊢
      wpOp onExit cfg allocaBase op env (fun env' => K env' ∗ R) :=
  wpOpG_frame (A := arm64V2Arch) R

theorem wpOps_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {K1 K2 : List Val → SepProp} (h : ∀ env', K1 env' ⊢ K2 env') :
    wpOps onExit cfg allocaBase ops env K1 ⊢ wpOps onExit cfg allocaBase ops env K2 :=
  wpOpsG_mono (A := arm64V2Arch) h

theorem wpOps_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {K : List Val → SepProp} (R : SepProp) :
    (wpOps onExit cfg allocaBase ops env K ∗ R) ⊢
      wpOps onExit cfg allocaBase ops env (fun env' => K env' ∗ R) :=
  wpOpsG_frame (A := arm64V2Arch) R

theorem wpSwitch_mono {onJump1 onJump2 : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {cases : List (BitVec 64 × BlockId × List Nat)}
    (hj : ∀ b a, onJump1 b a ⊢ onJump2 b a) :
    wpSwitch onJump1 env v cases ⊢ wpSwitch onJump2 env v cases :=
  wpSwitchG_mono (L := instIpmLogicAtomSep) hj

theorem wpSwitch_frame {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {cases : List (BitVec 64 × BlockId × List Nat)} (R : SepProp) :
    (wpSwitch onJump env v cases ∗ R) ⊢ wpSwitch (fun b a => onJump b a ∗ R) env v cases :=
  wpSwitchG_frame (L := instIpmLogicAtomSep) R

theorem wpTerm_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump1 onJump2 : BlockId → List Val → SepProp}
    {onRet1 onRet2 : List Val → SepProp}
    {t : Term} {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet1 onTailRet2 : List Val → SepProp}
    (hj : ∀ b a, onJump1 b a ⊢ onJump2 b a)
    (hr : ∀ rv, onRet1 rv ⊢ onRet2 rv)
    (htr : ∀ rv, onTailRet1 rv ⊢ onTailRet2 rv) :
    wpTerm onExit cfg onJump1 onRet1 t env allocas allocaBase onTailRet1 ⊢
      wpTerm onExit cfg onJump2 onRet2 t env allocas allocaBase onTailRet2 :=
  wpTermG_mono (A := arm64V2Arch) hj hr htr

theorem wpTerm_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp}
    {onRet : List Val → SepProp}
    {t : Term} {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} (R : SepProp) :
    (wpTerm onExit cfg onJump onRet t env allocas allocaBase onTailRet ∗ R) ⊢
      wpTerm onExit cfg (fun b a => onJump b a ∗ R) (fun rv => onRet rv ∗ R)
        t env allocas allocaBase (fun rv => onTailRet rv ∗ R) :=
  wpTermG_frame (A := arm64V2Arch) R

theorem wpBlockStep_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {K1 K2 : BlockId → List Val → SepProp}
    (hK : ∀ b a, K1 b a ⊢ K2 b a) (bid : BlockId) (args : List Val) :
    wpBlockStep onExit cfg fn allocaBase post tailPost K1 bid args ⊢
      wpBlockStep onExit cfg fn allocaBase post tailPost K2 bid args :=
  wpBlockStepG_mono (A := arm64V2Arch) hK bid args

theorem wpBlock_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {b : BasicBlock} (hb : fn.blocks[bid]? = some b) :
    wpOps onExit cfg allocaBase b.ops args.reverse (fun env' =>
      wpTerm onExit cfg
        (fun nextBid nextArgs => wpBlock onExit cfg fn allocaBase post nextBid nextArgs tailPost)
        post b.term env' fn.allocas allocaBase tailPost) ⊢
      wpBlock onExit cfg fn allocaBase post bid args tailPost :=
  wpBlockG_step (A := arm64V2Arch) hb

theorem wpBlock_frame {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val} (R : SepProp) :
    (wpBlock onExit cfg fn allocaBase post bid args tailPost ∗ R) ⊢
      wpBlock onExit cfg fn allocaBase (fun rv => post rv ∗ R) bid args (fun rv => tailPost rv ∗ R) :=
  wpBlockG_frame (A := arm64V2Arch) R

theorem wpBlock_mono {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List Val → SepProp}
    {bid : BlockId} {args : List Val}
    (hp : ∀ rv, post1 rv ⊢ post2 rv)
    (htp : ∀ rv, tailPost1 rv ⊢ tailPost2 rv) :
    wpBlock onExit cfg fn allocaBase post1 bid args tailPost1 ⊢
      wpBlock onExit cfg fn allocaBase post2 bid args tailPost2 :=
  wpBlockG_mono (A := arm64V2Arch) hp htp

theorem wpBlock_wand {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List Val → SepProp}
    {bid : BlockId} {args : List Val} :
    (wpBlock onExit cfg fn allocaBase post1 bid args tailPost1 ∗
      ((∀ₛ rv, post1 rv -∗ post2 rv) ∧ₛ (∀ₛ rv, tailPost1 rv -∗ tailPost2 rv))) ⊢
      wpBlock onExit cfg fn allocaBase post2 bid args tailPost2 :=
  wpBlockG_wand (A := arm64V2Arch)

theorem wpBlock_wf_loop {α : Sort _} (r : α → α → Prop) (hr : WellFounded r)
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (Inv : α → BlockId → List Val → SepProp)
    (hstep : ∀ x b a,
      (∀ y, r y x → ∀ b' a',
        Inv y b' a' ⊢ wpBlock onExit cfg fn allocaBase post b' a' tailPost) →
      Inv x b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost) :
    ∀ x b a, Inv x b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost :=
  wpBlockG_wf_loop (A := arm64V2Arch) r hr Inv hstep

theorem wpBlock_nat_loop
    {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (Inv : Nat → BlockId → List Val → SepProp)
    (hstep : ∀ n b a,
      (∀ m, m < n → ∀ b' a',
        Inv m b' a' ⊢ wpBlock onExit cfg fn allocaBase post b' a' tailPost) →
      Inv n b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost) :
    ∀ n b a, Inv n b a ⊢ wpBlock onExit cfg fn allocaBase post b a tailPost :=
  wpBlockG_nat_loop (A := arm64V2Arch) Inv hstep

theorem wpOps_nil {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {env : List Val} {K : List Val → SepProp} :
    K env ⊢ wpOps onExit cfg allocaBase [] env K :=
  wpOpsG_nil (A := arm64V2Arch)

theorem wpOps_pure {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {pOp : PureOp} {args : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    wpOps onExit cfg allocaBase rest
      (evalPureOp cfg.symAddr allocaBase pOp (envGetList env args) :: env) K ⊢
    wpOps onExit cfg allocaBase (.pure pOp args :: rest) env K :=
  wpOpsG_pure (A := arm64V2Arch)

theorem wpOps_pure_prefix {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {K : List Val → SepProp} :
    wpOps onExit cfg allocaBase
      (evalPurePrefix cfg.symAddr allocaBase ops env).1
      (evalPurePrefix cfg.symAddr allocaBase ops env).2 K ⊢
    wpOps onExit cfg allocaBase ops env K :=
  wpOpsG_pure_prefix (A := arm64V2Arch)

theorem wpOps_undef64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} :
    (∀ₛ v : BitVec 64, wpOps onExit cfg allocaBase rest (.i64 v :: env) K) ⊢
      wpOps onExit cfg allocaBase (.undef64 :: rest) env K :=
  wpOpsG_undef64 (A := arm64V2Arch)

theorem wpOps_load {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w signed out64 bs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.load w signed out64 addrIdx :: rest) env K :=
  wpOpsG_load (A := arm64V2Arch) hlen

theorem wpOps_loadPair64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} (h1 : bs1.length = 8) (h2 : bs2.length = 8) :
    (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2 ∗
      (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) dq bs2 -∗
        wpOps onExit cfg allocaBase rest
          (.i64 (Arm64.word64OfBytesLE bs2 0) :: .i64 (Arm64.word64OfBytesLE bs1 0) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadPair64 addrIdx :: rest) env K :=
  wpOpsG_loadPair64 (A := arm64V2Arch) h1 h2

theorem wpOps_loadD {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 ((Arm64.word64OfBytesLE bs 0).zeroExtend 128) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadD addrIdx :: rest) env K :=
  wpOpsG_loadD (A := arm64V2Arch) hlen

theorem wpOps_loadQ {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 (Arm64.word128OfBytesLE bs 0) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadQ addrIdx :: rest) env K :=
  wpOpsG_loadQ (A := arm64V2Arch) hlen

theorem wpOps_loadPairQ {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2 ∗
      (ptsTo (envGet env addrIdx).as64 dq bs1 ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) dq bs2 -∗
        wpOps onExit cfg allocaBase rest
          (.v128 (Arm64.word128OfBytesLE bs2 0) ::
           .v128 (Arm64.word128OfBytesLE bs1 0) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadPairQ addrIdx :: rest) env K :=
  wpOpsG_loadPairQ (A := arm64V2Arch) h1 h2

theorem wpOps_store_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 w.bytes ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_uninit (A := arm64V2Arch)

theorem wpOps_store_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_full (A := arm64V2Arch) hlen

theorem wpOps_storePair64_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 16 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64) ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePair64_uninit (A := arm64V2Arch)

theorem wpOps_storePair64_split_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 8 ∗
     ptsToUninit ((envGet env addrIdx).as64 + 8#64) 8 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64) ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePair64_split_uninit (A := arm64V2Arch)

theorem wpOps_storePair64_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs1 oldBs2 : List (BitVec 8)} (h1 : oldBs1.length = 8) (h2 : oldBs2.length = 8) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 8#64) .full oldBs2 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 (envGet env val1Idx).as64) ∗
       ptsTo ((envGet env addrIdx).as64 + 8#64) .full (leBytes64 (envGet env val2Idx).as64) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePair64 addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePair64_full (A := arm64V2Arch) h1 h2

theorem wpOps_storePairQ_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 32 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128) ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePairQ_uninit (A := arm64V2Arch)

theorem wpOps_storePairQ_split_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 16 ∗
     ptsToUninit ((envGet env addrIdx).as64 + 16#64) 16 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128) ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePairQ_split_uninit (A := arm64V2Arch)

theorem wpOps_storePairQ_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs1 oldBs2 : List (BitVec 8)} (h1 : oldBs1.length = 16) (h2 : oldBs2.length = 16) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs1 ∗
     ptsTo ((envGet env addrIdx).as64 + 16#64) .full oldBs2 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env val1Idx).as128) ∗
       ptsTo ((envGet env addrIdx).as64 + 16#64) .full (leBytes128 (envGet env val2Idx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storePairQ addrIdx val1Idx val2Idx :: rest) env K :=
  wpOpsG_storePairQ_full (A := arm64V2Arch) h1 h2

theorem wpOps_storeQ_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 16 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env valIdx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K :=
  wpOpsG_storeQ_uninit (A := arm64V2Arch)

theorem wpOps_storeQ_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = 16) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env valIdx).as128) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K :=
  wpOpsG_storeQ_full (A := arm64V2Arch) hlen

theorem wpOps_storeD_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 8 ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 ((envGet env valIdx).as128.truncate 64)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeD addrIdx valIdx :: rest) env K :=
  wpOpsG_storeD_uninit (A := arm64V2Arch)

theorem wpOps_storeD_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = 8) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (leBytes64 ((envGet env valIdx).as128.truncate 64)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeD addrIdx valIdx :: rest) env K :=
  wpOpsG_storeD_full (A := arm64V2Arch) hlen

theorem wpOps_load_eq {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (haddr : addr = (envGet env addrIdx).as64) (hlen : bs.length = w.bytes) :
    (ptsTo addr dq bs ∗
      (ptsTo addr dq bs -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w signed out64 bs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.load w signed out64 addrIdx :: rest) env K :=
  wpOpsG_load_eq (A := arm64V2Arch) haddr hlen

theorem wpOps_store_uninit_eq {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {addr : BitVec 64} (haddr : addr = (envGet env addrIdx).as64) :
    (ptsToUninit addr w.bytes ∗
      (ptsTo addr .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_uninit_eq (A := arm64V2Arch) haddr

theorem wpOps_store_full_eq {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {addr : BitVec 64} {oldBs : List (BitVec 8)}
    (haddr : addr = (envGet env addrIdx).as64) (hlen : oldBs.length = w.bytes) :
    (ptsTo addr .full oldBs ∗
      (ptsTo addr .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_full_eq (A := arm64V2Arch) haddr hlen

theorem wpOps_load_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + w.bytes ≤ bs.length) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg allocaBase rest
          (decodeLoadVal w signed out64 ((bs.drop off).take w.bytes) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.load w signed out64 addrIdx :: rest) env K :=
  wpOpsG_load_slice (A := arm64V2Arch) haddr hbound

theorem wpOps_store_slice_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + w.bytes ≤ bs.length) :
    (ptsTo base .full bs ∗
      (ptsTo base .full
        (bs.take off ++ encodeStoreVal w (envGet env valIdx) ++ bs.drop (off + w.bytes)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_slice_full (A := arm64V2Arch) haddr hbound

theorem wpOps_loadD_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 8 ≤ bs.length) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 ((Arm64.word64OfBytesLE ((bs.drop off).take 8) 0).zeroExtend 128) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadD addrIdx :: rest) env K :=
  wpOpsG_loadD_slice (A := arm64V2Arch) haddr hbound

theorem wpOps_loadQ_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 16 ≤ bs.length) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 (Arm64.word128OfBytesLE ((bs.drop off).take 16) 0) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadQ addrIdx :: rest) env K :=
  wpOpsG_loadQ_slice (A := arm64V2Arch) haddr hbound

theorem wpOps_storeD_slice_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 8 ≤ bs.length) :
    (ptsTo base .full bs ∗
      (ptsTo base .full
        (bs.take off ++ leBytes64 ((envGet env valIdx).as128.truncate 64) ++ bs.drop (off + 8)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeD addrIdx valIdx :: rest) env K :=
  wpOpsG_storeD_slice_full (A := arm64V2Arch) haddr hbound

theorem wpOps_storeQ_slice_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 16 ≤ bs.length) :
    (ptsTo base .full bs ∗
      (ptsTo base .full
        (bs.take off ++ leBytes128 (envGet env valIdx).as128 ++ bs.drop (off + 16)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K :=
  wpOpsG_storeQ_slice_full (A := arm64V2Arch) haddr hbound

theorem wpOps_load_slice_clean {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + w.bytes ≤ bs.length) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg allocaBase rest
          (decodeLoadValAt w signed out64 bs off :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.load w signed out64 addrIdx :: rest) env K :=
  wpOpsG_load_slice_clean (A := arm64V2Arch) haddr hbound

theorem wpOps_loadD_slice_clean {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 8 ≤ bs.length) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 ((Arm64.word64OfBytesLE bs off).zeroExtend 128) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadD addrIdx :: rest) env K :=
  wpOpsG_loadD_slice_clean (A := arm64V2Arch) haddr hbound

theorem wpOps_loadQ_slice_clean {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 16 ≤ bs.length) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg allocaBase rest
          (.v128 (Arm64.word128OfBytesLE bs off) :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadQ addrIdx :: rest) env K :=
  wpOpsG_loadQ_slice_clean (A := arm64V2Arch) haddr hbound

theorem wpOps_store8_slice_set {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 1 ≤ bs.length) :
    (ptsTo base .full bs ∗
      (ptsTo base .full (bs.set off ((envGet env valIdx).as64.truncate 8)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store .B8 addrIdx valIdx :: rest) env K :=
  wpOpsG_store8_slice_set (A := arm64V2Arch) haddr hbound

theorem wpOps_store_slice_writeSlice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + w.bytes ≤ bs.length) :
    (ptsTo base .full bs ∗
      (ptsTo base .full
        (AtomSep.Pure.writeSlice bs off (encodeStoreVal w (envGet env valIdx))) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.store w addrIdx valIdx :: rest) env K :=
  wpOpsG_store_slice_writeSlice (A := arm64V2Arch) haddr hbound

theorem wpOps_storeD_slice_writeSlice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 8 ≤ bs.length) :
    (ptsTo base .full bs ∗
      (ptsTo base .full
        (AtomSep.Pure.writeSlice bs off (leBytes64 ((envGet env valIdx).as128.truncate 64))) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeD addrIdx valIdx :: rest) env K :=
  wpOpsG_storeD_slice_writeSlice (A := arm64V2Arch) haddr hbound

theorem wpOps_storeQ_slice_writeSlice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (haddr : base + BitVec.ofNat 64 off = (envGet env addrIdx).as64)
    (hbound : off + 16 ≤ bs.length) :
    (ptsTo base .full bs ∗
      (ptsTo base .full
        (AtomSep.Pure.writeSlice bs off (leBytes128 (envGet env valIdx).as128)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K :=
  wpOpsG_storeQ_slice_writeSlice (A := arm64V2Arch) haddr hbound

theorem wpOps_loadVecN {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {n addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = n * (if q then 16 else 8)) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest ((decodeVecN q n bs).reverse ++ env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadVecN q n addrIdx :: rest) env K :=
  wpOpsG_loadVecN (A := arm64V2Arch) hlen

theorem wpOps_storeVecN_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {addrIdx : Nat} {valIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} :
    (ptsToUninit (envGet env addrIdx).as64 (valIdxs.length * (if q then 16 else 8)) ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeVecN q (envGetList env valIdxs)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeVecN q addrIdx valIdxs :: rest) env K :=
  wpOpsG_storeVecN_uninit (A := arm64V2Arch)

theorem wpOps_storeVecN_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {q : Bool} {addrIdx : Nat} {valIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)} (hlen : oldBs.length = valIdxs.length * (if q then 16 else 8)) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeVecN q (envGetList env valIdxs)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeVecN q addrIdx valIdxs :: rest) env K :=
  wpOpsG_storeVecN_full (A := arm64V2Arch) hlen

theorem wpOps_loadAtomic {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {out64 : Bool} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : bs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 dq bs ∗
      (ptsTo (envGet env addrIdx).as64 dq bs -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w false out64 bs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.loadAtomic w out64 addrIdx :: rest) env K :=
  wpOpsG_loadAtomic (A := arm64V2Arch) halign hlen

theorem wpOps_storeAtomic_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (halign : w.isAligned (envGet env addrIdx).as64 = true) :
    (ptsToUninit (envGet env addrIdx).as64 w.bytes ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeAtomic w addrIdx valIdx :: rest) env K :=
  wpOpsG_storeAtomic_uninit (A := arm64V2Arch) halign

theorem wpOps_storeAtomic_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.storeAtomic w addrIdx valIdx :: rest) env K :=
  wpOpsG_storeAtomic_full (A := arm64V2Arch) halign hlen

theorem wpOps_atomicRmw {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {aop : AtomicRmwOp} {w : MemWidth}
    {out64 : Bool} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full
          (encodeAtomicRmwBytes aop w oldBs (envGet env valIdx)) -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.atomicRmw aop w out64 addrIdx valIdx :: rest) env K :=
  wpOpsG_atomicRmw (A := arm64V2Arch) halign hlen

theorem wpOps_cas {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {out64 : Bool}
    {addrIdx cmpIdx newValIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗
      (ptsTo (envGet env addrIdx).as64 .full
          (encodeCasBytes w oldBs (envGet env cmpIdx) (envGet env newValIdx)) -∗
        wpOps onExit cfg allocaBase rest (decodeLoadVal w false out64 oldBs :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.cas w out64 addrIdx cmpIdx newValIdx :: rest) env K :=
  wpOpsG_cas (A := arm64V2Arch) halign hlen

theorem wpOps_stxr {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {w : MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {fuel : Nat} {oldBs : List (BitVec 8)}
    (halign : w.isAligned (envGet env addrIdx).as64 = true)
    (hlen : oldBs.length = w.bytes) :
    (ptsTo (envGet env addrIdx).as64 .full oldBs ∗ exclFuel fuel ∗
      ((ptsTo (envGet env addrIdx).as64 .full (encodeStoreVal w (envGet env valIdx)) ∗
        exclFuel fuel -∗
          wpOps onExit cfg allocaBase rest (.i32 0#32 :: env) K) ∧ₛ
       (⌜0 < fuel⌝ -∗
        ptsTo (envGet env addrIdx).as64 .full oldBs ∗ exclFuel (fuel - 1) -∗
          wpOps onExit cfg allocaBase rest (.i32 1#32 :: env) K))) ⊢
    wpOps onExit cfg allocaBase (.stxr w addrIdx valIdx :: rest) env K :=
  wpOpsG_stxr (A := arm64V2Arch) halign hlen

theorem wpOps_call {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {retCount vretCount : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length retCount spec.sig false
      (cfg.symSimdSig sym).1 vretCount = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ retVals : List Val,
       ⌜retValsValid retCount vretCount retVals⌝ -∗
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       wpOps onExit cfg allocaBase rest (retVals.reverse ++ env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs retCount vretCount :: rest) env K :=
  wpOpsG_call (A := arm64V2Arch) spec hchk

theorem wpOps_callIndirect {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {retCount : Nat} {isSret : Bool} {vargCount vretCount : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length retCount spec.sig isSret vargCount vretCount = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ retVals : List Val,
       ⌜retValsValid retCount vretCount retVals⌝ -∗
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       wpOps onExit cfg allocaBase rest (retVals.reverse ++ env) K)) ⊢
    wpOps onExit cfg allocaBase
      (.callIndirect targetIdx argIdxs retCount isSret vargCount vretCount :: rest) env K :=
  wpOpsG_callIndirect (A := arm64V2Arch) spec hchk hvargs

theorem wpTerm_jump {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {target : BlockId} {argIdxs : List Nat} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp} :
    onJump target (envGetList env argIdxs) ⊢
      wpTerm onExit cfg onJump onRet (.jump target argIdxs) env allocas allocaBase onTailRet :=
  wpTermG_jump (A := arm64V2Arch)

theorem wpTerm_condBr {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {c : Cond} {tTarget : BlockId} {tArgs : List Nat} {fTarget : BlockId} {fArgs : List Nat}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} {P : SepProp}
    (ht : evalCond env c = true → P ⊢ onJump tTarget (envGetList env tArgs))
    (hf : evalCond env c = false → P ⊢ onJump fTarget (envGetList env fArgs)) :
    P ⊢ wpTerm onExit cfg onJump onRet (.condBr c tTarget tArgs fTarget fArgs)
      env allocas allocaBase onTailRet :=
  wpTermG_condBr (A := arm64V2Arch) ht hf

theorem wpTerm_ret {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {valIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp} :
    onRet (envGetList env valIdxs) ⊢
      wpTerm onExit cfg onJump onRet (.ret valIdxs) env allocas allocaBase onTailRet :=
  wpTermG_ret (A := arm64V2Arch)

theorem wpTerm_tailCall {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {sym : SymId} {argIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkTailCall sym argIdxs.length
      (cfg.symRetCount sym (spec.sig.retLocs.length - (cfg.symSimdSig sym).2)) spec.sig
      (cfg.symSimdSig sym).1 (cfg.symSimdSig sym).2 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (match allocas with
      | [] => emp
      | _ :: _ => allocasUninit allocaBase allocas 0) ∗
     (∀ₛ retVals : List Val,
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       |==> (match allocas with | [] => onRet retVals | _ :: _ => onTailRet retVals))) ⊢
    wpTerm onExit cfg onJump onRet (.tailCall sym argIdxs) env allocas allocaBase onTailRet :=
  wpTermG_tailCall (A := arm64V2Arch) spec hchk

theorem wpTerm_callNoRet {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {sym : SymId} {argIdxs : List Nat} {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    (spec : CallSpec) {R : SepProp}
    (hchk : cfg.checkCall (some sym) argIdxs.length
      (cfg.symRetCount sym (spec.sig.retLocs.length - (cfg.symSimdSig sym).2)) spec.sig
      false (cfg.symSimdSig sym).1 (cfg.symSimdSig sym).2 = true)
    (habs : ∀ retVals : List Val,
      spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) ⊢ ⌜False⌝) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R) ⊢
    wpTerm onExit cfg onJump onRet (.callNoRet sym argIdxs) env allocas allocaBase onTailRet :=
  wpTermG_callNoRet (A := arm64V2Arch) spec hchk habs

theorem wpTerm_tailCallIndirect {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {targetIdx : VarId} {argIdxs : List VarId} {vargCount vretCount : Nat}
    {env : List Val} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length cfg.retCount spec.sig false vargCount vretCount = true)
    (hvret : vretCount = cfg.vretCount := by rfl)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (match allocas with
      | [] => emp
      | _ :: _ => allocasUninit allocaBase allocas 0) ∗
     (∀ₛ retVals : List Val,
       ⌜retValsValid cfg.retCount cfg.vretCount retVals⌝ -∗
       spec.post (abiValsOfVals (envGetList env argIdxs)) (abiValsOfVals retVals) -∗
       |==> (match allocas with | [] => onRet retVals | _ :: _ => onTailRet retVals))) ⊢
    wpTerm onExit cfg onJump onRet (.tailCallIndirect targetIdx argIdxs vargCount vretCount)
      env allocas allocaBase onTailRet :=
  wpTermG_tailCallIndirect (A := arm64V2Arch) spec hchk hvret hvargs

theorem wpSwitch_cons {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v k : BitVec 64} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)} {P : SepProp}
    (heq : v = k → P ⊢ onJump tgt (envGetList env args))
    (hne : v ≠ k → P ⊢ wpSwitch onJump env v rest) :
    P ⊢ wpSwitch onJump env v ((k, tgt, args) :: rest) :=
  wpSwitchG_cons (L := instIpmLogicAtomSep) heq hne

theorem wpTerm_switch {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    {P : SepProp} (h : P ⊢ wpSwitch onJump env (envGet env scrut).as64 cases) :
    P ⊢ wpTerm onExit cfg onJump onRet (.switch scrut cases) env allocas allocaBase onTailRet :=
  wpTermG_switch (A := arm64V2Arch) h

theorem wpTerm_unreachable {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} :
    ⌜False⌝ ⊢ wpTerm onExit cfg onJump onRet .unreachable env allocas allocaBase onTailRet :=
  wpTermG_unreachable (A := arm64V2Arch)

end VDec.V2
