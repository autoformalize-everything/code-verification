/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.ABI.V2
public import ProofLib.Logic.World

import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Arm64.V4.Arm64Raw
import ProofLib.Sep.Tactics

/-!
# AArch64 ProofLib V4 Ergonomic Bridges, Loop Induction, & Raw-Island Helpers

Complements `ProofLib.Core.V4.Tactics` (`wp_erased_*`, `wp_alloca_reclaim`, `v4_call_with`,
`v4_frame`, `v4_origin_rw`, `v4_ct_call`) with AArch64-specific `Arm64AtomBridge` glue
(`prooflib-arm64`, `Role::Proof`, `0 TCB`):

1. **`SepNoTpidr` instances & standard AAPCS64 `CallConv` / `V4CallSpec` builders**:
   - `SepNoTpidr` for `ptsToU{8,16,32,64}`, `ite`, `dite`, `sepExists` over `Prop`,
     `V4CallSpec.ofCallSpec`, `matchGprList`, and `mkV4GprSpec`.
   - `callConvToCallSig?_aapcs64C` and `callConvToCallSig?_aapcs64Sret` (eliminating per-package
     calling-convention signature proofs).
2. **Zero-boilerplate `Arm64AtomBridge` ↔ `AbiCallOk` / `FnSpecAt` adapters**:
   - `*_noAllocas` bridges for both `Tpidr` and `NoTpidr` atoms when `fn.allocas = []` (eliminating
     `allocaRes []` and `|==>` wrapping).
   - `*_conseq` adapters (`Tpidr`, `TpidrMod16`, `NoTpidr`, `NoTpidrMod16`, `NoTpidrWith`),
     `ctx`-supplied and existential `tpidrOwn` bridges (`*_Tpidr_ctx`, `*_Tpidr{,With}_tpidrPre`),
     and `fnSpecAt_of_abiCallOk_v4` for wiring existing V1/V2 callees into `Arm64EnvCtx`.
3. **Loop induction rules & address normalization**:
   - `wpBlockTerm_loop_erased` (`Nat.strongRecOn`), `wpBlockTerm_wf_loop_erased` (`WellFounded`),
     and `bv64_add_ofInt_zero` / `ptsToUninit_add_ofInt_zero`.
4. **Common pure AArch64 `Op.isaRaw` steppers**:
   - `wpOps_cons_isaRaw_erased` plus typed 1-line helpers for `smulh`, `umulh`, `fmov*`,
     `scalarToV128`, and `v128ToScalar`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1

public section

/-- Convert a `V4CallSpec` to an `AbiSpec` whose precondition carries
    `∃ₛ tp : BitVec 64, tpidrOwn .discarded tp`. -/
@[expose] def V4CallSpec.toAbiSpecTpidrPre (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (spec : V4CallSpec SepProp) : AbiSpec where
  pre rb := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp) ∗ spec.pre (readCallConvArgs cc rb)
  post rb rb' := spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')
  stackNeed := stackNeed

/-!
Ergonomic `.erased` V4 bridges, AAPCS64 calling-convention helpers, loop induction rules,
and common `Op.isaRaw` steppers. Scoped under `ProofLib.Arm64.V4.Bridges` so downstream
packages that open `ProofLib.Arm64.V4` alongside local helpers never hit name collisions;
`SepNoTpidr` instances and `@[simp]` lemmas remain globally discoverable.
-/
namespace Bridges

/-! ## 1. `SepNoTpidr` Instances, AAPCS64 `CallConv` Bridges, & `mkV4GprSpec` -/

instance sepNoTpidr_ptsToU8 (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) :
    SepNoTpidr (ptsToU8 addr dq b) := by
  unfold ptsToU8; infer_instance

instance sepNoTpidr_ptsToU16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    SepNoTpidr (ptsToU16 addr dq v) := by
  unfold ptsToU16; infer_instance

instance sepNoTpidr_ptsToU32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    SepNoTpidr (ptsToU32 addr dq v) := by
  unfold ptsToU32; infer_instance

instance sepNoTpidr_ptsToU64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    SepNoTpidr (ptsToU64 addr dq v) := by
  unfold ptsToU64; infer_instance

instance sepNoTpidr_ite (c : Prop) [Decidable c] (P Q : SepProp) [SepNoTpidr P] [SepNoTpidr Q] :
    SepNoTpidr (if c then P else Q) := by
  split <;> infer_instance

instance sepNoTpidr_dite (c : Prop) [Decidable c] (P : c → SepProp) (Q : ¬ c → SepProp)
    [∀ h, SepNoTpidr (P h)] [∀ h, SepNoTpidr (Q h)] :
    SepNoTpidr (if h : c then P h else Q h) := by
  split <;> infer_instance

instance sepNoTpidr_sepExists_prop {p : Prop} (Φ : p → SepProp) [∀ h, SepNoTpidr (Φ h)] :
    SepNoTpidr (sepExists Φ) := by
  by_cases hp : p
  · exact SepNoTpidr.of_bientails (sepExists_elim fun _ => Entails.refl _)
      (sepExists_intro Φ hp) (hq := inferInstanceAs (SepNoTpidr (Φ hp)))
  · exact SepNoTpidr.of_bientails (sepExists_elim fun h => False.elim (hp h))
      (pure_elim fun h => False.elim h) (hq := sepNoTpidr_pure False)

instance sepNoTpidr_v4CallSpec_ofCallSpec_pre (ccId : CallConvId) (spec : CallSpec)
    [∀ args, SepNoTpidr (spec.pre args)] (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpec ccId spec).pre args) := by
  dsimp only [V4CallSpec.ofCallSpec]; infer_instance

instance sepNoTpidr_v4CallSpec_ofCallSpec_post (ccId : CallConvId) (spec : CallSpec)
    [∀ args rets, SepNoTpidr (spec.post args rets)] (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpec ccId spec).post args rets) := by
  dsimp only [V4CallSpec.ofCallSpec]; infer_instance

private theorem aapcs64GprLocs_mapM (n : Nat) (hn : n ≤ 8) :
    (aapcs64GprLocs n).mapM arm64LocToRegLoc? = some (RegLoc.gprs n) := by
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

/-- Standard AAPCS64 integer calling convention (`nArgs ≤ 8`, `nRets ≤ 8`) maps directly to
    `CallSig.c`. -/
@[simp] theorem callConvToCallSig?_aapcs64C (nArgs nRets stackNeed : Nat)
    (flavor : AbiFlavor := .sysv) (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    callConvToCallSig? (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor =
      some (CallSig.c nArgs nRets stackNeed flavor) := by
  unfold callConvToCallSig? aapcs64CallConv mkArm64CallConv
  simp only [aapcs64VecLocs, List.take_zero, List.append_nil, Bool.false_eq_true, ↓reduceIte,
    aapcs64GprLocs_mapM nArgs hA, aapcs64GprLocs_mapM nRets hR]
  rfl

/-- Standard AAPCS64 `sret` calling convention (`nArgs ≤ 8`) maps directly to `aapcs64SretCallSig`. -/
@[simp] theorem callConvToCallSig?_aapcs64Sret (nArgs stackNeed : Nat)
    (flavor : AbiFlavor := .sysv) (hA : nArgs ≤ 8 := by omega) :
    callConvToCallSig? (aapcs64Sret nArgs) stackNeed flavor =
      some (aapcs64SretCallSig nArgs stackNeed flavor) := by
  match nArgs, hA with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

/-- Lift a `SepProp` predicate on `List (BitVec 64)` (exact length `n`) to `List Val`. -/
@[expose] def matchGprList : Nat → List Val → (List (BitVec 64) → SepProp) → SepProp
  | 0, [], k => k []
  | n + 1, .int .w64 v :: rest, k => matchGprList n rest (fun vs => k (v :: vs))
  | _, _, _ => ⌜False⌝

instance sepNoTpidr_matchGprList : (n : Nat) → (vals : List Val) → (k : List (BitVec 64) → SepProp) →
    [∀ vs, SepNoTpidr (k vs)] → SepNoTpidr (matchGprList n vals k)
  | 0, [], _, hk => hk []
  | n + 1, .int .w64 v :: rest, k, _ => sepNoTpidr_matchGprList n rest (fun vs => k (v :: vs))
  | 0, _ :: _, _, _ | _ + 1, [], _, _ | _ + 1, .int .w8 _ :: _, _, _ | _ + 1, .int .w16 _ :: _, _, _
  | _ + 1, .int .w32 _ :: _, _, _ | _ + 1, .v128 _ :: _, _, _ | _ + 1, .bool _ :: _, _, _ =>
      sepNoTpidr_pure False

/-- Generic GPR-only `V4CallSpec` builder (`nArgs` 64-bit args, `nRets` 64-bit rets) with
    automatic `SepNoTpidr` instances for both `pre` and `post`. -/
@[expose] def mkV4GprSpec (ccId : CallConvId) (nArgs nRets : Nat)
    (pre : List (BitVec 64) → SepProp) (post : List (BitVec 64) → List (BitVec 64) → SepProp) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args => matchGprList nArgs args pre
  post := fun args rets => matchGprList nArgs args (fun xs => matchGprList nRets rets (post xs))

instance sepNoTpidr_mkV4GprSpec_pre (ccId : CallConvId) (nArgs nRets : Nat)
    (pre : List (BitVec 64) → SepProp) (post : List (BitVec 64) → List (BitVec 64) → SepProp)
    [∀ xs, SepNoTpidr (pre xs)] (args : List Val) :
    SepNoTpidr ((mkV4GprSpec ccId nArgs nRets pre post).pre args) :=
  sepNoTpidr_matchGprList nArgs args pre

instance sepNoTpidr_mkV4GprSpec_post (ccId : CallConvId) (nArgs nRets : Nat)
    (pre : List (BitVec 64) → SepProp) (post : List (BitVec 64) → List (BitVec 64) → SepProp)
    [∀ xs rs, SepNoTpidr (post xs rs)] (args rets : List Val) :
    SepNoTpidr ((mkV4GprSpec ccId nArgs nRets pre post).post args rets) :=
  sepNoTpidr_matchGprList nArgs args (fun xs => matchGprList nRets rets (post xs))

/-- Evaluate `matchGprList` on a well-typed list of 64-bit GPR values. -/
theorem matchGprList_map_w64 : ∀ {n : Nat} {xs : List (BitVec 64)},
    xs.length = n → (k : List (BitVec 64) → SepProp) →
    matchGprList n (xs.map (Val.int .w64)) k = k xs
  | 0, [], _, _ => rfl
  | _ + 1, x :: _, hLen, k =>
    matchGprList_map_w64 (Nat.succ.inj hLen) (fun vs => k (x :: vs))

/-- Eliminate `matchGprList n vals pre ⊢ Q vals` into `∀ xs, xs.length = n → pre xs ⊢ Q (xs.map .w64)`
    (handles all malformed length/type cases automatically via `pure_elim False.elim`). -/
theorem matchGprList_elim : (n : Nat) → (vals : List Val) →
    (pre : List (BitVec 64) → SepProp) → (Q : List Val → SepProp) →
    (∀ xs : List (BitVec 64), xs.length = n → pre xs ⊢ Q (xs.map (Val.int .w64))) →
    matchGprList n vals pre ⊢ Q vals
  | 0, [], _, _, h => h [] rfl
  | n + 1, .int .w64 v :: rest, pre, Q, h =>
    matchGprList_elim n rest (fun vs => pre (v :: vs)) (fun rs => Q (.int .w64 v :: rs))
      (fun vs hLen => h (v :: vs) (by simp [hLen]))
  | 0, _ :: _, _, _, _ | _ + 1, [], _, _, _ | _ + 1, .int .w8 _ :: _, _, _, _
  | _ + 1, .int .w16 _ :: _, _, _, _ | _ + 1, .int .w32 _ :: _, _, _, _
  | _ + 1, .v128 _ :: _, _, _, _ | _ + 1, .bool _ :: _, _, _, _ =>
    pure_elim False.elim

/-- Eliminate `(matchGprList n vals pre ∗ R) ⊢ Q vals` (common for functions with `allocaRes`). -/
theorem matchGprList_sep_elim : (n : Nat) → (vals : List Val) →
    (pre : List (BitVec 64) → SepProp) → (R : SepProp) → (Q : List Val → SepProp) →
    (∀ xs : List (BitVec 64), xs.length = n → (pre xs ∗ R) ⊢ Q (xs.map (Val.int .w64))) →
    (matchGprList n vals pre ∗ R) ⊢ Q vals
  | 0, [], _, _, _, h => h [] rfl
  | n + 1, .int .w64 v :: rest, pre, R, Q, h =>
    matchGprList_sep_elim n rest (fun vs => pre (v :: vs)) R (fun rs => Q (.int .w64 v :: rs))
      (fun vs hLen => h (v :: vs) (by simp [hLen]))
  | 0, _ :: _, _, _, _, _ | _ + 1, [], _, _, _, _ | _ + 1, .int .w8 _ :: _, _, _, _, _
  | _ + 1, .int .w16 _ :: _, _, _, _, _ | _ + 1, .int .w32 _ :: _, _, _, _, _
  | _ + 1, .v128 _ :: _, _, _, _, _ | _ + 1, .bool _ :: _, _, _, _, _ =>
    pure_sepConj_elim_left False.elim

/-- Unpack 0-arg `matchGprList` without `rcases` boilerplate. -/
theorem matchGprList_elim0 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} (h : pre [] ⊢ Q []) :
    matchGprList 0 vals pre ⊢ Q vals :=
  matchGprList_elim 0 vals pre Q fun xs hLen => by
    rcases xs with _ | _ <;> simp at hLen; exact h

/-- Unpack 1-arg `matchGprList` without `rcases` boilerplate. -/
theorem matchGprList_elim1 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} (h : ∀ x0, pre [x0] ⊢ Q [.int .w64 x0]) :
    matchGprList 1 vals pre ⊢ Q vals :=
  matchGprList_elim 1 vals pre Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen; exact h x0

/-- Unpack 2-arg `matchGprList` without `rcases` boilerplate. -/
theorem matchGprList_elim2 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp} (h : ∀ x0 x1, pre [x0, x1] ⊢ Q [.int .w64 x0, .int .w64 x1]) :
    matchGprList 2 vals pre ⊢ Q vals :=
  matchGprList_elim 2 vals pre Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen; exact h x0 x1

/-- Unpack 3-arg `matchGprList` without `rcases` boilerplate. -/
theorem matchGprList_elim3 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp}
    (h : ∀ x0 x1 x2, pre [x0, x1, x2] ⊢ Q [.int .w64 x0, .int .w64 x1, .int .w64 x2]) :
    matchGprList 3 vals pre ⊢ Q vals :=
  matchGprList_elim 3 vals pre Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen; exact h x0 x1 x2

/-- Unpack 4-arg `matchGprList` without `rcases` boilerplate. -/
theorem matchGprList_elim4 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp}
    (h : ∀ x0 x1 x2 x3,
      pre [x0, x1, x2, x3] ⊢ Q [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3]) :
    matchGprList 4 vals pre ⊢ Q vals :=
  matchGprList_elim 4 vals pre Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
    exact h x0 x1 x2 x3

/-- Unpack 0-arg `(matchGprList 0 vals pre ∗ R)` without `rcases` boilerplate. -/
theorem matchGprList_sep_elim0 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {R : SepProp} {Q : List Val → SepProp} (h : (pre [] ∗ R) ⊢ Q []) :
    (matchGprList 0 vals pre ∗ R) ⊢ Q vals :=
  matchGprList_sep_elim 0 vals pre R Q fun xs hLen => by
    rcases xs with _ | _ <;> simp at hLen; exact h

/-- Unpack 1-arg `(matchGprList 1 vals pre ∗ R)` without `rcases` boilerplate. -/
theorem matchGprList_sep_elim1 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {R : SepProp} {Q : List Val → SepProp} (h : ∀ x0, (pre [x0] ∗ R) ⊢ Q [.int .w64 x0]) :
    (matchGprList 1 vals pre ∗ R) ⊢ Q vals :=
  matchGprList_sep_elim 1 vals pre R Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen; exact h x0

/-- Unpack 2-arg `(matchGprList 2 vals pre ∗ R)` without `rcases` boilerplate. -/
theorem matchGprList_sep_elim2 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {R : SepProp} {Q : List Val → SepProp}
    (h : ∀ x0 x1, (pre [x0, x1] ∗ R) ⊢ Q [.int .w64 x0, .int .w64 x1]) :
    (matchGprList 2 vals pre ∗ R) ⊢ Q vals :=
  matchGprList_sep_elim 2 vals pre R Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen; exact h x0 x1

/-- Unpack 3-arg `(matchGprList 3 vals pre ∗ R)` without `rcases` boilerplate. -/
theorem matchGprList_sep_elim3 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {R : SepProp} {Q : List Val → SepProp}
    (h : ∀ x0 x1 x2, (pre [x0, x1, x2] ∗ R) ⊢ Q [.int .w64 x0, .int .w64 x1, .int .w64 x2]) :
    (matchGprList 3 vals pre ∗ R) ⊢ Q vals :=
  matchGprList_sep_elim 3 vals pre R Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen; exact h x0 x1 x2

/-- Unpack 4-arg `(matchGprList 4 vals pre ∗ R)` without `rcases` boilerplate. -/
theorem matchGprList_sep_elim4 {vals : List Val} {pre : List (BitVec 64) → SepProp}
    {R : SepProp} {Q : List Val → SepProp}
    (h : ∀ x0 x1 x2 x3,
      (pre [x0, x1, x2, x3] ∗ R) ⊢ Q [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3]) :
    (matchGprList 4 vals pre ∗ R) ⊢ Q vals :=
  matchGprList_sep_elim 4 vals pre R Q fun xs hLen => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
    exact h x0 x1 x2 x3

/-- Concrete `AtomSep`-native direct call rule for a 0-return `mkV4GprSpec` callee (zero
    `IpmLogic.*` leakage and zero `cases rets` boilerplate). -/
theorem wpOps_call_mkV4GprSpec_void_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp}
    {pre : List (BitVec 64) → SepProp} {post : List (BitVec 64) → List (BitVec 64) → SepProp}
    {argBvs : List (BitVec 64)}
    (hCall : envCtx.calls sym cc (mkV4GprSpec cc nArgs 0 pre post))
    (hArgs : envGetList env argVars = argBvs.map (Val.int .w64))
    (hLen : argBvs.length = nArgs)
    (hPre : P ⊢ pre argBvs ∗ F)
    (hCont : (post argBvs [] ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := F) ?_ fun rets => ?_
  · rw [hArgs]; dsimp only [mkV4GprSpec]; rw [matchGprList_map_w64 hLen]; exact hPre
  · rw [hArgs]; dsimp only [mkV4GprSpec]; rw [matchGprList_map_w64 hLen]
    cases rets with
    | nil => exact hCont
    | cons _ _ => exact pure_sepConj_elim_left False.elim

/-- Concrete `AtomSep`-native direct call rule for a 1-`w64`-return `mkV4GprSpec` callee (zero
    `IpmLogic.*` leakage and zero `cases rets` boilerplate). -/
theorem wpOps_call_mkV4GprSpec_ret64_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp}
    {pre : List (BitVec 64) → SepProp} {post : List (BitVec 64) → List (BitVec 64) → SepProp}
    {argBvs : List (BitVec 64)}
    (hCall : envCtx.calls sym cc (mkV4GprSpec cc nArgs 1 pre post))
    (hArgs : envGetList env argVars = argBvs.map (Val.int .w64))
    (hLen : argBvs.length = nArgs)
    (hPre : P ⊢ pre argBvs ∗ F)
    (hCont : ∀ rv : BitVec 64, (post argBvs [rv] ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := F) ?_ fun rets => ?_
  · rw [hArgs]; dsimp only [mkV4GprSpec]; rw [matchGprList_map_w64 hLen]; exact hPre
  · rw [hArgs]; dsimp only [mkV4GprSpec]; rw [matchGprList_map_w64 hLen]
    exact matchGprList_sep_elim1 (Q := fun rs =>
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rs.reverse ++ env) k) hCont

/-! ## 2. Zero-Boilerplate `Arm64AtomBridge` ↔ `AbiCallOk` / `FnSpecAt` Adapters -/

/-- Strip `allocaRes []` and the trailing `|==>` when `fn.allocas = []`. -/
theorem wpFnTerm_strip_noAllocas
    {envCtx : Arm64EnvCtx} {fn : V4Fn} {spec : V4CallSpec SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    (hAlloc : fn.allocas = [])
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args := by
  intro tp args ab
  rw [hAlloc, allocaRes_nil, sepConj_emp]
  exact Entails.trans (hWp tp args ab) (wpFnTerm_mono arm64V4Arch .erased envCtx _ fn ab
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ _ h => h) args)

/-- `FnSpecAt` bridge from `Arm64AbiLowerSoundTermTpidr` when `fn.allocas = []` (no `allocaRes`
    or `|==>` boilerplate). -/
theorem fnSpecAt_of_abiLowerSoundTermTpidr_noAllocas
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {sig : CallSig} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hAlloc : fn.allocas = [] := by rfl)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidr hSig hLower (wpFnTerm_strip_noAllocas hAlloc hWp)

/-- `AbiCallOk` bridge from `Arm64AbiLowerSoundTermTpidr` when `fn.allocas = []`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_noAllocas
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hAlloc : fn.allocas = [] := by rfl)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidr hLower (wpFnTerm_strip_noAllocas hAlloc hWp)

/-- `FnSpecAt` bridge from `Arm64AbiLowerSoundTermNoTpidr` when `fn.allocas = []` (no `SepNoTpidr`,
    no `allocaRes`, no `|==>` boilerplate). -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hAlloc : fn.allocas = [] := by rfl)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr hSig hLower fun args ab => ?_
  rw [hAlloc, allocaRes_nil, sepConj_emp]
  exact Entails.trans (hWp args ab) (wpFnTerm_mono arm64V4Arch .erased envCtx _ fn ab
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ _ h => h) args)

/-- `AbiCallOk` bridge from `Arm64AbiLowerSoundTermNoTpidr` when `fn.allocas = []`. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hAlloc : fn.allocas = [] := by rfl)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      spec.pre args ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => ?_
  rw [hAlloc, allocaRes_nil, sepConj_emp]
  exact Entails.trans (hWp args ab) (wpFnTerm_mono arm64V4Arch .erased envCtx _ fn ab
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ _ h => h) args)

/-- Direct `Arm64AbiLowerSoundTermTpidr → AbiCallOk` bridge when persistent `ctx` already supplies
    `tpidrOwn .discarded tp`, requiring zero `SepNoTpidr` instances. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec] at hcap ⊢
  obtain ⟨ab, hReach⟩ := hLower tp rb cap (spec.post (readCallConvArgs cc rb))
    (spec.post (readCallConvArgs cc rb)) hsp hcap
  have hCurried : spec.pre (readCallConvArgs cc rb) ⊢
      (allocaRes fn.allocas ab -∗
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :=
    sepImp_intro (hWp (readCallConvArgs cc rb) ab)
  have hCtxTp : ctx ⊢ (ctx ∗ tpidrOwn .discarded tp) :=
    Entails.trans (by rw [← pers_dup]; exact Entails.rfl) (sepConj_mono_right ctx hTp)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine Entails.trans (sepConj_mono_left _ hCtxTp) ?_
    refine Entails.trans (Q := ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre (readCallConvArgs cc rb)) ∗ tpidrOwn .discarded tp)) (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ hCurried)))
  · intro pc'
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Direct `Arm64AbiLowerSoundTermTpidr → FnSpecAt` bridge when persistent `ctx` supplies
    `tpidrOwn .discarded tp`. -/
theorem fnSpecAt_of_abiLowerSoundTermTpidr_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? at hSig
    cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [hA, hR, callConvToCallSigAux] at hSig
    subst hSig; rfl
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidr_ctx hTp hLower hWp

/-- Direct `Arm64AbiLowerSoundTermTpidrWith → AbiCallOk` bridge when `tpidrOwn .discarded tp` is
    passed existentially in `pre`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecTpidrPre cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpecTpidrPre] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ∗
      tpidrOwn .discarded tp)
    ?_ (Reaches.exists_left fun tp => ?_)
  · refine Entails.trans
      (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)))
      (by sep_perm) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    exact sepExists_mono fun tp => by sep_perm
  · obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post (readCallConvArgs cc rb))
      (spec.post (readCallConvArgs cc rb)) hsp hcap
    have hCurried : spec.pre (readCallConvArgs cc rb) ⊢
        (allocaRes fn.allocas ab -∗
          wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb)) :=
      sepImp_intro (hWp tp (readCallConvArgs cc rb) ab hAb)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
    · exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ hCurried)))
    · intro pc'
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Direct `Arm64AbiLowerSoundTermTpidr → AbiCallOk` bridge when `tpidrOwn .discarded tp` is
    passed existentially in `pre`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_tpidrPre
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecTpidrPre cc stackNeed spec) flavor := by
  have hLowerWith : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor
      (fun _ => True) fn := fun tp rb cap post tailPost hsp hcap => by
    obtain ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap
    exact ⟨ab, trivial, hR⟩
  exact abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre hLowerWith fun tp args ab _ =>
    hWp tp args ab

/-- Lift `Arm64AbiLowerSoundTermTpidr` into an arbitrary `AbiSpec` adapted via `hPre`/`hPost`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermTpidr hLower hWp)

/-- Lift `Arm64AbiLowerSoundTermTpidrMod16` into an arbitrary `AbiSpec`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrMod16_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermTpidrMod16 hLower hWp)

/-- Lift `Arm64AbiLowerSoundTermNoTpidr` into an arbitrary `AbiSpec` (zero `SepNoTpidr`). -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp)

/-- Lift `Arm64AbiLowerSoundTermNoTpidrMod16` into an arbitrary `AbiSpec` (zero `SepNoTpidr`). -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrMod16_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidrMod16 hLower hWp)

/-- Lift `Arm64AbiLowerSoundTermNoTpidrWith` into an arbitrary `AbiSpec` (zero `SepNoTpidr`). -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {abiSpec : AbiSpec}
    {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower hWp)

/-- Turn an existing V1 `AbiCallOk` proof into a persistent `FnSpecAt` for a V4 callee `V4CallSpec`. -/
theorem fnSpecAt_of_abiCallOk_v4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? at hSig
    cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [hA, hR, callConvToCallSigAux] at hSig
    subst hSig; rfl
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav]
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-! ## 3. Loop Induction Rules & Address Normalization (`LeakModel.erased`) -/

/-- Strong-induction loop rule for `wpBlockTerm` indexed by a `Nat` measure. -/
theorem wpBlockTerm_loop_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (blkId : BlockId) (Inv : Nat → List Val → SepProp)
    (hStep : ∀ (n : Nat) (args : List Val),
      (∀ (m : Nat), m < n → ∀ args',
        Inv m args' ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args') →
      Inv n args ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args) :
    ∀ (n : Nat) (args : List Val),
      Inv n args ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  fun n => Nat.strongRecOn
    (motive := fun k => ∀ args, Inv k args ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args)
    n (fun k ih args => hStep k args ih)

/-- Well-founded loop rule for `wpBlockTerm` over any well-founded relation `r` on `α`. -/
theorem wpBlockTerm_wf_loop_erased {α : Type} {r : α → α → Prop} (hwf : WellFounded r)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (blkId : BlockId) (Inv : α → List Val → SepProp)
    (hStep : ∀ (a : α) (args : List Val),
      (∀ (b : α), r b a → ∀ args',
        Inv b args' ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args') →
      Inv a args ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args) :
    ∀ (a : α) (args : List Val),
      Inv a args ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  fun a => hwf.induction
    (C := fun x => ∀ args, Inv x args ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args)
    a (fun x ih args => hStep x args ih)

/-- Normalize `a + BitVec.ofInt 64 0` to `a` (common after `allocaAddr slot 0`). -/
@[simp] theorem bv64_add_ofInt_zero (a : BitVec 64) : a + BitVec.ofInt 64 0 = a := by
  simp [BitVec.ofInt]

/-- Normalize `ptsToUninit (a + BitVec.ofInt 64 0) n` to `ptsToUninit a n`. -/
@[simp] theorem ptsToUninit_add_ofInt_zero (a : BitVec 64) (n : Nat) :
    ptsToUninit (a + BitVec.ofInt 64 0) n = ptsToUninit a n := by
  simp [BitVec.ofInt]

/-! ## 4. Pure Raw-Island Steppers (`Op.isaRaw`, `LeakModel.erased`) -/

/-- Generic erased-mode stepper for any registered AArch64 `Op.isaRaw` island. -/
theorem wpOps_cons_isaRaw_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hRest : ∀ outs : List Val,
      arm64RawRel cfg id (envGetList env argVars) outs →
      outs.length = retTys.length →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id argVars :: rest) env k := by
  change P ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw id argVars) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_isaRaw_erased_eq arm64V4Arch envCtx cfg ab onExit id eff timing retTys argVars env _
    (by rw [arm64V4Arch_rawTable]; exact hTab)]
  rw [arm64V4Arch_rawRel]
  refine sepForall_intro fun outs => sepImp_intro ?_
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (pure_sepConj_elim_left fun ⟨hRel, hLen⟩ => hRest outs hRel hLen)

/-- Step `Op.isaRaw 9 [a, b]` (`SMULH`) in `.erased` mode. -/
theorem wpOps_cons_smulh_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {a b : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {va vb : BitVec 64}
    (hIns : envGetList env [a, b] = [.int .w64 va, .int .w64 vb])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (BitVec.truncate 64 ((BitVec.signExtend 128 va * BitVec.signExtend 128 vb) >>> 64)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 9 [a, b] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe) (retTys := [.int .w64])
    rfl fun outs hRel _ => ?_
  have ⟨a', b', hEq, hOut⟩ := (arm64RawRel_smulh cfg _ outs).mp hRel
  rw [hIns] at hEq
  cases hEq; subst hOut
  exact hRest

/-- Step `Op.isaRaw 10 [a, b]` (`UMULH`) in `.erased` mode. -/
theorem wpOps_cons_umulh_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {a b : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {va vb : BitVec 64}
    (hIns : envGetList env [a, b] = [.int .w64 va, .int .w64 vb])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (BitVec.truncate 64 ((BitVec.zeroExtend 128 va * BitVec.zeroExtend 128 vb) >>> 64)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 10 [a, b] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe) (retTys := [.int .w64])
    rfl fun outs hRel _ => ?_
  have ⟨a', b', hEq, hOut⟩ := (arm64RawRel_umulh cfg _ outs).mp hRel
  rw [hIns] at hEq
  cases hEq; subst hOut
  exact hRest

/-- Step `Op.isaRaw 0x110 [v]` (`FMOV Wd, Sn`) in `.erased` mode. -/
theorem wpOps_cons_fmovWFromS_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 ((vn.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x110 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.int .w64])
    rfl fun outs hRel _ => ?_
  have ⟨vn', hEq, hOut⟩ := (arm64RawRel_fmovWFromS cfg _ outs).mp hRel
  rw [hIns] at hEq
  injection hEq with hV; injection hV with hV; subst hV; subst hOut
  exact hRest

/-- Step `Op.isaRaw 0x111 [v]` (`FMOV Xd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_fmovXFromD_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (vn.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x111 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.int .w64])
    rfl fun outs hRel _ => ?_
  have ⟨vn', hEq, hOut⟩ := (arm64RawRel_fmovXFromD cfg _ outs).mp hRel
  rw [hIns] at hEq
  injection hEq with hV; injection hV with hV; subst hV; subst hOut
  exact hRest

/-- Step `Op.isaRaw 0x113 [v]` (`FMOV Sd, Wn`) in `.erased` mode. -/
theorem wpOps_cons_fmovSFromW_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {xn : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 xn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((xn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x113 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.v128])
    rfl fun outs hRel _ => ?_
  have ⟨xn', hEq, hOut⟩ := (arm64RawRel_fmovSFromW cfg _ outs).mp hRel
  rw [hIns] at hEq
  injection hEq with hV; cases hV; subst hOut
  exact hRest

/-- Step `Op.isaRaw 0x114 [v]` (`FMOV Dd, Xn`) in `.erased` mode. -/
theorem wpOps_cons_fmovDFromX_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {xn : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 xn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (xn.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x114 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.v128])
    rfl fun outs hRel _ => ?_
  have ⟨xn', hEq, hOut⟩ := (arm64RawRel_fmovDFromX cfg _ outs).mp hRel
  rw [hIns] at hEq
  injection hEq with hV; cases hV; subst hOut
  exact hRest

/-- Step `Op.isaRaw (SimdRawKey.scalarToV128 w).toRawId [v]` (`0x100..0x103`) in `.erased` mode. -/
theorem wpOps_cons_scalarToV128_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : W} {v : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {x : BitVec w.bits}
    (hIns : envGetList env [v] = [.int w x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.scalarToV128 w).toRawId [v] :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.scalarToV128 w).toRawId = some (.pureDet, .ditSafe, [.v128]) := by
    cases w <;> rfl
  refine wpOps_cons_isaRaw_erased hTab fun outs hRel _ => ?_
  have ⟨x', hEq, hOut⟩ := (arm64RawRel_scalarToV128 cfg w _ outs).mp hRel
  rw [hIns] at hEq
  injection hEq with hV; cases hV; subst hOut
  exact hRest

/-- Step `Op.isaRaw (SimdRawKey.v128ToScalar w).toRawId [v]` (`0x104..0x107`) in `.erased` mode. -/
theorem wpOps_cons_v128ToScalar_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : W} {v : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int w (vn.truncate w.bits) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.v128ToScalar w).toRawId [v] :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.v128ToScalar w).toRawId = some (.pureDet, .ditSafe, [.int w]) := by
    cases w <;> rfl
  refine wpOps_cons_isaRaw_erased hTab fun outs hRel _ => ?_
  have ⟨vn', hEq, hOut⟩ := (arm64RawRel_v128ToScalar cfg w _ outs).mp hRel
  rw [hIns] at hEq
  injection hEq with hV; injection hV with hV; subst hV; subst hOut
  exact hRest

/-- Step common pure AArch64 `Op.isaRaw` islands (`SMULH`, `UMULH`, `FMOV*`, `scalarToV128`,
    `v128ToScalar`) automatically in `.erased` mode. -/
syntax (name := wpArm64IsaRawStx) "wp_arm64_isaRaw" : tactic

end Bridges

end -- public section

public meta section

open Lean Meta Elab Tactic ProofLib.V4.Tactics

@[tactic Bridges.wpArm64IsaRawStx]
public def evalWpArm64IsaRaw : Tactic := fun _ => do
  introLeadingLets
  let g ← getMainGoal
  let some (_, _, rhs0) ← g.withContext <| extractIpmEntails? (← g.getType)
    | throwError "wp_arm64_isaRaw: goal is not an entailment"
  let rhs := (← g.withContext <| whnfR rhs0.consumeMData).consumeMData
  if !rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then
    throwError "wp_arm64_isaRaw: RHS is not `wpOps ...`"
  let rArgs := rhs.getAppArgs
  if !(← g.withContext <| isLeakModelErased rArgs[2]!) then
    throwError "wp_arm64_isaRaw: expected `LeakModel.erased`"
  let some (headOp, _) ← g.withContext <| matchOpCons? rArgs[7]!
    | throwError "wp_arm64_isaRaw: `wpOps` list is empty"
  let headOp' := (← g.withContext <| whnfR headOp).consumeMData
  if !headOp'.isAppOfArity ``ProofLib.V4.Op.isaRaw 2 then
    throwError "wp_arm64_isaRaw: leading op is `{headOp'.getAppFn}`, expected `Op.isaRaw`"
  let some rawId ← g.withContext <| ProofLib.V4.Tactics.evalNatLit? headOp'.getAppArgs[0]!
    | throwError "wp_arm64_isaRaw: `Op.isaRaw` id `{headOp'.getAppArgs[0]!}` is not a concrete literal"
  let stepTac : TSyntax `tactic ← match rawId with
    | 9 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_smulh_erased rfl ?_)
    | 10 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_umulh_erased rfl ?_)
    | 0x110 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_fmovWFromS_erased rfl ?_)
    | 0x111 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_fmovXFromD_erased rfl ?_)
    | 0x113 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_fmovSFromW_erased rfl ?_)
    | 0x114 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_fmovDFromX_erased rfl ?_)
    | 0x100 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_scalarToV128_erased (w := .w8) rfl ?_)
    | 0x101 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_scalarToV128_erased (w := .w16) rfl ?_)
    | 0x102 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_scalarToV128_erased (w := .w32) rfl ?_)
    | 0x103 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_scalarToV128_erased (w := .w64) rfl ?_)
    | 0x104 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_v128ToScalar_erased (w := .w8) rfl ?_)
    | 0x105 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_v128ToScalar_erased (w := .w16) rfl ?_)
    | 0x106 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_v128ToScalar_erased (w := .w32) rfl ?_)
    | 0x107 => `(tactic| refine ProofLib.Arm64.V4.Bridges.wpOps_cons_v128ToScalar_erased (w := .w64) rfl ?_)
    | _ => throwError "wp_arm64_isaRaw: raw island id {rawId} is not a built-in scalar stepper (use `wpOps_cons_isaRaw_erased` + `arm64RawRel_*`)"
  evalTactic stepTac
  simpEnvInGoal
  denormalizeCurrentGoals

end

end ProofLib.Arm64.V4
