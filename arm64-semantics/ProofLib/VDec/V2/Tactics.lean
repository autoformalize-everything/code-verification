/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM
public import ProofLib.VDec.V2.WP
public import ProofLib.VDec.V2.TacticsGeneric
public meta import ProofLib.IPM
public meta import ProofLib.VDec.V2.WP
public meta import ProofLib.VDec.V2.TacticsGeneric

/-!
# AArch64 VDec V2 Tactic Registration & Aliases (`ProofLib.VDec.V2.Tactics`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Re-exports the architecture-neutral VDec V2 tactics (`ProofLib.VDec.V2.TacticsGeneric`),
  provides backwards-compatible AArch64 stepping aliases, and registers `arm64V2ArchOps`.
-/

public section

set_option autoImplicit false

namespace VDec.V2

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM VDec.IR

/-! ### Backwards-Compatible AArch64 Helper Aliases -/

theorem ipm_step_spatial (name : String) {Δp Δs Δs' : Env SepProp} {P R Q G : SepProp}
    (hpull : Δs.interp = P ∗ Δs'.interp) (hstep : (P ∗ (R -∗ Q)) ⊢ G)
    (hnext : EnvsEntails Δp (.mkNode Δs' (.leaf name R)) Q) : EnvsEntails Δp Δs G :=
  ipm_step_spatialG name hpull hstep hnext

theorem ipm_step_pers {Δp Δp' Δs : Env SepProp} {P Q G : SepProp}
    (hpull : Δp.interp = P ∗ Δp'.interp) (hstep : (P ∗ (P -∗ Q)) ⊢ G)
    (hnext : EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs G :=
  ipm_step_persG hpull hstep hnext

theorem ipm_step_spatial_pair (n1 n2 : String) {Δp Δs Δs1 Δs2 : Env SepProp}
    {P1 P2 R1 R2 Q G : SepProp}
    (hpull1 : Δs.interp = P1 ∗ Δs1.interp) (hpull2 : Δs1.interp = P2 ∗ Δs2.interp)
    (hstep : (P1 ∗ P2 ∗ (R1 ∗ R2 -∗ Q)) ⊢ G)
    (hnext : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 R2)) Q) :
    EnvsEntails Δp Δs G :=
  ipm_step_spatial_pairG n1 n2 hpull1 hpull2 hstep hnext

theorem ipm_step_pers_pair {Δp Δp1 Δp2 Δs : Env SepProp} {P1 P2 Q G : SepProp}
    (hpull1 : Δp.interp = P1 ∗ Δp1.interp) (hpull2 : Δp.interp = P2 ∗ Δp2.interp)
    (hstep : (P1 ∗ P2 ∗ (P1 ∗ P2 -∗ Q)) ⊢ G) (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  ipm_step_pers_pairG hpull1 hpull2 hstep hnext

theorem ipm_step_stxr (n1 n2 : String) {Δp Δs Δs1 Δs2 : Env SepProp}
    {P1 P2 R1 R2 Q1 Q2 G : SepProp} {φ : Prop}
    (hpull1 : Δs.interp = P1 ∗ Δs1.interp)
    (hpull2 : Δs1.interp = P2 ∗ Δs2.interp)
    (hstep : (P1 ∗ P2 ∗ ((R1 ∗ P2 -∗ Q1) ∧ₛ (⌜φ⌝ -∗ P1 ∗ R2 -∗ Q2))) ⊢ G)
    (hsucc : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 P2)) Q1)
    (hfail : φ → EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 P1)) (.leaf n2 R2)) Q2) :
    EnvsEntails Δp Δs G :=
  ipm_step_stxrG n1 n2 hpull1 hpull2 hstep hsucc hfail

theorem ptsToUninit_split3 {base : BitVec 64} {off len total : Nat} (hbound : off + len ≤ total) :
    ptsToUninit base total ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) len ∗
      (ptsToUninit base off ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + len)) (total - (off + len))) :=
  ptsToUninit_split3G (L := instIpmLogicAtomSep) hbound

theorem ptsToUninit_split2_zero {base : BitVec 64} {len total : Nat} (hbound : len ≤ total) :
    ptsToUninit base total ⊢
      ptsToUninit base len ∗ ptsToUninit (base + BitVec.ofNat 64 len) (total - len) :=
  ptsToUninit_split2_zeroG (L := instIpmLogicAtomSep) hbound

theorem wpOps_call_0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (spec.post (abiValsOfVals (envGetList env argIdxs)) [] -∗
       wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 0 0 :: rest) env K :=
  wpOpsG_call_0 (A := arm64V2Arch) spec hchk

theorem wpOps_call_1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 1 spec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] -∗
       wpOps onExit cfg allocaBase rest (.i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 1 0 :: rest) env K :=
  wpOpsG_call_1 (A := arm64V2Arch) spec hchk

theorem wpOps_call_2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 2 spec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 r1 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1] -∗
       wpOps onExit cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 2 0 :: rest) env K :=
  wpOpsG_call_2 (A := arm64V2Arch) spec hchk

theorem wpOps_call_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 1 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 0 1 :: rest) env K :=
  wpOpsG_call_v1 (A := arm64V2Arch) spec hchk

theorem wpOps_call_v2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 spec.sig false (cfg.symSimdSig sym).1 2 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 v1 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1] -∗
       wpOps onExit cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 0 2 :: rest) env K :=
  wpOpsG_call_v2 (A := arm64V2Arch) spec hchk

theorem wpOps_call_1_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall (some sym) argIdxs.length 1 spec.sig false (cfg.symSimdSig sym).1 1 = true) :
    (FnSpecAt onExit (cfg.symAddr sym) spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ (r0 : BitVec 64) (v0 : BitVec 128),
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.call sym argIdxs 1 1 :: rest) env K :=
  wpOpsG_call_1_v1 (A := arm64V2Arch) spec hchk

theorem wpOps_callIndirect_0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 0 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (spec.post (abiValsOfVals (envGetList env argIdxs)) [] -∗
       wpOps onExit cfg allocaBase rest env K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 0 :: rest) env K :=
  wpOpsG_callIndirect_0 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 1 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] -∗
       wpOps onExit cfg allocaBase rest (.i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 0 :: rest) env K :=
  wpOpsG_callIndirect_1 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 2 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ r0 r1 : BitVec 64,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1] -∗
       wpOps onExit cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 2 isSret vargCount 0 :: rest) env K :=
  wpOpsG_callIndirect_2 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 0 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 1 :: rest) env K :=
  wpOpsG_callIndirect_v1 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_v2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 0 spec.sig isSret vargCount 2 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ v0 v1 : BitVec 128,
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1] -∗
       wpOps onExit cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 2 :: rest) env K :=
  wpOpsG_callIndirect_v2 (A := arm64V2Arch) spec hchk hvargs

theorem wpOps_callIndirect_1_v1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    (spec : CallSpec)
    (hchk : cfg.checkCall none argIdxs.length 1 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    (FnSpecAt onExit (envGet env targetIdx).as64 spec ∗
     spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗
     (∀ₛ (r0 : BitVec 64) (v0 : BitVec 128),
       spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0] -∗
       wpOps onExit cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K)) ⊢
    wpOps onExit cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 1 :: rest) env K :=
  wpOpsG_callIndirect_1_v1 (A := arm64V2Arch) spec hchk hvargs

theorem wpTerm_condBr_ipm {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {c : Cond} {tBid : BlockId} {tArgs : List Nat} {eBid : BlockId} {eArgs : List Nat}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → SepProp} {Δp Δs : Env SepProp}
    (ht : evalCond env c = true → EnvsEntails Δp Δs (onJump tBid (envGetList env tArgs)))
    (hf : evalCond env c = false → EnvsEntails Δp Δs (onJump eBid (envGetList env eArgs))) :
    EnvsEntails Δp Δs
      (wpTerm onExit cfg onJump onRet (.condBr c tBid tArgs eBid eArgs)
        env allocas allocaBase onTailRet) :=
  wpTermG_condBr_ipm (A := arm64V2Arch) ht hf

theorem wpTerm_switch_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {onJump : BlockId → List Val → SepProp} {onRet : List Val → SepProp}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64} {onTailRet : List Val → SepProp}
    {Δp Δs : Env SepProp}
    (h : EnvsEntails Δp Δs (wpSwitch onJump env (envGet env scrut).as64 cases)) :
    EnvsEntails Δp Δs
      (wpTerm onExit cfg onJump onRet (.switch scrut cases) env allocas allocaBase onTailRet) :=
  wpTermG_switch_step (A := arm64V2Arch) h

theorem wpSwitch_cons_ipm {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v k : BitVec 64} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)} {Δp Δs : Env SepProp}
    (heq : v = k → EnvsEntails Δp Δs (onJump tgt (envGetList env args)))
    (hne : v ≠ k → EnvsEntails Δp Δs (wpSwitch onJump env v rest)) :
    EnvsEntails Δp Δs (wpSwitch onJump env v ((k, tgt, args) :: rest)) :=
  wpSwitchG_cons_ipm heq hne

theorem wpSwitch_nil_ipm {onJump : BlockId → List Val → SepProp}
    {env : List Val} {v : BitVec 64} {Δp Δs : Env SepProp}
    (hfalse : False) :
    EnvsEntails Δp Δs (wpSwitch onJump env v []) :=
  wpSwitchG_nil_ipm hfalse


theorem regLoc_gprs_0 : RegLoc.gprs 0 = [] := rfl
theorem regLoc_gprs_1 : RegLoc.gprs 1 = [.x 0] := rfl
theorem regLoc_gprs_2 : RegLoc.gprs 2 = [.x 0, .x 1] := rfl
theorem regLoc_gprs_3 : RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := rfl
theorem regLoc_gprs_4 : RegLoc.gprs 4 = [.x 0, .x 1, .x 2, .x 3] := rfl
theorem regLoc_gprs_5 : RegLoc.gprs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := rfl
theorem regLoc_gprs_6 : RegLoc.gprs 6 = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5] := rfl
theorem regLoc_gprs_7 : RegLoc.gprs 7 = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6] := rfl
theorem regLoc_gprs_8 : RegLoc.gprs 8 = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 7] := rfl

theorem regLoc_simds_0 : RegLoc.simds 0 = [] := rfl
theorem regLoc_simds_1 : RegLoc.simds 1 = [.v 0] := rfl
theorem regLoc_simds_2 : RegLoc.simds 2 = [.v 0, .v 1] := rfl
theorem regLoc_simds_3 : RegLoc.simds 3 = [.v 0, .v 1, .v 2] := rfl
theorem regLoc_simds_4 : RegLoc.simds 4 = [.v 0, .v 1, .v 2, .v 3] := rfl
theorem regLoc_simds_5 : RegLoc.simds 5 = [.v 0, .v 1, .v 2, .v 3, .v 4] := rfl
theorem regLoc_simds_6 : RegLoc.simds 6 = [.v 0, .v 1, .v 2, .v 3, .v 4, .v 5] := rfl
theorem regLoc_simds_7 : RegLoc.simds 7 = [.v 0, .v 1, .v 2, .v 3, .v 4, .v 5, .v 6] := rfl
theorem regLoc_simds_8 : RegLoc.simds 8 = [.v 0, .v 1, .v 2, .v 3, .v 4, .v 5, .v 6, .v 7] := rfl

end VDec.V2

public meta section

namespace VDec.V2.Tactics

open Lean Meta Elab Tactic
open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.IPM.Engine VDec.IR VDec.V2

/-- Built-in AArch64 `V2ArchOps` descriptor. -/
def arm64V2ArchOps : V2ArchOps where
  archConst           := ``VDec.V2.arm64V2Arch
  propTy              := ``AtomSep.SepProp
  fnSpecAtConst       := ``AtomSep.ABI.V2.FnSpecAt
  callSpecType        := ``AtomSep.ABI.V2.CallSpec
  symAddrConst        := ``VDec.V2.CallCfg.symAddr
  argsMatchLocsConst  := ``VDec.V2.ArgsMatchLocs
  matchesValConst     := ``AtomSep.ABI.V2.RegLoc.matchesVal
  allocasUninitConst  := ``VDec.IR.allocasUninit
  exclFuelConst       := ``AtomSep.exclFuel
  wpBlockConst?       := some ``VDec.V2.wpBlock
  extraIrSimpConsts   := #[
    ``AtomSep.ABI.V2.CallSig.c, ``AtomSep.ABI.V2.CallSig.sret, ``AtomSep.ABI.V2.CallSig.mixed,
    ``AtomSep.ABI.V2.CallSig.regsOfVals, ``AtomSep.ABI.V2.RegLoc.gprs, ``AtomSep.ABI.V2.RegLoc.simds,
    ``AtomSep.ABI.V2.RegLoc.write, ``AtomSep.ABI.V2.writeGpr8, ``AtomSep.ABI.V2.writeSimd8,
    ``AtomSep.ABI.V2.CallSpec.ofAbiSpec,
    ``AtomSep.ABI.V2.CallSpec.fn0, ``AtomSep.ABI.V2.CallSpec.fn0_void, ``AtomSep.ABI.V2.CallSpec.fn0_pair,
    ``AtomSep.ABI.V2.CallSpec.fn1, ``AtomSep.ABI.V2.CallSpec.fn1_void, ``AtomSep.ABI.V2.CallSpec.fn1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn2, ``AtomSep.ABI.V2.CallSpec.fn2_void, ``AtomSep.ABI.V2.CallSpec.fn2_pair,
    ``AtomSep.ABI.V2.CallSpec.fn3, ``AtomSep.ABI.V2.CallSpec.fn3_void, ``AtomSep.ABI.V2.CallSpec.fn3_pair,
    ``AtomSep.ABI.V2.CallSpec.fn4, ``AtomSep.ABI.V2.CallSpec.fn4_void, ``AtomSep.ABI.V2.CallSpec.fn4_pair,
    ``AtomSep.ABI.V2.CallSpec.fn5, ``AtomSep.ABI.V2.CallSpec.fn5_void,
    ``AtomSep.ABI.V2.CallSpec.fn6, ``AtomSep.ABI.V2.CallSpec.fn6_void,
    ``AtomSep.ABI.V2.CallSpec.fn7, ``AtomSep.ABI.V2.CallSpec.fn7_void,
    ``AtomSep.ABI.V2.CallSpec.fn8, ``AtomSep.ABI.V2.CallSpec.fn8_void,
    ``AtomSep.ABI.V2.CallSpec.sret0, ``AtomSep.ABI.V2.CallSpec.sret1,
    ``AtomSep.ABI.V2.CallSpec.sret2, ``AtomSep.ABI.V2.CallSpec.sret3, ``AtomSep.ABI.V2.CallSpec.sret4,
    ``AtomSep.ABI.V2.CallSpec.fn_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1, ``AtomSep.ABI.V2.CallSpec.fn_x2_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_ret_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_void, ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_void,
    `VDec.V2.CallCfg.ofFn, `VDec.V2.symAddrOfSigs, `VDec.V2.symSigOfSigs,
    `VDec.Lift.symSimdSigOf, `AtomSep.ObjLink.LinkPlacement.targetBase
  ]
  checkCallSimpConsts := #[
    ``VDec.V2.arm64V2Arch, ``VDec.V2.V2Arch.checkCall, ``VDec.V2.V2Arch.checkTailCall,
    ``VDec.V2.V2Arch.symRetCount,
    ``VDec.V2.V2Arch.sigRetCount, ``VDec.V2.V2Arch.retCount,
    ``VDec.V2.V2Arch.vretCount, ``VDec.V2.V2Arch.symSimdSig,
    `VDec.V2.CallCfg.ofFn, `VDec.V2.symSigOfSigs, `VDec.Lift.symSimdSigOf,
    ``VDec.V2.CallCfg.checkCall, ``VDec.V2.CallCfg.checkTailCall, ``VDec.V2.CallCfg.symRetCount,
    ``VDec.V2.CallCfg.vretCount, ``VDec.V2.CallCfg.symSimdSig,
    ``VDec.V2.symSigMatches, ``AtomSep.ABI.V2.CallSig.fitsCall, ``AtomSep.ABI.V2.CallSig.c,
    ``AtomSep.ABI.V2.CallSig.sret, ``AtomSep.ABI.V2.CallSig.mixed,
    ``AtomSep.ABI.V2.RegLoc.gprs, ``AtomSep.ABI.V2.RegLoc.simds,
    ``AtomSep.ABI.V2.GenericCallSpec.sig, ``AtomSep.ABI.V2.CallSpec.ofAbiSpec,
    ``AtomSep.ABI.V2.CallSpec.fn0, ``AtomSep.ABI.V2.CallSpec.fn1,
    ``AtomSep.ABI.V2.CallSpec.fn2, ``AtomSep.ABI.V2.CallSpec.fn3, ``AtomSep.ABI.V2.CallSpec.fn4,
    ``AtomSep.ABI.V2.CallSpec.fn5, ``AtomSep.ABI.V2.CallSpec.fn6, ``AtomSep.ABI.V2.CallSpec.fn7,
    ``AtomSep.ABI.V2.CallSpec.fn8,
    ``AtomSep.ABI.V2.CallSpec.fn0_void, ``AtomSep.ABI.V2.CallSpec.fn1_void,
    ``AtomSep.ABI.V2.CallSpec.fn2_void, ``AtomSep.ABI.V2.CallSpec.fn3_void, ``AtomSep.ABI.V2.CallSpec.fn4_void,
    ``AtomSep.ABI.V2.CallSpec.fn5_void, ``AtomSep.ABI.V2.CallSpec.fn6_void,
    ``AtomSep.ABI.V2.CallSpec.fn7_void, ``AtomSep.ABI.V2.CallSpec.fn8_void,
    ``AtomSep.ABI.V2.CallSpec.fn0_pair, ``AtomSep.ABI.V2.CallSpec.fn1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn2_pair, ``AtomSep.ABI.V2.CallSpec.fn3_pair,
    ``AtomSep.ABI.V2.CallSpec.fn4_pair,
    ``AtomSep.ABI.V2.CallSpec.sret0, ``AtomSep.ABI.V2.CallSpec.sret1,
    ``AtomSep.ABI.V2.CallSpec.sret2, ``AtomSep.ABI.V2.CallSpec.sret3, ``AtomSep.ABI.V2.CallSpec.sret4,
    ``AtomSep.ABI.V2.CallSpec.fn_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1, ``AtomSep.ABI.V2.CallSpec.fn_x2_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_pair,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_ret_v1, ``AtomSep.ABI.V2.CallSpec.fn_v2_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_ret_v1,
    ``AtomSep.ABI.V2.CallSpec.fn_v1_void, ``AtomSep.ABI.V2.CallSpec.fn_x1_v1_void
  ]

run_meta registerV2ArchOps arm64V2ArchOps

end VDec.V2.Tactics

end
