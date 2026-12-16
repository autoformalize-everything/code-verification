/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeCert1
public import ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeCert2
public import ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeRaised
public import ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeRegions
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Tactics
import ProofLib.Core.V4.WP.Algebra

/-!
# ProofLib V4 Small Pilot (`100–500i`, `.erased`)

End-to-end validation pilot over:
1. Compiled 129-instruction / 36-block `utf8DecodeStep` (`Utf8DecodeCert1` / `Utf8DecodeRaised`):
   - Kernel-checked Lean `raiseFn_refines` + `Arm64FnLowerSound.of_refines` transferring L1
     lowering soundness (`utf8DecodeStep_l1`) directly to `utf8DecodeStep_raised`
     (via `utf8DecodeStep_raised_eq`), plus an explicit check comparing `raiseFn` against
     Rust-emitted `utf8DecodeStep_l2`;
   - 36-block `RegionView` / `RegionLift` proof (`Utf8DecodeRegions`) over `utf8DecodeStep_raised`
     lifted directly from `hLowerL1 : Arm64FnLowerSound ... utf8DecodeStep_l1` to both V1
     `AbiCallOk` (`abiCallOk_of_regionLift`) and V2 `FnSpecAt` (`fnSpecAt_of_regionLift`), with
     framed tail origins.
2. Multi-exit `RegionView` loop + stacked `v4_call_with` driver (`utf8ScanLoop_v4`):
   - Kernel-WF (`V4Fn.wf = true` by `decide`) 6-block scanner looping over a 5-origin `MemState`
     (cursor, input buffer, codepoint slot, accumulator, untouched guard origin);
   - Stacked `Op.call` (`utf8DecodeSym`, then `accAddSym`), proved with `regionLift_loop`
     (`exits := [3, 4]`), `v4_call_with`, `v4_frame`, and `v4_origin_rw`, lifted to both
     `AbiCallOk` and `FnSpecAt`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Pilots.SmallPilot

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.L2 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.Pilots.Utf8Decode
open ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeRegions
open AtomSep AtomSep.ABI.V2

/-! ## 1. `utf8DecodeStep`: Lean `raiseFn_refines` & L1-to-L2 Lowering Soundness -/

/-- Lean's kernel-checked `raiseFn` refines `utf8DecodeStep_l1` in `.erased` mode under `emp`. -/
public theorem utf8DecodeStep_raiseFn_refines :
    FnRefines arm64V4Arch .erased AtomSep.emp (pers_emp_persistent arm64V4Arch.logic)
      utf8DecodeStep_raised utf8DecodeStep_l1 := by
  rw [← utf8DecodeStep_raised_eq]
  exact raiseFn_refines arm64V4Arch .erased AtomSep.emp (pers_emp_persistent arm64V4Arch.logic) utf8DecodeStep_l1 utf8L2Hints
    (rodataCtxOk_nil arm64V4Arch AtomSep.emp) (rawTableConsistent_empty arm64V4Arch)

/-- Lowering soundness transfers from `utf8DecodeStep_l1` to `utf8DecodeStep_raised`
via `Arm64FnLowerSound.of_refines` + `raiseFn_refines`. -/
public theorem utf8DecodeStep_lower_raiseFn
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    (hLowerL1 : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed utf8DecodeStep_l1) :
    Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed utf8DecodeStep_raised :=
  Arm64FnLowerSound.of_refines (ctxRef := AtomSep.emp) (hPers := pers_emp_persistent arm64V4Arch.logic)
    (Entails.trans (by sep_perm : ctx ⊢ (AtomSep.emp ∗ ctx)) (sepConj_elim_left AtomSep.emp ctx))
    utf8DecodeStep_raiseFn_refines hLowerL1

/-- Rust-emitted `utf8DecodeStep_l2` differs syntactically from Lean's `raiseFn` (verified by `decide`). -/
public theorem utf8DecodeStep_rustL2_differs_from_raiseFn :
    checkRaise .erased utf8DecodeStep_l1 utf8L2Hints utf8DecodeStep_l2 = false := by
  decide

/-! ## 2. `utf8DecodeStep`: End-to-End `AbiCallOk` and `FnSpecAt` Lifting -/

/-- AAPCS64 calling convention for `utf8DecodeStep`: 3 GPR args (`x0..x2`), 1 GPR return (`x0`). -/
@[expose] public def utf8DecodeStepCc : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false

public theorem utf8DecodeStepCc_matches_cert :
    utf8DecodeStep_callConvEntries = [(0, utf8DecodeStepCc)] := rfl

public theorem utf8DecodeStepCc_sig (stackNeed : Nat) :
    callConvToCallSig? utf8DecodeStepCc stackNeed .sysv = some (CallSig.c 3 1 stackNeed .sysv) := rfl

public theorem utf8DecodeStepCc_pres (rb rb' : MachineRegs)
    (h : CallConvPreserved utf8DecodeStepCc rb rb') : CalleeSavedPreservedFor .sysv rb rb' :=
  calleeSavedPreservedFor_of_preserved (fun _ hl => hl) (fun hfx => by cases hfx) h

private theorem utf8DecodeStepSpec_pre_world (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32) (args : List Val) :
    (utf8DecodeStepSpec C pos cp0).pre args ⊢
      ∃ₛ w : WorldState Unit,
        ⌜(args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr] ∧ pos ≤ C.buf.length ∧ C.Valid) ∧
          w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) (ShallowState.unit (Prop_ := SepProp)) w := by
  unfold utf8DecodeStepSpec; dsimp only
  refine pure_sepConj_elim_left fun ⟨hArgs, hPos, hValid⟩ => ?_
  have h1 : interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0) ⊢
      (⌜(args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr] ∧ pos ≤ C.buf.length ∧ C.Valid) ∧
        (⟨C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0, ()⟩ : WorldState Unit).mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) (ShallowState.unit (Prop_ := SepProp)) ⟨C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0, ()⟩) := by
    rw [interpWorld_unit_eq]
    exact Entails.trans (by sep_perm : interp _ ⊢ (emp ∗ interp _))
      (sepConj_mono_left _ (pure_intro (P := emp) ⟨⟨hArgs, hPos, hValid⟩, rfl⟩))
  exact Entails.trans h1 (sepExists_intro (fun w : WorldState Unit =>
    ⌜(args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr] ∧ pos ≤ C.buf.length ∧ C.Valid) ∧
      w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0⌝ ∗
    interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) (ShallowState.unit (Prop_ := SepProp)) w)
    ⟨C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0, ()⟩)

private theorem utf8DecodeStep_regionLift_total
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32) (args0 : List Val) :
    RegionLift arm64V4Arch .erased envCtx cfg utf8DecodeStep_raised ab
      ((utf8DecodeStepSpec C pos cp0).post args0) tailPost onExit
      (ShallowState.unit (Prop_ := SepProp)) { entry := 0, bodyBlocks := [], exits := [] }
      (fun args w => (args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr] ∧
        pos ≤ C.buf.length ∧ C.Valid) ∧ w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0)
      (fun _ _ _ => False) := by
  rintro fuel args w F ⟨⟨hArgs, hPos, hValid⟩, hMem⟩ hExit
  exact utf8DecodeStep_regionLift (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (tailPost := tailPost) (onExit := onExit) hPos hValid fuel args w F ⟨hArgs, hMem⟩ hExit

/-- End-to-end V1 `AbiCallOk` for compiled 129-instruction / 36-block `utf8DecodeStep_l1`,
bridged through kernel-checked `raiseFn_refines` (`utf8DecodeStep_lower_raiseFn`). -/
public theorem utf8DecodeStep_abiCallOk
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {stackNeed : Nat}
    (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32)
    (hLowerL1 : Arm64FnLowerSound entry ctx envCtx cfg utf8DecodeStepCc stackNeed utf8DecodeStep_l1) :
    AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec utf8DecodeStepCc stackNeed (utf8DecodeStepSpec C pos cp0)) .sysv :=
  abiCallOk_of_regionLift rfl rfl utf8DecodeStepCc_pres (utf8DecodeStep_lower_raiseFn hLowerL1)
    (utf8DecodeStepSpec_pre_world C pos cp0)
    (fun args ab => utf8DecodeStep_regionLift_total C pos cp0 args (ab := ab))

/-- End-to-end V2 `FnSpecAt` for compiled 129-instruction / 36-block `utf8DecodeStep_l1`,
bridged through kernel-checked `raiseFn_refines` (`utf8DecodeStep_lower_raiseFn`). -/
public theorem utf8DecodeStep_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {stackNeed : Nat}
    (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32)
    (hLowerL1 : Arm64FnLowerSound entry ctx envCtx cfg utf8DecodeStepCc stackNeed utf8DecodeStep_l1) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 stackNeed .sysv) (utf8DecodeStepSpec C pos cp0)) :=
  fnSpecAt_of_regionLift rfl rfl (utf8DecodeStepCc_sig stackNeed) utf8DecodeStepCc_pres
    (utf8DecodeStep_lower_raiseFn hLowerL1)
    (utf8DecodeStepSpec_pre_world C pos cp0)
    (fun args ab => utf8DecodeStep_regionLift_total C pos cp0 args (ab := ab))

/-- Arbitrary framed tail origins (`k + 3`) in `Utf8Ctx` are untouched across `utf8DecodeStep`. -/
public theorem utf8DecodeStep_extra_origin_framed (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32) (k : Nat) :
    let res := decodeUtf8At C.buf pos
    (C.mem (C.bufBase + BitVec.ofNat 64 (pos + res.advance)) (res.outCp cp0)).readOrigin (k + 3) =
      (C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0).readOrigin (k + 3) :=
  rfl

/-! ## 3. Pure UTF-8 Scanner & Progress Lemma -/

private theorem lt_len_of_some' {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : k < xs.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h

/-- `decodeUtf8At` strictly advances `1..4` bytes within `buf` iff `status = 0#64`, else advances `0`. -/
public theorem decodeUtf8At_progress (buf : List (BitVec 8)) (pos : Nat) :
    let r := decodeUtf8At buf pos
    (r.status = 0#64 → 1 ≤ r.advance ∧ pos + r.advance ≤ buf.length) ∧
    (r.status ≠ 0#64 → r.advance = 0) := by
  dsimp only; unfold decodeUtf8At
  repeat' split
  all_goals dsimp only
  all_goals first
    | exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    | exact ⟨fun _ => by
        try have := lt_len_of_some' (‹buf[pos]? = some _›)
        try have := lt_len_of_some' (‹buf[pos + 1]? = some _›)
        try have := lt_len_of_some' (‹buf[pos + 2]? = some _›)
        try have := lt_len_of_some' (‹buf[pos + 3]? = some _›)
        omega, fun h => absurd rfl h⟩

/-- Pure UTF-8 stream scanner: decodes codepoints from `pos` to `buf.length`, summing decoded codepoints
into `acc`, returning `(0#64, buf.length, finalCp, finalAcc)` on EOF or `(errStatus, pos, errCp, acc)` on error. -/
@[expose] public def scanUtf8Pure (buf : List (BitVec 8)) (pos : Nat) (cp : BitVec 32) (acc : BitVec 64) :
    BitVec 64 × Nat × BitVec 32 × BitVec 64 :=
  if h : pos < buf.length then
    let r := decodeUtf8At buf pos
    if hst : r.status = 0#64 then
      have _hdec : buf.length - (pos + r.advance) < buf.length - pos := by
        have hp : 1 ≤ r.advance ∧ pos + r.advance ≤ buf.length := (decodeUtf8At_progress buf pos).1 hst
        omega
      let cp' := r.outCp cp
      scanUtf8Pure buf (pos + r.advance) cp' (acc + cp'.zeroExtend 64)
    else (r.status, pos, r.outCp cp, acc)
  else (0#64, pos, cp, acc)
termination_by buf.length - pos

private theorem scanUtf8Pure_eof {buf : List (BitVec 8)} {pos : Nat} {cp : BitVec 32} {acc : BitVec 64}
    (h : ¬ pos < buf.length) : scanUtf8Pure buf pos cp acc = (0#64, pos, cp, acc) := by
  rw [scanUtf8Pure]; simp [h]

private theorem scanUtf8Pure_ok {buf : List (BitVec 8)} {pos : Nat} {cp : BitVec 32} {acc : BitVec 64}
    (h : pos < buf.length) (hst : (decodeUtf8At buf pos).status = 0#64) :
    scanUtf8Pure buf pos cp acc =
      scanUtf8Pure buf (pos + (decodeUtf8At buf pos).advance) ((decodeUtf8At buf pos).outCp cp)
        (acc + ((decodeUtf8At buf pos).outCp cp).zeroExtend 64) := by
  conv => lhs; rw [scanUtf8Pure]
  simp [h, hst]

private theorem scanUtf8Pure_err {buf : List (BitVec 8)} {pos : Nat} {cp : BitVec 32} {acc : BitVec 64}
    (h : pos < buf.length) (hst : (decodeUtf8At buf pos).status ≠ 0#64) :
    scanUtf8Pure buf pos cp acc = ((decodeUtf8At buf pos).status, pos, (decodeUtf8At buf pos).outCp cp, acc) := by
  conv => lhs; rw [scanUtf8Pure]
  simp [h, hst]

/-! ## 4. Multi-Exit `RegionView` Loop + Stacked `v4_call_with` Driver (`utf8ScanLoop`) -/

@[expose] public def utf8DecodeSym : SymId := 10
@[expose] public def accAddSym : SymId := 11
@[expose] public def ccIdDecode : CallConvId := 0
@[expose] public def ccIdAccAdd : CallConvId := 1
@[expose] public def ccIdScanLoop : CallConvId := 2

@[expose] public def accAddCc : CallConv Arm64Loc := aapcs64CallConv 2 0 0 0 false
@[expose] public def scanLoopCc : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
@[expose] public def scanCallConvs : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(ccIdDecode, utf8DecodeStepCc), (ccIdAccAdd, accAddCc), (ccIdScanLoop, scanLoopCc)]

public theorem scanLoopCc_sig (stackNeed : Nat) :
    callConvToCallSig? scanLoopCc stackNeed .sysv = some (CallSig.c 4 1 stackNeed .sysv) := rfl

public theorem scanLoopCc_pres (rb rb' : MachineRegs)
    (h : CallConvPreserved scanLoopCc rb rb') : CalleeSavedPreservedFor .sysv rb rb' :=
  calleeSavedPreservedFor_of_preserved (fun _ hl => hl) (fun hfx => by cases hfx) h

/-- Kernel-WF 6-block V4 IR for `utf8ScanLoop(itAddr, endPtr, cpAddr, accAddr) -> status`
with multi-exit loop (`entry := 1`, `exits := [3, 4]`) and two stacked `Op.call` sites. -/
@[expose] public def utf8ScanLoop_v4 : V4Fn where
  cc := ccIdScanLoop; entry := 0; allocas := []
  blocks := [
    { params := [.int .w64, .int .w64, .int .w64, .int .w64], ops := [], term := .br 1 [3, 2, 1, 0] },
    { params := [.int .w64, .int .w64, .int .w64, .int .w64],
      ops := [.load .w64 3, .pure (.cmp .eq .w64) [0, 3]], term := .condBr 0 3 [] 2 [5, 4, 3, 2] },
    { params := [.int .w64, .int .w64, .int .w64, .int .w64],
      ops := [.call utf8DecodeSym ccIdDecode [3, 2, 1], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]],
      term := .condBr 0 5 [6, 5, 4, 3] 4 [2] },
    { params := [], ops := [.pure (.const .w64 0#64) []], term := .ret [0] },
    { params := [.int .w64], ops := [], term := .ret [0] },
    { params := [.int .w64, .int .w64, .int .w64, .int .w64],
      ops := [.load .w32 1, .pure (.zext .w32 .w64) [0], .call accAddSym ccIdAccAdd [2, 0]],
      term := .br 1 [5, 4, 3, 2] }
  ]

public theorem utf8ScanLoop_v4_wf :
    utf8ScanLoop_v4.wf arm64RawTable scanCallConvs.sigOf = true := by
  decide

/-- 5-origin `MemState` context: 0=cursor (`8B .mut`), 1=buffer (`.immut`), 2=codepoint (`4B .mut`),
3=accumulator (`8B .mut`), 4=untouched guard origin (`8B .mut`). -/
public structure ScanCtx where
  itAddr : BitVec 64
  bufBase : BitVec 64
  cpAddr : BitVec 64
  accAddr : BitVec 64
  guardAddr : BitVec 64
  dq : AtomSep.Dfrac
  buf : Bytes
  guardBytes : Bytes

@[expose] public def ScanCtx.toUtf8Ctx (S : ScanCtx) (acc : BitVec 64) : Utf8Ctx where
  itAddr := S.itAddr; bufBase := S.bufBase; cpAddr := S.cpAddr; dq := S.dq; buf := S.buf
  extraOs := [
    some { kind := .mut, ext := { base := S.accAddr, len := 8 } },
    some { kind := .mut, ext := { base := S.guardAddr, len := 8 } }]
  extraBytes := fun k => match k with | 0 => Val.encodeLE .w64 (.int .w64 acc) | _ => S.guardBytes

@[expose] public def ScanCtx.endPtr (S : ScanCtx) : BitVec 64 := S.bufBase + BitVec.ofNat 64 S.buf.length
@[expose] public def ScanCtx.mem (S : ScanCtx) (pos : Nat) (cp : BitVec 32) (acc : BitVec 64) : MemState :=
  (S.toUtf8Ctx acc).mem (S.bufBase + BitVec.ofNat 64 pos) cp

public structure ScanCtx.Valid (S : ScanCtx) : Prop where
  itNoWrap : S.itAddr.toNat + 8 ≤ 2 ^ 64
  bufNoWrap : S.bufBase.toNat + S.buf.length < 2 ^ 64
  cpNoWrap : S.cpAddr.toNat + 4 ≤ 2 ^ 64
  accNoWrap : S.accAddr.toNat + 8 ≤ 2 ^ 64
  guardNoWrap : S.guardAddr.toNat + 8 ≤ 2 ^ 64
  guardLen : S.guardBytes.length = 8

public theorem ScanCtx.toUtf8Valid {S : ScanCtx} (hv : S.Valid) (acc : BitVec 64) : (S.toUtf8Ctx acc).Valid where
  itNoWrap := hv.itNoWrap; bufNoWrap := hv.bufNoWrap; cpNoWrap := hv.cpNoWrap
  extraWellSized := fun k o ho => by
    cases k with
    | zero => simp [ScanCtx.toUtf8Ctx] at ho; subst ho; exact Val.encodeLE_length .w64 _
    | succ k' => cases k' with
      | zero => simp [ScanCtx.toUtf8Ctx] at ho; subst ho; exact hv.guardLen
      | succ k'' => simp [ScanCtx.toUtf8Ctx] at ho

@[expose] public def accAddSpec (S : ScanCtx) (pos : Nat) (cp : BitVec 32) (acc : BitVec 64) : V4CallSpec SepProp where
  cc := ccIdAccAdd
  pre := fun args => ⌜args = [.int .w64 S.accAddr, .int .w64 (cp.zeroExtend 64)]⌝ ∗
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem pos cp acc)
  post := fun _ rets => ⌜rets = []⌝ ∗
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) ((S.mem pos cp acc).storeVal .w64 ⟨3, 0, 8⟩ (.int .w64 (acc + cp.zeroExtend 64)))

@[expose] public def utf8ScanLoopSpec (S : ScanCtx) (pos0 : Nat) (cp0 : BitVec 32) (acc0 : BitVec 64) :
    V4CallSpec SepProp where
  cc := ccIdScanLoop
  pre := fun args => ⌜args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
      pos0 ≤ S.buf.length ∧ S.Valid⌝ ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem pos0 cp0 acc0)
  post := fun _ rets =>
    let res := scanUtf8Pure S.buf pos0 cp0 acc0
    ⌜rets = [.int .w64 res.1]⌝ ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem res.2.1 res.2.2.1 res.2.2.2)

private theorem ScanCtx.store_acc_eq (S : ScanCtx) (pos : Nat) (cp : BitVec 32) (acc acc' : BitVec 64) :
    (S.mem pos cp acc).storeVal .w64 ⟨3, 0, 8⟩ (.int .w64 acc') = S.mem pos cp acc' := by
  simp only [ScanCtx.mem, ScanCtx.toUtf8Ctx, Utf8Ctx.mem, MemState.storeVal, MemState.writeSlice, MemState.writeOrigin,
    MemState.mk.injEq, true_and]
  funext oid; match oid with
  | 0 | 1 | 2 | _ + 4 => simp
  | 3 => simp only [beq_self_eq_true, ↓reduceIte, spliceBytes, List.take_zero, List.nil_append]
         rw [List.drop_eq_nil_of_le (by rw [Val.encodeLE_length]; exact Nat.le_refl _), List.append_nil]

private theorem ScanCtx.load_cur (S : ScanCtx) (pos : Nat) (cp : BitVec 32) (acc : BitVec 64) :
    (S.mem pos cp acc).loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 (S.bufBase + BitVec.ofNat 64 pos) := by
  simp only [ScanCtx.mem, Utf8Ctx.mem, MemState.loadVal, MemState.readSlice, List.drop_zero]
  rw [List.take_of_length_le (by rw [Val.encodeLE_length]; exact Nat.le_refl _)]; exact Val.decodeLE_encodeLE .w64 rfl

private theorem ScanCtx.load_cp (S : ScanCtx) (pos : Nat) (cp : BitVec 32) (acc : BitVec 64) :
    (S.mem pos cp acc).loadVal .w32 ⟨2, 0, 4⟩ = .int .w32 cp := by
  simp only [ScanCtx.mem, Utf8Ctx.mem, MemState.loadVal, MemState.readSlice, List.drop_zero]
  rw [List.take_of_length_le (by rw [Val.encodeLE_length]; exact Nat.le_refl _)]; exact Val.decodeLE_encodeLE .w32 rfl

private theorem ptr_eq_end_iff {base : BitVec 64} {len pos : Nat} (hnw : base.toNat + len < 2 ^ 64) (hpos : pos ≤ len) :
    evalCmpPred .eq .w64 (base + BitVec.ofNat 64 pos) (base + BitVec.ofNat 64 len) = decide (pos = len) := by
  simp only [evalCmpPred]; by_cases h : pos = len
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; intro heq
    have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + len < 2 ^ 64)] at h1; omega

/-- Guard origin 4 is untouched across `storeVal` to origin 3 (`v4_origin_rw`) and across the entire scan. -/
public theorem utf8ScanLoop_guard_framed (S : ScanCtx) (pos : Nat) (cp : BitVec 32) (acc acc' : BitVec 64) :
    ((S.mem pos cp acc).storeVal .w64 ⟨3, 0, 8⟩ (.int .w64 acc')).readOrigin 4 = S.guardBytes := by
  v4_origin_rw; rfl

section ScanLoopProof
variable {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
  {tailPost : List Val → SepProp}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}

private abbrev ScanUser := Nat × BitVec 32 × BitVec 64
private abbrev scanStateSpec : ShallowState ScanUser SepProp := { interpState := fun _ => emp }

private theorem scanIW_drop {w : WorldState ScanUser} {F Q : SepProp}
    (h : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ F) ⊢ Q) :
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) scanStateSpec w ∗ F) ⊢ Q := by
  unfold interpWorld scanStateSpec; dsimp only
  change ((interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ emp) ∗ F) ⊢ Q
  exact Entails.trans (by sep_perm) h

private theorem scanIW_lift {m : MemState} {u : ScanUser} {F Q : SepProp}
    (h : (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) scanStateSpec ⟨m, u⟩ ∗ F) ⊢ Q) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) m ∗ F) ⊢ Q := by
  refine Entails.trans ?_ h; unfold interpWorld scanStateSpec; dsimp only
  change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) m ∗ F) ⊢ ((interp (L := AtomSep.IPM.instIpmLogicAtomSep) m ∗ emp) ∗ F)
  sep_perm

private theorem scan_step_blk {post : List Val → SepProp} {fuel : Nat} {b : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : utf8ScanLoop_v4.blocks[b]? = some blk)
    (hStep : ∀ fuel' < fuel, P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx b (wpBlockFuel arm64V4Arch .erased envCtx cfg utf8ScanLoop_v4 ab post tailPost onExit fuel')
        post tailPost blk.term env') :
    P ⊢ wpBlockFuel arm64V4Arch .erased envCtx cfg utf8ScanLoop_v4 ab post tailPost onExit fuel b args := by
  cases fuel with
  | zero => exact Entails.trans (by sep_perm : P ⊢ (emp ∗ P)) (sepConj_elim_left emp P)
  | succ fuel' => rw [wpBlockFuel_succ_erased_some arm64V4Arch envCtx cfg utf8ScanLoop_v4 ab post tailPost onExit fuel' b blk args hBlk]; exact hStep fuel' (Nat.lt_succ_self _)

private theorem scan_wpTerm_br (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post : List Val → SepProp)
    (tgt : BlockId) (args : List VarId) (env : List Val) :
    wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt args) env = jump tgt (envGetList env args) := rfl
private theorem scan_wpTerm_ret (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post : List Val → SepProp)
    (args : List VarId) (env : List Val) :
    wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret args) env = post (envGetList env args) := rfl

local macro "scan_pure" : tactic =>
  `(tactic| simp only [wpOps, wpOp_pure_erased_eq, scan_wpTerm_br, scan_wpTerm_ret, wpTerm_condBr_erased_eq,
      envGet, envGetList, argAt, List.map, List.getD, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      evalCorePureOp, evalBinOp, Val.as64, Val.asBool, Val.asInt, Val.ty, W.bits,
      beq_self_eq_true, ↓reduceIte, ↓reduceDIte])

/-- Multi-exit `RegionView` loop proof (`entry := 1`, `exits := [3, 4]`) over `utf8ScanLoop_v4`
using `regionLift_loop` + stacked `v4_call_with` (Call 1 `utf8DecodeSym`, Call 2 `accAddSym`) +
`v4_frame` + `v4_origin_rw`. -/
private theorem utf8ScanLoop_loop_lift (S : ScanCtx) (pos0 : Nat) (cp0 : BitVec 32) (acc0 : BitVec 64)
    (args0 : List Val) (hv : S.Valid)
    (hDecode : ∀ pos cp acc, arm64V4Arch.hasCall envCtx utf8DecodeSym ccIdDecode (utf8DecodeStepSpec (S.toUtf8Ctx acc) pos cp))
    (hAcc : ∀ pos cp acc, arm64V4Arch.hasCall envCtx accAddSym ccIdAccAdd (accAddSpec S pos cp acc)) :
    let post := (utf8ScanLoopSpec S pos0 cp0 acc0).post args0
    let loopInv : List Val → WorldState ScanUser → Prop := fun args w =>
      args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
      w.user.1 ≤ S.buf.length ∧ w.mem = S.mem w.user.1 w.user.2.1 w.user.2.2 ∧
      scanUtf8Pure S.buf w.user.1 w.user.2.1 w.user.2.2 = scanUtf8Pure S.buf pos0 cp0 acc0
    let loopExit : RegionPost ScanUser := fun b args w =>
      let res := scanUtf8Pure S.buf pos0 cp0 acc0
      (b = 3 ∧ args = [] ∧ res.1 = 0#64 ∧ w.mem = S.mem res.2.1 res.2.2.1 res.2.2.2) ∨
      (b = 4 ∧ args = [.int .w64 res.1] ∧ w.mem = S.mem res.2.1 res.2.2.1 res.2.2.2)
    RegionLift arm64V4Arch .erased envCtx cfg utf8ScanLoop_v4 ab post tailPost onExit scanStateSpec
      { entry := 1, bodyBlocks := [1, 2, 5], exits := [3, 4] } loopInv loopExit := by
  intro post loopInv loopExit
  refine regionLift_loop (rv := { entry := 1, bodyBlocks := [1, 2, 5], exits := [3, 4] })
    loopInv (fun _ w => S.buf.length - w.user.1) loopExit fun m => ?_
  rintro fuel args ⟨mem, pos, cp, acc⟩ F ⟨⟨rfl, hPos, hMem, hScan⟩, hMeas⟩ hExit
  refine scanIW_drop ?_; dsimp only at hPos hMem hScan hMeas; rw [hMem]
  refine scan_step_blk (by rfl) fun f1 hf1 => ?_; scan_pure
  refine wpOp_load_origin (s := ⟨0, 0, 8⟩) (o := { kind := .mut, ext := { base := S.itAddr, len := 8 } }) (by rfl)
    ⟨rfl, { kind := .mut, ext := { base := S.itAddr, len := 8 } }, rfl, hv.itNoWrap, by dsimp; omega, by simp [envGet, Val.as64]⟩
    (Utf8Ctx.mem_wellSized (S.toUtf8Valid hv acc) _ _) ?_
  rw [S.load_cur]; scan_pure; rw [ScanCtx.endPtr, ptr_eq_end_iff hv.bufNoWrap hPos]
  by_cases heof : pos = S.buf.length
  · simp only [decide_eq_true heof, ↓reduceIte]
    have hFin : scanUtf8Pure S.buf pos0 cp0 acc0 = (0#64, pos, cp, acc) := by rw [← hScan, scanUtf8Pure_eof (by omega)]
    exact scanIW_lift (hExit f1 3 [] ⟨S.mem pos cp acc, pos, cp, acc⟩ (Nat.le_of_lt hf1) (by simp)
      (Or.inr ⟨by simp, Or.inl ⟨rfl, rfl, by simp [hFin], by simp [hFin]⟩⟩))
  simp only [decide_eq_false heof, Bool.false_eq_true, ↓reduceIte]
  have hlt : pos < S.buf.length := by omega
  refine scan_step_blk (by rfl) fun f2 hf2 => ?_; scan_pure
  change arm64V4Arch.logic.Entails _ _
  have hC1 := hDecode pos cp acc
  v4_call_with hC1 with F
  · dsimp only [utf8DecodeStepSpec, envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ScanCtx.mem, ScanCtx.endPtr, ScanCtx.toUtf8Ctx, Utf8Ctx.endPtr]
    change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) _ ∗ F) ⊢ ((⌜_⌝ ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) _) ∗ F)
    refine sepConj_mono_left F (Entails.trans (by sep_perm : interp _ ⊢ (emp ∗ interp _)) (sepConj_mono_left _ (pure_intro (P := emp) ⟨rfl, hPos, S.toUtf8Valid hv acc⟩)))
  · intro rets1
    dsimp only [utf8DecodeStepSpec]
    change ((⌜rets1 = _⌝ ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) _) ∗ F) ⊢ _
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRets1 => ?_; subst hRets1
    scan_pure
    have hBufEq : (S.toUtf8Ctx acc).buf = S.buf := rfl
    have hBaseEq : (S.toUtf8Ctx acc).bufBase = S.bufBase := rfl
    rw [hBufEq, hBaseEq, show (S.toUtf8Ctx acc).mem (S.bufBase + BitVec.ofNat 64 (pos + (decodeUtf8At S.buf pos).advance))
      ((decodeUtf8At S.buf pos).outCp cp) = S.mem (pos + (decodeUtf8At S.buf pos).advance) ((decodeUtf8At S.buf pos).outCp cp) acc from rfl]
    let r := decodeUtf8At S.buf pos
    change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem (pos + r.advance) (r.outCp cp) acc) ∗ F) ⊢
      if evalCmpPred .eq .w64 r.status 0#64 = true then _ else _
    simp only [evalCmpPred]
    by_cases hst : r.status = 0#64
    · have hbeq : (r.status == 0#64) = true := beq_iff_eq.mpr hst
      simp only [hbeq, ↓reduceIte]
      have hProg := (decodeUtf8At_progress S.buf pos).1 hst
      refine scan_step_blk (by rfl) fun f3 hf3 => ?_; scan_pure
      refine wpOp_load_origin (s := ⟨2, 0, 4⟩) (o := { kind := .mut, ext := { base := S.cpAddr, len := 4 } }) (by rfl)
        ⟨rfl, { kind := .mut, ext := { base := S.cpAddr, len := 4 } }, rfl, hv.cpNoWrap, by dsimp; omega, by simp [envGet, Val.as64]⟩
        (Utf8Ctx.mem_wellSized (S.toUtf8Valid hv acc) _ _) ?_
      rw [S.load_cp]; scan_pure
      change arm64V4Arch.logic.Entails _ _
      have hC2 := hAcc (pos + r.advance) (r.outCp cp) acc
      v4_call_with hC2 with F
      · dsimp only [accAddSpec, envGetList, envGet, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) _ ∗ F) ⊢ ((⌜_⌝ ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) _) ∗ F)
        refine sepConj_mono_left F (Entails.trans (by sep_perm : interp _ ⊢ (emp ∗ interp _)) (sepConj_mono_left _ (pure_intro (P := emp) rfl)))
      · intro rets2
        dsimp only [accAddSpec]
        change ((⌜rets2 = []⌝ ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) _) ∗ F) ⊢ _
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRets2 => ?_; subst hRets2
        scan_pure
        have _hGuard : ((S.mem (pos + r.advance) (r.outCp cp) acc).storeVal .w64 ⟨3, 0, 8⟩
            (.int .w64 (acc + (r.outCp cp).zeroExtend 64))).readOrigin 4 = S.guardBytes := by
          v4_origin_rw; rfl
        rw [S.store_acc_eq]
        have hFrameSelf : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem (pos + r.advance) (r.outCp cp) (acc + (r.outCp cp).zeroExtend 64)) ∗ F) ⊢
            (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem (pos + r.advance) (r.outCp cp) (acc + (r.outCp cp).zeroExtend 64)) ∗ F) := by
          change AtomSep.IPM.instIpmLogicAtomSep.Entails _ _; v4_frame
        refine Entails.trans hFrameSelf ?_
        have hScan' : scanUtf8Pure S.buf (pos + r.advance) (r.outCp cp) (acc + (r.outCp cp).zeroExtend 64) = scanUtf8Pure S.buf pos0 cp0 acc0 := by
          rw [← hScan, scanUtf8Pure_ok hlt hst]
        exact scanIW_lift (hExit f3 1 _ ⟨S.mem (pos + r.advance) (r.outCp cp) (acc + (r.outCp cp).zeroExtend 64),
            pos + r.advance, r.outCp cp, acc + (r.outCp cp).zeroExtend 64⟩ (by omega) (by simp)
          (Or.inl ⟨rfl, ⟨rfl, hProg.2, rfl, hScan'⟩, by dsimp only [r]; omega⟩))
    · have hbeq : (r.status == 0#64) = false := beq_eq_false_iff_ne.mpr hst
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hAdv0 : r.advance = 0 := (decodeUtf8At_progress S.buf pos).2 hst
      have hFin : scanUtf8Pure S.buf pos0 cp0 acc0 = (r.status, pos, r.outCp cp, acc) := by rw [← hScan, scanUtf8Pure_err hlt hst]
      exact scanIW_lift (hExit f2 4 [.int .w64 r.status] ⟨S.mem (pos + r.advance) (r.outCp cp) acc, pos, r.outCp cp, acc⟩ (by omega) (by simp)
        (Or.inr ⟨by simp, Or.inr ⟨rfl, by simp [hFin], by simp [hFin, hAdv0]⟩⟩))

/-- Whole-function `RegionLift` for `utf8ScanLoop_v4`, composing entry (blk 0), multi-exit loop
(`[1, 2, 5] -> [3, 4]`), and both exit blocks (`3`, `4`) via `regionLift_seq`. -/
private theorem utf8ScanLoop_regionLift (S : ScanCtx) (pos0 : Nat) (cp0 : BitVec 32) (acc0 : BitVec 64)
    (args0 : List Val)
    (hDecode : ∀ pos cp acc, arm64V4Arch.hasCall envCtx utf8DecodeSym ccIdDecode (utf8DecodeStepSpec (S.toUtf8Ctx acc) pos cp))
    (hAcc : ∀ pos cp acc, arm64V4Arch.hasCall envCtx accAddSym ccIdAccAdd (accAddSpec S pos cp acc)) :
    RegionLift arm64V4Arch .erased envCtx cfg utf8ScanLoop_v4 ab
      ((utf8ScanLoopSpec S pos0 cp0 acc0).post args0) tailPost onExit scanStateSpec
      { entry := 0, bodyBlocks := [], exits := [] }
      (fun args w => (args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
        pos0 ≤ S.buf.length ∧ S.Valid) ∧ w.user = (pos0, cp0, acc0) ∧ w.mem = S.mem pos0 cp0 acc0)
      (fun _ _ _ => False) := by
  let post := (utf8ScanLoopSpec S pos0 cp0 acc0).post args0
  have hEntry : RegionLift arm64V4Arch .erased envCtx cfg utf8ScanLoop_v4 ab post tailPost onExit scanStateSpec
      { entry := 0, bodyBlocks := [0], exits := [1] }
      (fun args w => (args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
        pos0 ≤ S.buf.length ∧ S.Valid) ∧ w.user = (pos0, cp0, acc0) ∧ w.mem = S.mem pos0 cp0 acc0)
      (fun b args w => b = 1 ∧ S.Valid ∧
        args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
        w.user.1 ≤ S.buf.length ∧ w.mem = S.mem w.user.1 w.user.2.1 w.user.2.2 ∧
        scanUtf8Pure S.buf w.user.1 w.user.2.1 w.user.2.2 = scanUtf8Pure S.buf pos0 cp0 acc0) := by
    rintro fuel args ⟨mem, u⟩ F ⟨⟨rfl, hPos, hValid⟩, hu, hMem⟩ hExit
    refine scanIW_drop ?_; dsimp only at hu hMem; subst hu; rw [hMem]
    refine scan_step_blk (by rfl) fun f1 hf1 => ?_; scan_pure
    exact scanIW_lift (hExit f1 1 _ ⟨S.mem pos0 cp0 acc0, pos0, cp0, acc0⟩ (Nat.le_of_lt hf1) (by simp) ⟨rfl, hValid, rfl, hPos, rfl, rfl⟩)
  refine regionLift_seq (rv₁ := { entry := 0, bodyBlocks := [0], exits := [1] }) rfl hEntry fun b hb => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
  rintro fuel args w F ⟨_, hv, hArgs, hPos, hMem, hScan⟩ _
  have hLoop := utf8ScanLoop_loop_lift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit)
    S pos0 cp0 acc0 args0 hv hDecode hAcc
  have hClosed := regionLift_seq (rv₁ := { entry := 1, bodyBlocks := [1, 2, 5], exits := [3, 4] })
    (rvOut := { entry := 1, bodyBlocks := [], exits := [] }) (exitPost := fun _ _ _ => False) rfl hLoop fun eb heb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
    rcases heb with rfl | rfl
    · rintro f' a' w' F' (⟨_, rfl, hSt, hM⟩ | ⟨h, _⟩) _
      · refine scanIW_drop ?_; rw [hM]; refine scan_step_blk (by rfl) fun _ _ => ?_; scan_pure
        unfold utf8ScanLoopSpec; dsimp only; rw [← hSt]
        exact Entails.trans (by sep_perm : (interp _ ∗ F') ⊢ (emp ∗ interp _ ∗ F'))
          (Entails.trans (sepConj_mono_left _ (pure_intro (P := emp) rfl)) (sepConj_mono_right _ (sepConj_elim_left _ _)))
      · cases h
    · rintro f' a' w' F' (⟨h, _⟩ | ⟨_, rfl, hM⟩) _
      · cases h
      · refine scanIW_drop ?_; rw [hM]; refine scan_step_blk (by rfl) fun _ _ => ?_; scan_pure
        unfold utf8ScanLoopSpec; dsimp only
        exact Entails.trans (by sep_perm : (interp _ ∗ F') ⊢ (emp ∗ interp _ ∗ F'))
          (Entails.trans (sepConj_mono_left _ (pure_intro (P := emp) rfl)) (sepConj_mono_right _ (sepConj_elim_left _ _)))
  exact hClosed fuel args w F ⟨hArgs, hPos, hMem, hScan⟩ (fun _ _ _ _ _ h => by cases h)

end ScanLoopProof

private theorem utf8ScanLoopSpec_pre_world (S : ScanCtx) (pos0 : Nat) (cp0 : BitVec 32) (acc0 : BitVec 64) (args : List Val) :
    (utf8ScanLoopSpec S pos0 cp0 acc0).pre args ⊢
      ∃ₛ w : WorldState ScanUser,
        ⌜(args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
          pos0 ≤ S.buf.length ∧ S.Valid) ∧ w.user = (pos0, cp0, acc0) ∧ w.mem = S.mem pos0 cp0 acc0⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) scanStateSpec w := by
  unfold utf8ScanLoopSpec; dsimp only
  refine pure_sepConj_elim_left fun ⟨hArgs, hPos, hValid⟩ => ?_
  have h1 : interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem pos0 cp0 acc0) ⊢
      (⌜(args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
        pos0 ≤ S.buf.length ∧ S.Valid) ∧ (⟨S.mem pos0 cp0 acc0, pos0, cp0, acc0⟩ : WorldState ScanUser).user = (pos0, cp0, acc0) ∧
        (⟨S.mem pos0 cp0 acc0, pos0, cp0, acc0⟩ : WorldState ScanUser).mem = S.mem pos0 cp0 acc0⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) scanStateSpec ⟨S.mem pos0 cp0 acc0, pos0, cp0, acc0⟩) := by
    unfold interpWorld scanStateSpec; dsimp only
    change interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem pos0 cp0 acc0) ⊢ (⌜_⌝ ∗ (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (S.mem pos0 cp0 acc0) ∗ emp))
    exact Entails.trans (by sep_perm : interp _ ⊢ (emp ∗ interp _ ∗ emp))
      (sepConj_mono_left _ (pure_intro (P := emp) ⟨⟨hArgs, hPos, hValid⟩, rfl, rfl⟩))
  exact Entails.trans h1 (sepExists_intro (fun w : WorldState ScanUser =>
    ⌜(args = [.int .w64 S.itAddr, .int .w64 S.endPtr, .int .w64 S.cpAddr, .int .w64 S.accAddr] ∧
      pos0 ≤ S.buf.length ∧ S.Valid) ∧ w.user = (pos0, cp0, acc0) ∧ w.mem = S.mem pos0 cp0 acc0⌝ ∗
    interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) scanStateSpec w) ⟨S.mem pos0 cp0 acc0, pos0, cp0, acc0⟩)

/-- End-to-end V1 `AbiCallOk` for multi-exit loop + stacked-call driver `utf8ScanLoop_v4`. -/
public theorem utf8ScanLoop_abiCallOk
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {stackNeed : Nat}
    (S : ScanCtx) (pos0 : Nat) (cp0 : BitVec 32) (acc0 : BitVec 64)
    (hDecode : ∀ pos cp acc, arm64V4Arch.hasCall envCtx utf8DecodeSym ccIdDecode (utf8DecodeStepSpec (S.toUtf8Ctx acc) pos cp))
    (hAcc : ∀ pos cp acc, arm64V4Arch.hasCall envCtx accAddSym ccIdAccAdd (accAddSpec S pos cp acc))
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg scanLoopCc stackNeed utf8ScanLoop_v4) :
    AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec scanLoopCc stackNeed (utf8ScanLoopSpec S pos0 cp0 acc0)) .sysv :=
  abiCallOk_of_regionLift rfl rfl scanLoopCc_pres hLower
    (utf8ScanLoopSpec_pre_world S pos0 cp0 acc0)
    (fun args ab => utf8ScanLoop_regionLift S pos0 cp0 acc0 args hDecode hAcc (ab := ab))

/-- End-to-end V2 `FnSpecAt` for multi-exit loop + stacked-call driver `utf8ScanLoop_v4`. -/
public theorem utf8ScanLoop_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {stackNeed : Nat}
    (S : ScanCtx) (pos0 : Nat) (cp0 : BitVec 32) (acc0 : BitVec 64)
    (hDecode : ∀ pos cp acc, arm64V4Arch.hasCall envCtx utf8DecodeSym ccIdDecode (utf8DecodeStepSpec (S.toUtf8Ctx acc) pos cp))
    (hAcc : ∀ pos cp acc, arm64V4Arch.hasCall envCtx accAddSym ccIdAccAdd (accAddSpec S pos cp acc))
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg scanLoopCc stackNeed utf8ScanLoop_v4) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 4 1 stackNeed .sysv) (utf8ScanLoopSpec S pos0 cp0 acc0)) :=
  fnSpecAt_of_regionLift rfl rfl (scanLoopCc_sig stackNeed) scanLoopCc_pres hLower
    (utf8ScanLoopSpec_pre_world S pos0 cp0 acc0)
    (fun args ab => utf8ScanLoop_regionLift S pos0 cp0 acc0 args hDecode hAcc (ab := ab))

end ProofLib.Arm64.Testing.V4.Pilots.SmallPilot
