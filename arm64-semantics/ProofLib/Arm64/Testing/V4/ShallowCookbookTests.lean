/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Shallow Cookbook End-to-End Regression Tests (`ShallowCookbookTests`)

Compiled end-to-end recipes backing the `ProofLib/Arm64/V4/COOKBOOK.md` Shallow section
(`prooflib-arm64`, `Role::Test`, `0 TCB`):

- **Recipe A (`widgetCopyAndBump_fnSpecAt`)**: Multi-buffer `Origins` + `CallSummary` + `InstOk` +
  `V4CallSpec.ofShallowSummaryAt` + `wpOps_cons_{call,load,store}_shallow_erased` + `v4_frame` /
  `v4_origin_rw`, closing to persistent `FnSpecAt` (and `AbiCallOk`) via `Arm64ShallowBridges`, plus
  a direct raw-`ptsTo` `(ro, mut)` callee interop check via `wpOps_cons_call_shallow_ro_mut_erased`.
- **Recipe B (`widgetScanZero_fnSpecAt`)**: Multi-exit `RegionLiftTerm` loop (normal completion vs.
  early zero-byte sentinel exit) over `MemState` proved via `Shallow.regionLiftTerm_loop` +
  `regionLiftTerm_single_block_erased` + `Shallow.regionLiftTerm_seq` +
  `fnSpecAt_of_regionLiftTerm_mem_abiNoTpidrWith_noAllocas` (zero manual `wpBlockTerm` induction).
- **Recipe C (`widgetRawZero_fnSpecAt` & `widgetCarveStoreAbsorb_wpBlockTerm`)**: `FlatFallback`
  scoped `Origins` ↔ `FlatSlab` lowering (`arm64WpFnTerm_of_flatFallback_scoped`) and allocator
  carve/store/absorb interop (`arm64WpBlockTerm_of_flatFallback_{carve,absorb}`).
- **Recipe D (`widgetFdScratch_fnSpecAt`)**: `WorldState FdTable` with `ShallowState.withPure`
  user-state invariant, `wpOps_cons_{load,store}_world_erased`, automatic `SepNoTpidr` resolution
  under `Arm64AbiLowerSoundTermTpidr`, and `v4_frame` / `v4_origin_rw` framing on `FdTable`.
- **Recipe E (`widgetLogicSimpInterop`)**: `arm64V4Arch_logic_*`, `arm64V4ArchNoTpidr_logic_*`, and
  `arm64Ipm_*` `@[simp]` interop with `sep_perm`.
- **Recipe F (`widgetWorldCallSummary_fnSpecAt`, `widgetShallowSummary1_abiCallOk_demo`)**:
  `WorldCallSummary`, `V4CallSpec.ofWorldSummaryAt`, `wpOps_cons_call_shallowWorld`, and
  `fnSpecAt_of_shallowSummary1_abiCallOk`.
- **Recipe G (`widgetStoreAlloca_abiCallOk`, `widgetCountDown_abiCallOk`)**: `args`-aware and
  `ab`-parameterized `RegionLiftTerm` bridges, `regionLiftTerm_arm64_{single_block,loop}`,
  `UninitRegion` + `wpOps_materialize_uninit` + `wpOps_bupd_left_erased`, and `_conseq`.
- **Recipe H (`widgetFlatSlabStep_demo`, `widgetPtsToNoWrap_demo`)**: `FlatSlab` steppers
  (`wpOps_cons_{load,store}_slab_erased`) and `shallow_ptsTo{,Uninit}_noWrap`.
- **Recipe I (`widgetSysWrite_noTpidrSvc_abiCallOk`, `widgetSysReadSound_smoke`)**:
  `ProofLib.Arm64.V4.LinuxSyscalls` (`sysWriteStdoutTransition_sound_noTpidr`,
  `sysReadStdinTransition_sound{,_noTpidr}`) + `Arm64AbiLowerSoundTermNoTpidrSvc` +
  `abiCallOk_of_regionLiftTerm_abiNoTpidrSvc_noAllocas_args` over `arm64V4ArchNoTpidr`.
-/

set_option autoImplicit false

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

namespace ProofLib.Arm64.Testing.V4.ShallowCookbookTests

/-! ## Shared Fixture Helpers -/

private def cc2In1Out : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
private def cc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false

/-! ## Recipe A: Multi-Buffer `Origins` + `CallSummary` + `InstOk` + `v4_origin_rw` / `v4_frame` -/

/-- `V4Fn` taking `(x0 := srcPtr, x1 := dstPtr)`: calls helper `(srcPtr, dstPtr) -> ret`,
    loads 64-bit word from `srcPtr`, adds `ret`, stores result to `dstPtr`, and returns it. -/
private def widgetCopyAndBumpFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .call 0 0 [1, 0]
            , .load .w64 2
            , .pure (.bin .add .w64) [0, 1]
            , .store .w64 3 0 ]
          term := .ret [0] } ] }

/-- 3-origin initial state: `0` = read-only `src`, `1` = mutable `dst`, `2` = untouched `aux`. -/
private def widget3OriginState (srcPtr dstPtr auxPtr : BitVec 64)
    (srcBs dstBs auxBs : Bytes) : MemState where
  origins :=
    [ some ⟨.immut .discarded, ⟨srcPtr, 8⟩⟩
    , some ⟨.mut, ⟨dstPtr, 8⟩⟩
    , some ⟨.mut, ⟨auxPtr, 8⟩⟩ ]
  bytes := fun i => match i with | 0 => srcBs | 1 => dstBs | 2 => auxBs | _ => []

/-- Callee `CallSummary`: reads immutable param 0 (`src`), writes mutable param 1 (`dst`) with 8
    bytes, and returns a 64-bit bump value `bumpVal`. -/
private def widgetHelperSummary (bumpVal : BitVec 64) : CallSummary RegWidth where
  params := [false, true]
  pre := fun args ext _ =>
    ∃ s d, args = [.int .w64 s, .int .w64 d] ∧ ext = [⟨s, 8⟩, ⟨d, 8⟩]
  post := fun _ _ _ rets outs fresh =>
    rets = [.int .w64 bumpVal] ∧ fresh = [] ∧
      ∃ outDst : Bytes, outs = [[], outDst] ∧ outDst.length = 8

/-- Recipe A: multi-origin callee call + load + store preserving untouched origins (`v4_origin_rw`),
    discharging all the way to persistent `FnSpecAt` via `Arm64ShallowBridges`. -/
private theorem widgetCopyAndBump_fnSpecAt
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} (srcPtr dstPtr auxPtr bumpVal : BitVec 64)
    (srcBs dstBs auxBs : Bytes)
    (hSrcLen : srcBs.length = 8) (hDstLen : dstBs.length = 8) (hAuxLen : auxBs.length = 8)
    (hSrcNw : srcPtr.toNat + 8 ≤ 2 ^ 64) (hDstNw : dstPtr.toNat + 8 ≤ 2 ^ 64)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc2In1Out 32 .sysv
      widgetCopyAndBumpFn)
    (hCallee : envCtx.calls 0 0
      (V4CallSpec.ofShallowSummaryAt 0 (widgetHelperSummary bumpVal)
        (widget3OriginState srcPtr dstPtr auxPtr srcBs dstBs auxBs)
        [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8])) :
    let st0 := widget3OriginState srcPtr dstPtr auxPtr srcBs dstBs auxBs
    let expected := (Val.decodeLE .w64 srcBs).as64 + bumpVal
    let spec := mkV4GprMemSpec 0 2 1 st0
      (fun xs => xs = [srcPtr, dstPtr])
      (fun _ rs st' =>
        rs = [expected] ∧
        st'.readOrigin 0 = srcBs ∧
        st'.readOrigin 1 = AsmCore.leBytes64 expected ∧
        st'.readOrigin 2 = auxBs)
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 2 1 32 .sysv) spec) := by
  intro st0 expected spec
  -- Verify `SepNoTpidr` synthesizes automatically for `mkV4GprMemSpec` and `ofShallowSummaryAt`:
  have _ : ∀ a, SepNoTpidr (spec.pre a) := fun _ => inferInstance
  have _ : ∀ a r, SepNoTpidr (spec.post a r) := fun _ _ => inferInstance
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas rfl (callConvToCallSig?_aapcs64C 2 1 32)
    hLower fun args ab => ?_
  refine matchGprList_elim2 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    widgetCopyAndBumpFn ab (spec.post vs) (spec.post vs) (fun out _ => onExit out) vs) fun p0 p1 => ?_
  refine pure_sepConj_elim_left fun hEq => ?_
  injection hEq with hP0 hP1; injection hP1 with hP1 _; subst p0 p1
  have hWs0 : st0.WellSized := by
    intro i o ho
    match i with
    | 0 => simp [st0, widget3OriginState] at ho; subst ho; exact hSrcLen
    | 1 => simp [st0, widget3OriginState] at ho; subst ho; exact hDstLen
    | 2 => simp [st0, widget3OriginState] at ho; subst ho; exact hAuxLen
    | _ + 3 => simp [st0, widget3OriginState] at ho
  have hWrDst0 : Writable st0.origins (Slice.fullOrigin 1 8) :=
    ⟨⟨.mut, ⟨dstPtr, 8⟩⟩, rfl, rfl, hDstNw, Nat.le_refl 8⟩
  have hInst : InstOk st0 (widgetHelperSummary bumpVal) [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8] :=
    InstOk.of_params2_immut_mut rfl rfl hWrDst0 (Slice.disjoint_of_origin_ne (by decide))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  wp_erased_enter
  -- Step 1: Call shallow summary callee via `wpOps_cons_call_shallow_erased`:
  refine wpOps_cons_call_shallow_erased hCallee hInst ⟨srcPtr, dstPtr, rfl, by
      simp [sliceExtents, sliceExtent, sliceExtentAux, st0, widget3OriginState, Slice.fullOrigin]⟩
    fun rets outs fresh hPost => ?_
  rcases hPost with ⟨rfl, rfl, outDst, rfl, hOutLen⟩
  let st1 := st0.applyCall [false, true] [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8] [[], outDst] [] []
  have hOrig1 : st1.origins = st0.origins := applyCall_consumed_nil_fresh_nil_origins ..
  have hWs1 : st1.WellSized := by
    refine wellSized_applyCall hWs0 (fun k s out hp hσ ho => ?_) (fun _ hp => by cases hp)
    match k with
    | 0 => simp at hp
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hσ ho
      subst hσ; subst ho
      exact ⟨hOutLen, fun o ho' => by simp [st0, widget3OriginState] at ho'; subst ho'; exact Nat.le_refl 8⟩
    | _ + 2 => simp at hp
  have hResSrc1 : Resolves st1.origins srcPtr 8 (Slice.fullOrigin 0 8) := by
    rw [hOrig1]
    exact ⟨rfl, ⟨.immut .discarded, ⟨srcPtr, 8⟩⟩, rfl, hSrcNw, Nat.le_refl 8, by simp⟩
  have hWrDst1 : Writable st1.origins (Slice.fullOrigin 1 8) := by rw [hOrig1]; exact hWrDst0
  have hResDst1 : Resolves st1.origins dstPtr 8 (Slice.fullOrigin 1 8) := by
    rw [hOrig1]
    exact ⟨rfl, ⟨.mut, ⟨dstPtr, 8⟩⟩, rfl, hDstNw, Nat.le_refl 8, by simp⟩
  -- Step 2: Load `srcPtr` directly from `Shallow.interp st1`:
  change (Shallow.interp st1 ∗ emp) ⊢ _
  refine wpOps_cons_load_shallow_erased (w := .w64) (s := Slice.fullOrigin 0 8) rfl hResSrc1 hWs1 ?_
  have hReadSrc1 : st1.readSlice (Slice.fullOrigin 0 8) = srcBs := by
    have hUnchanged : st1.readOrigin 0 = st0.readOrigin 0 :=
      readOrigin_applyCall_immut st0 [false, true] [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8]
        [[], outDst] [] [] (by simp [st0, widget3OriginState]) fun k s hσ hId => by
          match k with
          | 0 => rfl
          | 1 => simp at hσ; subst hσ; simp at hId
          | _ + 2 => simp at hσ
    simp only [MemState.readSlice, List.drop_zero]
    change (st1.readOrigin 0).take 8 = srcBs
    rw [hUnchanged]; change srcBs.take 8 = srcBs; exact List.take_of_length_le (by omega)
  have hLoadVal : st1.loadVal .w64 (Slice.fullOrigin 0 8) = .int .w64 (Val.decodeLE .w64 srcBs).as64 := by
    simp only [MemState.loadVal, hReadSrc1]
    cases hD : Val.decodeLE .w64 srcBs with
    | int w v =>
      have hTy := Val.decodeLE_ty .w64 srcBs
      rw [hD] at hTy; cases hTy; rfl
    | v128 _ | bool _ =>
      have hTy := Val.decodeLE_ty .w64 srcBs; rw [hD] at hTy; cases hTy
  rw [hLoadVal]
  -- Step 3: Pure addition via `wp_erased_pure`, then store to `dstPtr`:
  wp_erased_pure
  refine wpOps_cons_store_shallow_erased (w := .w64) (s := Slice.fullOrigin 1 8) rfl hWrDst1 hResDst1 hWs1 ?_
  wp_erased_steps
  -- Step 4: Discharge postcondition & untouched-origin framing via `v4_origin_rw` / `v4_frame`:
  let st2 := st1.storeVal .w64 (Slice.fullOrigin 1 8) (.int .w64 expected)
  have hRead0 : st2.readOrigin 0 = srcBs := by
    dsimp only [st2, st1]
    v4_origin_rw
    exact readOrigin_applyCall_immut st0 (oid := 0) [false, true]
      [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8] [[], outDst] [] []
      (by simp [st0, widget3OriginState]) fun k s hσ hId => by
        match k with
        | 0 => rfl
        | 1 => simp at hσ; subst hσ; simp at hId
        | _ + 2 => simp at hσ
  have hRead2 : st2.readOrigin 2 = auxBs := by
    dsimp only [st2, st1]
    v4_origin_rw
    exact readOrigin_applyCall_immut st0 (oid := 2) [false, true]
      [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8] [[], outDst] [] []
      (by simp [st0, widget3OriginState]) fun k s hσ hId => by
        match k with
        | 0 => simp at hσ; subst hσ; simp at hId
        | 1 => simp at hσ; subst hσ; simp at hId
        | _ + 2 => simp at hσ
  have hRead1 : st2.readOrigin 1 = AsmCore.leBytes64 expected := by
    have hLen1 : (st1.bytes 1).length = 8 := by
      exact hWs1 1 ⟨.mut, ⟨dstPtr, 8⟩⟩ (by rw [hOrig1]; rfl)
    exact readOrigin_writeSlice_full st1 (AsmCore.leBytes64 expected) hLen1
  rw [sepConj_emp]
  refine Entails.trans ?_ (sepExists_intro _ st2)
  exact pure_sepConj_intro_left ⟨rfl, hRead0, hRead1, hRead2⟩ (Entails.refl _)

/-- Recipe A (addendum): stepping a raw `ptsTo`-based `(ro, mut)` callee from `Shallow.interp st`
    via `wpOps_cons_call_shallow_ro_mut_erased` without rewriting the callee into a `CallSummary`. -/
private theorem widgetRawRoMutCallee_interop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {srcPtr dstPtr auxPtr : BitVec 64} {srcBs dstBs auxBs : Bytes}
    (hSrcLen : srcBs.length = 8) (hDstLen : dstBs.length = 8) (hAuxLen : auxBs.length = 8)
    (hSrcNw : srcPtr.toNat + 8 ≤ 2 ^ 64) (hDstNw : dstPtr.toNat + 8 ≤ 2 ^ 64)
    {spec : V4CallSpec SepProp} {F : SepProp} {k : List Val → SepProp}
    (hCall : envCtx.calls 7 0 spec)
    (hSpecPre : (ptsTo srcPtr .discarded srcBs ∗ ptsTo dstPtr .full dstBs) ⊢
      spec.pre [.int .w64 srcPtr, .int .w64 dstPtr])
    (hSpecPost : ∀ rets, spec.post [.int .w64 srcPtr, .int .w64 dstPtr] rets ⊢
      ∃ₛ newBs : Bytes, ⌜newBs.length = 8 ∧ newBs = srcBs⌝ ∗
        ptsTo srcPtr .discarded srcBs ∗ ptsTo dstPtr .full newBs)
    (hCont : ∀ rets : List Val,
      (Shallow.interp ((widget3OriginState srcPtr dstPtr auxPtr srcBs dstBs auxBs).applyCall
          [false, true] [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8] [[], srcBs] [] []) ∗ F) ⊢
        k (rets.reverse ++ [.int .w64 dstPtr, .int .w64 srcPtr])) :
    (Shallow.interp (widget3OriginState srcPtr dstPtr auxPtr srcBs dstBs auxBs) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit [.call 7 0 [1, 0]]
        [.int .w64 dstPtr, .int .w64 srcPtr] k := by
  let st0 := widget3OriginState srcPtr dstPtr auxPtr srcBs dstBs auxBs
  have hWs0 : st0.WellSized := by
    intro i o ho
    match i with
    | 0 => simp [st0, widget3OriginState] at ho; subst ho; exact hSrcLen
    | 1 => simp [st0, widget3OriginState] at ho; subst ho; exact hDstLen
    | 2 => simp [st0, widget3OriginState] at ho; subst ho; exact hAuxLen
    | _ + 3 => simp [st0, widget3OriginState] at ho
  have hInst : InstOk st0 (widgetHelperSummary 0#64) [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8] :=
    InstOk.of_params2_immut_mut rfl rfl
      ⟨⟨.mut, ⟨dstPtr, 8⟩⟩, rfl, rfl, hDstNw, Nat.le_refl 8⟩
      (Slice.disjoint_of_origin_ne (by decide))
  have hReadSrc : st0.readSlice (Slice.fullOrigin 0 8) = srcBs := by
    simp [MemState.readSlice, st0, widget3OriginState, ← hSrcLen]
  have hReadDst : st0.readSlice (Slice.fullOrigin 1 8) = dstBs := by
    simp [MemState.readSlice, st0, widget3OriginState, ← hDstLen]
  refine wpOps_cons_call_shallow_ro_mut_erased (S := widgetHelperSummary 0#64) (st := st0)
    (addrRo := srcPtr) (addrMut := dstPtr) (nRo := 8) (nMut := 8)
    (sRo := Slice.fullOrigin 0 8) (sMut := Slice.fullOrigin 1 8)
    (oRo := ⟨.immut .discarded, ⟨srcPtr, 8⟩⟩) (postRel := fun _ newBs => newBs = srcBs)
    hCall rfl hInst rfl
    ⟨rfl, ⟨.immut .discarded, ⟨srcPtr, 8⟩⟩, rfl, hSrcNw, Nat.le_refl 8, by simp⟩
    ⟨rfl, ⟨.mut, ⟨dstPtr, 8⟩⟩, rfl, hDstNw, Nat.le_refl 8, by simp⟩
    hWs0
    (by simpa [hReadSrc, hReadDst] using hSpecPre)
    (by intro rets; simpa [hReadSrc] using hSpecPost rets)
    (fun rets newBs _ hEq => by subst hEq; exact hCont rets)

/-! ## Recipe B: Multi-Exit `RegionLiftTerm` Loop over `MemState` (`strnlen` Sentinel Scan) -/

/-- 5-block sentinel-scan `V4Fn` (`x0 := ptr`, `x1 := len`):
    - Block 0 (entry): initializes `idx = 0`, jumps to Block 1 `(ptr, len, 0)`.
    - Block 1 (loop header): if `rem == 0`, exits normally to Block 2 `(idx)`; else Block 3.
    - Block 3 (loop body): loads byte `ptr[idx]`; if `0#8`, early-exits to Block 4 `(idx)`,
      else back-edges to Block 1 `(ptr, rem - 1, idx + 1)`.
    - Block 2 (normal exit): returns `idx` (`= len`).
    - Block 4 (early exit): returns `idx` (`< len`, with `bs[idx] = 0#8`). -/
private def widgetScanZeroFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops := [.pure (.const .w64 0#64) []]
          term := .br 1 [2, 1, 0] }
      , { params := [.int .w64, .int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 0#64) []
            , .pure (.cmp .eq .w64) [2, 0] ]
          term := .condBr 0 2 [2] 3 [4, 3, 2] }
      , { params := [.int .w64]
          ops := []
          term := .ret [0] }
      , { params := [.int .w64, .int .w64, .int .w64]
          ops :=
            [ .pure (.bin .add .w64) [2, 0]
            , .load .w8 0
            , .pure (.const .w8 0#8) []
            , .pure (.cmp .eq .w8) [1, 0]
            , .pure (.const .w64 1#64) []
            , .pure (.bin .sub .w64) [6, 0]
            , .pure (.bin .add .w64) [6, 1] ]
          term := .condBr 3 4 [7] 1 [9, 1, 0] }
      , { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

/-- Single-origin read-only `MemState` for Recipe B. -/
private def widgetBufState (ptr : BitVec 64) (bs : Bytes) : MemState where
  origins := [some ⟨.immut .discarded, ⟨ptr, bs.length⟩⟩]
  bytes := fun i => if i == 0 then bs else []

/-- Pure specification for Recipe B: returned `idx` is either `len` (all bytes non-zero) or the
    first index `< len` where `bs[idx]? = some 0#8`. -/
private def ScanResult (bs : Bytes) (len idx : Nat) : Prop :=
  idx ≤ len ∧
  (∀ j, j < idx → bs[j]? ≠ some 0#8) ∧
  (idx < len → bs[idx]? = some 0#8)

/-- Recipe B: multi-exit `RegionLiftTerm` loop proved via `Shallow.regionLiftTerm_loop` +
    `regionLiftTerm_single_block_erased` + `Shallow.regionLiftTerm_seq`, closed to `FnSpecAt`
    through `fnSpecAt_of_regionLiftTerm_mem_abiNoTpidrWith_noAllocas` (zero manual `wpBlockTerm`
    induction). -/
private theorem widgetScanZero_fnSpecAt
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {abPred : (AllocaId → BitVec 64) → Prop}
    (ptr len : BitVec 64) (bs : Bytes)
    (hLen : bs.length = len.toNat) (hNw : ptr.toNat + bs.length ≤ 2 ^ 64)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc2In1Out 16 .sysv
      abPred widgetScanZeroFn) :
    let st0 := widgetBufState ptr bs
    let spec := mkV4GprMemSpec 0 2 1 st0
      (fun xs => xs = [ptr, len])
      (fun _ rs st' => st' = st0 ∧ ∃ r : BitVec 64, rs = [r] ∧ ScanResult bs len.toNat r.toNat)
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 2 1 16 .sysv) spec) := by
  intro st0 spec
  let unitSpec : ShallowState Unit SepProp := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)
  let rvWhole : RegionView := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4], exits := [] }
  let rvLoop : RegionView := { entry := 1, bodyBlocks := [1, 3], exits := [2, 4] }
  let pre0 : List Val → MemState → Prop := fun args st =>
    args = [.int .w64 ptr, .int .w64 len] ∧ st = st0
  let loopInv : List Val → WorldState Unit → Prop := fun args w =>
    w.mem = st0 ∧ ∃ rem idx : BitVec 64,
      args = [.int .w64 ptr, .int .w64 rem, .int .w64 idx] ∧
      idx.toNat + rem.toNat = len.toNat ∧
      ∀ j, j < idx.toNat → bs[j]? ≠ some 0#8
  let loopMeas : List Val → WorldState Unit → Nat := fun args _ =>
    match args with | [_, .int .w64 rem, _] => rem.toNat | _ => 0
  let loopExitPost : RegionPost Unit := fun b args w =>
    w.mem = st0 ∧ ∃ idx : BitVec 64, args = [.int .w64 idx] ∧
      ((b = 2 ∧ idx.toNat = len.toNat ∧ ∀ j, j < idx.toNat → bs[j]? ≠ some 0#8) ∨
       (b = 4 ∧ idx.toNat < len.toNat ∧ bs[idx.toNat]? = some 0#8 ∧
         ∀ j, j < idx.toNat → bs[j]? ≠ some 0#8))
  have hWs0 : st0.WellSized := by
    intro i o ho; match i with | 0 => simp [st0, widgetBufState] at ho; subst ho; rfl | _ + 1 => simp [st0, widgetBufState] at ho
  refine fnSpecAt_of_regionLiftTerm_mem_abiNoTpidrWith_noAllocas (rv := rvWhole)
    (pre := pre0) (exitPost := fun _ _ _ => False) (callConvToCallSig?_aapcs64C 2 1 16) hLower
    (fun args => matchGprList_elim2 (Q := fun vs => ∃ₛ st : MemState, ⌜pre0 vs st⌝ ∗ Shallow.interp st)
      fun p0 p1 => pure_sepConj_elim_left fun hEq => by
        injection hEq with hP0 hP1; injection hP1 with hP1 _; subst p0 p1
        refine Entails.trans ?_ (sepExists_intro _ st0)
        exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
    fun args ab _ _ ⟨hArgsEq, _⟩ => ?_
  subst hArgsEq
  -- Step 1: Prove the multi-exit loop region `{ entry := 1, exits := [2, 4] }` by `regionLiftTerm_loop`:
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } widgetScanZeroFn ab
      (spec.post [.int .w64 ptr, .int .w64 len]) (spec.post [.int .w64 ptr, .int .w64 len])
      (fun out _ => onExit out) unitSpec rvLoop loopInv loopExitPost := by
    refine regionLiftTerm_loop loopInv loopMeas loopExitPost fun m => ?_
    refine regionLiftTerm_single_block_erased
      (rv := { entry := 1, bodyBlocks := [1, 3], exits := [1, 2, 4] })
      rfl fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
    rcases hInv with ⟨hMem, rem, idx, rfl, hSum, hNonZero⟩
    simp only [loopMeas] at hMeas
    wp_erased_steps
    wp_erased_split hRemZero
    · -- Normal exit to block 2 (`rem == 0#64`):
      have hRem0 : rem.toNat = 0 := by
        have hEq : rem = 0#64 := by simpa [Val.asBool] using hRemZero
        simp [hEq]
      exact hExit 2 [.int .w64 idx] w (by simp)
        (Or.inr ⟨by simp [rvLoop], hMem, idx, rfl, Or.inl ⟨rfl, by omega, hNonZero⟩⟩)
    · -- Non-zero `rem`: step into body block 3, load byte `ptr[idx]`, branch to early exit 4 or back-edge 1:
      have hRemPos : 0 < rem.toNat := by
        have hNe : rem ≠ 0#64 := by simpa [Val.asBool] using hRemZero
        exact Nat.pos_of_ne_zero fun h0 => hNe (BitVec.eq_of_toNat_eq (by simp [h0]))
      wp_erased_enter
      wp_erased_pure
      have hIdxLt : idx.toNat < bs.length := by omega
      have hResByte : Resolves w.mem.origins (ptr + idx) 1 ⟨0, idx.toNat, 1⟩ := by
        rw [hMem]
        refine ⟨rfl, ⟨.immut .discarded, ⟨ptr, bs.length⟩⟩, rfl, hNw, by dsimp; omega, ?_⟩
        simp [BitVec.ofNat_toNat]
      refine wpOps_cons_load_world_erased (w := .w8) (s := ⟨0, idx.toNat, 1⟩)
        rfl hResByte (by rw [hMem]; exact hWs0) ?_
      have hByteEq : w.mem.loadVal .w8 ⟨0, idx.toNat, 1⟩ = .int .w8 (bs[idx.toNat]'hIdxLt) := by
        rw [hMem]; simp only [MemState.loadVal, MemState.readSlice, st0, widgetBufState, beq_self_eq_true, ↓reduceIte]
        have hDrop : (bs.drop idx.toNat).take 1 = [bs[idx.toNat]'hIdxLt] := by
          rw [List.drop_eq_getElem_cons hIdxLt]; rfl
        rw [hDrop]; rfl
      rw [hByteEq]
      wp_erased_steps
      wp_erased_split hFoundZero
      · -- Early exit to block 4 (`bs[idx] == 0#8`):
        have hIsZero : bs[idx.toNat]'hIdxLt = 0#8 := by simpa [Val.asBool] using hFoundZero
        exact hExit 4 [.int .w64 idx] w (by simp)
          (Or.inr ⟨by simp [rvLoop], hMem, idx, rfl,
            Or.inr ⟨rfl, by omega, by rw [List.getElem?_eq_getElem hIdxLt, hIsZero], hNonZero⟩⟩)
      · -- Back-edge to block 1 with `(ptr, rem - 1, idx + 1)` and strictly smaller measure `rem - 1 < m`:
        have hNotZero : bs[idx.toNat]'hIdxLt ≠ 0#8 := by simpa [Val.asBool] using hFoundZero
        have hRemSub : (rem - 1#64).toNat = rem.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
        have hIdxAdd : (idx + 1#64).toNat = idx.toNat + 1 := by
          have hLt : idx.toNat + 1 < 2 ^ 64 := by have := len.isLt; omega
          rw [BitVec.toNat_add]; simp; omega
        refine hExit 1 [.int .w64 ptr, .int .w64 (rem - 1#64), .int .w64 (idx + 1#64)] w (by simp)
          (Or.inl ⟨rfl, ⟨hMem, rem - 1#64, idx + 1#64, rfl, by omega, fun j hj => ?_⟩, by
            simp only [loopMeas]; omega⟩)
        by_cases hJ : j = idx.toNat
        · subst hJ; rw [List.getElem?_eq_getElem hIdxLt]; exact fun h => hNotZero (Option.some.inj h)
        · exact hNonZero j (by omega)
  -- Step 2: Compose entry block 0 -> loop region -> exit blocks 2 & 4 via `regionLiftTerm_seq`:
  have hEntry : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } widgetScanZeroFn ab
      (spec.post [.int .w64 ptr, .int .w64 len]) (spec.post [.int .w64 ptr, .int .w64 len])
      (fun out _ => onExit out) unitSpec { entry := 0, bodyBlocks := [0], exits := [1] }
      (fun vs w => pre0 vs w.mem)
      (fun b vs w => b = 1 ∧ vs = [.int .w64 ptr, .int .w64 len, .int .w64 0#64] ∧ w.mem = st0) := by
    refine regionLiftTerm_single_block_erased rfl fun bArgs w F ⟨hEq, hMem⟩ hExit => ?_
    subst hEq
    wp_erased_steps
    exact hExit 1 [.int .w64 ptr, .int .w64 len, .int .w64 0#64] w (by simp) ⟨rfl, rfl, hMem⟩
  have hExitRet : ∀ (b : BlockId), b ∈ rvLoop.exits →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } widgetScanZeroFn ab
        (spec.post [.int .w64 ptr, .int .w64 len]) (spec.post [.int .w64 ptr, .int .w64 len])
        (fun out _ => onExit out) unitSpec { entry := b, bodyBlocks := [0, 1, 2, 3, 4], exits := [] }
        (loopExitPost b) (fun _ _ _ => False) := by
    intro b hb
    simp only [rvLoop, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine regionLiftTerm_single_block_erased rfl fun bArgs w F ⟨hMem, idx, hBArgs, hCase⟩ _ => ?_
      subst hBArgs
      rcases hCase with ⟨_, hIdxEq, hNZ⟩ | ⟨hNe, _⟩
      · wp_erased_steps
        refine Entails.trans (sepConj_elim_left _ _) ?_
        rw [shallow_interpWorld_unit, hMem]
        refine Entails.trans ?_ (sepExists_intro _ st0)
        exact pure_sepConj_intro_left ⟨rfl, idx, rfl, ⟨by omega, hNZ, fun hLt => by omega⟩⟩
          (Entails.refl _)
      · cases hNe
    · refine regionLiftTerm_single_block_erased rfl fun bArgs w F ⟨hMem, idx, hBArgs, hCase⟩ _ => ?_
      subst hBArgs
      rcases hCase with ⟨hNe, _⟩ | ⟨_, hIdxLt, hZero, hNZ⟩
      · cases hNe
      · wp_erased_steps
        refine Entails.trans (sepConj_elim_left _ _) ?_
        rw [shallow_interpWorld_unit, hMem]
        refine Entails.trans ?_ (sepExists_intro _ st0)
        exact pure_sepConj_intro_left ⟨rfl, idx, rfl, ⟨by omega, hNZ, fun _ => hZero⟩⟩
          (Entails.refl _)
  exact regionLiftTerm_seq (rv₁ := { entry := 0, bodyBlocks := [0], exits := [1] })
    (rvOut := rvWhole) rfl hEntry fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_seq (rv₁ := rvLoop)
      (rvOut := { entry := 1, bodyBlocks := rvWhole.bodyBlocks, exits := rvWhole.exits })
      rfl (regionLiftTerm_weaken hLoop
        (fun vs w ⟨_, hVs, hMem⟩ => ⟨hMem, len, 0#64, hVs, by simp, fun _ hj => by simp at hj⟩)
        (fun _ _ _ _ h => h)) hExitRet

/-! ## Recipe C: `FlatFallback` Slab Carve/Absorb & Scoped Origin Interop (`wpFnTerm` / `wpBlockTerm`) -/

/-- `V4Fn` writing byte `0#8` at address `x0` and returning `0#64`. -/
private def widgetRawZeroFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w8 0#8) []
            , .store .w8 1 0
            , .pure (.const .w64 0#64) [] ]
          term := .ret [0] } ] }

/-- 2-origin state for Recipe C (`0` = mutable target buffer, `1` = framed neighbor buffer). -/
private def widget2OriginState (p0 p1 : BitVec 64) (bs0 bs1 : Bytes) : MemState where
  origins := [some ⟨.mut, ⟨p0, bs0.length⟩⟩, some ⟨.mut, ⟨p1, bs1.length⟩⟩]
  bytes := fun i => match i with | 0 => bs0 | 1 => bs1 | _ => []

/-- Recipe C.1: scoped `Origins` ↔ `FlatSlab` lowering via `arm64WpFnTerm_of_flatFallback_scoped`,
    updating byte `0` of origin `0` in raw flat-slab mode while framing origin `1` by `rfl`, then
    closing to persistent `FnSpecAt`. -/
private theorem widgetRawZero_fnSpecAt
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} (p0 p1 : BitVec 64) (b0 : BitVec 8) (tail0 bs1 : Bytes)
    (hNw0 : p0.toNat + (b0 :: tail0).length ≤ 2 ^ 64)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc1In1Out 16 .sysv
      widgetRawZeroFn) :
    let st0 := widget2OriginState p0 p1 (b0 :: tail0) bs1
    let spec := mkV4GprMemSpec 0 1 1 st0
      (fun xs => xs = [p0])
      (fun _ rs st' =>
        rs = [0#64] ∧
        st'.readOrigin 0 = 0#8 :: tail0 ∧
        st'.readOrigin 1 = bs1)
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 1 1 16 .sysv) spec) := by
  intro st0 spec
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas rfl (callConvToCallSig?_aapcs64C 1 1 16)
    hLower fun args ab => ?_
  refine matchGprList_elim1 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    widgetRawZeroFn ab (spec.post vs) (spec.post vs) (fun out _ => onExit out) vs) fun p => ?_
  refine pure_sepConj_elim_left fun hEq => ?_
  injection hEq with hP _; subst p
  -- Drop origin `0` into a `FlatSlab` via `arm64WpFnTerm_of_flatFallback_scoped` and re-fold on exit:
  have hPostAdapt : ∀ rets : List Val,
      (∃ₛ s' : FlatSlab, ⌜s'.base = p0⌝ ∗
        Shallow.interp (st0.writeOrigin 0 s'.toBytes) ∗
        ⌜rets = [.int .w64 0#64] ∧ s'.toBytes = 0#8 :: tail0⌝) ⊢
      spec.post [.int .w64 p0] rets := fun rets =>
    sepExists_elim fun s' => pure_sepConj_elim_left fun _ => by
      rw [sepConj_comm]
      refine pure_sepConj_elim_left fun ⟨hRets, hBytes⟩ => ?_
      subst hRets
      refine Entails.trans ?_ (sepExists_intro _ (st0.writeOrigin 0 s'.toBytes))
      exact pure_sepConj_intro_left ⟨rfl, by simp [MemState.readOrigin, MemState.writeOrigin, hBytes], rfl⟩
        (Entails.refl _)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans ?_ (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    widgetRawZeroFn ab hPostAdapt hPostAdapt (fun _ _ h => h) [.int .w64 p0])
  refine arm64WpFnTerm_of_flatFallback_scoped (st := st0) (oid := 0)
    (o := ⟨.mut, ⟨p0, (b0 :: tail0).length⟩⟩) rfl rfl hNw0 ?_
  let s0 := FlatSlab.ofBytes p0 (b0 :: tail0) hNw0
  let s1 := s0.writeRange 0 [0#8]
  have hToBytes0 : s0.toBytes = b0 :: tail0 := FlatSlab.ofBytes_toBytes p0 (b0 :: tail0) hNw0
  have hToBytes1 : s1.toBytes = 0#8 :: tail0 := by
    rw [FlatSlab.toBytes_writeRange s0 0 [0#8] (by simp [s0, FlatSlab.ofBytes])]
    simp [hToBytes0, spliceBytes]
  wp_erased_enter
  wp_erased_pure
  change (s0.interp ∗ Shallow.interp (st0.free 0) ∗ emp) ⊢ _
  rw [shallow_flatSlab_interp_eq, hToBytes0]
  change (ptsTo p0 .full (b0 :: tail0) ∗ Shallow.interp (st0.free 0) ∗ emp) ⊢ _
  have hLenBound : ([b0] : Bytes).length + tail0.length ≤ 2 ^ 64 := by simp at hNw0 ⊢; omega
  have hSlice : ptsTo p0 .full (b0 :: tail0) ⊢ ptsTo p0 .full [b0] ∗ ptsTo (p0 + 1#64) .full tail0 := by
    have hEq : b0 :: tail0 = [b0] ++ tail0 := rfl
    rw [hEq, ptsTo_append hLenBound]; exact Entails.refl _
  refine Entails.trans (sepConj_mono_left _ hSlice) ?_
  rw [sepConj_assoc]
  refine wpOps_store_full_erased (A := arm64V4Arch) (w := .w8) (a := p0) (oldBs := [b0]) rfl rfl ?_
  wp_erased_steps
  change (ptsTo p0 .full [0#8] ∗ ptsTo (p0 + 1#64) .full tail0 ∗ Shallow.interp (st0.free 0) ∗ emp) ⊢ _
  have hMerge : (ptsTo p0 .full [0#8] ∗ ptsTo (p0 + 1#64) .full tail0) ⊢ s1.interp := by
    rw [shallow_flatSlab_interp_eq, hToBytes1]
    change (ptsTo p0 .full [0#8] ∗ ptsTo (p0 + 1#64) .full tail0) ⊢ ptsTo p0 .full (0#8 :: tail0)
    have hEq : 0#8 :: tail0 = [0#8] ++ tail0 := rfl
    rw [hEq, ptsTo_append (by simp at hNw0 ⊢; omega)]; exact Entails.refl _
  refine Entails.trans (Q := (ptsTo p0 .full [0#8] ∗ ptsTo (p0 + 1#64) .full tail0) ∗
      Shallow.interp (st0.free 0)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hMerge) ?_
  refine Entails.trans ?_ (sepExists_intro _ s1)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _).symm)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (pure_intro ⟨trivial, hToBytes1⟩))

/-- Recipe C.2: allocator carve → shallow origin store → absorb cycle under cyclic `wpBlockTerm`,
    combining `arm64WpBlockTerm_of_flatFallback_carve`, `wpOps_cons_store_shallow_erased`, and
    `arm64WpBlockTerm_of_flatFallback_absorb`. -/
private theorem widgetCarveStoreAbsorb_wpBlockTerm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (st : MemState) (hWs : st.WellSized)
    (slab : FlatSlab) (off : Nat) (hBnd : off + 1 ≤ slab.len) (F : SepProp) :
    let carved := slab.carve off 1 hBnd
    let p := slab.base + BitVec.ofNat 64 off
    let merged := carved.1.absorb [0#8] carved.2.2
      (by simp only [carved, FlatSlab.carve, List.length_singleton])
      (by
        simp only [carved, FlatSlab.carve, List.length_singleton]
        have := slab.noWrap; omega)
    (Shallow.interp st ∗ slab.interp ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg widgetRawZeroFn ab
        (fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Shallow.interp st ∗ merged.interp ∗ F)
        (fun _ => ⌜False⌝) onExit 0 [.int .w64 p] := by
  intro carved p merged
  -- Step 1: Carve `[off, off + 1)` out of `slab` into a fresh mutable origin at `oid := st.origins.length`:
  refine arm64WpBlockTerm_of_flatFallback_carve hBnd ?_
  let oNew : Origin := ⟨.mut, ⟨p, 1⟩⟩
  let st1 := (st.alloc oNew carved.2.1.toBytes).1
  have hWs1 : st1.WellSized := wellSized_alloc hWs (FlatSlab.toBytes_length carved.2.1)
  have hoNew : st1.origins[st.origins.length]? = some (some oNew) := by
    simp [st1, MemState.alloc]
  have hNwNew : oNew.ext.NoWrap := by
    have := slab.noWrap
    exact bv_add_ofNat_noWrap (off := off) (len := 1) (by omega)
  -- Step 2: Store `0#8` into the carved origin via `wpOps_cons_store_shallow_erased`:
  wp_erased_enter
  wp_erased_pure
  have hWr : Writable st1.origins (Slice.fullOrigin st.origins.length 1) :=
    ⟨oNew, hoNew, rfl, hNwNew, Nat.le_refl 1⟩
  have hRes : Resolves st1.origins p 1 (Slice.fullOrigin st.origins.length 1) :=
    ⟨rfl, oNew, hoNew, hNwNew, Nat.le_refl 1, by simp [oNew]⟩
  refine wpOps_cons_store_shallow_erased (w := .w8) (s := Slice.fullOrigin st.origins.length 1)
    rfl hWr hRes hWs1 ?_
  wp_erased_steps
  -- Step 3: Absorb the updated carved origin back into surrounding prefix/suffix `FlatSlab`s:
  let st2 := st1.storeVal .w8 (Slice.fullOrigin st.origins.length 1) (.int .w8 0#8)
  have hWs2 : st2.WellSized :=
    wellSized_storeVal hWs1 (s := Slice.fullOrigin st.origins.length 1) (w := .w8) rfl
      (fun o' ho' => by rw [hoNew] at ho'; cases ho'; exact Nat.le_refl 1)
  have hBytes2 : st2.bytes st.origins.length = [0#8] := by
    have hLen1 : (st1.bytes st.origins.length).length = 1 := hWs1 st.origins.length oNew hoNew
    exact readOrigin_writeSlice_full st1 [0#8] hLen1
  have hAbs : (Shallow.interp st2 ∗ (carved.1.interp ∗ carved.2.2.interp)) ⊢
      (Shallow.interp (st2.free st.origins.length) ∗ merged.interp) := by
    have hRaw : (Shallow.interp st2 ∗ (carved.1.interp ∗ carved.2.2.interp)) ⊢
        (Shallow.interp (st2.free st.origins.length) ∗
          (carved.1.absorb (st2.bytes st.origins.length) carved.2.2 _ _).interp) :=
      Shallow.interp_free_absorb (L := AtomSep.IPM.instIpmLogicAtomSep)
        (st := st2) (oid := st.origins.length) (o := oNew) hoNew rfl hWs2 carved.1 carved.2.2
        rfl
        (by simp only [carved, FlatSlab.carve, oNew])
        (by
          simp only [carved, FlatSlab.carve, oNew]
          have := slab.noWrap; omega)
    simpa only [hBytes2, merged] using hRaw
  have hFreeEq : Shallow.interp (st2.free st.origins.length) = Shallow.interp st := by
    calc Shallow.interp (st2.free st.origins.length)
        = Shallow.interp (st1.free st.origins.length) :=
          shallow_interp_free_writeOrigin st1 st.origins.length _
      _ = Shallow.interp st :=
          shallow_interp_free_alloc st oNew carved.2.1.toBytes
  rw [hFreeEq] at hAbs
  refine pure_sepConj_intro_left trivial ?_
  change (Shallow.interp st2 ∗ (carved.1.interp ∗ carved.2.2.interp) ∗ F) ⊢ _
  refine Entails.trans (Q := (Shallow.interp st2 ∗ (carved.1.interp ∗ carved.2.2.interp)) ∗ F)
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left F hAbs) (by sep_perm)

/-! ## Recipe D: `WorldState FdTable` with `ShallowState.withPure`, `SepNoTpidr`, & `v4_origin_rw` -/

/-- Minimal `ShallowState FdTable SepProp` with an automatic `SepNoTpidr` instance: asserts
    pure existence of an open writable descriptor `1#32` via `ShallowState.withPure`. -/
private def widgetFdBaseState : ShallowState FdTable SepProp where
  interpState := fun tbl => ⌜(tbl 1#32).isSome⌝

private instance sepNoTpidr_widgetFdBaseState (tbl : FdTable) :
    SepNoTpidr (widgetFdBaseState.interpState tbl) := by
  dsimp only [widgetFdBaseState]; infer_instance

/-- Attach an extra pure invariant requiring descriptor `2#32` to stay untouched/present. -/
private abbrev widgetFdState : ShallowState FdTable SepProp :=
  ShallowState.withPure (L := AtomSep.IPM.instIpmLogicAtomSep)
    (fun tbl => (tbl 2#32).isSome) widgetFdBaseState

/-- `V4Fn` loading a 64-bit counter at `x0`, incrementing by `1#64`, storing it back, and returning
    the updated counter. -/
private def widgetIncCounterFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .load .w64 0
            , .pure (.const .w64 1#64) []
            , .pure (.bin .add .w64) [1, 0]
            , .store .w64 3 0 ]
          term := .ret [0] } ] }

/-- Recipe D: `WorldState FdTable` with `ShallowState.withPure`, `wpOps_cons_{load,store}_world_erased`,
    and automatic `SepNoTpidr` synthesis under `Arm64AbiLowerSoundTermTpidr`, framing both the
    `FdTable` user state and untouched memory origins automatically. -/
private theorem widgetFdScratch_fnSpecAt
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} (ctrPtr logPtr : BitVec 64) (ctrVal : BitVec 64) (logBs : Bytes)
    (tbl : FdTable)
    (hCtrNw : ctrPtr.toNat + 8 ≤ 2 ^ 64)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc1In1Out 16 .sysv
      widgetIncCounterFn) :
    let st0 : MemState :=
      { origins := [some ⟨.mut, ⟨ctrPtr, 8⟩⟩, some ⟨.immut .discarded, ⟨logPtr, logBs.length⟩⟩]
        bytes := fun i => match i with | 0 => AsmCore.leBytes64 ctrVal | 1 => logBs | _ => [] }
    let w0 : WorldState FdTable := ⟨st0, tbl⟩
    let spec := mkV4GprShallowSpec 0 1 1 widgetFdState w0
      (fun xs => xs = [ctrPtr])
      (fun _ rs w' =>
        rs = [ctrVal + 1#64] ∧
        w'.user = tbl ∧
        w'.mem.readOrigin 0 = AsmCore.leBytes64 (ctrVal + 1#64) ∧
        w'.mem.readOrigin 1 = logBs)
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 1 1 16 .sysv) spec) := by
  intro st0 w0 spec
  -- `Arm64AbiLowerSoundTermTpidr` requires `SepNoTpidr` on `spec.pre`/`spec.post`, solved automatically!
  refine fnSpecAt_of_abiLowerSoundTermTpidr_noAllocas rfl (callConvToCallSig?_aapcs64C 1 1 16)
    hLower fun _ args ab => ?_
  refine matchGprList_elim1 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx _
    widgetIncCounterFn ab (spec.post vs) (spec.post vs) (fun out _ => onExit out) vs) fun p => ?_
  refine pure_sepConj_elim_left fun hEq => ?_
  injection hEq with hP _; subst p
  have hWs0 : st0.WellSized := by
    intro i o ho
    match i with
    | 0 => simp [st0] at ho; subst ho; exact Val.encodeLE_length .w64 (.int .w64 ctrVal)
    | 1 => simp [st0] at ho; subst ho; rfl
    | _ + 2 => simp [st0] at ho
  have hWr0 : Writable st0.origins (Slice.fullOrigin 0 8) :=
    ⟨⟨.mut, ⟨ctrPtr, 8⟩⟩, rfl, rfl, hCtrNw, Nat.le_refl 8⟩
  have hRes0 : Resolves st0.origins ctrPtr 8 (Slice.fullOrigin 0 8) :=
    ⟨rfl, ⟨.mut, ⟨ctrPtr, 8⟩⟩, rfl, hCtrNw, Nat.le_refl 8, by simp⟩
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  wp_erased_enter
  -- Load and store directly through `interpWorld widgetFdState`, framing `FdTable` untouched:
  refine wpOps_cons_load_world_erased (w := .w64) (s := Slice.fullOrigin 0 8) rfl hRes0 hWs0 ?_
  have hLoad0 : st0.loadVal .w64 (Slice.fullOrigin 0 8) = .int .w64 ctrVal := by
    have hLen : (AsmCore.leBytes64 ctrVal).length = 8 := Val.encodeLE_length .w64 (.int .w64 ctrVal)
    simp only [MemState.loadVal, MemState.readSlice, List.drop_zero, st0]
    rw [List.take_of_length_le (by omega)]
    exact val_decodeLE_w64 ctrVal
  rw [hLoad0]
  wp_erased_pure
  refine wpOps_cons_store_world_erased (w := .w64) (s := Slice.fullOrigin 0 8) rfl hWr0 hRes0 hWs0 ?_
  wp_erased_steps
  let w1 := w0.withMem (st0.storeVal .w64 (Slice.fullOrigin 0 8) (.int .w64 (ctrVal + 1#64)))
  have hRead0 : w1.mem.readOrigin 0 = AsmCore.leBytes64 (ctrVal + 1#64) :=
    readOrigin_writeSlice_full st0 (AsmCore.leBytes64 (ctrVal + 1#64))
      (Val.encodeLE_length .w64 (.int .w64 ctrVal))
  have hRead1 : w1.mem.readOrigin 1 = logBs := by
    dsimp only [w1, WorldState.withMem]
    v4_origin_rw
    rfl
  rw [sepConj_emp]
  refine Entails.trans ?_ (sepExists_intro _ w1)
  exact pure_sepConj_intro_left ⟨rfl, rfl, hRead0, hRead1⟩ (Entails.refl _)

/-- Recipe D (addendum): `v4_frame` and `rfl` framing of untouched `FdId`s across `FdTable` updates. -/
private theorem widgetFdTable_frame_demo (tbl : FdTable) (s : FdStream) (data : Bytes) :
    (((tbl.openFd 3#32 s).writeFd 3#32 data).1.closeFd 3#32) 1#32 = tbl 1#32 := by
  v4_frame

/-! ## Recipe E: `arm64V4Arch_logic_*` + `arm64Ipm_*` `@[simp]` Interop -/

private theorem widgetLogicSimpInterop (P Q : SepProp) (a : BitVec 64) (bs : Bytes) :
    arm64V4Arch.logic.Entails
      (AtomSep.IPM.instIpmLogicAtomSep.sepConj P
        (arm64V4ArchNoTpidr.logic.sepConj (arm64V4Arch.logic.ptsTo a .full bs) Q))
      (ptsTo a .full bs ∗ Q ∗ P) := by
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_ptsTo,
    arm64V4ArchNoTpidr_logic_sepConj, arm64Ipm_sepConj]
  sep_perm

/-! ## Recipe F: `WorldCallSummary` + `V4CallSpec.ofWorldSummaryAt` + `wpOps_cons_call_shallowWorld` -/

private def widgetWorldBumpFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops := [ .call 0 0 [0] ]
          term := .ret [0] } ] }

/-- User-state-updating `WorldCallSummary`: mutates slice 0 (8 bytes) and increments a pure `Nat`
    counter in `WorldState Nat`. -/
private def widgetWorldBumpSummary : Shallow.WorldCallSummary Nat RegWidth where
  params := [true]
  consumed := []
  pre := fun args exts _ _ =>
    ∃ p : BitVec 64, args = [.int .w64 p] ∧ exts = [⟨p, 8⟩]
  post := fun _ _ _ u rets outs fresh u' =>
    u' = u + 1 ∧ rets = [.int .w64 (BitVec.ofNat 64 (u + 1))] ∧ fresh = [] ∧
    ∃ bs' : Bytes, outs = [bs'] ∧ bs'.length = 8

private def widgetNatState : ShallowState Nat SepProp where
  interpState := fun _ => emp

private instance sepNoTpidr_widgetNatState (n : Nat) :
    SepNoTpidr (widgetNatState.interpState n) := by
  dsimp only [widgetNatState]; infer_instance

private theorem widgetWorldCallSummary_fnSpecAt
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} (ptr : BitVec 64) (bs : Bytes) (n0 : Nat)
    (hNw : ptr.toNat + 8 ≤ 2 ^ 64)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc1In1Out 16 .sysv
      widgetWorldBumpFn)
    (hCallee : envCtx.calls 0 0
      (V4CallSpec.ofWorldSummaryAt 0 widgetNatState widgetWorldBumpSummary
        ⟨{ origins := [some ⟨.mut, ⟨ptr, 8⟩⟩], bytes := fun i => if i == 0 then bs else [] }, n0⟩
        [Slice.fullOrigin 0 8])) :
    let st0 : MemState :=
      { origins := [some ⟨.mut, ⟨ptr, 8⟩⟩], bytes := fun i => if i == 0 then bs else [] }
    let w0 : WorldState Nat := ⟨st0, n0⟩
    let spec := mkV4GprShallowSpec 0 1 1 widgetNatState w0
      (fun xs => xs = [ptr])
      (fun _ rs w' => rs = [BitVec.ofNat 64 (n0 + 1)] ∧ w'.user = n0 + 1)
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 1 1 16 .sysv) spec) := by
  intro st0 w0 spec
  refine fnSpecAt_of_abiLowerSoundTermTpidr_noAllocas rfl (callConvToCallSig?_aapcs64C 1 1 16)
    hLower fun _ args ab => ?_
  refine matchGprList_elim1 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx _
    widgetWorldBumpFn ab (spec.post vs) (spec.post vs) (fun out _ => onExit out) vs) fun p => ?_
  refine pure_sepConj_elim_left fun hEq => ?_
  injection hEq with hP _; subst p
  have hWr0 : Writable st0.origins (Slice.fullOrigin 0 8) :=
    ⟨⟨.mut, ⟨ptr, 8⟩⟩, rfl, rfl, hNw, Nat.le_refl 8⟩
  have hInst : widgetWorldBumpSummary.instOk w0 [Slice.fullOrigin 0 8] :=
    Shallow.WorldCallSummary.instOk_of_consumed_nil rfl rfl
      (fun k s hk _ => by
        cases k with
        | zero => simp at hk; subst hk; exact hWr0
        | succ _ => simp at hk)
      (fun k l _ _ hlt hk hl _ => by
        cases k with
        | zero => cases l with | zero => omega | succ _ => simp at hl
        | succ _ => simp at hk)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  wp_erased_enter
  have hPreCall : widgetWorldBumpSummary.pre (envGetList [.int .w64 ptr] [0])
      (sliceExtents w0.mem.origins [Slice.fullOrigin 0 8])
      ([Slice.fullOrigin 0 8].map w0.mem.readSlice) w0.user :=
    ⟨ptr, rfl, by simp [sliceExtents, sliceExtent, sliceExtentAux, w0, st0]⟩
  refine Bridges.wpOps_cons_call_shallowWorld hCallee hInst hPreCall fun rets outs fresh u' hPost => ?_
  rcases hPost with ⟨rfl, rfl, rfl, bs', rfl, _⟩
  wp_erased_steps
  rw [sepConj_emp]
  refine Entails.trans ?_ (sepExists_intro _ ⟨st0.applyCall [true] [Slice.fullOrigin 0 8] [bs'] [] [], n0 + 1⟩)
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-- Bridge a 1-arg V1 `AbiCallOk` into `FnSpecAt` over `V4CallSpec.ofShallowSummaryAt`. -/
private theorem widgetShallowSummary1_abiCallOk_demo
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (ptr : BitVec 64) (bs : Bytes) (hLen : bs.length = 8) (hNw : ptr.toNat + 8 ≤ 2 ^ 64)
    (abiSpec : AbiSpec) (hStack : abiSpec.stackNeed ≤ 16)
    (hPre : ∀ rb : MachineRegs, rb.x0 = ptr → ptsTo ptr .full bs ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, rb.x0 = ptr →
      abiSpec.post rb rb' ⊢ ⌜rb'.x0 = 1#64⌝ ∗ ptsTo ptr .full bs)
    (hOk : AbiCallOk onExit entry ctx abiSpec .sysv) :
    let st0 : MemState :=
      { origins := [some ⟨.mut, ⟨ptr, 8⟩⟩], bytes := fun i => if i == 0 then bs else [] }
    let S : CallSummary RegWidth :=
      { params := [true], consumed := []
        pre := fun args _ _ => args = [.int .w64 ptr]
        post := fun _ _ _ rets outs fresh => rets = [.int .w64 1#64] ∧ outs = [bs] ∧ fresh = [] }
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 16 .sysv)
        (V4CallSpec.ofShallowSummaryAt 0 S st0 [Slice.fullOrigin 0 8])) := by
  intro st0 S
  have hWs : st0.WellSized := by
    intro i o ho; match i with
    | 0 => simp [st0] at ho; subst ho; exact hLen
    | _ + 1 => simp [st0] at ho
  have hRes : Resolves st0.origins ptr 8 (Slice.fullOrigin 0 8) :=
    ⟨rfl, ⟨.mut, ⟨ptr, 8⟩⟩, rfl, hNw, Nat.le_refl 8, by simp⟩
  have hRead : st0.readSlice (Slice.fullOrigin 0 8) = bs := by
    simp only [MemState.readSlice, List.drop_zero, st0]
    exact List.take_of_length_le (by simp [hLen])
  refine Bridges.fnSpecAt_of_shallowSummary1_abiCallOk (cc := cc1In1Out) (ccId := 0)
    (callConvToCallSig?_aapcs64C 1 1 16) hStack rfl rfl hRes hWs ?_ ?_ hOk
  · intro rb _ hPreS
    have hx0 : rb.x0 = ptr := by
      simp only [S, cc1In1Out, readCallConvArgs, aapcs64CallConv] at hPreS
      injection hPreS with hHead _; cases hHead; rfl
    rw [hRead]; exact hPre rb hx0
  · intro rb rb' _ hPreS
    have hx0 : rb.x0 = ptr := by
      simp only [S, cc1In1Out, readCallConvArgs, aapcs64CallConv] at hPreS
      injection hPreS with hHead _; cases hHead; rfl
    refine Entails.trans (hPost rb rb' hx0) (pure_sepConj_elim_left fun hRet => ?_)
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_intro_left ⟨hLen, ?_, rfl, rfl⟩ (Entails.refl _)
    simp only [cc1In1Out, readCallConvRets, aapcs64CallConv]
    exact congrArg (fun v => [Val.int .w64 v]) hRet

/-! ## Recipe G: `args`-Aware / `ab`-Parameterized `RegionLiftTerm`, `regionLiftTerm_arm64_{single_block,loop}`, `UninitRegion`, & `|==>` -/

/-- `V4Fn` with 1 stack alloca (`8` bytes): stores `x0` into `ab 0`, then returns `x0`. -/
private def widgetStoreAllocaFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := [{ size := 8 }]
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.allocaAddr 0 0) []
            , .store .w64 0 1 ]
          term := .ret [1] } ] }

/-- Exercises `abiCallOk_of_regionLiftTerm_abiNoTpidrWith_args` with `(AllocaId → BitVec 64)`-
    parameterized `stSpec`, `regionLiftTerm_arm64_single_block`, `wpOps_materialize_uninit`,
    `wpOps_bupd_left_erased`, and `interp_reclaim_origin_to_uninit`. -/
private theorem widgetStoreAlloca_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {abPred : (AllocaId → BitVec 64) → Prop}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc1In1Out 16 .sysv abPred
      widgetStoreAllocaFn) :
    let spec := mkV4GprSpec 0 1 1 (fun _ => emp)
      (fun xs rs => match xs, rs with | [x], [r] => ⌜r = x⌝ | _, _ => ⌜False⌝)
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc1In1Out 16 spec) .sysv := by
  intro spec
  let rvWhole : RegionView := { entry := 0, bodyBlocks := [0], exits := [] }
  refine abiCallOk_of_regionLiftTerm_abiNoTpidrWith_args (U := UninitRegion)
    (stSpec := fun _ => uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := rvWhole)
    (pre := fun ab entryArgs bArgs w =>
      ∃ x : BitVec 64, entryArgs = [.int .w64 x] ∧ bArgs = [.int .w64 x] ∧
        (ab 0).toNat + 8 ≤ 2 ^ 64 ∧ w.mem = ⟨[], fun _ => []⟩ ∧ w.user = ⟨ab 0, 8⟩)
    (exitPost := fun _ _ _ _ _ => False) hLower ?_ ?_
  · intro args ab _
    refine matchGprList_sep_elim1 (Q := fun vs =>
      ∃ₛ w : WorldState UninitRegion,
        ⌜∃ x : BitVec 64, vs = [.int .w64 x] ∧ vs = [.int .w64 x] ∧
          (ab 0).toNat + 8 ≤ 2 ^ 64 ∧ w.mem = ⟨[], fun _ => []⟩ ∧ w.user = ⟨ab 0, 8⟩⌝ ∗
        Shallow.interpWorld uninitRegionState w) fun x => ?_
    dsimp only [widgetStoreAllocaFn, allocaRes, allocaResAux]
    refine Entails.trans (Q := ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hNw => ?_
    let w0 : WorldState UninitRegion := ⟨⟨[], fun _ => []⟩, ⟨ab 0, 8⟩⟩
    refine Entails.trans ?_ (sepExists_intro _ w0)
    refine pure_sepConj_intro_left ⟨x, rfl, rfl, hNw, rfl, rfl⟩ ?_
    simp only [w0, Shallow.interpWorld, uninitRegionState, shallow_interp_nil,
      arm64Ipm_sepConj, arm64Ipm_ptsToUninit]
    sep_perm
  · intro args ab _ _ ⟨x, hArgsEq, _, hNw, _, _⟩
    refine Bridges.regionLiftTerm_arm64_single_block rfl fun bArgs w F ⟨x', hE', hB', _, hMem', hUser'⟩ _ => ?_
    have hxEq : x' = x := by rw [hArgsEq] at hE'; cases hE'; rfl
    subst x'; rw [hB', hArgsEq]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    wp_erased_pure
    have hAddr : (envGet [.int .w64 (ab 0), .int .w64 x] 0).as64 = w.user.base := by
      rw [hUser']; rfl
    have hLen : MemW.w64.bytes ≤ w.user.len := by rw [hUser']; exact Nat.le_refl 8
    refine wpOps_materialize_uninit hAddr hLen ?_
    let mem1 := (w.mem.alloc ⟨.mut, ⟨w.user.base, 8⟩⟩ (Val.encodeLE .w64 (.int .w64 x))).1
    have hMem1Ws : mem1.WellSized := by
      intro i o ho
      dsimp only [mem1] at ho
      rw [hMem'] at ho
      match i with
      | 0 =>
          simp only [MemState.alloc, List.nil_append, List.getElem?_cons_zero] at ho
          injection ho with ho'; cases ho'
          simpa [mem1, MemState.alloc, hMem'] using Val.encodeLE_length .w64 (.int .w64 x)
      | _ + 1 => simp [MemState.alloc] at ho
    have ho0 : mem1.origins[0]? = some (some ⟨.mut, ⟨w.user.base, 8⟩⟩) := by
      simp [mem1, MemState.alloc, hMem']
    have hReclaim : Shallow.interp mem1 ⊢ |==> ptsToUninit (ab 0) 8 := by
      refine Entails.trans (Shallow.interp_reclaim_origin_to_uninit
        (L := AtomSep.IPM.instIpmLogicAtomSep) ho0 rfl hMem1Ws) ?_
      refine bupd_mono ?_
      change (Shallow.interp (mem1.free 0) ∗ ptsToUninit w.user.base 8) ⊢ ptsToUninit (ab 0) 8
      rw [hUser']
      exact sepConj_elim_right _ _
    refine wpOps_bupd_left_erased
      (P' := ptsToUninit (ab 0) 8)
      (by
        change ((Shallow.interp mem1 ∗ ptsToUninit (w.user.advance 8).base (w.user.advance 8).len) ∗ F) ⊢ _
        refine Entails.trans (sepConj_elim_left _ F) ?_
        exact Entails.trans (sepConj_elim_left _ _) hReclaim) ?_
    wp_erased_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [widgetStoreAllocaFn, allocaRes, allocaResAux, spec, mkV4GprSpec, matchGprList]
    refine Entails.trans (pure_sepConj_intro_left hNw (Entails.refl _)) ?_
    refine Entails.trans (pure_sepConj_intro_left (rfl : x = x) (Entails.refl _)) (by sep_perm)

/-- `regionLiftTerm_arm64_loop` + `abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas_conseq` smoke test. -/
private def widgetCountDownFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 0#64) []
            , .pure (.cmp .eq .w64) [1, 0] ]
          term := .condBr 0 1 [] 2 [2] }
      , { params := []
          ops := [ .pure (.const .w64 0#64) [] ]
          term := .ret [0] }
      , { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 1#64) []
            , .pure (.bin .sub .w64) [1, 0] ]
          term := .br 0 [0] } ] }

private theorem widgetCountDown_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc1In1Out 0 .sysv
      widgetCountDownFn) :
    let spec := mkV4GprSpec 0 1 1 (fun _ => emp)
      (fun _ rs => match rs with | [r] => ⌜r = 0#64⌝ | _ => ⌜False⌝)
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc1In1Out 0 spec) .sysv := by
  intro spec
  let rvWhole : RegionView := { entry := 0, bodyBlocks := [0, 1, 2], exits := [] }
  let rvLoop : RegionView := { entry := 0, bodyBlocks := [0, 2], exits := [1] }
  let unitSpec : ShallowState Unit SepProp := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)
  refine abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas_conseq
    (stSpec := unitSpec) (rv := rvWhole)
    (pre := fun entryArgs bArgs w =>
      (∃ n : BitVec 64, entryArgs = [.int .w64 n]) ∧
      (∃ n : BitVec 64, bArgs = [.int .w64 n]) ∧ w.mem = ⟨[], fun _ => []⟩)
    (exitPost := fun _ _ _ _ => False)
    (post' := fun entryArgs rets =>
      ⌜(∃ n : BitVec 64, entryArgs = [.int .w64 n]) ∧ rets = [.int .w64 0#64]⌝)
    hLower ?_ ?_ fun args ab _ ⟨hEntryArg, _, _⟩ => ?_
  · intro args
    refine matchGprList_elim1 (Q := fun vs =>
      ∃ₛ w : WorldState Unit,
        ⌜(∃ n : BitVec 64, vs = [.int .w64 n]) ∧ (∃ n : BitVec 64, vs = [.int .w64 n]) ∧
          w.mem = ⟨[], fun _ => []⟩⌝ ∗
        Shallow.interpWorld unitSpec w) fun n => ?_
    refine Entails.trans ?_ (sepExists_intro _ ⟨⟨[], fun _ => []⟩, ()⟩)
    exact pure_sepConj_intro_left ⟨⟨n, rfl⟩, ⟨n, rfl⟩, rfl⟩
      (by simp [unitSpec, Shallow.interpWorld, Shallow.ShallowState.unit]; exact Entails.refl _)
  · intro args rets
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (pure_sepConj_elim_left fun ⟨⟨n, hArg⟩, hRet⟩ => ?_)
    rw [hArg, hRet]
    dsimp only [spec, mkV4GprSpec, matchGprList]
    exact pure_intro rfl
  · have hLoop :
        RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } widgetCountDownFn ab
          (fun rets => ⌜(∃ n : BitVec 64, args = [.int .w64 n]) ∧ rets = [.int .w64 0#64]⌝)
          (fun rets => ⌜(∃ n : BitVec 64, args = [.int .w64 n]) ∧ rets = [.int .w64 0#64]⌝)
          (fun out _ => onExit out) unitSpec rvLoop
          (fun bArgs w =>
            (∃ n : BitVec 64, args = [.int .w64 n]) ∧
            (∃ n : BitVec 64, bArgs = [.int .w64 n]) ∧ w.mem = ⟨[], fun _ => []⟩)
          (fun b bArgs w => b = 1 ∧ bArgs = [] ∧ w.mem = ⟨[], fun _ => []⟩) := by
      refine Bridges.regionLiftTerm_arm64_loop
        (fun bArgs w =>
          (∃ n : BitVec 64, args = [.int .w64 n]) ∧
          (∃ n : BitVec 64, bArgs = [.int .w64 n]) ∧ w.mem = ⟨[], fun _ => []⟩)
        (fun bArgs _ => match bArgs with | [.int .w64 n] => n.toNat | _ => 0)
        (fun b bArgs w => b = 1 ∧ bArgs = [] ∧ w.mem = ⟨[], fun _ => []⟩) fun m => ?_
      refine Bridges.regionLiftTerm_arm64_single_block
        (rv := { entry := 0, bodyBlocks := [0, 2], exits := [0, 1] }) rfl
        fun bArgs w F ⟨⟨hEA, ⟨n, hB⟩, hMem⟩, hMeas⟩ hExit => ?_
      subst hB
      wp_erased_steps
      wp_erased_split hZero
      · exact hExit 1 [] w (by simp) (Or.inr ⟨by simp [rvLoop], rfl, rfl, hMem⟩)
      · wp_erased_enter; wp_erased_steps
        have hNe : n.toNat ≠ 0 := by
          intro hz
          have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq hz
          subst hn0; simp at hZero
        have hMeas' : (n - 1#64).toNat < m := by
          simp only at hMeas
          have hSub : (n - 1#64).toNat = n.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ n.toNat; simp; omega)]
            simp
          omega
        exact hExit 0 [.int .w64 (n - 1#64)] w (by simp)
          (Or.inl ⟨rfl, ⟨hEA, ⟨n - 1#64, rfl⟩, hMem⟩, hMeas'⟩)
    refine regionLiftTerm_then hLoop (fun b hb => ?_) rfl
    simp only [rvLoop, List.mem_singleton] at hb; subst hb
    refine Bridges.regionLiftTerm_arm64_single_block rfl fun bArgs w F ⟨_, hB, _⟩ _ => ?_
    subst hB
    wp_erased_steps
    exact pure_intro ⟨hEntryArg, trivial⟩

/-! ## Recipe H: `FlatSlab` Steppers (`wpOps_cons_{load,store}_slab_erased`) & `shallow_ptsTo_noWrap` -/

private theorem widgetFlatSlabStep_demo
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (s : FlatSlab) (hLen : 8 ≤ s.len) (F : SepProp) :
    (s.interp ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        [ .load .w64 0, .store .w64 1 0 ] [.int .w64 s.base]
        (fun _ => (s.storeVal .w64 0 (s.loadVal .w64 0)).interp ∗ F) := by
  refine wpOps_cons_load_slab_erased (off := 0) (by simp [envGet]) (by omega) ?_
  refine wpOps_cons_store_slab_erased (off := 0) (by simp [envGet]) (by omega) ?_
  exact Entails.refl _

private theorem widgetPtsToNoWrap_demo (a : BitVec 64) (bs : Bytes) (n : Nat) :
    (ptsTo a .full bs ∗ ptsToUninit a n) ⊢
      ⌜a.toNat + bs.length ≤ 2 ^ 64 ∧ a.toNat + n ≤ 2 ^ 64⌝ ∗
      (ptsTo a .full bs ∗ ptsToUninit a n) := by
  refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap a .full bs) (shallow_ptsToUninit_noWrap a n)) ?_
  refine Entails.trans (Q := ⌜a.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      (⌜a.toNat + n ≤ 2 ^ 64⌝ ∗ (ptsTo a .full bs ∗ ptsToUninit a n))) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
  exact pure_sepConj_intro_left ⟨h1, h2⟩ (Entails.refl _)

/-! ## Recipe I: `LinuxSyscalls` (`sysReadStdinTransition`, `sysWriteStdoutTransition`) & `Arm64AbiLowerSoundTermNoTpidrSvc` -/

/-- `V4Fn` issuing Linux `SYS_write(1, x0, x1)` (`SVC #0`, `x8 = 64`) and returning `x0`. -/
private def widgetSysWriteFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 64#64) []
            , .pure (.const .w64 1#64) []
            , .syscall 1 [0, 3, 2] ]
          term := .ret [0] } ] }

/-- End-to-end `SVC #0` `SYS_write(stdout)` proof via `Arm64AbiLowerSoundTermNoTpidrSvc` +
    `abiCallOk_of_regionLiftTerm_abiNoTpidrSvc_noAllocas_args` + `LinuxSyscalls.sysWriteStdoutTransition_sound_noTpidr`
    (zero `tpidrOwn` or `SepNoTpidr` obligations!). -/
private theorem widgetSysWrite_noTpidrSvc_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} (ptr : BitVec 64) (bs outBytes : Bytes)
    (hMax : bs.length ≤ MAX_RW_COUNT) (hNw : ptr.toNat + bs.length ≤ 2 ^ 64)
    (hZero : bs.length = 0 → ptr.toNat ≤ USER_VA_LIMIT)
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc2In1Out 0 .sysv
      widgetSysWriteFn) :
    let spec := mkV4GprSpec 0 2 1
      (fun xs => ⌜xs = [ptr, BitVec.ofNat 64 bs.length]⌝ ∗
        ptsTo ptr .discarded bs ∗ stdoutStream outBytes)
      (fun _ rs => ⌜rs = [BitVec.ofNat 64 bs.length]⌝ ∗
        ptsTo ptr .discarded bs ∗ stdoutStream (outBytes ++ bs))
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc2In1Out 0 spec) .sysv := by
  intro spec
  let st0 : MemState :=
    { origins := [some ⟨.immut .discarded, ⟨ptr, bs.length⟩⟩]
      bytes := fun i => if i == 0 then bs else [] }
  let rvWhole : RegionView := { entry := 0, bodyBlocks := [0], exits := [] }
  refine abiCallOk_of_regionLiftTerm_abiNoTpidrSvc_noAllocas_args
    (stSpec := LinuxSyscalls.stdoutFdState) (rv := rvWhole)
    (pre := fun entryArgs bArgs w =>
      entryArgs = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
      bArgs = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
      w = ⟨st0, LinuxSyscalls.mkStdoutFdTable outBytes⟩)
    (exitPost := fun _ _ _ _ => False) hLower ?_ ?_
  · intro args
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine matchGprList_sep_elim2 (Q := fun vs =>
      ∃ₛ w : WorldState FdTable,
        ⌜vs = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          vs = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          w = ⟨st0, LinuxSyscalls.mkStdoutFdTable outBytes⟩⌝ ∗
        Shallow.interpWorld LinuxSyscalls.stdoutFdState w) fun p n => ?_
    refine Entails.trans (Q := ⌜[p, n] = [ptr, BitVec.ofNat 64 bs.length]⌝ ∗
        (ptsTo ptr .discarded bs ∗ stdoutStream outBytes ∗ effErased)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hEq => ?_
    injection hEq with hP hRest; injection hRest with hN _; subst p n
    refine Entails.trans ?_ (sepExists_intro _ ⟨st0, LinuxSyscalls.mkStdoutFdTable outBytes⟩)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ ?_
    simp only [Shallow.interpWorld, LinuxSyscalls.stdoutFdState, LinuxSyscalls.mkStdoutFdTable_one,
      LinuxSyscalls.stdoutFdStream, st0, shallow_interp_cons_some, shallow_interpFrom_nil,
      arm64Ipm_sepConj, Kind.dq, beq_self_eq_true, ↓reduceIte]
    sep_perm
  · intro args ab _ ⟨hArgsEq, _, _⟩
    refine regionLiftTerm_arm64NoTpidr_single_block rfl fun bArgs w F ⟨_, hB, hW⟩ _ => ?_
    subst hB; subst hW
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    have hWs0 : st0.WellSized := by
      intro i o ho; match i with
      | 0 => simp [st0] at ho; subst ho; rfl
      | _ + 1 => simp [st0] at ho
    have hBsLenNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      have : MAX_RW_COUNT < 2 ^ 64 := by decide
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    have hRes0 : Resolves st0.origins ptr (BitVec.ofNat 64 bs.length).toNat
        (Slice.fullOrigin 0 bs.length) := by
      rw [hBsLenNat]
      exact ⟨rfl, ⟨.immut .discarded, ⟨ptr, bs.length⟩⟩, rfl, hNw, by simp, by simp⟩
    have hEnvArgs : envGetList
        [.int .w64 1#64, .int .w64 64#64, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 ptr]
        [0, 3, 2] =
        [.int .w64 1#64, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] := rfl
    have hPreSys : (LinuxSyscalls.sysWriteStdoutTransition (Slice.fullOrigin 0 bs.length)).pre
        (envGetList [.int .w64 1#64, .int .w64 64#64, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 ptr]
          [0, 3, 2])
        ⟨st0, LinuxSyscalls.mkStdoutFdTable outBytes⟩ := by
      rw [hEnvArgs]
      refine ⟨.int .w64 1#64, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
        ⟨.immut .discarded, ⟨ptr, bs.length⟩⟩, LinuxSyscalls.stdoutFdStream outBytes,
        rfl, rfl, rfl, rfl, rfl, hRes0, hWs0, ?_, ?_, rfl, rfl, rfl, rfl⟩
      · simpa [Val.as64, hBsLenNat] using hMax
      · intro h0; exact hZero (by simpa [Val.as64, hBsLenNat] using h0)
    refine LinuxSyscalls.wpOps_syscall_erased_step_noTpidr
      (LinuxSyscalls.sysWriteStdoutTransition_sound_noTpidr (Slice.fullOrigin 0 bs.length))
      rfl hPreSys ?_
    wp_erased_steps
    have hRead0 : st0.readSlice (Slice.fullOrigin 0 bs.length) = bs := by
      simp [st0, MemState.readSlice]
    have hStep1 :
        ((LinuxSyscalls.sysWriteStdoutTransition (Slice.fullOrigin 0 bs.length)).step
          (envGetList [.int .w64 1#64, .int .w64 64#64, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 ptr]
            [0, 3, 2])
          ⟨st0, LinuxSyscalls.mkStdoutFdTable outBytes⟩).1 =
        .int .w64 (BitVec.ofNat 64 bs.length) := by
      simp [LinuxSyscalls.sysWriteStdoutTransition, hRead0, FdTable.writeFd,
        LinuxSyscalls.mkStdoutFdTable_one, FdStream.writeChunk, LinuxSyscalls.stdoutFdStream]
    have hStep2 :
        ((LinuxSyscalls.sysWriteStdoutTransition (Slice.fullOrigin 0 bs.length)).step
          (envGetList [.int .w64 1#64, .int .w64 64#64, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 ptr]
            [0, 3, 2])
          ⟨st0, LinuxSyscalls.mkStdoutFdTable outBytes⟩).2.1.user 1#32 =
        some { LinuxSyscalls.stdoutFdStream outBytes with
          pos := outBytes.length + bs.length, buf := outBytes ++ bs } := by
      simp [LinuxSyscalls.sysWriteStdoutTransition, hRead0, FdTable.writeFd,
        LinuxSyscalls.mkStdoutFdTable_one, FdStream.writeChunk, LinuxSyscalls.stdoutFdStream,
        FdTable.setFd]
    change (Shallow.interpWorld LinuxSyscalls.stdoutFdState _ ∗ F) ⊢ _
    rw [hEnvArgs] at hStep1 hStep2
    rw [hStep1, hArgsEq]
    dsimp only [spec, mkV4GprSpec, matchGprList]
    simp only [Shallow.interpWorld, LinuxSyscalls.stdoutFdState, arm64Ipm_sepConj]
    rw [hStep2]
    simp only [LinuxSyscalls.sysWriteStdoutTransition, st0, shallow_interp_cons_some,
      shallow_interpFrom_nil, Kind.dq, beq_self_eq_true, ↓reduceIte]
    refine pure_sepConj_intro_left trivial ?_
    refine Entails.trans (sepConj_elim_left _ F) ?_
    refine Entails.trans (Q := effErased ∗ (ptsTo ptr .discarded bs ∗ stdoutStream (outBytes ++ bs)))
      (by sep_perm) ?_
    exact sepConj_elim_right effErased _

/-- Smoke check that `LinuxSyscalls.sysReadStdinTransition_sound` and `_sound_noTpidr` elaborate
    cleanly with `arm64V4Arch` and `arm64V4ArchNoTpidr`. -/
private theorem widgetSysReadSound_smoke (tp : BitVec 64) :
    LinuxSyscalls.sysReadStdinTransition.Sound arm64V4Arch .erased { tlsBase := tp }
      (ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep)
        LinuxSyscalls.stdinFdState
        (uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))) ∧
    LinuxSyscalls.sysReadStdinTransition.Sound arm64V4ArchNoTpidr .erased { tlsBase := 0#64 }
      (ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep)
        LinuxSyscalls.stdinFdState
        (uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))) :=
  ⟨LinuxSyscalls.sysReadStdinTransition_sound tp, LinuxSyscalls.sysReadStdinTransition_sound_noTpidr⟩

/-! ## Recipe 2.3: Flat CFG Invariant Table + `v4_cfg_cases` + `v4_vcgen` + `v4_state_simp` (Arm64)

End-to-end Arm64 `FnSpecAt` test proving a 4-block two-exit loop over concrete `AtomSep.SepProp`
using `fnSpecAt_of_cfgTable_mem_abiNoTpidr_noAllocas`, `v4_cfg_cases`, `v4_vcgen`, and
`v4_state_simp` (zero nested `RegionView` / `regionLiftTerm_loop` / `regionLiftTerm_seq`). -/

private def widgetCfgLoopFn : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]]
        term := .condBr 0 2 [] 1 [3, 2] },
      { params := [.int .w64, .int .w64]
        ops := [.pure (.cmp .eq .w64) [1, 0], .pure (.const .w64 1#64) [],
                .pure (.bin .sub .w64) [3, 0]]
        term := .condBr 2 3 [] 0 [0, 3] },
      { params := [], ops := [.pure (.const .w64 0#64) []], term := .ret [0] },
      { params := [], ops := [.pure (.const .w64 1#64) []], term := .ret [0] } ]

/-- End-to-end Arm64 `FnSpecAt` proof via flat CFG invariant table (`fnSpecAt_of_cfgTable_mem_*`)
    + `v4_cfg_cases` + `v4_vcgen` + `v4_state_simp` (design adopted from Kraken's `MachineWP.cfg`
    + `cfg_cases` + `vcgen` + `StateSimp`). -/
theorem widgetCfgTableLoop_fnSpecAt
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} (n0 bad0 : BitVec 64) (st0 : MemState)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx
      (aapcs64CallConv 2 1 0 0) 16 .sysv widgetCfgLoopFn) :
    let spec := mkV4GprMemSpec 0 2 1 st0
      (fun xs => xs = [n0, bad0])
      (fun _ rs st' => (rs = [0#64] ∨ rs = [1#64]) ∧ st' = st0)
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 1 16 .sysv) spec) := by
  intro spec
  let pre0 : List Val → MemState → Prop :=
    fun args st => args = [.int .w64 n0, .int .w64 bad0] ∧ st = st0
  let T : List Val → (AllocaId → BitVec 64) → MemState →
      BlockId → List Val → MemState → Prop := fun _ _ stInit b args st =>
    st = stInit ∧
    match b with
    | 0 => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad]
    | 1 => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad] ∧ n ≠ 0#64
    | 2 => args = []
    | 3 => args = []
    | _ => False
  let μ : List Val → (AllocaId → BitVec 64) → MemState →
      BlockId → List Val → MemState → Nat := fun _ _ _ b args _ =>
    match b, args with
    | 0, [.int .w64 n, _] => 2 * n.toNat + 2
    | 1, [.int .w64 n, _] => 2 * n.toNat + 1
    | _, _ => 0
  have hPack : ∀ args, spec.pre args ⊢ ∃ₛ st : MemState, ⌜pre0 args st⌝ ∗ Shallow.interp st := by
    intro args
    dsimp only [spec, mkV4GprMemSpec]
    refine matchGprList_elim2 (Q := fun vs => ∃ₛ st : MemState, ⌜pre0 vs st⌝ ∗ Shallow.interp st) fun p0 p1 => ?_
    refine pure_sepConj_elim_left fun hEq => ?_
    injection hEq with h0 h1; injection h1 with h1 _; subst p0 p1
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_ (sepExists_intro (fun st => ⌜pre0 [.int .w64 n0, .int .w64 bad0] st⌝ ∗ Shallow.interp st) st0)
    exact sepConj_mono_left _ (pure_intro ⟨rfl, rfl⟩)
  refine fnSpecAt_of_cfgTable_mem_abiNoTpidr_noAllocas
    (pre := pre0) [0, 1, 2, 3] T μ (callConvToCallSig?_aapcs64C 2 1 16) hLower hPack
    (by decide) (fun _ _ _ ⟨hA, _⟩ => ⟨rfl, n0, bad0, hA⟩) ?_
  intro args0 ab stInit ⟨hArgs0, hStInit⟩
  v4_cfg_cases
  · rcases hInv with ⟨rfl, n, bad, rfl⟩
    v4_vcgen
    · exact ⟨rfl, rfl⟩
    · simp [μ] at hMeas ⊢; omega
    · have hNe : n ≠ 0#64 := by intro h; subst h; simp at hCond
      exact ⟨rfl, n, bad, rfl, hNe⟩
    · simp [μ] at hMeas ⊢; omega
  · rcases hInv with ⟨rfl, n, bad, rfl, hNe⟩
    v4_vcgen
    · exact ⟨rfl, rfl⟩
    · simp [μ] at hMeas ⊢; omega
    · exact ⟨rfl, n - 1#64, bad, rfl⟩
    · simp only [μ] at hMeas ⊢
      have hPos : 0 < n.toNat := by
        cases h0 : n.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hNe
        | succ _ => omega
      have hSub : (n - 1#64).toNat = n.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ n.toNat; change 1 ≤ n.toNat; omega)]
        rfl
      omega
  · rcases hInv with ⟨rfl, rfl⟩
    v4_vcgen
    subst hArgs0 hStInit
    dsimp only [spec, mkV4GprMemSpec, mkV4GprSpec, matchGprList]
    refine Entails.trans (sepConj_elim_left _ F) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_ (sepExists_intro _ w)
    exact sepConj_mono_left _ (pure_intro ⟨Or.inl rfl, rfl⟩)
  · rcases hInv with ⟨rfl, rfl⟩
    v4_vcgen
    subst hArgs0 hStInit
    dsimp only [spec, mkV4GprMemSpec, mkV4GprSpec, matchGprList]
    refine Entails.trans (sepConj_elim_left _ F) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_ (sepExists_intro _ w)
    exact sepConj_mono_left _ (pure_intro ⟨Or.inr rfl, rfl⟩)

end ProofLib.Arm64.Testing.V4.ShallowCookbookTests

