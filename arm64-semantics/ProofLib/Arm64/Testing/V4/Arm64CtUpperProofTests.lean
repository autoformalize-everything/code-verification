/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics

/-!
# AArch64 ProofLib V4 Unified `CtUpperProof`, ABI Bridge, & Multi-Call CT Validation Suite

End-to-end validation suite (`Role::Proof`, `0 TCB`) exercising the upper-layer AArch64 V4
bridges (`ProofLib.Arm64.V4.Arm64Abi`, `ProofLib.Arm64.V4.Arm64CtBridge`) and Core V4 tactics
(`v4_call_with`, `v4_frame`, `v4_origin_rw`, `v4_ct_call`):

1. **Calling-Convention & ABI Bridge Validation (`Arm64Abi`)**: `arm64DefaultCallConvTable`,
   `callConvToCallSig?`, `readCallConvArgs_map_valToAbiVal_eq`, `CallConvPreserved` →
   `CalleeSavedPreservedFor` (including `.fixedX18` for outline atomics), a 2-call `V4Fn` over
   3-origin `Origins` proved via `v4_call_with`/`v4_frame`/`v4_origin_rw` and lifted via
   `Arm64FnLowerSound` + `RegionLift` to `Arm64CcCallOk`/`AbiCallOk`/`FnSpecAt`, and
   `FlatFallback` carve/scoped bridges.
2. **Multi-Call Constant-Time Composition (`Arm64CtBridge` + `v4_ct_call`)**: secret-independent
   `CtCallSummary`/`Arm64CtWitness` composition, traced multi-call WP with `V4CallSpec.ofCtCallSummaryAt`,
   `arm64Ct_compose_two_calls`, `arm64EmitLeak_mem_public_eq`, `FnSpecEffAt`/`CtFnSpecAt` lifts,
   fail-closed `.rawVarTime` (`fdivF64`), and `.ditSafe` (`aese`).
3. **Unified V4 `ct_upper` Functional + CT + Exact Memory-Bound Validation**: kernel-WF branchless
   `ctUpperByteV4Fn` using `CorePureOp.select`, `Op.load .w8`, and `Op.store .w8` proved in one
   unified `LeakModel.traced` derivation with exact 2-byte credit accounting, lifted via
   `Arm64CtWitness.loop` (`2 * chunkLen` in-place + `2 * n` I/O = `4 * n`) to `CtFnSpecAt`.
4. **Unified Whole-Binary `ElfConstantTime` + `ElfRunsTo` (`memAccessBytes = 4 * n`) Bridge**:
   direct instantiation of `elfConstantTime_and_memExact_of_v4_traced`, `elfConstantTime_of_v4_traced`,
   and `elfConstantTime_and_memBound_of_v4_traced` against `CtUpperConstantTimeStmt` and
   `CtUpperLinearBoundsStmt`.
-/

namespace ProofLib.Arm64.Testing.V4

set_option autoImplicit false

open AtomSep AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4

/-- ASCII lowercase-to-uppercase byte transform matching `ProofLib/Testing/Effects/Specs.lean`. -/
@[expose] public def asciiUpperByte (b : BitVec 8) : BitVec 8 :=
  if 0x61#8 ≤ b ∧ b ≤ 0x7a#8 then b - 0x20#8 else b

/-- Public view exposing everything in `ProcessInputs` except `stdin` byte contents. -/
@[expose] public def publicStdinLenView (i : AsmCore.Process.ProcessInputs) :
    List (List (BitVec 8)) × List (List (BitVec 8)) × List (BitVec 8) ×
    List (String × List (BitVec 8)) × List String × AsmCore.Process.ProcessInit × Nat :=
  (i.argv, i.envp, i.execfn, i.files, i.dirs, i.init, i.stdin.length)

/-- Constant-time statement matching `ProofLib.Testing.Effects.CtUpperConstantTimeStmt`. -/
@[expose] public def CtUpperConstantTimeStmt (elfBytes : List (BitVec 8)) : Prop :=
  _root_.Arm64.Process.ElfConstantTime elfBytes
    (fun inputs => inputs.Valid)
    publicStdinLenView

/-- Exact linear memory-access statement matching `ProofLib.Testing.Effects.CtUpperLinearBoundsStmt`. -/
@[expose] public def CtUpperLinearBoundsStmt (elfBytes : List (BitVec 8)) : Prop :=
  _root_.Arm64.Process.ElfRunsTo elfBytes
    (fun inputs => inputs.Valid)
    (fun inputs out =>
      out.exitCode = 0#64 ∧
      out.signal = none ∧
      out.stdout = inputs.stdin.map asciiUpperByte ∧
      out.stderr = [] ∧
      out.fs.entries = (AsmCore.Process.initFsState inputs).entries)
    (fun _ _ => False)
    _root_.Arm64.Program.pureMem
    (fun inputs _ tr =>
      AsmCore.memAccessBytes tr = 4 * inputs.stdin.length)

private abbrev L : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep

private theorem sepConj_mono_l {P1 P2 : SepProp} (Q : SepProp) (h : P1 ⊢ P2) :
    (P1 ∗ Q) ⊢ (P2 ∗ Q) :=
  L.sepConj_mono_left Q h

private theorem memAccessBytes_read1_write1 (a b : BitVec 64) :
    AsmCore.memAccessBytes
      ([AsmCore.Effect.memRead a 1, AsmCore.Effect.memWrite b 1] : List _root_.Arm64.Effect) = 2 := by
  rw [memAccessBytes_cons, memAccessBytes_memRead, memAccessBytes_memWrite]

private theorem sum_replicate_two (n : Nat) : (List.replicate n 2).sum = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih]; omega

private theorem peel_dit_blockEntry (blk : BlockId) (P : SepProp) :
    (AtomSep.ditOwn .discarded true ∗ P) ⊢
      (arm64V4Arch.emitLeak .traced (.blockEntry blk) ∗ AtomSep.ditOwn .discarded true ∗ P) := by
  have hDup : AtomSep.ditOwn .discarded true ⊢
      (AtomSep.ditOwn .discarded true ∗ AtomSep.ditOwn .discarded true) :=
    AtomSep.Entails.of_eq (AtomSep.pers_dup (AtomSep.ditOwn .discarded true))
  have hBlk : AtomSep.ditOwn .discarded true ⊢ arm64V4Arch.emitLeak .traced (.blockEntry blk) :=
    arm64EmitLeak_traced_of_ditOwn (.blockEntry blk) rfl rfl
  refine AtomSep.Entails.trans (sepConj_mono_l P hDup) ?_
  refine AtomSep.Entails.trans ?_ (sepConj_mono_l _ hBlk)
  sep_perm

private theorem write_wand_close {addr : BitVec 64} {st : MemState} {s : Slice} {b : BitVec 8}
    {R : SepProp} :
    (((∀ₛ newBs : Bytes, ⌜newBs.length = 1⌝ -∗
          AtomSep.ptsTo addr .full newBs -∗ Shallow.interp (st.writeSlice s newBs)) ∗ R) ∗
      AtomSep.ptsTo addr .full [b]) ⊢
    (Shallow.interp (st.writeSlice s [b]) ∗ R) := by
  have hSpec :
      (∀ₛ newBs : Bytes, ⌜newBs.length = 1⌝ -∗
          AtomSep.ptsTo addr .full newBs -∗ Shallow.interp (st.writeSlice s newBs)) ⊢
      (AtomSep.ptsTo addr .full [b] -∗ Shallow.interp (st.writeSlice s [b])) := by
    refine L.entails_trans (L.sepForallT_elim _ [b]) ?_
    have h1 : (AtomSep.emp ∗
        (⌜([b] : Bytes).length = 1⌝ -∗
          AtomSep.ptsTo addr .full [b] -∗ Shallow.interp (st.writeSlice s [b]))) ⊢
        (AtomSep.ptsTo addr .full [b] -∗ Shallow.interp (st.writeSlice s [b])) := by
      refine AtomSep.Entails.trans ?_
        (L.sepImp_mp_symm ⌜([b] : Bytes).length = 1⌝
          (AtomSep.ptsTo addr .full [b] -∗ Shallow.interp (st.writeSlice s [b])))
      exact sepConj_mono_l _ (L.pure_intro rfl)
    rw [AtomSep.emp_sepConj] at h1
    exact h1
  refine AtomSep.Entails.trans (sepConj_mono_l _ (sepConj_mono_l _ hSpec)) ?_
  have hPerm :
      (((AtomSep.ptsTo addr .full [b] -∗ Shallow.interp (st.writeSlice s [b])) ∗ R) ∗
        AtomSep.ptsTo addr .full [b]) ⊢
      ((AtomSep.ptsTo addr .full [b] ∗
          (AtomSep.ptsTo addr .full [b] -∗ Shallow.interp (st.writeSlice s [b]))) ∗ R) := by
    sep_perm
  exact AtomSep.Entails.trans hPerm (sepConj_mono_l R (L.sepImp_mp_symm _ _))

/-! ## 1. Calling-Convention & ABI Bridge Validation (`Arm64Abi`) -/

public theorem test_callConvToCallSig_all_default_profiles (stackNeed : Nat) :
    arm64DefaultCallConvTable.lookup ccIdAapcs64Default = some aapcs64Default ∧
    arm64DefaultCallConvTable.lookup ccIdAapcs64Sret = some (aapcs64Sret 2) ∧
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic1 = some (outlineAtomicCallConv 1) ∧
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic2 = some (outlineAtomicCallConv 2) ∧
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic3 = some (outlineAtomicCallConv 3) ∧
    arm64DefaultCallConvTable.lookup ccIdCustomKernel2Ptr = some customKernel2PtrCallConv ∧
    arm64DefaultCallConvTable.lookup ccIdCustomKernel3Ptr = some customKernel3PtrCallConv ∧
    arm64DefaultCallConvTable.lookup ccIdCustomSimd3Ptr = some customSimd3PtrCallConv ∧
    arm64DefaultCallConvTable.lookup ccIdCustomSimdCore = some customSimdCoreCallConv ∧
    callConvToCallSig? aapcs64Default stackNeed .sysv = some (CallSig.c 2 1 stackNeed .sysv) ∧
    callConvToCallSig? (aapcs64Sret 2) stackNeed .sysv =
      some (aapcs64SretCallSig 2 stackNeed .sysv) ∧
    callConvToCallSig? (outlineAtomicCallConv 1) stackNeed .fixedX18 =
      some (CallSig.c 1 1 stackNeed .fixedX18) ∧
    callConvToCallSig? (outlineAtomicCallConv 2) stackNeed .fixedX18 =
      some (CallSig.c 2 1 stackNeed .fixedX18) ∧
    callConvToCallSig? (outlineAtomicCallConv 3) stackNeed .fixedX18 =
      some (CallSig.c 3 1 stackNeed .fixedX18) ∧
    callConvToCallSig? customKernel2PtrCallConv stackNeed .sysv =
      some (CallSig.c 2 0 stackNeed .sysv) ∧
    callConvToCallSig? customKernel3PtrCallConv stackNeed .sysv =
      some (CallSig.c 3 0 stackNeed .sysv) ∧
    callConvToCallSig? customSimd3PtrCallConv stackNeed .sysv =
      some (CallSig.c 3 0 stackNeed .sysv) ∧
    callConvToCallSig? customSimdCoreCallConv stackNeed .sysv =
      some (customSimdCoreCallSig stackNeed .sysv) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp

public theorem test_readCallConvArgs_and_rets_bridge (rb rb' : MachineRegs) (stackNeed : Nat) :
    (readCallConvArgs aapcs64Default rb).map valToAbiVal =
      (CallSig.c 2 1 stackNeed .sysv).readArgs rb ∧
    (readCallConvRets aapcs64Default rb').map valToAbiVal =
      (CallSig.c 2 1 stackNeed .sysv).readRets rb' ∧
    (readCallConvArgs (outlineAtomicCallConv 2) rb).map valToAbiVal =
      (CallSig.c 2 1 stackNeed .fixedX18).readArgs rb ∧
    (readCallConvArgs customSimdCoreCallConv rb).map valToAbiVal =
      (customSimdCoreCallSig stackNeed .sysv).readArgs rb ∧
    (readCallConvRets customSimdCoreCallConv rb').map valToAbiVal =
      (customSimdCoreCallSig stackNeed .sysv).readRets rb' :=
  ⟨readCallConvArgs_map_valToAbiVal_eq (callConvToCallSig?_aapcs64Default stackNeed .sysv) rb,
   readCallConvRets_map_valToAbiVal_eq (callConvToCallSig?_aapcs64Default stackNeed .sysv) rb',
   readCallConvArgs_map_valToAbiVal_eq (callConvToCallSig?_outlineAtomic2 stackNeed .fixedX18) rb,
   readCallConvArgs_map_valToAbiVal_eq (callConvToCallSig?_customSimdCore stackNeed .sysv) rb,
   readCallConvRets_map_valToAbiVal_eq (callConvToCallSig?_customSimdCore stackNeed .sysv) rb'⟩

public theorem test_callConvPreserved_to_calleeSavedFor (rb rb' : MachineRegs) :
    (CallConvPreserved aapcs64Default rb rb' → CalleeSavedPreserved rb rb') ∧
    (CallConvPreserved (aapcs64Sret 2) rb rb' → CalleeSavedPreserved rb rb') ∧
    (CallConvPreserved (outlineAtomicCallConv 1) rb rb' →
      CalleeSavedPreservedFor .fixedX18 rb rb') ∧
    (CallConvPreserved (outlineAtomicCallConv 2) rb rb' →
      CalleeSavedPreservedFor .fixedX18 rb rb') ∧
    (CallConvPreserved (outlineAtomicCallConv 3) rb rb' →
      CalleeSavedPreservedFor .fixedX18 rb rb') ∧
    (CallConvPreserved customKernel2PtrCallConv rb rb' → CalleeSavedPreserved rb rb') ∧
    (CallConvPreserved customKernel3PtrCallConv rb rb' → CalleeSavedPreserved rb rb') ∧
    (CallConvPreserved customSimd3PtrCallConv rb rb' → CalleeSavedPreserved rb rb') ∧
    (CallConvPreserved customSimdCoreCallConv rb rb' → CalleeSavedPreserved rb rb') :=
  ⟨calleeSavedPreserved_of_aapcs64Default,
   calleeSavedPreserved_of_aapcs64Sret 2 0,
   calleeSavedPreservedFor_of_outlineAtomicCallConv 1 .fixedX18,
   calleeSavedPreservedFor_of_outlineAtomicCallConv 2 .fixedX18,
   calleeSavedPreservedFor_of_outlineAtomicCallConv 3 .fixedX18,
   calleeSavedPreserved_of_customKernel2PtrCallConv,
   calleeSavedPreserved_of_customKernel3PtrCallConv,
   calleeSavedPreserved_of_customSimd3PtrCallConv,
   calleeSavedPreserved_of_customSimdCoreCallConv⟩

public def symStep1 : SymId := 101
public def symStep2 : SymId := 102

/-- Two-call V4 function: calls `symStep1(inPtr, outPtr)` then `symStep2(r1, outPtr)`. -/
public def twoCallV4Fn : V4Fn where
  cc := ccIdAapcs64Default
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64, .int .w64]
    ops := [.call symStep1 ccIdAapcs64Default [1, 0], .call symStep2 ccIdAapcs64Default [0, 1]]
    term := .ret [0]
  }]

public theorem test_twoCallV4Fn_wf :
    twoCallV4Fn.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true := by
  decide

public def step1Summary (out1 : Bytes) (ret1 : BitVec 64) :
    CallSummary AsmCore.RegWidth where
  params := [false, true]
  pre := fun _ _ ins => ins.length = 2
  post := fun _ _ _ rets outs fresh =>
    rets = [.int .w64 ret1] ∧ outs = [[], out1] ∧ fresh = []

public def step2Summary (out2 : Bytes) (ret2 : BitVec 64) :
    CallSummary AsmCore.RegWidth where
  params := [false, true]
  pre := fun args _ ins => args.length = 2 ∧ ins.length = 2
  post := fun _ _ _ rets outs fresh =>
    rets = [.int .w64 ret2] ∧ outs = [[], out2] ∧ fresh = []

/-- 3-origin initial `MemState`: origin 0 = RO input, origin 1 = MUT scratch, origin 2 = frame. -/
public def threeOriginState (inBase mutBase frameBase : BitVec 64)
    (inBs mutBs frameBs : Bytes) : MemState where
  origins := [
    some ⟨.immut .discarded, ⟨inBase, inBs.length⟩⟩,
    some ⟨.mut, ⟨mutBase, mutBs.length⟩⟩,
    some ⟨.mut, ⟨frameBase, frameBs.length⟩⟩
  ]
  bytes := fun | 0 => inBs | 1 => mutBs | 2 => frameBs | _ => []

public def sliceIn (n : Nat) : Slice := ⟨0, 0, n⟩
public def sliceMut (n : Nat) : Slice := ⟨1, 0, n⟩
public def sliceFrame (n : Nat) : Slice := ⟨2, 0, n⟩

private theorem threeOrigin_wellSized (inBase mutBase frameBase : BitVec 64)
    (inBs mutBs frameBs : Bytes) :
    (threeOriginState inBase mutBase frameBase inBs mutBs frameBs).WellSized := by
  intro i o hi
  match i with
  | 0 | 1 | 2 => cases hi; rfl
  | _ + 3 => cases hi

public theorem test_threeOrigin_untouched_frame_rfl
    (inBase mutBase frameBase : BitVec 64) (inBs mutBs frameBs out1 out2 : Bytes) :
    let st0 := threeOriginState inBase mutBase frameBase inBs mutBs frameBs
    let σ := [sliceIn inBs.length, sliceMut mutBs.length]
    let st1 := st0.applyCall [false, true] σ [[], out1] [] []
    let st2 := st1.applyCall [false, true] σ [[], out2] [] []
    st2.readOrigin 2 = frameBs ∧ st2.readOrigin 0 = inBs ∧
      st2.readSlice (sliceFrame frameBs.length) = frameBs := by
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [threeOriginState, sliceIn, sliceMut, sliceFrame, MemState.readSlice,
    MemState.applyCall, MemState.applyFresh, MemState.applyConsumed, MemState.applyWrites,
    MemState.writeSlice, MemState.writeOrigin]
  simp

public theorem test_twoCallV4Fn_wp_erased
    (symAddr : SymId → BitVec 64) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop)
    (inBase mutBase frameBase ret1 ret2 : BitVec 64)
    (inBs mutBs frameBs out1 out2 : Bytes)
    (hOut1Len : out1.length = mutBs.length) (hOut2Len : out2.length = mutBs.length)
    (hNoWrap : mutBase.toNat + mutBs.length ≤ 2 ^ 64) (F : SepProp) :
    let st0 := threeOriginState inBase mutBase frameBase inBs mutBs frameBs
    let σ := [sliceIn inBs.length, sliceMut mutBs.length]
    let S1 := step1Summary out1 ret1
    let S2 := step2Summary out2 ret2
    let st1 := st0.applyCall S1.params σ [[], out1] [] []
    let st2 := st1.applyCall S2.params σ [[], out2] [] []
    let spec1 := V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default S1 st0 σ
    let spec2 := V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default S2 st1 σ
    let envCtx := ((Arm64EnvCtx.empty symAddr).withCall symStep1 ccIdAapcs64Default spec1).withCall
      symStep2 ccIdAapcs64Default spec2
    (Shallow.interp st0 ∗ F) ⊢
      wpFn arm64V4Arch .erased envCtx cfg twoCallV4Fn ab
        (fun rets => ⌜rets = [.int .w64 ret2] ∧ st2.readSlice (sliceMut mutBs.length) = out2 ∧
          st2.readOrigin 2 = frameBs⌝ ∗ Shallow.interp st2 ∗ F)
        (fun _ => AtomSep.pure False) onExit
        [.int .w64 inBase, .int .w64 mutBase] := by
  intro st0 σ S1 S2 st1 st2 spec1 spec2 envCtx
  have hCall1 : arm64V4Arch.hasCall envCtx symStep1 ccIdAapcs64Default spec1 :=
    Arm64EnvCtx.withCall_hasCall_prev (Arm64EnvCtx.withCall_hasCall_self _ _ _ _)
  have hCall2 : arm64V4Arch.hasCall envCtx symStep2 ccIdAapcs64Default spec2 :=
    Arm64EnvCtx.withCall_hasCall_self _ _ _ _
  have hMutW0 : Writable st0.origins (sliceMut mutBs.length) :=
    ⟨⟨.mut, ⟨mutBase, mutBs.length⟩⟩, rfl, rfl, hNoWrap, by simp [sliceMut]⟩
  have hDisj01 : (sliceIn inBs.length).disjoint (sliceMut mutBs.length) :=
    Slice.disjoint_of_origin_ne (by simp [sliceIn, sliceMut])
  have hInst1 : InstOk st0 S1 σ := InstOk.of_params2_immut_mut rfl rfl hMutW0 hDisj01
  have hInst2 : InstOk st1 S2 σ :=
    InstOk.of_origins_eq rfl (InstOk.of_params2_immut_mut rfl rfl hMutW0 hDisj01)
  have hRead2 : st2.readSlice (sliceMut mutBs.length) = out2 := by
    change (st1.writeSlice (sliceMut mutBs.length) out2).readSlice (sliceMut mutBs.length) = out2
    apply readSlice_writeSlice_eq st1 (by simpa [sliceMut] using hOut2Len)
    have hLen1 : (st1.bytes 1).length = mutBs.length := by
      change (spliceBytes mutBs 0 mutBs.length out1).length = mutBs.length
      simp [spliceBytes, hOut1Len]
    simp [sliceMut, hLen1]
  have hFrame2 : st2.readOrigin 2 = frameBs := rfl
  apply L.sepForallT_intro; intro fuel
  cases fuel with
  | zero => exact L.affine_elim _
  | succ fuel =>
    change (Shallow.interp st0 ∗ F) ⊢
      (AtomSep.emp ∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit
        [.call symStep1 ccIdAapcs64Default [1, 0], .call symStep2 ccIdAapcs64Default [0, 1]]
        [.int .w64 mutBase, .int .w64 inBase]
        fun env' => wpTerm arm64V4Arch .erased envCtx 0 _ _ _ (.ret [0]) env')
    rw [AtomSep.emp_sepConj]
    change arm64V4Arch.logic.Entails _ _
    v4_call_with hCall1 with F
    · dsimp only [spec1, V4CallSpec.ofShallowSummaryAt]
      exact L.sepConj_mono_left F (L.pure_sepConj_intro_left ⟨hInst1, rfl⟩ (L.entails_refl _))
    · intro rets1
      dsimp only [spec1, V4CallSpec.ofShallowSummaryAt]
      change L.Entails (L.sepConj (L.sepExistsT _) F) _
      rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro outs1
      change L.Entails (L.sepConj (L.sepExistsT _) F) _
      rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro fresh1
      change L.Entails (L.sepConj (L.sepConj (L.pure _) _) F) _
      rw [L.sepConj_assoc]; apply L.pure_sepConj_elim_left
      rintro ⟨rfl, rfl, rfl⟩
      change arm64V4Arch.logic.Entails _ _
      v4_call_with hCall2 with F
      · dsimp only [spec2, V4CallSpec.ofShallowSummaryAt]
        exact L.sepConj_mono_left F (L.pure_sepConj_intro_left ⟨hInst2, ⟨rfl, rfl⟩⟩ (L.entails_refl _))
      · intro rets2
        dsimp only [spec2, V4CallSpec.ofShallowSummaryAt]
        change L.Entails (L.sepConj (L.sepExistsT _) F) _
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro outs2
        change L.Entails (L.sepConj (L.sepExistsT _) F) _
        rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro fresh2
        change L.Entails (L.sepConj (L.sepConj (L.pure _) _) F) _
        rw [L.sepConj_assoc]; apply L.pure_sepConj_elim_left
        rintro ⟨rfl, rfl, rfl⟩
        change (Shallow.interp st2 ∗ F) ⊢
          (⌜[Val.int .w64 ret2] = [Val.int .w64 ret2] ∧ st2.readSlice (sliceMut mutBs.length) = out2 ∧
            st2.readOrigin 2 = frameBs⌝ ∗ Shallow.interp st2 ∗ F)
        v4_origin_rw
        exact L.pure_sepConj_intro_left ⟨trivial, hRead2, hFrame2⟩ (by v4_frame)

public theorem test_twoCallV4Fn_lift_to_abiCallOk_and_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {symAddr : SymId → BitVec 64} {cfg : Arm64CallCfg} {stackNeed : Nat}
    (inBase mutBase frameBase ret1 ret2 : BitVec 64)
    (inBs mutBs frameBs out1 out2 : Bytes)
    (hOut1Len : out1.length = mutBs.length) (hOut2Len : out2.length = mutBs.length)
    (hNoWrap : mutBase.toNat + mutBs.length ≤ 2 ^ 64)
    (hLower : Arm64FnLowerSound entry ctx
      (((Arm64EnvCtx.empty symAddr).withCall symStep1 ccIdAapcs64Default
          (V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default (step1Summary out1 ret1)
            (threeOriginState inBase mutBase frameBase inBs mutBs frameBs)
            [sliceIn inBs.length, sliceMut mutBs.length])).withCall
        symStep2 ccIdAapcs64Default
          (V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default (step2Summary out2 ret2)
            ((threeOriginState inBase mutBase frameBase inBs mutBs frameBs).applyCall
              [false, true] [sliceIn inBs.length, sliceMut mutBs.length] [[], out1] [] [])
            [sliceIn inBs.length, sliceMut mutBs.length]))
      cfg aapcs64Default stackNeed twoCallV4Fn) :
    let st0 := threeOriginState inBase mutBase frameBase inBs mutBs frameBs
    let σ := [sliceIn inBs.length, sliceMut mutBs.length]
    let st2 := (st0.applyCall [false, true] σ [[], out1] [] []).applyCall [false, true] σ [[], out2] [] []
    let fnSpec : V4CallSpec SepProp :=
      { cc := ccIdAapcs64Default
        pre := fun args => ⌜args = [.int .w64 inBase, .int .w64 mutBase]⌝ ∗ Shallow.interp st0
        post := fun _ rets =>
          ⌜rets = [.int .w64 ret2] ∧ st2.readSlice (sliceMut mutBs.length) = out2 ∧
            st2.readOrigin 2 = frameBs⌝ ∗ Shallow.interp st2 }
    Arm64CcCallOk onExit entry ctx aapcs64Default stackNeed fnSpec ∧
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec aapcs64Default stackNeed fnSpec) .sysv ∧
    (ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 1 stackNeed .sysv) fnSpec)) := by
  intro st0 σ st2 fnSpec
  let st1 := st0.applyCall [false, true] σ [[], out1] [] []
  let spec1 := V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default (step1Summary out1 ret1) st0 σ
  let spec2 := V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default (step2Summary out2 ret2) st1 σ
  let envCtx := ((Arm64EnvCtx.empty symAddr).withCall symStep1 ccIdAapcs64Default spec1).withCall
    symStep2 ccIdAapcs64Default spec2
  have hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      fnSpec.pre args ⊢ wpFn arm64V4Arch .erased envCtx cfg twoCallV4Fn ab
        (fnSpec.post args) (fnSpec.post args) (fun out _ => onExit out) args := by
    intro args ab
    dsimp only [fnSpec]
    apply L.pure_sepConj_elim_left; intro hArgs; subst hArgs
    have hBase := test_twoCallV4Fn_wp_erased symAddr cfg ab (fun out _ => onExit out)
      inBase mutBase frameBase ret1 ret2 inBs mutBs frameBs out1 out2
      hOut1Len hOut2Len hNoWrap AtomSep.emp
    dsimp only at hBase; rw [AtomSep.sepConj_emp] at hBase
    refine L.entails_trans hBase ?_
    exact wpFn_mono arm64V4Arch .erased envCtx cfg twoCallV4Fn ab
      (fun _ => by rw [AtomSep.sepConj_emp]; exact L.entails_refl _)
      (fun _ => L.pure_elim (fun h => h.elim)) (fun _ _ h => h) _
  exact ⟨arm64CcCallOk_of_wpFn hLower hWp,
    abiCallOk_of_wpFn (fun _ _ => calleeSavedPreserved_of_aapcs64Default) hLower hWp,
    fnSpecAt_of_wpFn (callConvToCallSig?_aapcs64Default stackNeed .sysv)
      (fun _ _ => calleeSavedPreserved_of_aapcs64Default) hLower hWp⟩

public def retZeroV4Fn : V4Fn where
  cc := ccIdAapcs64Default
  entry := 0
  allocas := []
  blocks := [{ params := [.int .w64, .int .w64], ops := [.pure (.const .w64 0#64) []], term := .ret [0] }]

public theorem test_retZeroV4Fn_regionLift_abiCallOk_and_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {stackNeed : Nat}
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg aapcs64Default stackNeed retZeroV4Fn) :
    let emptyMem : MemState := ⟨[], fun _ => []⟩
    let callSpec : V4CallSpec SepProp :=
      { cc := ccIdAapcs64Default
        pre := fun args => ⌜args.length = 2⌝ ∗ Shallow.interp emptyMem
        post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Shallow.interp emptyMem }
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec aapcs64Default stackNeed callSpec) .sysv ∧
    (ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 1 stackNeed .sysv) callSpec)) := by
  intro emptyMem callSpec
  let rv : RegionView := { entry := 0, bodyBlocks := [0], exits := [] }
  let pre : List Val → WorldState Unit → Prop := fun args w => args.length = 2 ∧ w.mem = emptyMem
  have hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : WorldState Unit, ⌜pre args w⌝ ∗ interpWorld (L := L) ShallowState.unit w := by
    intro args
    apply L.pure_sepConj_elim_left; intro hLen
    refine L.entails_trans ?_ (L.sepExistsT_intro _ ⟨emptyMem, ()⟩)
    apply L.pure_sepConj_intro_left ⟨hLen, rfl⟩
    dsimp only [interpWorld, ShallowState.unit]; rw [L.sepConj_emp]; exact L.entails_refl _
  have hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLift arm64V4Arch .erased envCtx cfg retZeroV4Fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        (ShallowState.unit (Prop_ := SepProp)) rv pre (fun _ _ _ => False) := by
    intro args ab
    refine regionLift_single_block (blk := retZeroV4Fn.blocks[0]) rfl ?_
    intro fuel _ w F ⟨_, hMem⟩ _
    change (interpWorld (L := L) ShallowState.unit w ∗ F) ⊢
      (AtomSep.emp ∗ (⌜[Val.int .w64 0#64] = [Val.int .w64 0#64]⌝ ∗ Shallow.interp emptyMem))
    rw [AtomSep.emp_sepConj]; dsimp only [interpWorld, ShallowState.unit]
    rw [hMem, L.sepConj_emp]
    exact L.pure_sepConj_intro_left rfl (L.sepConj_elim_left _ _)
  exact ⟨abiCallOk_of_regionLift rfl rfl (fun _ _ => calleeSavedPreserved_of_aapcs64Default)
      hLower hPre hLift,
    fnSpecAt_of_regionLift rfl rfl (callConvToCallSig?_aapcs64Default stackNeed .sysv)
      (fun _ _ => calleeSavedPreserved_of_aapcs64Default) hLower hPre hLift⟩

public theorem test_retZeroV4Fn_flatFallback_carve_and_scoped
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop)
    (st : MemState) (s : FlatSlab) (off n : Nat) (h : off + n ≤ s.len)
    (oid : OriginId) (o : Origin)
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.base.toNat + (st.bytes oid).length ≤ 2 ^ 64)
    (F : SepProp) (entryArgs : List Val) :
    ((Shallow.interp st ∗ s.interp ∗ F) ⊢
      wpFn arm64V4Arch .erased envCtx cfg retZeroV4Fn ab
        (fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗
          Shallow.interp (st.alloc ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
            (s.carve off n h).2.1.toBytes).1 ∗
          ((s.carve off n h).1.interp ∗ (s.carve off n h).2.2.interp) ∗ F)
        (fun _ => AtomSep.pure False) onExit entryArgs) ∧
    ((Shallow.interp st ∗ F) ⊢
      wpFn arm64V4Arch .erased envCtx cfg retZeroV4Fn ab
        (fun rets => ∃ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ (⌜rets = [.int .w64 0#64]⌝ ∗ F))
        (fun rets => ∃ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ (⌜rets = [.int .w64 0#64]⌝ ∗ F))
        onExit entryArgs) := by
  constructor
  · apply arm64WpFn_of_flatFallback_carve h; dsimp only
    apply L.sepForallT_intro; intro fuel
    cases fuel with
    | zero => exact L.affine_elim _
    | succ fuel =>
      change _ ⊢ (AtomSep.emp ∗ _); rw [AtomSep.emp_sepConj]
      change _ ⊢ (⌜[Val.int .w64 0#64] = [Val.int .w64 0#64]⌝ ∗ _)
      exact L.pure_sepConj_intro_left rfl (L.entails_refl _)
  · apply arm64WpFn_of_flatFallback_scoped ho hmut hnw
    apply L.sepForallT_intro; intro fuel
    cases fuel with
    | zero => exact L.affine_elim _
    | succ fuel =>
      change _ ⊢ (AtomSep.emp ∗ _); rw [AtomSep.emp_sepConj]
      change _ ⊢ (∃ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
        s'.interp ∗ Shallow.interp (st.free oid) ∗
        (⌜[Val.int .w64 0#64] = [Val.int .w64 0#64]⌝ ∗ F))
      refine L.entails_trans ?_
        (L.sepExistsT_intro _ (FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw))
      apply L.pure_sepConj_intro_left rfl
      exact L.sepConj_mono_right _ (L.sepConj_mono_right _
        (L.pure_sepConj_intro_left rfl (L.entails_refl _)))

/-! ## 2. Multi-Call Constant-Time Composition (`Arm64CtBridge` + `v4_ct_call`) -/

public structure TwoStepPub where
  srcAddr : BitVec 64
  dstAddr : BitVec 64
  len : Nat
  deriving DecidableEq, Repr

public structure TwoStepSec where
  inBs : Bytes
  out1 : Bytes
  out2 : Bytes
  ret1 : BitVec 64
  ret2 : BitVec 64

public def step1Ct : CtCallSummary TwoStepPub TwoStepSec AsmCore.RegWidth where
  ctDelta := fun pub =>
    [AsmCore.Effect.memRead pub.srcAddr 1, AsmCore.Effect.memWrite pub.dstAddr 1]
  summary := fun pub sec =>
    { params := [false, true], pre := fun _ _ ins => ins.length = 2
      post := fun _ _ _ rets outs fresh =>
        rets = [.int .w64 sec.ret1] ∧ outs = [[], sec.out1] ∧ fresh = []
      consumed := []
      ctDelta := some
        [AsmCore.Effect.memRead pub.srcAddr 1, AsmCore.Effect.memWrite pub.dstAddr 1] }
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun pub =>
    ⟨[AsmCore.Effect.memRead pub.srcAddr 1, AsmCore.Effect.memWrite pub.dstAddr 1], rfl⟩

public def step2Ct : CtCallSummary TwoStepPub TwoStepSec AsmCore.RegWidth where
  ctDelta := fun pub =>
    [AsmCore.Effect.memRead pub.dstAddr 1, AsmCore.Effect.memWrite pub.dstAddr 1]
  summary := fun pub sec =>
    { params := [false, true], pre := fun args _ ins => args.length = 2 ∧ ins.length = 2
      post := fun _ _ _ rets outs fresh =>
        rets = [.int .w64 sec.ret2] ∧ outs = [[], sec.out2] ∧ fresh = []
      consumed := []
      ctDelta := some
        [AsmCore.Effect.memRead pub.dstAddr 1, AsmCore.Effect.memWrite pub.dstAddr 1] }
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun pub =>
    ⟨[AsmCore.Effect.memRead pub.dstAddr 1, AsmCore.Effect.memWrite pub.dstAddr 1], rfl⟩

public def wStep1 : Arm64CtWitness TwoStepPub TwoStepSec := Arm64CtWitness.ofSummary step1Ct
public def wStep2 : Arm64CtWitness TwoStepPub TwoStepSec := Arm64CtWitness.ofSummary step2Ct
public def wTwoStep : Arm64CtWitness TwoStepPub TwoStepSec := wStep1.seq wStep2

public theorem test_arm64CtWitness_seq_sound_and_cost (pub : TwoStepPub)
    (sec₁ sec₂ : TwoStepSec) :
    wTwoStep.memCost pub = 4 ∧
    AsmCore.ctTraceEquiv (wTwoStep.summary.ctDelta pub) (wTwoStep.summary.ctDelta pub) ∧
    AsmCore.ctTraceEquiv
      (step1Ct.ctDelta pub ++ step2Ct.ctDelta pub)
      (step1Ct.ctDelta pub ++ step2Ct.ctDelta pub) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [wTwoStep, wStep1, wStep2, Arm64CtWitness.seq, Arm64CtWitness.ofSummary,
      step1Ct, step2Ct]
    rw [memAccessBytes_read1_write1, memAccessBytes_read1_write1]
  · exact wTwoStep.noninterference pub sec₁ sec₂ _ _
      (wTwoStep.summary.ctDelta_eq pub sec₁) (wTwoStep.summary.ctDelta_eq pub sec₂)
  · have h1a := step1Ct.ctDelta_eq pub sec₁
    have h1b := step1Ct.ctDelta_eq pub sec₂
    have h2a := step2Ct.ctDelta_eq pub sec₁
    have h2b := step2Ct.ctDelta_eq pub sec₂
    v4_ct_call [step1Ct, step2Ct]

public theorem test_twoCallV4Fn_wp_traced_and_compose
    (symAddr : SymId → BitVec 64) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop)
    (pub : TwoStepPub) (sec : TwoStepSec)
    (frameBase : BitVec 64) (mutBs frameBs : Bytes) (ct0 : List _root_.Arm64.Effect)
    (hMutLen : mutBs.length = pub.len) (hOut1Len : sec.out1.length = pub.len)
    (hNoWrap : pub.dstAddr.toNat + pub.len ≤ 2 ^ 64) :
    let st0 := threeOriginState pub.srcAddr pub.dstAddr frameBase sec.inBs mutBs frameBs
    let σ := [sliceIn pub.len, sliceMut pub.len]
    let st1 := st0.applyCall (step1Ct.summary pub sec).params σ [[], sec.out1] [] []
    let st2 := st1.applyCall (step2Ct.summary pub sec).params σ [[], sec.out2] [] []
    let spec1 := V4CallSpec.ofCtCallSummaryAt ccIdAapcs64Default step1Ct pub sec st0 σ ct0 2 true
    let spec2 := V4CallSpec.ofCtCallSummaryAt ccIdAapcs64Default step2Ct pub sec st1 σ
      (ct0 ++ step1Ct.ctDelta pub) 2 true
    let envCtx := ((Arm64EnvCtx.empty symAddr).withCall symStep1 ccIdAapcs64Default spec1).withCall
      symStep2 ccIdAapcs64Default spec2
    (Shallow.interp st0 ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true ∗
      AtomSep.memCredits 4) ⊢
      wpFn arm64V4Arch .traced envCtx cfg twoCallV4Fn ab
        (fun rets => ⌜rets = [.int .w64 sec.ret2] ∧ st2.readOrigin 2 = frameBs⌝ ∗
          Shallow.interp st2 ∗
          AtomSep.ctTraceOwn (ct0 ++ step1Ct.ctDelta pub ++ step2Ct.ctDelta pub) ∗
          AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 4)
        (fun _ => AtomSep.pure False) onExit
        [.int .w64 pub.srcAddr, .int .w64 pub.dstAddr] := by
  intro st0 σ st1 st2 spec1 spec2 envCtx
  have hCall1 : arm64V4Arch.hasCall envCtx symStep1 ccIdAapcs64Default spec1 :=
    Arm64EnvCtx.withCall_hasCall_prev (Arm64EnvCtx.withCall_hasCall_self _ _ _ _)
  have hCall2 : arm64V4Arch.hasCall envCtx symStep2 ccIdAapcs64Default spec2 :=
    Arm64EnvCtx.withCall_hasCall_self _ _ _ _
  have hMutW0 : Writable st0.origins (sliceMut pub.len) :=
    ⟨⟨.mut, ⟨pub.dstAddr, mutBs.length⟩⟩, rfl, rfl,
      by dsimp only [Extent.NoWrap]; rw [hMutLen]; exact hNoWrap, by simp [sliceMut, hMutLen]⟩
  have hDisj01 : (sliceIn pub.len).disjoint (sliceMut pub.len) :=
    Slice.disjoint_of_origin_ne (by simp [sliceIn, sliceMut])
  have hWs0 : st0.WellSized :=
    threeOrigin_wellSized pub.srcAddr pub.dstAddr frameBase sec.inBs mutBs frameBs
  have hWs1 : st1.WellSized := by
    intro i o hi
    match i with
    | 0 | 2 => cases hi; rfl
    | 1 => cases hi; change (spliceBytes mutBs 0 pub.len sec.out1).length = mutBs.length
           simp [spliceBytes, hMutLen, hOut1Len]
    | _ + 3 => cases hi
  have hInst1 : InstOk st0 (step1Ct.summary pub sec) σ :=
    InstOk.of_params2_immut_mut rfl rfl hMutW0 hDisj01
  have hInst2 : InstOk st1 (step2Ct.summary pub sec) σ :=
    InstOk.of_origins_eq rfl (InstOk.of_params2_immut_mut rfl rfl hMutW0 hDisj01)
  have hFrame2 : st2.readOrigin 2 = frameBs := rfl
  apply L.sepForallT_intro; intro fuel
  cases fuel with
  | zero => exact L.affine_elim _
  | succ fuel =>
    change _ ⊢ (arm64V4Arch.emitLeak .traced (.blockEntry 0) ∗
      wpOps arm64V4Arch .traced envCtx cfg ab onExit
        [.call symStep1 ccIdAapcs64Default [1, 0], .call symStep2 ccIdAapcs64Default [0, 1]]
        [.int .w64 pub.dstAddr, .int .w64 pub.srcAddr]
        fun env' => wpTerm arm64V4Arch .traced envCtx 0 _ _ _ (.ret [0]) env')
    rw [AtomSep.memCredits_add 2 2]
    have hPeel :
        (Shallow.interp st0 ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true ∗
          (AtomSep.memCredits 2 ∗ AtomSep.memCredits 2)) ⊢
        (arm64V4Arch.emitLeak .traced (.blockEntry 0) ∗
          (Shallow.interp st0 ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true ∗
            AtomSep.memCredits 2 ∗ AtomSep.memCredits 2)) := by
      have h1 :
          (Shallow.interp st0 ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.ditOwn .discarded true ∗
            (AtomSep.memCredits 2 ∗ AtomSep.memCredits 2)) ⊢
          (AtomSep.ditOwn .discarded true ∗
            (Shallow.interp st0 ∗ AtomSep.ctTraceOwn ct0 ∗ AtomSep.memCredits 2 ∗ AtomSep.memCredits 2)) := by
        sep_perm
      refine AtomSep.Entails.trans h1 (AtomSep.Entails.trans (peel_dit_blockEntry 0 _) ?_)
      sep_perm
    refine AtomSep.Entails.trans hPeel (L.sepConj_mono_right _ ?_)
    change arm64V4Arch.logic.Entails _ _
    v4_call_with hCall1 with (AtomSep.memCredits 2)
    · dsimp only [spec1, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
        V4CallSpec.withArm64CtMemExact, V4CallSpec.withArm64Ct]
      have hP1 : Shallow.interp st0 ⊢
          (⌜InstOk st0 (step1Ct.summary pub sec) σ ∧ st0.WellSized ∧
            (step1Ct.summary pub sec).pre [.int .w64 pub.srcAddr, .int .w64 pub.dstAddr]
              (ctSliceExtents st0.origins σ) (σ.map st0.readSlice)⌝ ∗ Shallow.interp st0) :=
        L.pure_sepConj_intro_left ⟨hInst1, hWs0, rfl⟩ (L.entails_refl _)
      refine AtomSep.Entails.trans (sepConj_mono_l _ hP1) ?_
      change _ ⊢ (_ ∗ _); sep_perm
    · intro rets1
      dsimp only [spec1, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
        V4CallSpec.withArm64CtMemExact, V4CallSpec.withArm64Ct]
      change L.Entails (L.sepConj (L.sepConj (L.sepConj (L.sepExistsT _) _) _) _) _
      repeat rw [L.sepExistsT_sepConj_left]
      apply L.sepExistsT_elim; intro outs1
      change L.Entails (L.sepConj (L.sepConj (L.sepConj (L.sepExistsT _) _) _) _) _
      repeat rw [L.sepExistsT_sepConj_left]
      apply L.sepExistsT_elim; intro fresh1
      change L.Entails (L.sepConj (L.sepConj (L.sepConj (L.sepConj (L.pure _) _) _) _) _) _
      repeat rw [L.sepConj_assoc]
      apply L.pure_sepConj_elim_left; rintro ⟨rfl, rfl, rfl⟩
      change arm64V4Arch.logic.Entails _ _
      v4_call_with hCall2 with (AtomSep.memSpent 2)
      · dsimp only [spec2, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
          V4CallSpec.withArm64CtMemExact, V4CallSpec.withArm64Ct]
        have hP2 : Shallow.interp st1 ⊢
            (⌜InstOk st1 (step2Ct.summary pub sec) σ ∧ st1.WellSized ∧
              (step2Ct.summary pub sec).pre [.int .w64 sec.ret1, .int .w64 pub.dstAddr]
                (ctSliceExtents st1.origins σ) (σ.map st1.readSlice)⌝ ∗ Shallow.interp st1) :=
          L.pure_sepConj_intro_left ⟨hInst2, hWs1, ⟨rfl, rfl⟩⟩ (L.entails_refl _)
        refine AtomSep.Entails.trans (sepConj_mono_l _ hP2) ?_
        change (_ ∗ (AtomSep.memSpent 2 ∗
          ((AtomSep.ctTraceOwn (ct0 ++ step1Ct.ctDelta pub) ∗ AtomSep.ditOwn .discarded true) ∗
            AtomSep.memCredits 2))) ⊢ (_ ∗ _)
        dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, envGet]
        sep_perm
      · intro rets2
        dsimp only [spec2, V4CallSpec.ofCtCallSummaryAt, V4CallSpec.withArm64CtMemMode,
          V4CallSpec.withArm64CtMemExact, V4CallSpec.withArm64Ct]
        change L.Entails (L.sepConj (L.sepConj (L.sepConj (L.sepExistsT _) _) _) _) _
        repeat rw [L.sepExistsT_sepConj_left]
        apply L.sepExistsT_elim; intro outs2
        change L.Entails (L.sepConj (L.sepConj (L.sepConj (L.sepExistsT _) _) _) _) _
        repeat rw [L.sepExistsT_sepConj_left]
        apply L.sepExistsT_elim; intro fresh2
        change L.Entails (L.sepConj (L.sepConj (L.sepConj (L.sepConj (L.pure _) _) _) _) _) _
        repeat rw [L.sepConj_assoc]
        apply L.pure_sepConj_elim_left; rintro ⟨rfl, rfl, rfl⟩
        change _ ⊢
          (⌜[Val.int .w64 sec.ret2] = [Val.int .w64 sec.ret2] ∧ st2.readOrigin 2 = frameBs⌝ ∗
            Shallow.interp st2 ∗
            AtomSep.ctTraceOwn (ct0 ++ step1Ct.ctDelta pub ++ step2Ct.ctDelta pub) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 4)
        rw [AtomSep.memSpent_add 2 2]
        v4_origin_rw
        apply L.pure_sepConj_intro_left ⟨trivial, hFrame2⟩
        change (Shallow.interp st2 ∗ AtomSep.memSpent 2 ∗
          (AtomSep.ctTraceOwn (ct0 ++ step1Ct.ctDelta pub ++ step2Ct.ctDelta pub) ∗
            AtomSep.ditOwn .discarded true) ∗ AtomSep.memSpent 2) ⊢ _
        sep_perm

public theorem test_arm64Ct_compose_two_calls_and_public_mem_eq
    (pub : TwoStepPub) (secA secB : TwoStepSec)
    (frameBase : BitVec 64) (mutBsA mutBsB frameBsA frameBsB : Bytes)
    (hMutA : mutBsA.length = pub.len) (hMutB : mutBsB.length = pub.len)
    (hInA : secA.inBs.length = pub.len) (hInB : secB.inBs.length = pub.len)
    (hFrameLen : frameBsA.length = frameBsB.length)
    (hNoWrap : pub.dstAddr.toNat + pub.len ≤ 2 ^ 64) (hPos : 1 ≤ pub.len)
    (pref₁ pref₂ : List _root_.Arm64.Effect) (hPref : AsmCore.ctTraceEquiv pref₁ pref₂) :
    let stA := threeOriginState pub.srcAddr pub.dstAddr frameBase secA.inBs mutBsA frameBsA
    let stB := threeOriginState pub.srcAddr pub.dstAddr frameBase secB.inBs mutBsB frameBsB
    let σ := [sliceIn pub.len, sliceMut pub.len]
    let stA2 := (stA.applyCall (step1Ct.summary pub secA).params σ [[], secA.out1] [] []).applyCall
      (step2Ct.summary pub secA).params σ [[], secA.out2] [] []
    let stB2 := (stB.applyCall (step1Ct.summary pub secB).params σ [[], secB.out1] [] []).applyCall
      (step2Ct.summary pub secB).params σ [[], secB.out2] [] []
    (Shallow.CtCallStep stA2 stB2
        (pref₁ ++ step1Ct.ctDelta pub) (pref₂ ++ step1Ct.ctDelta pub)
        (step2Ct.ctDelta pub) (step2Ct.ctDelta pub) ∧
      AsmCore.ctTraceEquiv
        (pref₁ ++ (step1Ct.ctDelta pub ++ step2Ct.ctDelta pub))
        (pref₂ ++ (step1Ct.ctDelta pub ++ step2Ct.ctDelta pub)) ∧
      AtomSep.memCredits (2 + 2) = (AtomSep.memCredits 2 ∗ AtomSep.memCredits 2)) ∧
    (arm64V4Arch.emitLeak .traced (.memRead pub.dstAddr .w8) =
        arm64V4Arch.emitLeak .traced (.memRead pub.dstAddr .w8) ∧
      arm64V4Arch.emitLeak .traced (.memWrite pub.dstAddr .w8) =
        arm64V4Arch.emitLeak .traced (.memWrite pub.dstAddr .w8)) := by
  intro stA stB σ stA2 stB2
  have hLay : PublicLayout stA.origins stB.origins := by
    intro i o1 o2 h1 h2
    match i with
    | 0 => cases h1; cases h2; simp [hInA, hInB]
    | 1 => cases h1; cases h2; simp [hMutA, hMutB]
    | 2 => cases h1; cases h2; simp [hFrameLen]
    | _ + 3 => cases h1
  have hMutWA : Writable stA.origins (sliceMut pub.len) :=
    ⟨⟨.mut, ⟨pub.dstAddr, mutBsA.length⟩⟩, rfl, rfl,
      by dsimp only [Extent.NoWrap]; rw [hMutA]; exact hNoWrap, by simp [sliceMut, hMutA]⟩
  have hMutWB : Writable stB.origins (sliceMut pub.len) :=
    ⟨⟨.mut, ⟨pub.dstAddr, mutBsB.length⟩⟩, rfl, rfl,
      by dsimp only [Extent.NoWrap]; rw [hMutB]; exact hNoWrap, by simp [sliceMut, hMutB]⟩
  have hDisj01 : (sliceIn pub.len).disjoint (sliceMut pub.len) :=
    Slice.disjoint_of_origin_ne (by simp [sliceIn, sliceMut])
  have hInst1A : InstOk stA (step1Ct.summary pub secA) σ :=
    InstOk.of_params2_immut_mut rfl rfl hMutWA hDisj01
  have hInst1B : InstOk stB (step1Ct.summary pub secB) σ :=
    InstOk.of_params2_immut_mut rfl rfl hMutWB hDisj01
  have hInst2A := InstOk.of_origins_eq (st₂ := stA.applyCall [false, true] σ [[], secA.out1] [] [])
    rfl (InstOk.of_params2_immut_mut (S := step2Ct.summary pub secA) rfl rfl hMutWA hDisj01)
  have hInst2B := InstOk.of_origins_eq (st₂ := stB.applyCall [false, true] σ [[], secB.out1] [] [])
    rfl (InstOk.of_params2_immut_mut (S := step2Ct.summary pub secB) rfl rfl hMutWB hDisj01)
  have hResA : Resolves stA.origins pub.dstAddr 1 ⟨1, 0, 1⟩ :=
    ⟨rfl, ⟨.mut, ⟨pub.dstAddr, mutBsA.length⟩⟩, rfl,
      by dsimp only [Extent.NoWrap]; rw [hMutA]; exact hNoWrap, by simp [hMutA, hPos], by simp⟩
  have hResB : Resolves stB.origins pub.dstAddr 1 ⟨1, 0, 1⟩ :=
    ⟨rfl, ⟨.mut, ⟨pub.dstAddr, mutBsB.length⟩⟩, rfl,
      by dsimp only [Extent.NoWrap]; rw [hMutB]; exact hNoWrap, by simp [hMutB, hPos], by simp⟩
  exact ⟨arm64Ct_compose_two_calls step1Ct step2Ct pub secA secB pub secA secB
      hLay rfl σ hInst1A hInst1B [[], secA.out1] [[], secB.out1] [] [] rfl
      σ hInst2A hInst2B [[], secA.out2] [[], secB.out2] [] [] rfl
      hPref rfl rfl rfl rfl 2 2,
    arm64EmitLeak_mem_public_eq hLay hResA hResB⟩

public theorem test_fdivF64_failClosed_and_aese_ditSafe
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop)
    (args : List VarId) (env : List Val) (k : List Val → SepProp)
    {s s' : _root_.Arm64.State} {effs : List (AsmCore.Effect AsmCore.RegWidth)}
    (hStepAese : arm64RawStep cfg (.aes .AESE 0#5 1#5) s s' effs) :
    arm64V4Arch.emitLeak .traced (.rawVarTime Arm64RawId.fdivF64.toRawId) = AtomSep.pure False ∧
    arm64V4Arch.emitLeak .erased (.rawVarTime Arm64RawId.fdivF64.toRawId) = AtomSep.emp ∧
    (wpOp arm64V4Arch .traced envCtx cfg ab onExit
        (.isaRaw Arm64RawId.fdivF64.toRawId args) env k ⊢ AtomSep.pure False) ∧
    (rawTiming? arm64RawTable Arm64RawId.aese.toRawId = some .ditSafe ∧
      AsmCore.ctTrace? effs = some effs) :=
  ⟨arm64V4Arch_emitLeak_traced_rawVarTime _, arm64V4Arch_emitLeak_erased _,
   wpOp_isaRaw_varTime_failClosed arm64V4Arch envCtx cfg ab onExit
     Arm64RawId.fdivF64.toRawId .pureDet [.v128] args env k
     (by rw [arm64V4Arch_rawTable]; rfl)
     (by rw [arm64V4Arch_emitLeak_traced_rawVarTime]; exact L.entails_refl _),
   rawTiming?_aese,
   arm64IslandSpec_ditSafe_ctTrace? (r := Arm64RawId.aese.toRawId)
     (inLocs := [Arm64Loc.v0, Arm64Loc.v1]) (outLocs := [Arm64Loc.v0])
     rfl hStepAese rawTiming?_aese⟩

/-! ## 3. Unified V4 `ct_upper` Functional + CT + Exact Memory-Bound Validation -/

/-- Branchless V4 IR implementation of single-byte in-place ASCII uppercase using
    `CorePureOp.select (.int .w8)`, `Op.load .w8`, and `Op.store .w8` (zero secret branches). -/
public def ctUpperByteV4Fn : V4Fn where
  cc := ccIdAapcs64Default
  entry := 0
  allocas := []
  blocks := [{
    params := [.int .w64, .int .w64]
    ops := [
      .pure (.bin .add .w64) [1, 0],
      .load .w8 0,
      .pure (.const .w8 0x61#8) [],
      .pure (.cmp .ule .w8) [0, 1],
      .pure (.const .w8 0x7a#8) [],
      .pure (.cmp .ule .w8) [3, 0],
      .pure .boolAnd [2, 0],
      .pure (.const .w8 0x20#8) [],
      .pure (.bin .sub .w8) [6, 0],
      .pure (.select (.int .w8)) [2, 0, 7],
      .store .w8 9 0
    ]
    term := .ret [9]
  }]

public theorem test_ctUpperByteV4Fn_wf :
    ctUpperByteV4Fn.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true := by
  decide

private theorem ctUpperByte_select_eq (b : BitVec 8) :
    (if (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)) then b - 0x20#8 else b) =
      asciiUpperByte b := by
  unfold asciiUpperByte
  by_cases h1 : 0x61#8 ≤ b
  · by_cases h2 : b ≤ 0x7a#8 <;> simp [h1, h2]
  · simp [h1]

public structure CtUpperBytePub where
  bufBase : BitVec 64
  bufLen : Nat
  idx : Nat
  deriving DecidableEq, Repr

public structure CtUpperByteSec where
  bufBs : Bytes
  frameBs : Bytes

public def ctUpperByteSummary :
    CtCallSummary CtUpperBytePub CtUpperByteSec AsmCore.RegWidth where
  ctDelta := fun pub =>
    let addr := pub.bufBase + BitVec.ofNat 64 pub.idx
    [AsmCore.Effect.memRead addr 1, AsmCore.Effect.memWrite addr 1]
  summary := fun pub _sec =>
    let addr := pub.bufBase + BitVec.ofNat 64 pub.idx
    { params := [true]
      pre := fun args _ ins =>
        args = [.int .w64 pub.bufBase, .int .w64 (BitVec.ofNat 64 pub.idx)] ∧
        ∃ b : BitVec 8, ins = [[b]]
      post := fun _ _ ins rets outs fresh =>
        rets = [.int .w64 addr] ∧ (∃ b : BitVec 8, ins = [[b]] ∧ outs = [[asciiUpperByte b]]) ∧
        fresh = []
      consumed := []
      ctDelta := some [AsmCore.Effect.memRead addr 1, AsmCore.Effect.memWrite addr 1] }
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun pub =>
    let addr := pub.bufBase + BitVec.ofNat 64 pub.idx
    ⟨[AsmCore.Effect.memRead addr 1, AsmCore.Effect.memWrite addr 1], rfl⟩

public def ctUpperByteWitness : Arm64CtWitness CtUpperBytePub CtUpperByteSec :=
  Arm64CtWitness.ofSummary ctUpperByteSummary

public structure CtUpperChunkPub where
  bufBase : BitVec 64
  chunkLen : Nat
  deriving DecidableEq, Repr

public def ctUpperChunkWitness : Arm64CtWitness CtUpperChunkPub CtUpperByteSec :=
  Arm64CtWitness.loop (fun pub => pub.chunkLen) fun i =>
    ctUpperByteWitness.reparam
      (fun pub => { bufBase := pub.bufBase, bufLen := pub.chunkLen, idx := i }) id

public theorem test_ctUpperChunkWitness_exact_2n_and_4n_total (pub : CtUpperChunkPub) :
    ctUpperChunkWitness.memCost pub = 2 * pub.chunkLen ∧
    AsmCore.memAccessBytes (ctUpperChunkWitness.summary.ctDelta pub) = 2 * pub.chunkLen ∧
    ctUpperChunkWitness.memCost pub + pub.chunkLen + pub.chunkLen = 4 * pub.chunkLen := by
  have hMap : ((List.range pub.chunkLen).map fun i =>
      AsmCore.memAccessBytes
        ([AsmCore.Effect.memRead (pub.bufBase + BitVec.ofNat 64 i) 1,
          AsmCore.Effect.memWrite (pub.bufBase + BitVec.ofNat 64 i) 1] :
          List _root_.Arm64.Effect)) = List.replicate pub.chunkLen 2 := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_map, List.getElem_replicate]
    exact memAccessBytes_read1_write1 _ _
  have hCost : ctUpperChunkWitness.memCost pub = 2 * pub.chunkLen := by
    dsimp only [ctUpperChunkWitness, Arm64CtWitness.loop, Arm64CtWitness.reparam,
      ctUpperByteWitness, Arm64CtWitness.ofSummary, ctUpperByteSummary]
    rw [hMap, sum_replicate_two]
  have hBytes : AsmCore.memAccessBytes (ctUpperChunkWitness.summary.ctDelta pub) =
      2 * pub.chunkLen := by
    dsimp only [ctUpperChunkWitness, Arm64CtWitness.loop, Arm64CtWitness.reparam,
      ctUpperByteWitness, Arm64CtWitness.ofSummary, ctUpperByteSummary,
      Shallow.CtCallSummary.loop, Shallow.CtCallSummary.reparam]
    have hFlat : AsmCore.memAccessBytes
        ((List.range pub.chunkLen).flatMap fun i =>
          ([AsmCore.Effect.memRead (pub.bufBase + BitVec.ofNat 64 i) 1,
            AsmCore.Effect.memWrite (pub.bufBase + BitVec.ofNat 64 i) 1] :
            List _root_.Arm64.Effect)) =
        ((List.range pub.chunkLen).map fun i =>
          AsmCore.memAccessBytes
            ([AsmCore.Effect.memRead (pub.bufBase + BitVec.ofNat 64 i) 1,
              AsmCore.Effect.memWrite (pub.bufBase + BitVec.ofNat 64 i) 1] :
              List _root_.Arm64.Effect)).sum := by
      induction (List.range pub.chunkLen) with
      | nil => rfl
      | cons _ _ ih =>
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, memAccessBytes_append]
    rw [hFlat, hMap, sum_replicate_two]
  exact ⟨hCost, hBytes, by omega⟩

private theorem ctUpperByte_pure_steps_eq (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop)
    (b : BitVec 8) (addr bufBase : BitVec 64) (idx : Nat) (k : List Val → SepProp) :
    wpOps arm64V4Arch .traced envCtx cfg ab onExit
      [.pure (.const .w8 0x61#8) [], .pure (.cmp .ule .w8) [0, 1],
       .pure (.const .w8 0x7a#8) [], .pure (.cmp .ule .w8) [3, 0],
       .pure .boolAnd [2, 0], .pure (.const .w8 0x20#8) [],
       .pure (.bin .sub .w8) [6, 0], .pure (.select (.int .w8)) [2, 0, 7]]
      [Val.decodeLE .w8 [b], .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] k =
    k [.int .w8 (asciiUpperByte b), .int .w8 (b - 0x20#8), .int .w8 0x20#8,
       .bool (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)),
       .bool (decide (b ≤ 0x7a#8)), .int .w8 0x7a#8,
       .bool (decide (0x61#8 ≤ b)), .int .w8 0x61#8,
       .int .w8 b, .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] := by
  have hDec : Val.decodeLE .w8 [b] = .int .w8 b := by simp [Val.decodeLE]
  have hSel : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      (.select (.int .w8))
      [.bool (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)),
       .int .w8 (b - 0x20#8), .int .w8 b] = .int .w8 (asciiUpperByte b) := by
    rw [← ctUpperByte_select_eq b]
    cases (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8))
    · exact evalCorePureOp_select_false _ _ _ (.int .w8) rfl
    · exact evalCorePureOp_select_true _ _ _ (.int .w8) rfl
  rw [hDec]; dsimp only [wpOps]
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.const .w8 0x61#8) [] _ _ rfl]
  change wpOp arm64V4Arch .traced envCtx cfg ab onExit (.pure (.cmp .ule .w8) [0, 1]) _ _ = _
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.cmp .ule .w8) [0, 1] _ _ rfl]
  change wpOp arm64V4Arch .traced envCtx cfg ab onExit (.pure (.const .w8 0x7a#8) [])
    [.bool (decide (0x61#8 ≤ b)), .int .w8 0x61#8, .int .w8 b,
     .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] _ = _
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.const .w8 0x7a#8) [] _ _ rfl]
  change wpOp arm64V4Arch .traced envCtx cfg ab onExit (.pure (.cmp .ule .w8) [3, 0]) _ _ = _
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.cmp .ule .w8) [3, 0] _ _ rfl]
  change wpOp arm64V4Arch .traced envCtx cfg ab onExit (.pure .boolAnd [2, 0])
    [.bool (decide (b ≤ 0x7a#8)), .int .w8 0x7a#8, .bool (decide (0x61#8 ≤ b)),
     .int .w8 0x61#8, .int .w8 b,
     .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] _ = _
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit .boolAnd [2, 0] _ _ rfl]
  change wpOp arm64V4Arch .traced envCtx cfg ab onExit (.pure (.const .w8 0x20#8) [])
    [.bool (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)),
     .bool (decide (b ≤ 0x7a#8)), .int .w8 0x7a#8, .bool (decide (0x61#8 ≤ b)),
     .int .w8 0x61#8, .int .w8 b,
     .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] _ = _
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.const .w8 0x20#8) [] _ _ rfl]
  change wpOp arm64V4Arch .traced envCtx cfg ab onExit (.pure (.bin .sub .w8) [6, 0]) _ _ = _
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.bin .sub .w8) [6, 0] _ _ rfl]
  change wpOp arm64V4Arch .traced envCtx cfg ab onExit (.pure (.select (.int .w8)) [2, 0, 7])
    [.int .w8 (b - 0x20#8), .int .w8 0x20#8,
     .bool (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)),
     .bool (decide (b ≤ 0x7a#8)), .int .w8 0x7a#8,
     .bool (decide (0x61#8 ≤ b)), .int .w8 0x61#8, .int .w8 b,
     .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] _ = _
  rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.select (.int .w8)) [2, 0, 7] _ _ rfl]
  change k (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      (.select (.int .w8))
      [.bool (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)),
       .int .w8 (b - 0x20#8), .int .w8 b] :: _) = _
  rw [hSel]

/-- Single unified `LeakModel.traced` proof of `ctUpperByteV4Fn`: functional correctness
    (`st'.readSlice s = [asciiUpperByte b]` + frame `F`), CT cleanliness (`ditOwn .discarded true`),
    and exact 2-byte memory credit accounting (`memCredits 2` → 1 load + 1 store). -/
public theorem test_ctUpperByteV4Fn_unified_traced_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop)
    (st : MemState) (s : Slice) (o : Origin) (b : BitVec 8)
    (bufBase : BitVec 64) (idx : Nat) (F : SepProp)
    (ho : st.origins[s.origin]? = some (some o)) (hmut : o.kind = .mut)
    (hsLen : s.len = 1) (hBase : o.ext.base = bufBase) (hsOff : s.off = idx)
    (hBound : idx + 1 ≤ o.ext.len) (hNoWrap : o.ext.base.toNat + o.ext.len ≤ 2 ^ 64)
    (hws : st.WellSized) (hRead : st.readSlice s = [b]) :
    let addr := bufBase + BitVec.ofNat 64 idx
    let st' := st.writeSlice s [asciiUpperByte b]
    (Shallow.interp st ∗ AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
      wpFn arm64V4Arch .traced envCtx cfg ctUpperByteV4Fn ab
        (fun rets =>
          ⌜rets = [.int .w64 addr] ∧ st'.readSlice s = [asciiUpperByte b]⌝ ∗
          Shallow.interp st' ∗ AtomSep.ditOwn .discarded true ∗ F)
        (fun _ => AtomSep.pure False) onExit
        [.int .w64 bufBase, .int .w64 (BitVec.ofNat 64 idx)] := by
  intro addr st'
  have hW : Writable st.origins s := ⟨o, ho, hmut, hNoWrap, by omega⟩
  have hRes : Resolves st.origins addr 1 s :=
    ⟨hsLen, o, ho, hNoWrap, by omega, by simp [addr, hBase, hsOff]⟩
  have hRead' : st'.readSlice s = [asciiUpperByte b] :=
    readSlice_writeSlice_eq st (by simp [hsLen]) (by have := hws s.origin o ho; omega)
  apply L.sepForallT_intro; intro fuel
  cases fuel with
  | zero => exact L.affine_elim _
  | succ fuel =>
    change _ ⊢ (arm64V4Arch.emitLeak .traced (.blockEntry 0) ∗
      wpOps arm64V4Arch .traced envCtx cfg ab onExit ctUpperByteV4Fn.blocks[0].ops
        [.int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase]
        fun env' => wpTerm arm64V4Arch .traced envCtx 0 _ _ _ (.ret [9]) env')
    have hPeel :
        (Shallow.interp st ∗ AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
        (arm64V4Arch.emitLeak .traced (.blockEntry 0) ∗
          (Shallow.interp st ∗ AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true ∗ F)) := by
      have h1 : (Shallow.interp st ∗ AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
          (AtomSep.ditOwn .discarded true ∗ (Shallow.interp st ∗ AtomSep.memCredits 2 ∗ F)) := by
        sep_perm
      refine AtomSep.Entails.trans h1 (AtomSep.Entails.trans (peel_dit_blockEntry 0 _) ?_)
      sep_perm
    refine AtomSep.Entails.trans hPeel (L.sepConj_mono_right _ ?_)
    let postFn : List Val → SepProp := fun rets =>
      ⌜rets = [.int .w64 addr] ∧ st'.readSlice s = [asciiUpperByte b]⌝ ∗
      Shallow.interp st' ∗ AtomSep.ditOwn .discarded true ∗ F
    let kTerm : List Val → SepProp := fun env' =>
      wpTerm arm64V4Arch .traced envCtx 0
        (wpBlockFuel arm64V4Arch .traced envCtx cfg ctUpperByteV4Fn ab postFn
          (fun _ => AtomSep.pure False) onExit fuel)
        postFn (fun _ => AtomSep.pure False) (.ret [9]) env'
    have hOps : ctUpperByteV4Fn.blocks[0].ops =
        [.pure (.bin .add .w64) [1, 0], .load .w8 0] ++
        ([.pure (.const .w8 0x61#8) [], .pure (.cmp .ule .w8) [0, 1],
          .pure (.const .w8 0x7a#8) [], .pure (.cmp .ule .w8) [3, 0],
          .pure .boolAnd [2, 0], .pure (.const .w8 0x20#8) [],
          .pure (.bin .sub .w8) [6, 0], .pure (.select (.int .w8)) [2, 0, 7]] ++
         [.store .w8 9 0]) := rfl
    rw [hOps]
    have hApp1 := wpOps_append arm64V4Arch .traced envCtx cfg ab onExit
      [.pure (.bin .add .w64) [1, 0], .load .w8 0]
      ([.pure (.const .w8 0x61#8) [], .pure (.cmp .ule .w8) [0, 1],
        .pure (.const .w8 0x7a#8) [], .pure (.cmp .ule .w8) [3, 0],
        .pure .boolAnd [2, 0], .pure (.const .w8 0x20#8) [],
        .pure (.bin .sub .w8) [6, 0], .pure (.select (.int .w8)) [2, 0, 7]] ++
       [.store .w8 9 0])
      [.int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] kTerm
    rw [hApp1]
    dsimp only [wpOps]
    rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit (.bin .add .w64) [1, 0] _ _ rfl]
    have hAddrEv : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
        (.bin .add .w64)
        (envGetList [.int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] [1, 0]) = .int .w64 addr := rfl
    rw [hAddrEv]
    -- 1. Load byte at `addr`, consuming 1st memory credit
    have hFocusR := interp_focus_read (L := L) ho hRes hws; rw [hRead] at hFocusR
    have hPrepLoad :
        (Shallow.interp st ∗ AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
        (arm64V4Arch.emitLeak .traced (.memRead addr .w8) ∗
          (AtomSep.ptsTo addr o.kind.dq [b] ∗
            ((AtomSep.ptsTo addr o.kind.dq [b] -∗ Shallow.interp st) ∗
              AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F))) := by
      have h1 : (Shallow.interp st ∗ AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
          ((AtomSep.ptsTo addr o.kind.dq [b] ∗ (AtomSep.ptsTo addr o.kind.dq [b] -∗ Shallow.interp st)) ∗
            ((arm64V4Arch.emitLeak .traced (.memRead addr .w8) ∗
              AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true) ∗ F)) := by
        refine L.sepConj_mono hFocusR (AtomSep.Entails.trans ?_
          (L.sepConj_mono_left _ (arm64EmitLeak_traced_mem_split addr .w8 1)))
        change (AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
          ((AtomSep.memCredits 2 ∗ AtomSep.ditOwn .discarded true) ∗ F)
        sep_perm
      exact AtomSep.Entails.trans h1 (by sep_perm)
    refine AtomSep.Entails.trans hPrepLoad ?_
    refine wpOp_load_intro arm64V4Arch .traced envCtx cfg ab onExit .w8 0
      [.int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase] _ o.kind.dq [b] rfl ?_
    have hRestore :
        (((AtomSep.ptsTo addr o.kind.dq [b] -∗ Shallow.interp st) ∗
            AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F) ∗
          AtomSep.ptsTo addr o.kind.dq [b]) ⊢
        (Shallow.interp st ∗ AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F) := by
      have hPerm :
          (((AtomSep.ptsTo addr o.kind.dq [b] -∗ Shallow.interp st) ∗
              AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F) ∗
            AtomSep.ptsTo addr o.kind.dq [b]) ⊢
          ((AtomSep.ptsTo addr o.kind.dq [b] ∗
              (AtomSep.ptsTo addr o.kind.dq [b] -∗ Shallow.interp st)) ∗
            (AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F)) := by
        sep_perm
      exact AtomSep.Entails.trans hPerm (sepConj_mono_l _ (L.sepImp_mp_symm _ _))
    refine AtomSep.Entails.trans hRestore ?_
    -- 2. Execute branchless `select` transform (zero leakage, zero credits)
    have hApp2 := wpOps_append arm64V4Arch .traced envCtx cfg ab onExit
      [.pure (.const .w8 0x61#8) [], .pure (.cmp .ule .w8) [0, 1],
       .pure (.const .w8 0x7a#8) [], .pure (.cmp .ule .w8) [3, 0],
       .pure .boolAnd [2, 0], .pure (.const .w8 0x20#8) [],
       .pure (.bin .sub .w8) [6, 0], .pure (.select (.int .w8)) [2, 0, 7]]
      [.store .w8 9 0]
      [Val.decodeLE .w8 [b], .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase]
      kTerm
    rw [hApp2, ctUpperByte_pure_steps_eq]
    dsimp only [wpOps]
    -- 3. Store `asciiUpperByte b` at `addr`, consuming 2nd memory credit
    have hFocusW := interp_focus_write (L := L) hW hRes hws; rw [hRead] at hFocusW
    have hPrepStore :
        (Shallow.interp st ∗ AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
        (arm64V4Arch.emitLeak .traced (.memWrite addr .w8) ∗
          (AtomSep.ptsTo addr .full [b] ∗
            ((∀ₛ newBs : Bytes, ⌜newBs.length = 1⌝ -∗
                AtomSep.ptsTo addr .full newBs -∗ Shallow.interp (st.writeSlice s newBs)) ∗
              AtomSep.ditOwn .discarded true ∗ F))) := by
      have h1 : (Shallow.interp st ∗ AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
          ((AtomSep.ptsTo addr .full [b] ∗
              (∀ₛ newBs : Bytes, ⌜newBs.length = 1⌝ -∗
                AtomSep.ptsTo addr .full newBs -∗ Shallow.interp (st.writeSlice s newBs))) ∗
            ((arm64V4Arch.emitLeak .traced (.memWrite addr .w8) ∗
              AtomSep.memCredits 0 ∗ AtomSep.ditOwn .discarded true) ∗ F)) := by
        refine L.sepConj_mono hFocusW (AtomSep.Entails.trans ?_
          (L.sepConj_mono_left _ (arm64EmitLeak_traced_memWrite_split addr .w8 0)))
        change (AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true ∗ F) ⊢
          ((AtomSep.memCredits 1 ∗ AtomSep.ditOwn .discarded true) ∗ F)
        sep_perm
      refine AtomSep.Entails.trans h1 ?_
      rw [AtomSep.memCredits_zero]; sep_perm
    refine AtomSep.Entails.trans hPrepStore ?_
    refine wpOp_store_intro_full arm64V4Arch .traced envCtx cfg ab onExit .w8 9 0
      [.int .w8 (asciiUpperByte b), .int .w8 (b - 0x20#8), .int .w8 0x20#8,
       .bool (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)),
       .bool (decide (b ≤ 0x7a#8)), .int .w8 0x7a#8,
       .bool (decide (0x61#8 ≤ b)), .int .w8 0x61#8,
       .int .w8 b, .int .w64 addr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 bufBase]
      _ [b] rfl ?_
    have hEnc : Val.encodeLE .w8 (.int .w8 (asciiUpperByte b)) = [asciiUpperByte b] := by
      simp [Val.encodeLE, Val.asInt_int]
    change (((∀ₛ newBs : Bytes, ⌜newBs.length = 1⌝ -∗
              AtomSep.ptsTo addr .full newBs -∗ Shallow.interp (st.writeSlice s newBs)) ∗
            AtomSep.ditOwn .discarded true ∗ F) ∗
          AtomSep.ptsTo addr .full (Val.encodeLE .w8 (.int .w8 (asciiUpperByte b)))) ⊢
        (⌜[Val.int .w64 addr] = [Val.int .w64 addr] ∧ st'.readSlice s = [asciiUpperByte b]⌝ ∗
          Shallow.interp st' ∗ AtomSep.ditOwn .discarded true ∗ F)
    rw [hEnc]
    exact L.pure_sepConj_intro_left ⟨rfl, hRead'⟩ write_wand_close

public theorem test_ctUpperByte_noninterference_and_public_layout
    (pub : CtUpperBytePub) (secA secB : CtUpperByteSec) (frameBase : BitVec 64)
    (hFrameLen : secA.frameBs.length = secB.frameBs.length)
    (hIdx : pub.idx + 1 ≤ pub.bufLen) (hNoWrap : pub.bufBase.toNat + pub.bufLen ≤ 2 ^ 64)
    (bA bB : BitVec 8) :
    let stA : MemState :=
      { origins := [some ⟨.mut, ⟨pub.bufBase, pub.bufLen⟩⟩,
                    some ⟨.mut, ⟨frameBase, secA.frameBs.length⟩⟩]
        bytes := fun | 0 => secA.bufBs | 1 => secA.frameBs | _ => [] }
    let stB : MemState :=
      { origins := [some ⟨.mut, ⟨pub.bufBase, pub.bufLen⟩⟩,
                    some ⟨.mut, ⟨frameBase, secB.frameBs.length⟩⟩]
        bytes := fun | 0 => secB.bufBs | 1 => secB.frameBs | _ => [] }
    let s : Slice := ⟨0, pub.idx, 1⟩
    let addr := pub.bufBase + BitVec.ofNat 64 pub.idx
    let stA' := stA.writeSlice s [asciiUpperByte bA]
    let stB' := stB.writeSlice s [asciiUpperByte bB]
    PublicLayout stA'.origins stB'.origins ∧
    stA'.readOrigin 1 = secA.frameBs ∧
    AsmCore.ctTraceEquiv (ctUpperByteSummary.ctDelta pub) (ctUpperByteSummary.ctDelta pub) ∧
    (arm64V4Arch.emitLeak .traced (.memRead addr .w8) =
        arm64V4Arch.emitLeak .traced (.memRead addr .w8) ∧
      arm64V4Arch.emitLeak .traced (.memWrite addr .w8) =
        arm64V4Arch.emitLeak .traced (.memWrite addr .w8)) ∧
    ctUpperByteWitness.memCost pub = 2 := by
  intro stA stB s addr stA' stB'
  have hLay : PublicLayout stA.origins stB.origins := by
    intro i o1 o2 h1 h2
    match i with
    | 0 => cases h1; cases h2; rfl
    | 1 => cases h1; cases h2; simp [hFrameLen]
    | _ + 2 => cases h1
  have hResA : Resolves stA.origins addr 1 s :=
    ⟨rfl, ⟨.mut, ⟨pub.bufBase, pub.bufLen⟩⟩, rfl, hNoWrap, hIdx, rfl⟩
  have hResB : Resolves stB.origins addr 1 s :=
    ⟨rfl, ⟨.mut, ⟨pub.bufBase, pub.bufLen⟩⟩, rfl, hNoWrap, hIdx, rfl⟩
  refine ⟨PublicLayout.preserve_writeSlice hLay s s _ _, rfl, ?_,
    arm64EmitLeak_mem_public_eq hLay hResA hResB, ?_⟩
  · have hA := ctUpperByteSummary.ctDelta_eq pub secA
    have hB := ctUpperByteSummary.ctDelta_eq pub secB
    v4_ct_call ctUpperByteSummary
  · dsimp only [ctUpperByteWitness, Arm64CtWitness.ofSummary, ctUpperByteSummary]
    exact memAccessBytes_read1_write1 _ _

public theorem test_ctUpperChunk_lift_to_ctFnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64} {stackNeed : Nat}
    {fn : V4Fn} (stOf : CtUpperChunkPub → CtUpperByteSec → MemState)
    (σOf : CtUpperChunkPub → List Slice)
    (hLower : Arm64FnLowerSoundEff ctx envCtx cfg entry (CallSig.c 2 1 stackNeed .sysv) fn)
    (hWp : ∀ (pub : CtUpperChunkPub) (sec : CtUpperByteSec) (ct0 : List _root_.Arm64.Effect)
      (args : List AbiVal) (ab : AllocaId → BitVec 64),
      args.length = (CallSig.c 2 1 stackNeed .sysv).argLocs.length →
      let vspec := V4CallSpec.ofCtCallSummaryAt ccIdAapcs64Default
        ctUpperChunkWitness.summary pub sec (stOf pub sec) (σOf pub)
        ct0 (ctUpperChunkWitness.memCost pub) true
      (ctx ∗ vspec.pre (args.map ctAbiValToV4Val)) ⊢
        wpFn arm64V4Arch .traced envCtx cfg fn ab
          (fun rets => vspec.post (args.map ctAbiValToV4Val)
            ((rets.map ctV4ValToAbiVal).map ctAbiValToV4Val))
          (fun rets => vspec.post (args.map ctAbiValToV4Val)
            ((rets.map ctV4ValToAbiVal).map ctAbiValToV4Val)) onExit
          (args.map ctAbiValToV4Val)) :
    ctx ⊢ CtFnSpecAt onExit entry
      (arm64CtCallSpecOfSummary (CallSig.c 2 1 stackNeed .sysv) ccIdAapcs64Default
        ctUpperChunkWitness.summary stOf σOf ctUpperChunkWitness.memCost true) :=
  ctFnSpecAt_of_ctCallSummary ctUpperChunkWitness.summary stOf σOf
    ctUpperChunkWitness.memCost true hLower hWp

public theorem test_ctFnSpecAt_and_fnSpecEffAt_of_wpFn_traced
    {Pub Sec : Type}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {sig : CallSig} {fn : V4Fn}
    {spec : Pub → Sec → List _root_.Arm64.Effect → List _root_.Arm64.Effect → CallSpec}
    (hSig : ∀ pub sec ct0 ctDelta, (spec pub sec ct0 ctDelta).sig = sig)
    (hLower : Arm64FnLowerSoundEff ctx envCtx cfg entry sig fn)
    (hWp : ∀ pub : Pub, ∃ ctDelta : List _root_.Arm64.Effect,
      ∀ (sec : Sec) (ct0 : List _root_.Arm64.Effect)
        (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length →
        (ctx ∗ (spec pub sec ct0 ctDelta).pre args) ⊢
          wpFn arm64V4Arch .traced envCtx cfg fn ab
            (fun rets => (spec pub sec ct0 ctDelta).post args (rets.map ctV4ValToAbiVal))
            (fun rets => (spec pub sec ct0 ctDelta).post args (rets.map ctV4ValToAbiVal)) onExit
            (args.map ctAbiValToV4Val)) :
    (ctx ⊢ CtFnSpecAt onExit entry spec) ∧
    (∀ pub : Pub, ∃ ctDelta : List _root_.Arm64.Effect, ∀ sec ct0,
      ctx ⊢ FnSpecEffAt onExit entry (spec pub sec ct0 ctDelta)) := by
  refine ⟨ctFnSpecAt_of_wpFn_traced hSig hLower hWp, fun pub => ?_⟩
  rcases hWp pub with ⟨ctDelta, hPub⟩
  refine ⟨ctDelta, fun sec ct0 => ?_⟩
  have hLower' : Arm64FnLowerSoundEff ctx envCtx cfg entry (spec pub sec ct0 ctDelta).sig fn := by
    rwa [hSig pub sec ct0 ctDelta]
  exact fnSpecEffAt_of_wpFn_traced hLower' (fun args ab hLen =>
    hPub sec ct0 args ab (by rwa [hSig pub sec ct0 ctDelta] at hLen))

/-! ## 4. Unified Whole-Binary `ElfConstantTime` + `ElfRunsTo` (`memAccessBytes = 4 * n`) Bridge -/

public theorem test_ctUpper_unified_elfConstantTime_and_linearBounds
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    (hparse : AsmCore.Process.ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs : AsmCore.Process.ProcessInputs, inputs.Valid →
      inputs.init.stackTop.toNat ≤ _root_.Arm64.USER_VA_LIMIT)
    (hload_ex : ∀ inputs : AsmCore.Process.ProcessInputs, inputs.Valid →
      ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ p, ∃ ct : List _root_.Arm64.Effect,
      ∀ inputs s0, inputs.Valid → publicStdinLenView inputs = p →
        img.loadState inputs = .ok s0 →
        (AtomSep.fullStateWorld s0 ∗
          (AtomSep.Effects.ctModeCtx ∗ AtomSep.ctTraceOwn [] ∗ AtomSep.ditOwn .full false ∗
            AtomSep.memBoundCap (4 * inputs.stdin.length) ∗
            AtomSep.memCredits (4 * inputs.stdin.length))) ⊢
          AtomSep.ExecAtEff
            (fun out tr =>
              (out.exitCode = 0#64 ∧ out.signal = none ∧
               out.stdout = inputs.stdin.map asciiUpperByte ∧ out.stderr = [] ∧
               out.fs.entries = (AsmCore.Process.initFsState inputs).entries) ∧
              AsmCore.ctTrace? tr = some ct ∧
              AsmCore.memAccessBytes tr = 4 * inputs.stdin.length)
            img.entry) :
    CtUpperConstantTimeStmt elfBytes ∧ CtUpperLinearBoundsStmt elfBytes :=
  elfConstantTime_and_memExact_of_v4_traced
    (B := fun inputs => 4 * inputs.stdin.length) hparse htop
    (fun i hv => by have hr := hv.2.1.2.2; cases hrl : i.init.rlimits with | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl)
    hload_ex hexec

public theorem test_ctUpper_elfConstantTime_of_v4_traced
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage} {bodyPc : BitVec 64}
    {mid : AsmCore.Process.ProcessInputs → _root_.Arm64.State → SepProp}
    {ctInit : _ → List _root_.Arm64.Effect}
    (hparse : AsmCore.Process.ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs : AsmCore.Process.ProcessInputs, inputs.Valid →
      inputs.init.stackTop.toNat ≤ _root_.Arm64.USER_VA_LIMIT)
    (hload_ex : ∀ inputs : AsmCore.Process.ProcessInputs, inputs.Valid →
      ∃ s0, img.loadState inputs = .ok s0)
    (hPrologue : ∀ p (ct : List _root_.Arm64.Effect)
      (inputs : AsmCore.Process.ProcessInputs) (s0 : _root_.Arm64.State),
      inputs.Valid → publicStdinLenView inputs = p → img.loadState inputs = .ok s0 →
      AtomSep.Effects.ReachesEffAt (fun _ tr => True ∧ AsmCore.ctTrace? tr = some ct)
        img.entry
        (AtomSep.fullStateWorld s0 ∗
          (AtomSep.Effects.ctUnboundedCtx ∗ AtomSep.ctTraceOwn [] ∗ AtomSep.ditOwn .full false))
        bodyPc
        (mid inputs s0 ∗ AtomSep.Effects.ctUnboundedCtx ∗
          AtomSep.ctTraceOwn (ctInit p) ∗ arm64V4Arch.ditInv .traced))
    (hBody : ∀ p, ∃ ct : List _root_.Arm64.Effect,
      ∀ inputs s0, inputs.Valid → publicStdinLenView inputs = p → img.loadState inputs = .ok s0 →
        (mid inputs s0 ∗ AtomSep.Effects.ctUnboundedCtx ∗
          AtomSep.ctTraceOwn (ctInit p) ∗ arm64V4Arch.ditInv .traced) ⊢
          AtomSep.ExecAtEff (fun _ tr => True ∧ AsmCore.ctTrace? tr = some ct) bodyPc) :
    CtUpperConstantTimeStmt elfBytes :=
  elfConstantTime_of_v4_traced hparse htop
    (fun i hv => by have hr := hv.2.1.2.2; cases hrl : i.init.rlimits with | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl)
    hload_ex hPrologue hBody

public theorem test_ctUpper_elfConstantTime_and_memBound_of_v4_traced
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    (hparse : AsmCore.Process.ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs : AsmCore.Process.ProcessInputs, inputs.Valid →
      inputs.init.stackTop.toNat ≤ _root_.Arm64.USER_VA_LIMIT)
    (hload_ex : ∀ inputs : AsmCore.Process.ProcessInputs, inputs.Valid →
      ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ p, ∃ ct : List _root_.Arm64.Effect,
      ∀ inputs s0, inputs.Valid → publicStdinLenView inputs = p → img.loadState inputs = .ok s0 →
        (AtomSep.fullStateWorld s0 ∗
          (AtomSep.Effects.ctModeCtx ∗ AtomSep.ctTraceOwn [] ∗ AtomSep.ditOwn .full false ∗
            AtomSep.memBoundCap (4 * inputs.stdin.length) ∗
            AtomSep.memCredits (4 * inputs.stdin.length))) ⊢
          AtomSep.ExecAtEff
            (fun out tr =>
              (out.exitCode = 0#64 ∧ out.signal = none ∧
               out.stdout = inputs.stdin.map asciiUpperByte ∧ out.stderr = [] ∧
               out.fs.entries = (AsmCore.Process.initFsState inputs).entries) ∧
              AsmCore.ctTrace? tr = some ct ∧
              AsmCore.memAccessBytes tr ≤ 4 * inputs.stdin.length)
            img.entry) :
    CtUpperConstantTimeStmt elfBytes ∧
    _root_.Arm64.Process.ElfRunsTo elfBytes
      (fun inputs => inputs.Valid)
      (fun inputs out =>
        out.exitCode = 0#64 ∧ out.signal = none ∧
        out.stdout = inputs.stdin.map asciiUpperByte ∧ out.stderr = [] ∧
        out.fs.entries = (AsmCore.Process.initFsState inputs).entries)
      (fun _ _ => False) _root_.Arm64.Program.pureMem
      (fun inputs _ tr => AsmCore.memAccessBytes tr ≤ 4 * inputs.stdin.length) :=
  elfConstantTime_and_memBound_of_v4_traced
    (B := fun inputs => 4 * inputs.stdin.length) hparse htop
    (fun i hv => by have hr := hv.2.1.2.2; cases hrl : i.init.rlimits with | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl)
    hload_ex hexec

end ProofLib.Arm64.Testing.V4
