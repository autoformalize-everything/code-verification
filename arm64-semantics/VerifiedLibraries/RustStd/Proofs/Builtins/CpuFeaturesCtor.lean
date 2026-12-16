/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtorV4

/-!
# `__init_cpu_features_constructor.isra.0` (`VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtor`)

Verifies `init_cpu_features_constructor_isra_0Atom`
(`@[fn_spec "__init_cpu_features_constructor.isra.0"]`), which populates
`__aarch64_cpu_features` (`aarch64_cpu_featuresAtom`) with bit 63 set (`≠ 0#64`), using ProofLib V4
(`CpuFeaturesCtorV4`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Contract for `__init_cpu_features_constructor.isra.0(hwcap_flagged : x0, hwcap2_ptr : x1)`:
    reads `[x1]` (when bit 62 of `x0` is set) and stores a non-zero CPU feature bitmask (bit 63 set)
    into `featAddr` (`__aarch64_cpu_features`). -/
def initCpuFeaturesConstructorSpec (featAddr : BitVec 64) (dqArg : Dfrac)
    (hwcap2 prevFeat : BitVec 64) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ptsToU64 rb.x1 dqArg hwcap2 ∗
    ptsToU64 featAddr .full prevFeat
  post := fun rb _ =>
    ptsToU64 rb.x1 dqArg hwcap2 ∗
    ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal

#derive_abi_frames initCpuFeaturesConstructorSpec

theorem or_bit63_ne_zero (v : BitVec 64) :
    (v ||| 0x8000000000000000#64) ≠ 0#64 := by
  intro h
  have h63 := congrArg (fun x => x.getLsbD 63) h
  simp at h63

theorem ctor_feat_intro (featAddr featVal : BitVec 64) (hne : featVal ≠ 0#64) :
    ptsTo featAddr .full (leBytes64 featVal) ⊢
      ∃ₛ v : BitVec 64, ⌜v ≠ 0#64⌝ ∗ ptsToU64 featAddr .full v := by
  refine Entails.trans ?_
    (sepExists_intro (fun v => ⌜v ≠ 0#64⌝ ∗ ptsToU64 featAddr .full v) featVal)
  dsimp only [ptsToU64]
  exact pure_sepConj_intro_left hne (Entails.refl _)

private def allPureOps : List ProofLib.V4.Op → Bool
  | [] => true
  | .pure _ _ :: rest => allPureOps rest
  | _ => false

private theorem wpOps_allPure_erased
    (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ops : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (P : SepProp)
    (hPure : allPureOps ops = true)
    (hCont : ∀ env' : List ProofLib.V4.Val,
      (∀ i : Nat, ProofLib.V4.envGet env' (i + ops.length) = ProofLib.V4.envGet env i) → P ⊢ k env') :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing env with
  | nil =>
    exact hCont env (fun _ => rfl)
  | cons op rest ih =>
    cases op with
    | pure pop argVars =>
      simp only [allPureOps] at hPure
      refine ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := ProofLib.Arm64.V4.arm64V4Arch) rfl ?_
      refine ih _ hPure ?_
      intro env' hshift
      refine hCont env' (fun i => ?_)
      have h1 := hshift (i + 1)
      have hidx : i + (rest.length + 1) = (i + 1) + rest.length := by omega
      rw [List.length_cons, hidx, h1]
      rfl
    | _ => simp [allPureOps] at hPure

/-- `init_cpu_features_constructor_isra_0Atom` satisfies `initCpuFeaturesConstructorSpec`. -/
theorem init_cpu_features_constructor_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr init_cpu_features_constructor_isra_0Atom.id)
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl)
      (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        dqArg hwcap2 prevFeat) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2 in
  let featAddr := pl.atomAddr aarch64_cpu_featuresAtom.id
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 0 then featAddr else 0#64
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
  }
  have hLower := ctor_lower_l2 (onExit := onExit) pl
    (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl) envCtx
    (Entails.refl _) rfl
  let selfV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 0
    pre := fun args =>
      match args with
      | [Val.int .w64 _, Val.int .w64 ptr] =>
          ptsToU64 ptr dqArg hwcap2 ∗ ptsToU64 featAddr .full prevFeat
      | _ => ⌜False⌝
    post := fun args _ =>
      match args with
      | [Val.int .w64 _, Val.int .w64 ptr] =>
          ptsToU64 ptr dqArg hwcap2 ∗
          ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal
      | _ => ⌜False⌝
  }
  refine abiCallOk_of_v4_noTpidr_noAllocas rfl
    (envCtx := envCtx) (cc := cc2_0) (stackNeed := 64) (flavor := .sysv)
    (fn := ctor_l2) (v4Spec := selfV4)
    (Nat.le_refl 64)
    (fun rb => by
      simp only [initCpuFeaturesConstructorSpec, selfV4, readCallConvArgs, cc2_0]
      exact Entails.refl _)
    (fun rb _ => by
      simp only [initCpuFeaturesConstructorSpec, selfV4, readCallConvArgs, cc2_0]
      exact Entails.refl _)
    hLower ?_
  intro args ab
  dsimp only [wpFnTerm, selfV4]
  have hentry : ctor_l2.entry = 0 := rfl
  rw [hentry]
  split
  · rename_i x0 ptr
    dsimp only [ptsToU64]
    refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap ptr dqArg (leBytes64 hwcap2))
      (shallow_ptsTo_noWrap featAddr .full (leBytes64 prevFeat))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜ptr.toNat + (leBytes64 hwcap2).length ≤ 2 ^ 64⌝ ∗
          ⌜featAddr.toNat + (leBytes64 prevFeat).length ≤ 2 ^ 64⌝ ∗
          (ptsTo ptr dqArg (leBytes64 hwcap2) ∗ ptsTo featAddr .full (leBytes64 prevFeat))) ?_
    refine pure_sepConj_elim_left fun hPtrNw => pure_sepConj_elim_left fun hFeatNw => ?_
    simp only [length_leBytes64] at hPtrNw hFeatNw
    let oPtr : Origin := ⟨.immut dqArg, ⟨ptr, 8⟩⟩
    let oFeat : Origin := ⟨.mut, ⟨featAddr, 8⟩⟩
    let st0 : MemState := memState2 oPtr (leBytes64 hwcap2) oFeat (leBytes64 prevFeat)
    have hWs0 : st0.WellSized := memStateOfEntries_wellSized _ fun i o bs hi => by
      match i with
      | 0 => simp [oPtr] at hi; rcases hi with ⟨rfl, rfl⟩; exact length_leBytes64 hwcap2
      | 1 => simp [oFeat] at hi; rcases hi with ⟨rfl, rfl⟩; exact length_leBytes64 prevFeat
      | _ + 2 => simp at hi
    have hSt0 : (ptsTo ptr dqArg (leBytes64 hwcap2) ∗ ptsTo featAddr .full (leBytes64 prevFeat)) ⊢
        (Shallow.interp (L := arm64V4Arch.logic) st0 ∗ emp) := by
      change (ptsTo ptr dqArg (leBytes64 hwcap2) ∗ ptsTo featAddr .full (leBytes64 prevFeat)) ⊢
        ((ptsTo ptr dqArg (leBytes64 hwcap2) ∗ ptsTo featAddr .full (leBytes64 prevFeat) ∗ emp) ∗ emp)
      exact by sep_perm
    refine Entails.trans hSt0 ?_
    let postFn : List Val → SepProp := fun _ =>
      ptsTo ptr dqArg (leBytes64 hwcap2) ∗
        ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal
    have hBlk4 : ∀ b4args : List Val,
        (Shallow.interp (L := arm64V4Arch.logic) st0 ∗ emp) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } ctor_l2 ab
            postFn postFn (fun out _ => onExit out) 4 b4args := by
      intro b4args
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := ctor_l2.blocks[4]!) (by rfl) ?_
      let ops4 := (ctor_l2.blocks[4]!).ops
      let p0 := ops4.take 3
      let p1 := (ops4.drop 3).take 3
      let p2 := (ops4.drop 6).take 7
      let p3 := (ops4.drop 13).take 4
      let p4 := (ops4.drop 17).take 241
      let p5 := ops4.drop 258
      have hops4 : (ctor_l2.blocks[4]!).ops = p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ p5)))) := by
        dsimp only [p0, p1, p2, p3, p4, p5, ops4]
        have h1 : ops4.take 3 ++ ops4.drop 3 = ops4 := List.take_append_drop 3 ops4
        have h2 : (ops4.drop 3).take 3 ++ (ops4.drop 3).drop 3 = ops4.drop 3 := List.take_append_drop 3 _
        have h3 : (ops4.drop 6).take 7 ++ (ops4.drop 6).drop 7 = ops4.drop 6 := List.take_append_drop 7 _
        have h4 : (ops4.drop 13).take 4 ++ (ops4.drop 13).drop 4 = ops4.drop 13 := List.take_append_drop 4 _
        have h5 : (ops4.drop 17).take 241 ++ (ops4.drop 17).drop 241 = ops4.drop 17 := List.take_append_drop 241 _
        simp only [List.drop_drop] at h2 h3 h4 h5
        rw [h5, h4, h3, h2, h1]
      have hp0_pure : allPureOps p0 = true := by decide +kernel
      have hp2_pure : allPureOps p2 = true := by decide +kernel
      have hp4_pure : allPureOps p4 = true := by decide +kernel
      have hp2_len : p2.length = 7 := by decide +kernel
      have hp4_len : p4.length = 241 := by decide +kernel
      have hp1_eq : p1 =
          [Op.pure (CorePureOp.symAddr 0 0) [],
           Op.pure (CorePureOp.const W.w64 0xfffffffffffff000#64) [],
           Op.pure (CorePureOp.bin BinOp.and W.w64) [1, 0]] := rfl
      have hp3_eq : p3 =
          [Op.pure (CorePureOp.symAddr 0 0) [],
           Op.pure (CorePureOp.const W.w64 0x0000000000000fff#64) [],
           Op.pure (CorePureOp.bin BinOp.and W.w64) [1, 0],
           Op.pure (CorePureOp.bin BinOp.add W.w64) [10, 0]] := rfl
      have hp5_eq : p5 =
          [Op.pure (CorePureOp.const W.w64 0x8000000000000000#64) [],
           Op.pure (CorePureOp.bin BinOp.or W.w64) [1, 0],
           Op.store MemW.w64 243 0] := rfl
      have hofInt0 : BitVec.ofInt 64 0 = 0#64 := rfl
      have hpage : (featAddr &&& 0xfffffffffffff000#64) + (featAddr &&& 0x0000000000000fff#64) =
          featAddr := by
        simpa [Obj.pageOf, Obj.lo12Of] using AtomSep.Pure.pageOf_add_lo12Of featAddr
      rw [hops4]
      rw [wpOps_append (A := arm64V4Arch) (envCtx := envCtx) (cfg := { tlsBase := 0#64 })]
      refine wpOps_allPure_erased _ _ _ _ _ _ _ _ hp0_pure fun e0 _ => ?_
      rw [wpOps_append (A := arm64V4Arch) (envCtx := envCtx) (cfg := { tlsBase := 0#64 })]
      rw [hp1_eq]
      refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl
        (wpOps_pure_erased_step_val (A := arm64V4Arch) rfl
          (wpOps_pure_erased_step_val (A := arm64V4Arch) rfl (wpOps_nil_erased (A := arm64V4Arch) ?_)))
      rw [wpOps_append (A := arm64V4Arch) (envCtx := envCtx) (cfg := { tlsBase := 0#64 })]
      refine wpOps_allPure_erased _ _ _ _ _ _ _ _ hp2_pure fun e2 he2 => ?_
      have he2_7 : envGet e2 7 = Val.int .w64 (featAddr &&& 0xfffffffffffff000#64) := by
        have hs := he2 0
        rw [hp2_len] at hs
        simpa [evalCorePureOp, evalBinOp, argAt, envGetList, envGet, Val.asInt, W.bits,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.map, dite_true, arm64V4Arch, envCtx, beq_self_eq_true, ↓reduceIte, hofInt0, BitVec.add_zero] using hs
      rw [wpOps_append (A := arm64V4Arch) (envCtx := envCtx) (cfg := { tlsBase := 0#64 })]
      rw [hp3_eq]
      refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl
        (wpOps_pure_erased_step_val (A := arm64V4Arch) rfl
          (wpOps_pure_erased_step_val (A := arm64V4Arch) rfl
            (wpOps_pure_erased_step_val (A := arm64V4Arch) rfl (wpOps_nil_erased (A := arm64V4Arch) ?_))))
      rw [wpOps_append (A := arm64V4Arch) (envCtx := envCtx) (cfg := { tlsBase := 0#64 })]
      refine wpOps_allPure_erased _ _ _ _ _ _ _ _ hp4_pure fun e4 he4 => ?_
      have he4_241 : envGet e4 241 = Val.int .w64 featAddr := by
        have hs := he4 0
        rw [hp4_len] at hs
        rw [hs]
        simp only [evalCorePureOp, evalBinOp, argAt, envGetList, envGet, Val.asInt, W.bits,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.map, dite_true, arm64V4Arch, envCtx, beq_self_eq_true, ↓reduceIte, hofInt0, BitVec.add_zero]
        have h7 : (e2[7]?.getD (Val.int W.w64 0#64)) = Val.int .w64 (featAddr &&& 0xfffffffffffff000#64) := he2_7
        rw [h7]
        simp [hpage]
      rw [hp5_eq]
      refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl
        (wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_)
      have haddr : (envGet
          (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { tlsBase := 0#64 })
              (CorePureOp.bin BinOp.or W.w64)
            (envGetList (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { tlsBase := 0#64 })
              (CorePureOp.const W.w64 0x8000000000000000#64) (envGetList e4 []) :: e4) [1, 0]) ::
           evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { tlsBase := 0#64 })
             (CorePureOp.const W.w64 0x8000000000000000#64) (envGetList e4 []) :: e4) 243).as64 =
          oFeat.ext.base + BitVec.ofNat 64 0 := by
        change (envGet e4 241).as64 = featAddr + 0#64
        rw [he4_241, BitVec.add_zero]
      refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oFeat) (off := 0)
        rfl rfl hFeatNw hWs0 haddr (Nat.le_refl 8) ?_
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_erased (A := arm64V4Arch) ?_)
      dsimp only [postFn]
      let storedVal := envGet
          (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { tlsBase := 0#64 })
              (CorePureOp.bin BinOp.or W.w64)
            (envGetList (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { tlsBase := 0#64 })
              (CorePureOp.const W.w64 0x8000000000000000#64) (envGetList e4 []) :: e4) [1, 0]) ::
           evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase { tlsBase := 0#64 })
             (CorePureOp.const W.w64 0x8000000000000000#64) (envGetList e4 []) :: e4) 0
      have hval : Val.encodeLE .w64 storedVal =
          leBytes64 ((envGet e4 0).asInt .w64 ||| 0x8000000000000000#64) := by
        simp only [storedVal, evalCorePureOp, evalBinOp, argAt, envGetList, envGet, Val.asInt, W.bits,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.map, dite_true, Val.encodeLE]
      have hOut0 : (st0.storeVal .w64 ⟨1, 0, 8⟩ storedVal).bytes 0 = leBytes64 hwcap2 := rfl
      have hOut1 : (st0.storeVal .w64 ⟨1, 0, 8⟩ storedVal).bytes 1 =
          leBytes64 ((envGet e4 0).asInt .w64 ||| 0x8000000000000000#64) := by
        simp [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
          st0, memState2, memStateOfEntries, hval]
      change ((ptsTo ptr dqArg ((st0.storeVal .w64 ⟨1, 0, 8⟩ storedVal).bytes 0) ∗
               ptsTo featAddr .full ((st0.storeVal .w64 ⟨1, 0, 8⟩ storedVal).bytes 1) ∗ emp) ∗ emp) ⊢ _
      rw [hOut0, hOut1]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo ptr dqArg (leBytes64 hwcap2) ∗
        ptsTo featAddr .full (leBytes64 ((envGet e4 0).asInt .w64 ||| 0x8000000000000000#64))) ?_
      exact sepConj_mono (Entails.refl _)
        (ctor_feat_intro featAddr ((envGet e4 0).asInt .w64 ||| 0x8000000000000000#64)
          (or_bit63_ne_zero _))
    have hBlk2 : ∀ b2args : List Val,
        (Shallow.interp (L := arm64V4Arch.logic) st0 ∗ emp) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } ctor_l2 ab
            postFn postFn (fun out _ => onExit out) 2 b2args := by
      intro b2args
      wp_erased_enter
      refine wpOps_allPure_erased _ _ _ _ _ _ _ _ (by decide) fun env2 _ => ?_
      refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
      split
      · exact hBlk4 _
      · wp_erased_enter
        refine wpOps_allPure_erased _ _ _ _ _ _ _ _ (by decide) fun env3 _ => ?_
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        exact hBlk4 _
    wp_erased_enter
    refine wpOps_allPure_erased _ _ _ _ _ _ _ _ (by decide +kernel) fun env0 henv0 => ?_
    refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
    split
    · wp_erased_enter
      refine wpOps_allPure_erased _ _ _ _ _ _ _ _ (by decide) fun env5 _ => ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      exact hBlk2 _
    · wp_erased_enter
      have hptr : (envGet (envGetList env0 [5, 4]).reverse 0).as64 = oPtr.ext.base + BitVec.ofNat 64 0 := by
        have hrev : envGetList env0 [5, 4] = [Val.int .w64 x0, Val.int .w64 ptr] := by
          have h5 := henv0 1
          have h4 := henv0 0
          simp only [List.length_cons, List.length_nil] at h5 h4
          simp only [envGetList, List.map, h5, h4]
          rfl
        rw [hrev]; simp [oPtr]
      refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oPtr) (off := 0)
        rfl hPtrNw hWs0 hptr (Nat.le_refl 8) ?_
      refine wpOps_allPure_erased _ _ _ _ _ _ _ _ (by decide +kernel) fun env1 _ => ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      exact hBlk2 _
  · exact pure_elim fun h => False.elim h

@[fn_spec "__init_cpu_features_constructor.isra.0"]
theorem init_cpu_features_constructor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqArg : Dfrac) (hwcap2 prevFeat : BitVec 64)
    (hsym : pl.symAddr "__init_cpu_features_constructor.isra.0" =
      pl.atomAddr init_cpu_features_constructor_isra_0Atom.id) :
    AbiCallOk onExit (pl.symAddr "__init_cpu_features_constructor.isra.0")
      (CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl)
      (initCpuFeaturesConstructorSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        dqArg hwcap2 prevFeat) := by
  rw [hsym]
  exact init_cpu_features_constructor_atom_ok onExit pl dqArg hwcap2 prevFeat

end VerifiedLibraries.RustStd

end
