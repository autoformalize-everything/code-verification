/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Refinement

/-!
# ProofLib V4 WP Operational Semantics Laws & `FnRefines` Algebra (`ProofLib.Core.V4.WP.Algebra`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Purpose**: Completes the operational-semantics metatheory over frozen `ProofLib.Core.V4.WP.Refinement`:
  1. Zero-overhead `LeakModel.erased` reduction equations for every leak-emitting `Op`, `Term`, and
     `wpBlockFuel` step.
  2. Introduction/elimination rules for `Op.assert`, `Op.undef`, `Op.load`/`store`, atomics,
     `Op.storeExcl`, `Op.call`/`callInd`, `Op.syscall`, and `Op.isaRaw` (including fail-closed
     `.varTime` under `.traced`).
  3. Separation-logic framing (`wpOp_frame_l`, `wpOps_frame_l`, `wpTerm_frame_l`,
     `wpBlockFuel_frame_l`, `wpFn_frame_l`) and fuel anti-monotonicity (`wpBlockFuel_anti_mono`).
  4. Full `FnRefines` algebra: persistent `□ctx` elimination/composition (`elim_ctx_emp`,
     `elim_pers`, `trans_split_ctx`, `weaken_ctx_left`/`right`, `add_ditInv`), context-preserving
     block/slice congruence (`of_block_equiv_ctx`, `of_ops_equiv_ctx`, `wpOps_replace_slice`),
     `.erased` CFG block-remapping (`of_block_map_erased_ctx`), and DCE rules.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

open AtomSep
open AtomSep.IPM

/-! ## 1. Private Separation-Logic Plumbing -/

private theorem sepExistsT_frame_l {Prop_ α : Type} (L : IpmLogic Prop_)
    (R : Prop_) (Φ : α → Prop_) :
    L.Entails (L.sepConj R (L.sepExistsT Φ)) (L.sepExistsT fun x => L.sepConj R (Φ x)) := by
  rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
  refine L.sepExistsT_elim fun x => ?_
  rw [L.sepConj_comm]
  exact L.sepExistsT_intro (fun x => L.sepConj R (Φ x)) x

private theorem sepForallT_frame_l {Prop_ α : Type} (L : IpmLogic Prop_)
    (R : Prop_) (Φ : α → Prop_) :
    L.Entails (L.sepConj R (L.sepForallT Φ)) (L.sepForallT fun x => L.sepConj R (Φ x)) :=
  letI : IpmLogic Prop_ := L
  L.sepForallT_intro fun x =>
    IpmLogic.sepConj_mono_right R (L.sepForallT_elim Φ x)

private theorem sepImp_frame_l {Prop_ : Type} (L : IpmLogic Prop_)
    (R P Q : Prop_) :
    L.Entails (L.sepConj R (L.sepImp P Q)) (L.sepImp P (L.sepConj R Q)) := by
  letI : IpmLogic Prop_ := L
  refine L.sepImp_intro ?_
  rw [L.sepConj_assoc]
  exact IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp P Q)

private theorem sepOr_frame_l {Prop_ : Type} (L : IpmLogic Prop_)
    (R P Q : Prop_) :
    L.Entails (L.sepConj R (L.sepOr P Q)) (L.sepOr (L.sepConj R P) (L.sepConj R Q)) := by
  rw [L.sepOr_sepConj_right]
  exact L.entails_refl _

private theorem sepConj_swap_l {Prop_ : Type} (L : IpmLogic Prop_) (R P Q : Prop_) :
    L.sepConj R (L.sepConj P Q) = L.sepConj P (L.sepConj R Q) := by
  rw [← L.sepConj_assoc, L.sepConj_comm R P, L.sepConj_assoc]

theorem pers_sepConj_persistent {Prop_ : Type} (L : IpmLogic Prop_)
    {P Q : Prop_} (hP : L.Persistent P) (hQ : L.Persistent Q) :
    L.Persistent (L.sepConj P Q) := by
  apply L.persistent_of_pers_eq
  rw [L.pers_sepConj, L.pers_eq_self P hP, L.pers_eq_self Q hQ]

theorem pers_emp_persistent {Prop_ : Type} (L : IpmLogic Prop_) :
    L.Persistent L.emp :=
  L.persistent_of_pers_eq L.emp L.pers_emp

private theorem pure_false_sepConj_elim {Prop_ : Type} (L : IpmLogic Prop_) (R Q : Prop_) :
    L.Entails (L.sepConj R (L.pure False)) Q := by
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left False.elim

/-! ## 2. Zero-Trace-Overhead `LeakModel.erased` Reduction Equations -/

theorem wpOp_load_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr : VarId) (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let a := (envGet env addr).as64
    wpOp A .erased envCtx cfg ab onExit (.load w addr) env k =
      L.sepOr
        (L.sepExistsT fun dq : AtomSep.Dfrac =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a dq bs)
                (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env)))))
        (L.sepConj (L.ptsToUninit a w.bytes)
          (L.sepForallT fun bs : List (BitVec 8) =>
            L.sepImp (L.pure (bs.length = w.bytes))
              (L.sepImp (L.ptsTo a .full bs) (k (Val.decodeLE w bs :: env))))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_store_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr val : VarId) (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let a := (envGet env addr).as64
    let v := envGet env val
    wpOp A .erased envCtx cfg ab onExit (.store w addr val) env k =
      L.bupd (L.sepConj (wpWritable L a w.bytes)
        (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_loadAtm_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr : VarId) (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let a := (envGet env addr).as64
    wpOp A .erased envCtx cfg ab onExit (.loadAtm w ord addr) env k =
      L.sepExistsT fun dq : AtomSep.Dfrac =>
        L.sepExistsT fun bs : List (BitVec 8) =>
          L.sepConj (L.pure (bs.length = w.bytes))
            (L.sepConj (L.ptsTo a dq bs)
              (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env)))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_storeAtm_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let a := (envGet env addr).as64
    let v := envGet env val
    wpOp A .erased envCtx cfg ab onExit (.storeAtm w ord addr val) env k =
      L.bupd (L.sepConj (wpWritable L a w.bytes)
        (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_rmwAtm_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (rop : RmwOp) (w : MemW) (ord : AtomOrd) (addr val : VarId)
    (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let a := (envGet env addr).as64
    let v := envGet env val
    wpOp A .erased envCtx cfg ab onExit (.rmwAtm rop w ord addr val) env k =
      L.sepExistsT fun bs : List (BitVec 8) =>
        let old := Val.decodeLE w bs
        let next := evalRmwVal rop w old v
        L.sepConj (L.pure (bs.length = w.bytes))
          (L.sepConj (L.ptsTo a .full bs)
            (L.sepImp (L.ptsTo a .full (Val.encodeLE w next)) (k (old :: env)))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_casAtm_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ordSucc ordFail : AtomOrd) (addr expected desired : VarId)
    (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let a := (envGet env addr).as64
    let exp := envGet env expected
    let des := envGet env desired
    wpOp A .erased envCtx cfg ab onExit (.casAtm w ordSucc ordFail addr expected desired) env k =
      L.sepExistsT fun bs : List (BitVec 8) =>
        let old := Val.decodeLE w bs
        let matched := decide (old = exp)
        let newBs := if matched then Val.encodeLE w des else bs
        L.sepConj (L.pure (bs.length = w.bytes))
          (L.sepConj (L.ptsTo a .full bs)
            (L.sepImp (L.ptsTo a .full newBs) (k (old :: env)))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]
  congr 1
  funext bs
  split <;> simp only [A.logic.emp_sepConj]

theorem wpOp_storeExcl_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let a := (envGet env addr).as64
    let v := envGet env val
    wpOp A .erased envCtx cfg ab onExit (.storeExcl w ord addr val) env k =
      L.sepExistsT fun fuel : Nat =>
        L.sepConj (A.exclFuel fuel)
          (L.sepOr
            (L.sepConj (L.ptsToUninit a w.bytes)
              (L.sepForallT fun succeeded : Bool =>
                if succeeded then
                  L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
                else
                  L.sepImp (L.pure (0 < fuel))
                    (L.sepImp (A.exclFuel (fuel - 1))
                      (L.sepImp (L.ptsToUninit a w.bytes) (k (.bool false :: env))))))
            (L.sepExistsT fun oldBs : List (BitVec 8) =>
              L.sepConj (L.pure (oldBs.length = w.bytes))
                (L.sepConj (L.ptsTo a .full oldBs)
                  (L.sepForallT fun succeeded : Bool =>
                    if succeeded then
                      L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
                    else
                      L.sepImp (L.pure (0 < fuel))
                        (L.sepImp (A.exclFuel (fuel - 1))
                          (L.sepImp (L.ptsTo a .full oldBs) (k (.bool false :: env)))))))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_callInd_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (target : VarId) (cc : CallConvId) (args : List VarId)
    (env : List Val) (k : List Val → Prop_) :
    let L := A.logic
    let tgt := (envGet env target).as64
    let argVals := envGetList env args
    wpOp A .erased envCtx cfg ab onExit (.callInd target cc args) env k =
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
          (L.sepConj (spec.pre argVals)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post argVals retVals) (k (retVals.reverse ++ env)))) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_syscall_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (nr : VarId) (args : List VarId) (env : List Val) (k : List Val → Prop_) :
    wpOp A .erased envCtx cfg ab onExit (.syscall nr args) env k =
      A.wpSyscall .erased cfg onExit (envGet env nr).as64 (envGetList env args)
        (fun r => k (r :: env)) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_isaRaw_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hTab : A.rawTable id = some (eff, timing, retTys)) :
    wpOp A .erased envCtx cfg ab onExit (.isaRaw id args) env k =
      A.logic.sepForallT fun outs : List Val =>
        A.logic.sepImp
          (A.logic.pure (A.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length))
          (k (outs.reverse ++ env)) := by
  cases timing <;> simp only [wpOp, hTab, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpTerm_condBr_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (cond : VarId) (tBlk : BlockId) (tArgs : List VarId)
    (eBlk : BlockId) (eArgs : List VarId) (env : List Val) :
    wpTerm A .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env =
      if (envGet env cond).asBool then
        jump tBlk (envGetList env tArgs)
      else
        jump eBlk (envGetList env eArgs) := by
  simp only [wpTerm, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpTerm_switch_arm_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (scrut : VarId) (arms : List (BlockId × List VarId))
    (defTgt : Option (BlockId × List VarId)) (env : List Val)
    (tgt : BlockId) (armArgs : List VarId)
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs)) :
    wpTerm A .erased envCtx blkId jump post tailPost (.switch scrut arms defTgt) env =
      jump tgt (envGetList env armArgs) := by
  simp only [wpTerm, hArm, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpTerm_switch_default_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (scrut : VarId) (arms : List (BlockId × List VarId))
    (defBlk : BlockId) (defArgs : List VarId) (env : List Val)
    (hNone : arms[(envGet env scrut).asNat]? = none) :
    wpTerm A .erased envCtx blkId jump post tailPost
      (.switch scrut arms (some (defBlk, defArgs))) env =
      jump defBlk (envGetList env defArgs) := by
  simp only [wpTerm, hNone, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpTerm_tailCallInd_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (target : VarId) (cc : CallConvId) (args : List VarId) (env : List Val) :
    let L := A.logic
    let tgt := (envGet env target).as64
    let argVals := envGetList env args
    wpTerm A .erased envCtx blkId jump post tailPost (.tailCallInd target cc args) env =
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
          (L.sepConj (spec.pre argVals)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post argVals retVals) (tailPost retVals))) := by
  simp only [wpTerm, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpBlockFuel_succ_erased_some {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) (blkId : BlockId) (blk : V4Block) (args : List Val)
    (hBlk : fn.blocks[blkId]? = some blk) :
    wpBlockFuel A .erased envCtx cfg fn ab post tailPost onExit (fuel + 1) blkId args =
      wpOps A .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
        wpTerm A .erased envCtx blkId
          (wpBlockFuel A .erased envCtx cfg fn ab post tailPost onExit fuel)
          post tailPost blk.term env' := by
  simp only [wpBlockFuel, hBlk, A.emitLeak_erased, A.logic.emp_sepConj]

/-! ## 3. Operational Introduction, Elimination, & Fail-Closed `.varTime` Rules -/

theorem wpOp_assert_true_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (cond : VarId) (env : List Val) (k : List Val → Prop_)
    (hTrue : (envGet env cond).asBool = true) :
    wpOp A lm envCtx cfg ab onExit (.assert cond) env k = k env := by
  simp only [wpOp, hTrue, A.logic.pure_true, A.logic.emp_sepConj]

theorem wpOp_assert_false_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (cond : VarId) (env : List Val) (k : List Val → Prop_)
    (hFalse : (envGet env cond).asBool = false) :
    A.logic.Entails (wpOp A lm envCtx cfg ab onExit (.assert cond) env k) (A.logic.pure False) := by
  simp only [wpOp, hFalse]
  exact A.logic.pure_sepConj_elim_left (fun h => Bool.false_ne_true h |>.elim)

theorem wpOp_undef_elim {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ty : Ty) (env : List Val) (k : List Val → Prop_) {v : Val} (hv : v.ty = ty) :
    A.logic.Entails (wpOp A lm envCtx cfg ab onExit (.undef ty) env k) (k (v :: env)) := by
  let L := A.logic
  simp only [wpOp]
  have hInst : L.Entails (L.sepForallT fun w : Val => L.sepImp (L.pure (w.ty = ty)) (k (w :: env)))
      (L.sepImp (L.pure (v.ty = ty)) (k (v :: env))) :=
    L.sepForallT_elim _ v
  have hStep : L.Entails
      (L.sepConj (L.sepImp (L.pure (v.ty = ty)) (k (v :: env))) (L.pure (v.ty = ty)))
      (k (v :: env)) :=
    L.sepImp_elim (L.entails_refl _)
  refine L.entails_trans hInst (L.entails_trans ?_ hStep)
  rw [L.sepConj_comm]
  exact L.pure_sepConj_intro_left hv (L.entails_refl _)

theorem wpOp_load_intro {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr : VarId) (env : List Val) (k : List Val → Prop_)
    (dq : AtomSep.Dfrac) (bs : List (BitVec 8)) (hLen : bs.length = w.bytes)
    {P : Prop_}
    (hK : A.logic.Entails (A.logic.sepConj P (A.logic.ptsTo (envGet env addr).as64 dq bs))
      (k (Val.decodeLE w bs :: env))) :
    A.logic.Entails
      (A.logic.sepConj (A.emitLeak lm (.memRead (envGet env addr).as64 w))
        (A.logic.sepConj (A.logic.ptsTo (envGet env addr).as64 dq bs) P))
      (wpOp A lm envCtx cfg ab onExit (.load w addr) env k) := by
  let L := A.logic
  simp only [wpOp]
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
  refine L.pure_sepConj_intro_left hLen ?_
  refine L.sepConj_mono (L.entails_refl _) (L.sepImp_intro hK)

/-- Introduction rule for `Op.load` from uninitialized writable memory (`ptsToUninit`),
    materializing arbitrary bytes `bs` of length `w.bytes` as full initialized ownership
    (`ptsTo a .full bs`) in the continuation. -/
theorem wpOp_load_uninit_intro {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr : VarId) (env : List Val) (k : List Val → Prop_)
    {P : Prop_}
    (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      A.logic.Entails (A.logic.sepConj P (A.logic.ptsTo (envGet env addr).as64 .full bs))
        (k (Val.decodeLE w bs :: env))) :
    A.logic.Entails
      (A.logic.sepConj (A.emitLeak lm (.memRead (envGet env addr).as64 w))
        (A.logic.sepConj (A.logic.ptsToUninit (envGet env addr).as64 w.bytes) P))
      (wpOp A lm envCtx cfg ab onExit (.load w addr) env k) := by
  let L := A.logic
  simp only [wpOp]
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.sepForallT_intro fun bs => ?_
  refine L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hLen => ?_
  exact L.sepImp_intro (hK bs hLen)

/-- Erased-mode convenience wrapper around `wpOp_load_uninit_intro` given a precondition
    decomposition `P ⊢ ptsToUninit a w.bytes ∗ R`. -/
theorem wpOp_load_uninit_erased_intro {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr : VarId) (env : List Val) (k : List Val → Prop_)
    {P R : Prop_}
    (hPre : A.logic.Entails P
      (A.logic.sepConj (A.logic.ptsToUninit (envGet env addr).as64 w.bytes) R))
    (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      A.logic.Entails (A.logic.sepConj (A.logic.ptsTo (envGet env addr).as64 .full bs) R)
        (k (Val.decodeLE w bs :: env))) :
    A.logic.Entails P (wpOp A .erased envCtx cfg ab onExit (.load w addr) env k) := by
  let L := A.logic
  have h1 : L.Entails P
      (L.sepConj (A.emitLeak .erased (.memRead (envGet env addr).as64 w))
        (L.sepConj (L.ptsToUninit (envGet env addr).as64 w.bytes) R)) := by
    rw [A.emitLeak_erased, L.emp_sepConj]
    exact hPre
  refine L.entails_trans h1 (wpOp_load_uninit_intro A .erased envCtx cfg ab onExit w addr env k ?_)
  intro bs hLen
  rw [L.sepConj_comm]
  exact hK bs hLen

theorem wpOp_store_intro_full {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr val : VarId) (env : List Val) (k : List Val → Prop_)
    (oldBs : List (BitVec 8)) (hLen : oldBs.length = w.bytes) {P : Prop_}
    (hK : A.logic.Entails
      (A.logic.sepConj P (A.logic.ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))))
      (k env)) :
    A.logic.Entails
      (A.logic.sepConj (A.emitLeak lm (.memWrite (envGet env addr).as64 w))
        (A.logic.sepConj (A.logic.ptsTo (envGet env addr).as64 .full oldBs) P))
      (wpOp A lm envCtx cfg ab onExit (.store w addr val) env k) := by
  let L := A.logic
  simp only [wpOp, wpWritable]
  refine L.sepConj_mono (L.entails_refl _) (L.entails_trans ?_ (L.bupd_intro _))
  refine L.sepConj_mono ?_ (L.sepImp_intro hK)
  refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ oldBs)
  exact L.pure_sepConj_intro_left hLen (L.entails_refl _)

theorem wpOp_store_intro_uninit {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr val : VarId) (env : List Val) (k : List Val → Prop_) {P : Prop_}
    (hK : A.logic.Entails
      (A.logic.sepConj P (A.logic.ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))))
      (k env)) :
    A.logic.Entails
      (A.logic.sepConj (A.emitLeak lm (.memWrite (envGet env addr).as64 w))
        (A.logic.sepConj (A.logic.ptsToUninit (envGet env addr).as64 w.bytes) P))
      (wpOp A lm envCtx cfg ab onExit (.store w addr val) env k) := by
  let L := A.logic
  simp only [wpOp, wpWritable]
  refine L.sepConj_mono (L.entails_refl _) (L.entails_trans ?_ (L.bupd_intro _))
  exact L.sepConj_mono (L.sepOr_intro_left _ _) (L.sepImp_intro hK)

theorem wpOp_store_bupd_intro {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr val : VarId) (env : List Val) (k : List Val → Prop_)
    {P : Prop_}
    (h : A.logic.Entails P
      (A.logic.bupd (A.logic.sepConj (wpWritable A.logic (envGet env addr).as64 w.bytes)
        (A.logic.sepImp (A.logic.ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))) (k env))))) :
    A.logic.Entails (A.logic.sepConj (A.emitLeak lm (.memWrite (envGet env addr).as64 w)) P)
      (wpOp A lm envCtx cfg ab onExit (.store w addr val) env k) := by
  simp only [wpOp]
  exact A.logic.sepConj_mono (A.logic.entails_refl _) h

theorem wpOp_call_intro {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec) {P : Prop_}
    (hK : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj P (spec.post (envGetList env args) retVals))
        (k (retVals.reverse ++ env))) :
    A.logic.Entails
      (A.logic.sepConj (spec.pre (envGetList env args)) P)
      (wpOp A lm envCtx cfg ab onExit (.call sym cc args) env k) := by
  let L := A.logic
  simp only [wpOp]
  refine L.entails_trans ?_ (L.sepExistsT_intro _ spec)
  refine L.pure_sepConj_intro_left hCall ?_
  refine L.sepConj_mono (L.entails_refl _) ?_
  exact L.sepForallT_intro fun retVals => L.sepImp_intro (hK retVals)

theorem wpOp_storeExcl_intro_init {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → Prop_)
    (fuel : Nat) (oldBs : List (BitVec 8)) (hLen : oldBs.length = w.bytes) {P : Prop_}
    (hSucc : A.logic.Entails
      (A.logic.sepConj P (A.logic.ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))))
      (k (.bool true :: env)))
    (hFail : 0 < fuel → A.logic.Entails
      (A.logic.sepConj P
        (A.logic.sepConj (A.exclFuel (fuel - 1)) (A.logic.ptsTo (envGet env addr).as64 .full oldBs)))
      (k (.bool false :: env))) :
    A.logic.Entails
      (A.logic.sepConj (A.exclFuel fuel)
        (A.logic.sepConj (A.emitLeak lm (.memWrite (envGet env addr).as64 w))
          (A.logic.sepConj (A.logic.ptsTo (envGet env addr).as64 .full oldBs) P)))
      (wpOp A lm envCtx cfg ab onExit (.storeExcl w ord addr val) env k) := by
  let L := A.logic
  simp only [wpOp]
  refine L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
  refine L.sepConj_mono (L.entails_refl (A.exclFuel fuel)) ?_
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ oldBs)
  refine L.pure_sepConj_intro_left hLen ?_
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.sepForallT_intro fun succeeded => ?_
  cases succeeded with
  | true => exact L.sepImp_intro hSucc
  | false =>
      refine L.sepImp_intro ?_
      rw [L.sepConj_comm]
      refine L.pure_sepConj_elim_left fun hPos => ?_
      refine L.sepImp_intro (L.sepImp_intro ?_)
      rw [L.sepConj_assoc]
      exact hFail hPos

theorem wpOp_storeExcl_intro_uninit {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → Prop_)
    (fuel : Nat) {P : Prop_}
    (hSucc : A.logic.Entails
      (A.logic.sepConj P (A.logic.ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))))
      (k (.bool true :: env)))
    (hFail : 0 < fuel → A.logic.Entails
      (A.logic.sepConj P
        (A.logic.sepConj (A.exclFuel (fuel - 1)) (A.logic.ptsToUninit (envGet env addr).as64 w.bytes)))
      (k (.bool false :: env))) :
    A.logic.Entails
      (A.logic.sepConj (A.exclFuel fuel)
        (A.logic.sepConj (A.emitLeak lm (.memWrite (envGet env addr).as64 w))
          (A.logic.sepConj (A.logic.ptsToUninit (envGet env addr).as64 w.bytes) P)))
      (wpOp A lm envCtx cfg ab onExit (.storeExcl w ord addr val) env k) := by
  let L := A.logic
  simp only [wpOp]
  refine L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
  refine L.sepConj_mono (L.entails_refl (A.exclFuel fuel)) ?_
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.sepForallT_intro fun succeeded => ?_
  cases succeeded with
  | true => exact L.sepImp_intro hSucc
  | false =>
      refine L.sepImp_intro ?_
      rw [L.sepConj_comm]
      refine L.pure_sepConj_elim_left fun hPos => ?_
      refine L.sepImp_intro (L.sepImp_intro ?_)
      rw [L.sepConj_assoc]
      exact hFail hPos

/-- In `.traced` mode, any `Op.isaRaw` tagged `RawTiming.varTime` fails closed whenever the
    architecture enforces `emitLeak .traced (.rawVarTime id) ⊢ ⌜False⌝`. -/
theorem wpOp_isaRaw_varTime_failClosed {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (retTys : List Ty) (args : List VarId)
    (env : List Val) (k : List Val → Prop_)
    (hTab : A.rawTable id = some (eff, .varTime, retTys))
    (hFail : A.logic.Entails (A.emitLeak .traced (.rawVarTime id)) (A.logic.pure False)) :
    A.logic.Entails
      (wpOp A .traced envCtx cfg ab onExit (.isaRaw id args) env k)
      (A.logic.pure False) := by
  simp only [wpOp, hTab]
  exact A.logic.entails_trans (A.logic.sepConj_elim_left _ _) hFail

/-! ## 4. Framing Laws (`wpOp`, `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`) -/

/-- Framing rule for `wpOp` (requires a framing law on `A.wpSyscall` for `Op.syscall`). -/
theorem wpOp_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : ∀ R nr args k,
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
        (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (R : Prop_) (op : Op) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails
      (A.logic.sepConj R (wpOp A lm envCtx cfg ab onExit op env k))
      (wpOp A lm envCtx cfg ab onExit op env (fun env' => A.logic.sepConj R (k env'))) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  cases op with
  | pure pop args =>
      simp only [wpOp]
      cases pop with
      | bin bop w =>
          simp only
          split
          · rw [sepConj_swap_l L]
            exact L.entails_refl _
          · exact L.entails_refl _
      | _ => exact L.entails_refl _
  | undef ty =>
      simp only [wpOp]
      refine L.entails_trans (sepForallT_frame_l L R _) ?_
      exact L.sepForallT_intro fun v =>
        L.entails_trans (L.sepForallT_elim _ v) (sepImp_frame_l L R _ _)
  | assert cond =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      exact L.entails_refl _
  | load w addr =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepOr_frame_l L R _ _) ?_)
      refine L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        refine L.entails_trans (sepExistsT_frame_l L R _) ?_
        refine L.sepExistsT_elim fun dq =>
          L.entails_trans (sepExistsT_frame_l L R _)
            (L.entails_trans ?_ (L.sepExistsT_intro _ dq))
        refine L.sepExistsT_elim fun bs =>
          L.entails_trans ?_ (L.sepExistsT_intro _ bs)
        rw [sepConj_swap_l L]
        refine IpmLogic.sepConj_mono_right _ ?_
        rw [sepConj_swap_l L]
        exact IpmLogic.sepConj_mono_right _ (sepImp_frame_l L R _ _)
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        rw [sepConj_swap_l L]
        refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
        refine L.sepForallT_intro fun bs =>
          L.entails_trans (L.sepForallT_elim _ bs) ?_
        refine L.entails_trans (sepImp_frame_l L R _ _) ?_
        exact IpmLogic.sepImp_mono (L.entails_refl _) (sepImp_frame_l L R _ _)
  | store w addr val =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (IpmLogic.bupd_frame_l R _) (L.bupd_mono ?_))
      rw [sepConj_swap_l L]
      exact IpmLogic.sepConj_mono_right _ (sepImp_frame_l L R _ _)
  | loadAtm w ord addr =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepExistsT_frame_l L R _) ?_)
      refine L.sepExistsT_elim fun dq =>
        L.entails_trans (sepExistsT_frame_l L R _)
          (L.entails_trans ?_ (L.sepExistsT_intro _ dq))
      refine L.sepExistsT_elim fun bs =>
        L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      exact IpmLogic.sepConj_mono_right _ (sepImp_frame_l L R _ _)
  | storeAtm w ord addr val =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (IpmLogic.bupd_frame_l R _) (L.bupd_mono ?_))
      rw [sepConj_swap_l L]
      exact IpmLogic.sepConj_mono_right _ (sepImp_frame_l L R _ _)
  | rmwAtm rop w ord addr val =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepExistsT_frame_l L R _) ?_)
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      exact IpmLogic.sepConj_mono_right _ (sepImp_frame_l L R _ _)
  | casAtm w os of_ addr expected desired =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepExistsT_frame_l L R _) ?_)
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      exact IpmLogic.sepConj_mono_right _ (sepImp_frame_l L R _ _)
  | storeExcl w ord addr val =>
      simp only [wpOp]
      refine L.entails_trans (sepExistsT_frame_l L R _) ?_
      refine L.sepExistsT_elim fun fuel => L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepOr_frame_l L R _ _) ?_)
      refine L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        rw [sepConj_swap_l L]
        refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
        refine L.sepForallT_intro fun succeeded =>
          L.entails_trans (L.sepForallT_elim _ succeeded) ?_
        cases succeeded
        · refine L.entails_trans (sepImp_frame_l L R _ _) ?_
          refine IpmLogic.sepImp_mono (L.entails_refl _) (L.entails_trans (sepImp_frame_l L R _ _) ?_)
          exact IpmLogic.sepImp_mono (L.entails_refl _) (sepImp_frame_l L R _ _)
        · exact sepImp_frame_l L R _ _
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        refine L.entails_trans (sepExistsT_frame_l L R _) ?_
        refine L.sepExistsT_elim fun oldBs => L.entails_trans ?_ (L.sepExistsT_intro _ oldBs)
        rw [sepConj_swap_l L]
        refine IpmLogic.sepConj_mono_right _ ?_
        rw [sepConj_swap_l L]
        refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
        refine L.sepForallT_intro fun succeeded =>
          L.entails_trans (L.sepForallT_elim _ succeeded) ?_
        cases succeeded
        · refine L.entails_trans (sepImp_frame_l L R _ _) ?_
          refine IpmLogic.sepImp_mono (L.entails_refl _) (L.entails_trans (sepImp_frame_l L R _ _) ?_)
          exact IpmLogic.sepImp_mono (L.entails_refl _) (sepImp_frame_l L R _ _)
        · exact sepImp_frame_l L R _ _
  | call sym cc args =>
      simp only [wpOp]
      refine L.entails_trans (sepExistsT_frame_l L R _) ?_
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
      exact L.sepForallT_intro fun retVals =>
        L.entails_trans (L.sepForallT_elim _ retVals) (sepImp_frame_l L R _ _)
  | callInd target cc args =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepExistsT_frame_l L R _) ?_)
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
      exact L.sepForallT_intro fun retVals =>
        L.entails_trans (L.sepForallT_elim _ retVals) (sepImp_frame_l L R _ _)
  | syscall nr args =>
      simp only [wpOp]
      rw [sepConj_swap_l L]
      exact IpmLogic.sepConj_mono_right _ (hSysFrame R _ _ _)
  | isaRaw id args =>
      simp only [wpOp]
      cases hTab : A.rawTable id with
      | none => exact pure_false_sepConj_elim L R _
      | some entry =>
          rcases entry with ⟨eff, timing, retTys⟩
          rw [sepConj_swap_l L]
          refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
          exact L.sepForallT_intro fun outs =>
            L.entails_trans (L.sepForallT_elim _ outs) (sepImp_frame_l L R _ _)

theorem wpOps_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : ∀ R nr args k,
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
        (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (R : Prop_) (ops : List Op) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails
      (A.logic.sepConj R (wpOps A lm envCtx cfg ab onExit ops env k))
      (wpOps A lm envCtx cfg ab onExit ops env (fun env' => A.logic.sepConj R (k env'))) := by
  induction ops generalizing env with
  | nil => exact A.logic.entails_refl _
  | cons op rest ih =>
      simp only [wpOps]
      exact A.logic.entails_trans
        (wpOp_frame_l A lm envCtx cfg ab onExit hSysFrame R op env _)
        (wpOp_mono A lm envCtx cfg ab (fun _ _ h => h) op env fun env' => ih env')

/-- Unconditional framing rule for `wpTerm`. -/
theorem wpTerm_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (R : Prop_) (t : Term) (env : List Val) :
    A.logic.Entails
      (A.logic.sepConj R (wpTerm A lm envCtx blkId jump post tailPost t env))
      (wpTerm A lm envCtx blkId
        (fun b vs => A.logic.sepConj R (jump b vs))
        (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs))
        t env) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  cases t with
  | br target args => exact L.entails_refl _
  | condBr cond tBlk tArgs eBlk eArgs =>
      simp only [wpTerm]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      split <;> exact L.entails_refl _
  | switch scrut arms defTgt =>
      simp only [wpTerm]
      cases arms[(envGet env scrut).asNat]? with
      | some tgtArgs =>
          rw [sepConj_swap_l L]
          exact L.entails_refl _
      | none =>
          cases defTgt with
          | some tgtArgs =>
              rw [sepConj_swap_l L]
              exact L.entails_refl _
          | none => exact pure_false_sepConj_elim L R _
  | ret vals => exact L.entails_refl _
  | tailCall sym cc args =>
      simp only [wpTerm]
      refine L.entails_trans (sepExistsT_frame_l L R _) ?_
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
      exact L.sepForallT_intro fun retVals =>
        L.entails_trans (L.sepForallT_elim _ retVals) (sepImp_frame_l L R _ _)
  | tailCallInd target cc args =>
      simp only [wpTerm]
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepExistsT_frame_l L R _) ?_)
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ ?_
      rw [sepConj_swap_l L]
      refine IpmLogic.sepConj_mono_right _ (L.entails_trans (sepForallT_frame_l L R _) ?_)
      exact L.sepForallT_intro fun retVals =>
        L.entails_trans (L.sepForallT_elim _ retVals) (sepImp_frame_l L R _ _)
  | unreachable => exact pure_false_sepConj_elim L R _

theorem wpBlockFuel_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : ∀ R nr args k,
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
        (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (R : Prop_) (fuel : Nat) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (A.logic.sepConj R (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel blkId args))
      (wpBlockFuel A lm envCtx cfg fn ab
        (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs))
        onExit fuel blkId args) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  induction fuel generalizing blkId args with
  | zero => exact IpmLogic.affine_elim _
  | succ fuel ih =>
      simp only [wpBlockFuel]
      cases fn.blocks[blkId]? with
      | none => exact pure_false_sepConj_elim L R _
      | some blk =>
          rw [sepConj_swap_l L]
          refine IpmLogic.sepConj_mono_right _ ?_
          refine L.entails_trans
            (wpOps_frame_l A lm envCtx cfg ab onExit hSysFrame R blk.ops args.reverse _) ?_
          refine wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops args.reverse fun env' => ?_
          refine L.entails_trans (wpTerm_frame_l A lm envCtx blkId _ post tailPost R blk.term env') ?_
          exact wpTerm_mono A lm envCtx blkId (fun b vs => ih b vs)
            (fun _ => L.entails_refl _) (fun _ => L.entails_refl _) blk.term env'

theorem wpFn_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : ∀ R nr args k,
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
        (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (R : Prop_) (entryArgs : List Val) :
    A.logic.Entails
      (A.logic.sepConj R (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs))
      (wpFn A lm envCtx cfg fn ab
        (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs))
        onExit entryArgs) := by
  let L := A.logic
  simp only [wpFn]
  refine L.entails_trans (sepForallT_frame_l L R _) ?_
  exact L.sepForallT_intro fun fuel =>
    L.entails_trans (L.sepForallT_elim _ fuel)
      (wpBlockFuel_frame_l A lm envCtx cfg fn ab post tailPost onExit hSysFrame R fuel fn.entry entryArgs)

/-! ## 5. Step-Indexed Fuel Monotonicity & `wpFn` Unfolding -/

/-- Higher fuel budgets imply lower fuel budgets (`fuel1 ≤ fuel2 → wpBlockFuel fuel2 ⊢ wpBlockFuel fuel1`). -/
theorem wpBlockFuel_anti_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {fuel1 fuel2 : Nat} (hLe : fuel1 ≤ fuel2) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel2 blkId args)
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel1 blkId args) := by
  letI : IpmLogic Prop_ := A.logic
  induction fuel1 generalizing fuel2 blkId args with
  | zero => exact IpmLogic.affine_elim _
  | succ f1 ih =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
          simp only [wpBlockFuel]
          cases fn.blocks[blkId]? with
          | none => exact A.logic.entails_refl _
          | some blk =>
              refine IpmLogic.sepConj_mono_right _ ?_
              exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops args.reverse fun env' =>
                wpTerm_mono A lm envCtx blkId
                  (fun b vs => ih (Nat.le_of_succ_le_succ hLe) b vs)
                  (fun _ => A.logic.entails_refl _)
                  (fun _ => A.logic.entails_refl _)
                  blk.term env'

theorem wpFn_elim_fuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (fuel : Nat) :
    A.logic.Entails
      (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel fn.entry entryArgs) :=
  A.logic.sepForallT_elim _ fuel

/-! ## 6. Local DCE & Op-Slice Rewriting Combinators -/

/-- Replace a contiguous slice `midHi` with `midLo` inside `pre ++ midHi ++ suf` under `□ctx`. -/
theorem wpOps_replace_slice {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : ∀ R nr args k,
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
        (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (ctx : Prop_) (pre midHi midLo suf : List Op) (env : List Val) (k : List Val → Prop_)
    (hMid : ∀ env' k',
      A.logic.Entails
        (A.logic.sepConj (A.logic.pers ctx) (wpOps A lm envCtx cfg ab onExit midHi env' k'))
        (wpOps A lm envCtx cfg ab onExit midLo env' k')) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpOps A lm envCtx cfg ab onExit (pre ++ midHi ++ suf) env k))
      (wpOps A lm envCtx cfg ab onExit (pre ++ midLo ++ suf) env k) := by
  rw [List.append_assoc pre midHi suf, List.append_assoc pre midLo suf,
      wpOps_append, wpOps_append]
  refine A.logic.entails_trans
    (wpOps_frame_l A lm envCtx cfg ab onExit hSysFrame (A.logic.pers ctx) pre env _) ?_
  refine wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) pre env fun env' => ?_
  rw [wpOps_append, wpOps_append]
  exact hMid env' _

/-- Dead-code elimination for any non-division `CorePureOp` (valid in both `.erased` and `.traced`). -/
theorem wpOp_pure_nonDiv_dce {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val)
    (k1 k2 : List Val → Prop_) (hNonDiv : pop.isDiv = false)
    (hDead : ∀ v, A.logic.Entails (k1 (v :: env)) (k2 env)) :
    A.logic.Entails (wpOp A lm envCtx cfg ab onExit (.pure pop args) env k1) (k2 env) := by
  rw [wpOp_pure_nonDiv_eq A lm envCtx cfg ab onExit pop args env k1 hNonDiv]
  exact hDead _

/-- Dead-code elimination for any `CorePureOp` (including division) in `.erased` mode. -/
theorem wpOp_pure_erased_dce {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val)
    (k1 k2 : List Val → Prop_)
    (hDead : ∀ v, A.logic.Entails (k1 (v :: env)) (k2 env)) :
    A.logic.Entails (wpOp A .erased envCtx cfg ab onExit (.pure pop args) env k1) (k2 env) := by
  rw [wpOp_pure_erased_eq]
  exact hDead _

/-- Dead-code elimination for `Op.undef` in both `.erased` and `.traced` modes (instantiates
    the demonic value with `Val.default ty`). -/
theorem wpOp_undef_dce {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ty : Ty) (env : List Val) (k1 k2 : List Val → Prop_)
    (hDead : ∀ v, v.ty = ty → A.logic.Entails (k1 (v :: env)) (k2 env)) :
    A.logic.Entails (wpOp A lm envCtx cfg ab onExit (.undef ty) env k1) (k2 env) :=
  A.logic.entails_trans
    (wpOp_undef_elim A lm envCtx cfg ab onExit ty env k1 (Val.default_ty ty))
    (hDead (Val.default ty) (Val.default_ty ty))

/-! ## 7. Full `FnRefines` Algebra (`□ctx` Elimination, Splitting, Context-Carrying Congruence) -/

namespace FnRefines

/-- Eliminate an `emp` persistent context to obtain direct `wpFn fnHi ⊢ wpFn fnLo`. -/
theorem elim_ctx_emp {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {hPers : A.logic.Persistent A.logic.emp} {fnHi fnLo : V4Fn}
    (hRef : FnRefines A lm A.logic.emp hPers fnHi fnLo)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFn A lm envCtx cfg fnHi ab post tailPost onExit entryArgs)
      (wpFn A lm envCtx cfg fnLo ab post tailPost onExit entryArgs) := by
  have h := hRef envCtx cfg ab post tailPost onExit entryArgs
  rwa [A.logic.pers_emp, A.logic.emp_sepConj] at h

/-- Apply `FnRefines` directly with an unboxed persistent `ctx` (`ctx ∗ wpFn fnHi ⊢ wpFn fnLo`). -/
theorem elim_pers {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx : Prop_} {hPers : A.logic.Persistent ctx} {fnHi fnLo : V4Fn}
    (hRef : FnRefines A lm ctx hPers fnHi fnLo)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (A.logic.sepConj ctx (wpFn A lm envCtx cfg fnHi ab post tailPost onExit entryArgs))
      (wpFn A lm envCtx cfg fnLo ab post tailPost onExit entryArgs) := by
  have h := hRef envCtx cfg ab post tailPost onExit entryArgs
  rwa [A.logic.pers_eq_self ctx hPers] at h

/-- Construct `FnRefines` under any persistent context from a context-free `wpFn` entailment. -/
theorem of_wp_entails {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hWp : ∀ envCtx cfg ab post tailPost onExit entryArgs,
      A.logic.Entails
        (wpFn A lm envCtx cfg fnHi ab post tailPost onExit entryArgs)
        (wpFn A lm envCtx cfg fnLo ab post tailPost onExit entryArgs)) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  letI : IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _)
    (hWp envCtx cfg ab post tailPost onExit entryArgs)

/-- Weaken by adjoining an additional persistent context on the right (`ctx1 ∗ ctx2 ⊢ ctx1`). -/
theorem weaken_ctx_left {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} (hPers2 : A.logic.Persistent ctx2)
    {fnHi fnLo : V4Fn} (hRef : FnRefines A lm ctx1 hPers1 fnHi fnLo) :
    FnRefines A lm (A.logic.sepConj ctx1 ctx2) (pers_sepConj_persistent A.logic hPers1 hPers2)
      fnHi fnLo :=
  weaken_ctx (A.logic.sepConj_elim_left ctx1 ctx2) hRef

/-- Weaken by adjoining an additional persistent context on the left (`ctx1 ∗ ctx2 ⊢ ctx2`). -/
theorem weaken_ctx_right {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} (hPers1 : A.logic.Persistent ctx1) {hPers2 : A.logic.Persistent ctx2}
    {fnHi fnLo : V4Fn} (hRef : FnRefines A lm ctx2 hPers2 fnHi fnLo) :
    FnRefines A lm (A.logic.sepConj ctx1 ctx2) (pers_sepConj_persistent A.logic hPers1 hPers2)
      fnHi fnLo :=
  letI : IpmLogic Prop_ := A.logic
  weaken_ctx (IpmLogic.sepConj_elim_right ctx1 ctx2) hRef

/-- Adjoin `A.ditInv lm` into the persistent context of any `FnRefines` derivation. -/
theorem add_ditInv {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx : Prop_} {hPers : A.logic.Persistent ctx} {fnHi fnLo : V4Fn}
    (hRef : FnRefines A lm ctx hPers fnHi fnLo) :
    FnRefines A lm (A.logic.sepConj ctx (A.ditInv lm))
      (pers_sepConj_persistent A.logic hPers (A.ditInv_pers lm)) fnHi fnLo :=
  weaken_ctx_left (A.ditInv_pers lm) hRef

/-- Compose two `FnRefines` derivations carrying distinct persistent contexts `ctx1` and `ctx2`. -/
theorem trans_split_ctx {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_}
    {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fn1 fn2 fn3 : V4Fn}
    (h12 : FnRefines A lm ctx1 hPers1 fn1 fn2)
    (h23 : FnRefines A lm ctx2 hPers2 fn2 fn3) :
    FnRefines A lm (A.logic.sepConj ctx1 ctx2)
      (pers_sepConj_persistent A.logic hPers1 hPers2) fn1 fn3 :=
  trans (weaken_ctx_left hPers2 h12) (weaken_ctx_right hPers1 h23)

/-- Context-carrying block-level congruence: lifts per-block refinement **using `□ctx`** at every
    block to whole-function `FnRefines` across both `.erased` and `.traced` modes (required for
    `.rodata` constant folding and `DIT`-dependent L2 passes). -/
theorem of_block_equiv_ctx {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ blkId : BlockId, fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jumpHi jumpLo : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          (∀ b vs, A.logic.Entails (A.logic.sepConj (A.logic.pers ctx) (jumpHi b vs)) (jumpLo b vs)) →
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx)
              (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A lm envCtx blkId jumpHi post tailPost bHi.term env'))
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jumpLo post tailPost bLo.term env')) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  intro envCtx cfg ab post tailPost onExit entryArgs
  rw [wpFn, wpFn, hEntry]
  refine L.entails_trans (sepForallT_frame_l L (L.pers ctx) _) ?_
  refine L.sepForallT_intro fun fuel => L.entails_trans (L.sepForallT_elim _ fuel) ?_
  suffices hFuel : ∀ f blkId args,
      L.Entails
        (L.sepConj (L.pers ctx)
          (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f blkId args))
        (wpBlockFuel A lm envCtx cfg fnLo ab post tailPost onExit f blkId args) by
    exact hFuel fuel fnLo.entry entryArgs
  intro f
  induction f with
  | zero =>
      intro blkId args
      exact IpmLogic.affine_elim _
  | succ f ih =>
      intro blkId args
      simp only [wpBlockFuel]
      cases hHi : fnHi.blocks[blkId]? with
      | none =>
          rw [hNone blkId hHi]
          exact pure_false_sepConj_elim L (L.pers ctx) _
      | some bHi =>
          obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
          rw [hLo, sepConj_swap_l L]
          refine IpmLogic.sepConj_mono_right _ ?_
          exact hBlk envCtx cfg ab onExit
            (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f)
            (wpBlockFuel A lm envCtx cfg fnLo ab post tailPost onExit f)
            post tailPost args ih

/-- Context-carrying op-sequence congruence (keeping identical terminators, using `hSysFrame` to
    propagate `□ctx` past `bLo.ops` into the recursive block continuation). -/
theorem of_ops_equiv_ctx {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hSysFrame : ∀ R cfg onExit nr args k,
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
        (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ blkId : BlockId, fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hOps : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        bHi.term = bLo.term ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (args : List Val) (k : List Val → Prop_),
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx) (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse k))
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse k)) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  refine of_block_equiv_ctx A lm ctx hPers hEntry hNone ?_
  intro blkId bHi hHi
  obtain ⟨bLo, hLo, hTerm, hOp⟩ := hOps blkId bHi hHi
  refine ⟨bLo, hLo, ?_⟩
  intro envCtx cfg ab onExit jumpHi jumpLo post tailPost args hJump
  rw [hTerm]
  have hDup : L.Entails
      (L.sepConj (L.pers ctx)
        (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
          wpTerm A lm envCtx blkId jumpHi post tailPost bLo.term env'))
      (L.sepConj (L.pers ctx)
        (L.sepConj (L.pers ctx)
          (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
            wpTerm A lm envCtx blkId jumpHi post tailPost bLo.term env'))) := by
    rw [← L.sepConj_assoc, ← L.pers_dup_box ctx]
    exact L.entails_refl _
  refine L.entails_trans hDup ?_
  refine L.entails_trans (IpmLogic.sepConj_mono_right (L.pers ctx)
    (hOp envCtx cfg ab onExit args _)) ?_
  refine L.entails_trans
    (wpOps_frame_l A lm envCtx cfg ab onExit (fun R nr args' k => hSysFrame R cfg onExit nr args' k)
      (L.pers ctx) bLo.ops args.reverse _) ?_
  refine wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) bLo.ops args.reverse fun env' => ?_
  refine L.entails_trans (wpTerm_frame_l A lm envCtx blkId jumpHi post tailPost (L.pers ctx) bLo.term env') ?_
  exact wpTerm_mono A lm envCtx blkId hJump
    (fun _ => IpmLogic.sepConj_elim_right _ _)
    (fun _ => IpmLogic.sepConj_elim_right _ _)
    bLo.term env'

/-- Block-index remapping congruence in `LeakModel.erased` mode under `□ctx`: supports CFG
    compaction and dead-block removal via any index map `σ : BlockId → BlockId` with
    `σ fnHi.entry = fnLo.entry` (zero `blockEntry` trace obligations in `.erased` mode). -/
theorem of_block_map_erased_ctx {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (σ : BlockId → BlockId)
    (hEntry : σ fnHi.entry = fnLo.entry)
    (hNone : ∀ blkId : BlockId, fnHi.blocks[blkId]? = none → fnLo.blocks[σ blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[σ blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jumpHi jumpLo : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          (∀ b vs, A.logic.Entails (A.logic.sepConj (A.logic.pers ctx) (jumpHi b vs)) (jumpLo (σ b) vs)) →
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx)
              (wpOps A .erased envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A .erased envCtx blkId jumpHi post tailPost bHi.term env'))
            (wpOps A .erased envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A .erased envCtx (σ blkId) jumpLo post tailPost bLo.term env')) :
    FnRefines A .erased ctx hPers fnHi fnLo := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  intro envCtx cfg ab post tailPost onExit entryArgs
  rw [wpFn, wpFn, ← hEntry]
  refine L.entails_trans (sepForallT_frame_l L (L.pers ctx) _) ?_
  refine L.sepForallT_intro fun fuel => L.entails_trans (L.sepForallT_elim _ fuel) ?_
  suffices hFuel : ∀ f blkId args,
      L.Entails
        (L.sepConj (L.pers ctx)
          (wpBlockFuel A .erased envCtx cfg fnHi ab post tailPost onExit f blkId args))
        (wpBlockFuel A .erased envCtx cfg fnLo ab post tailPost onExit f (σ blkId) args) by
    exact hFuel fuel fnHi.entry entryArgs
  intro f
  induction f with
  | zero =>
      intro blkId args
      exact IpmLogic.affine_elim _
  | succ f ih =>
      intro blkId args
      cases hHi : fnHi.blocks[blkId]? with
      | none =>
          simp only [wpBlockFuel, hHi, hNone blkId hHi]
          exact pure_false_sepConj_elim L (L.pers ctx) _
      | some bHi =>
          obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
          rw [wpBlockFuel_succ_erased_some A envCtx cfg fnHi ab post tailPost onExit f blkId bHi args hHi,
              wpBlockFuel_succ_erased_some A envCtx cfg fnLo ab post tailPost onExit f (σ blkId) bLo args hLo]
          exact hBlk envCtx cfg ab onExit
            (wpBlockFuel A .erased envCtx cfg fnHi ab post tailPost onExit f)
            (wpBlockFuel A .erased envCtx cfg fnLo ab post tailPost onExit f)
            post tailPost args ih

end FnRefines

end ProofLib.V4
