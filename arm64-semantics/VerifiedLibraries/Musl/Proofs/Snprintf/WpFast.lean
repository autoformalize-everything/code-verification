/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Logic
public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Upper

import ProofLib.Sep.Tactics

/-!
# V4 Calling-Convention Table & Fast Erased-WP Helpers (`VerifiedLibraries.Musl.Proofs.Snprintf.WpFast`)

Self-contained V4 calling-convention table (`snprintfCcTable`), typed `ptsToU*` load/store
steppers, `AbiCallOk` lifting bridges, and fast erased pure-op steppers for the musl `snprintf`
proof stack.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4

public section

/-! ## 1. Calling-Convention Table (`snprintfCcTable`) -/

@[expose] def snprintfCcC (nArgs nRets : Nat) : CallConv Arm64Loc :=
  aapcs64CallConv nArgs nRets 0 0 false

@[expose] def ccIdC3_0 : CallConvId := 3
@[expose] def ccIdC4_0 : CallConvId := 4
@[expose] def ccIdC1_1 : CallConvId := 11
@[expose] def ccIdC3_1 : CallConvId := 13
@[expose] def ccIdC4_1 : CallConvId := 14
@[expose] def ccIdC5_1 : CallConvId := 15

@[expose] def snprintfCcEntries : List (CallConvId × CallConv Arm64Loc) :=
  [ (ccIdC3_0, snprintfCcC 3 0),
    (ccIdC4_0, snprintfCcC 4 0),
    (ccIdC1_1, snprintfCcC 1 1),
    (ccIdC3_1, snprintfCcC 3 1),
    (ccIdC4_1, snprintfCcC 4 1),
    (ccIdC5_1, snprintfCcC 5 1) ]

@[expose] def snprintfCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf snprintfCcEntries

end

private theorem mapM_aapcs64GprLocs : ∀ k, (aapcs64GprLocs k).mapM arm64LocToRegLoc? = some (RegLoc.gprs k)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | k + 8 => by
      rw [show aapcs64GprLocs (k + 8) = aapcs64GprLocs 8 by simp [aapcs64GprLocs],
          show RegLoc.gprs (k + 8) = RegLoc.gprs 8 by simp [RegLoc.gprs]]; rfl

public section

@[simp] theorem callConvToCallSig?_snprintfCcC (nArgs nRets : Nat) (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? (snprintfCcC nArgs nRets) stackNeed flavor =
      some (CallSig.c nArgs nRets stackNeed flavor) := by
  unfold callConvToCallSig? snprintfCcC aapcs64CallConv mkArm64CallConv
  simp only [Bool.false_eq_true, ↓reduceIte, aapcs64VecLocs, List.take_zero, List.append_nil]
  rw [mapM_aapcs64GprLocs, mapM_aapcs64GprLocs]; rfl

/-! ## 2. Little-Endian Decode/Encode & Typed `ptsToU*` WP Steppers -/

theorem decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := rfl

theorem decodeLE_w32_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (Arm64.leBytes32 v) = .int .w32 v :=
  Val.decodeLE_encodeLE .w32 (v := .int .w32 v) rfl

theorem decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (Arm64.leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

theorem encodeLE_w32_int (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = Arm64.leBytes32 v := rfl

theorem encodeLE_w64_int (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v := rfl

section WpMem

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

theorem wpBlockTerm_step_erased {fn : V4Fn} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  have hStep : P ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit) blkId args := by
    change P ⊢ match fn.blocks[blkId]? with
      | none => ⌜False⌝
      | some b => emp ∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit b.ops args.reverse fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost b.term env'
    rw [hBlk]; exact Entails.trans hBody (Entails.of_eq (emp_sepConj _).symm)
  exact Entails.trans hStep
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args)

theorem wpOps_nil_erased (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k := h

theorem wpOps_cons_pure_erased {op : CorePureOp} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  Entails.trans h (Entails.of_eq
    (wpOp_pure_erased_eq arm64V4Arch envCtx cfg ab onExit op argVars env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)).symm)

theorem wpOps_cons_pure_val_erased {op : CorePureOp} {argVars : List VarId} {v : Val}
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  wpOps_cons_pure_erased (hv ▸ h)

theorem wpOps_cons_const_erased {w : W} {v : BitVec w.bits} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.const w v) argVars :: rest) env k := h

theorem wpOps_cons_constBool_erased {b : Bool} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool b :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.constBool b) argVars :: rest) env k := h

theorem wpOps_cons_const128_erased {v : BitVec 128} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.const128 v) argVars :: rest) env k := h

theorem wpOps_cons_allocaAddr_erased {slot : AllocaId} {off : Int} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (ab slot + BitVec.ofInt 64 off) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.pure (.allocaAddr slot off) argVars :: rest) env k := h

theorem wpOps_cons_symAddr_erased {sym : SymId} {addend : Int} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (envCtx.symAddr sym + BitVec.ofInt 64 addend) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.pure (.symAddr sym addend) argVars :: rest) env k := h

theorem wpOps_cons_tlsBase_erased {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 cfg.tlsBase :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure .tlsBase argVars :: rest) env k := h

theorem wpOps_cons_load_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsTo (envGet env addrVar).as64 dq bs ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_load_intro arm64V4Arch .erased envCtx cfg ab onExit w addrVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) dq bs hLen (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro; exact hIntro

theorem wpOps_cons_load_val_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hVal : Val.decodeLE w bs = v)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  wpOps_cons_load_erased hAddr hLen (hVal ▸ hRest)

theorem wpOps_cons_store_full_erased {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64}
    {oldBs : List (BitVec 8)} (hAddr : (envGet env addrVar).as64 = addr) (hLen : oldBs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsTo (envGet env addrVar).as64 .full oldBs ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_store_intro_full arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) oldBs hLen (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro; exact hIntro

theorem wpOps_cons_store_uninit_erased {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsToUninit (envGet env addrVar).as64 w.bytes ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro; exact hIntro

theorem wpOps_cons_store_bupd_erased {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hBupd : P ⊢ |==> (wpWritable AtomSep.IPM.instIpmLogicAtomSep addr w.bytes ∗
      (ptsTo addr .full (Val.encodeLE w (envGet env valVar)) -∗
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k))) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  refine Entails.trans (by rw [hAddr]; exact hBupd) (Entails.of_eq
    (wpOp_store_erased_eq arm64V4Arch envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)).symm)

theorem wpOps_cons_store_bupd_uninit_erased {w : MemW} {addrVar valVar : VarId} {F : SepProp}
    {addr : BitVec 64} (hAddr : (envGet env addrVar).as64 = addr)
    (hBupd : P ⊢ |==> (ptsToUninit addr w.bytes ∗ F))
    (hRest : (F ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  wpOps_cons_store_bupd_erased hAddr
    (Entails.trans hBupd (bupd_mono (sepConj_mono (sepOr_intro_left _ _) (sepImp_intro hRest))))

theorem wpOps_cons_call_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val, (P ∗ spec.post (envGetList env argVars) retVals) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) spec hCall hRest

theorem wpOps_cons_callInd_erased {targetVar : VarId} {cc : CallConvId} {argVars : List VarId}
    {tgt : BitVec 64} {spec : V4CallSpec SepProp}
    (hTgt : (envGet env targetVar).as64 = tgt) (hCall : envCtx.callsInd tgt cc spec)
    (hRest : ∀ retVals : List Val, (P ∗ spec.post (envGetList env argVars) retVals) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.callInd targetVar cc argVars :: rest) env k := by
  refine Entails.trans ?_ (Entails.of_eq
    (wpOp_callInd_erased_eq arm64V4Arch envCtx cfg ab onExit targetVar cc argVars env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)).symm)
  rw [hTgt]
  refine Entails.trans ?_ (sepExists_intro _ spec)
  exact pure_sepConj_intro_left hCall
    (sepConj_mono (Entails.refl _) (sepForall_intro fun r => sepImp_intro (hRest r)))

section WpTerm

variable {bid : BlockId} {jump : BlockId → List Val → SepProp}
  {post tailPost : List Val → SepProp}

theorem wpTerm_br_erased {tgt : BlockId} {argVars : List VarId}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.br tgt argVars) env := h

theorem wpTerm_ret_erased {retVars : List VarId} (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.ret retVars) env := h

theorem wpTerm_condBr_erased {cVar : VarId} {tId : BlockId} {tArgs : List VarId}
    {fId : BlockId} {fArgs : List VarId}
    (h : P ⊢ if (envGet env cVar).asBool then jump tId (envGetList env tArgs)
             else jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env :=
  Entails.trans h (Entails.of_eq
    (wpTerm_condBr_erased_eq arm64V4Arch envCtx bid jump post tailPost cVar tId tArgs fId fArgs env).symm)

theorem wpTerm_condBr_true_erased {cVar : VarId} {tId : BlockId} {tArgs : List VarId}
    {fId : BlockId} {fArgs : List VarId}
    (hCond : (envGet env cVar).asBool = true) (h : P ⊢ jump tId (envGetList env tArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_erased (by rw [hCond]; exact h)

theorem wpTerm_condBr_false_erased {cVar : VarId} {tId : BlockId} {tArgs : List VarId}
    {fId : BlockId} {fArgs : List VarId}
    (hCond : (envGet env cVar).asBool = false) (h : P ⊢ jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_erased (by rw [hCond]; exact h)

theorem wpTerm_switch_arm_erased {scrut : VarId} {arms : List (BlockId × List VarId)}
    {defTgt : Option (BlockId × List VarId)} {tgt : BlockId} {armArgs : List VarId}
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs))
    (h : P ⊢ jump tgt (envGetList env armArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.switch scrut arms defTgt) env :=
  Entails.trans h (Entails.of_eq
    (wpTerm_switch_arm_erased_eq arm64V4Arch envCtx bid jump post tailPost scrut arms defTgt env
      tgt armArgs hArm).symm)

end WpTerm

theorem wpOps_loadU8 {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsToU8 addr dq b) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (ptsToU8 addr dq b ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w8 addrVar :: rest) env k :=
  wpOps_cons_load_val_erased hAddr rfl (decodeLE_w8_singleton b) hRest

theorem wpOps_loadU32 {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsToU32 addr dq v) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    (ptsToU32 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w32 addrVar :: rest) env k :=
  wpOps_cons_load_val_erased hAddr (by simp [Arm64.leBytes32, MemW.bytes])
    (decodeLE_w32_leBytes32 v) hRest

theorem wpOps_loadU64 {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsToU64 addr dq v) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsToU64 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w64 addrVar :: rest) env k :=
  wpOps_cons_load_val_erased hAddr (by simp [Arm64.leBytes64, MemW.bytes])
    (decodeLE_w64_leBytes64 v) hRest

theorem wpOps_storeU32_full {addrVar valVar : VarId} {addr : BitVec 64} {old v : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : (envGet env valVar).asInt .w32 = v)
    (hRest : (P ∗ ptsToU32 addr .full v) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU32 addr .full old ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w32 addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_full_erased hAddr (by simp [Arm64.leBytes32, MemW.bytes]) ?_
  rw [Val.encodeLE, hVal]; exact hRest

theorem wpOps_storeU64_full {addrVar valVar : VarId} {addr : BitVec 64} {old v : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : (envGet env valVar).as64 = v)
    (hRest : (P ∗ ptsToU64 addr .full v) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU64 addr .full old ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_full_erased hAddr (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [Val.encodeLE, hVal]; exact hRest

theorem wpOps_storeU8_uninit {addrVar valVar : VarId} {addr : BitVec 64} {b : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : (envGet env valVar).asInt .w8 = b)
    (hRest : (P ∗ ptsToU8 addr .full b) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 1 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w8 addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_uninit_erased (w := .w8) hAddr ?_
  rw [Val.encodeLE, hVal]; exact hRest

theorem wpOps_storeU32_uninit {addrVar valVar : VarId} {addr : BitVec 64} {v : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : (envGet env valVar).asInt .w32 = v)
    (hRest : (P ∗ ptsToU32 addr .full v) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 4 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w32 addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_uninit_erased (w := .w32) hAddr ?_
  rw [Val.encodeLE, hVal]; exact hRest

theorem wpOps_storeU64_uninit {addrVar valVar : VarId} {addr : BitVec 64} {v : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : (envGet env valVar).as64 = v)
    (hRest : (P ∗ ptsToU64 addr .full v) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 8 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_uninit_erased (w := .w64) hAddr ?_
  rw [Val.encodeLE, hVal]; exact hRest

end WpMem

/-! ## 3. `AbiCallOk` Lifting & `select` Erased Steppers -/

theorem fnSpecAt_v4_of_abiCallOk_bupd_pre
    {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {sig : CallSig} {abi : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hstack : abi.stackNeed ≤ sig.stackNeed)
    (hpre : ∀ rb, v4Spec.pre ((sig.readArgs rb).map abiValToValExact) ⊢ |==> abi.pre rb)
    (hpost : ∀ rb rb', CalleeSavedPreservedFor sig.flavor rb rb' →
      abi.post rb rb' ⊢ v4Spec.post ((sig.readArgs rb).map abiValToValExact)
        ((sig.readRets rb').map abiValToValExact))
    (hok : AbiCallOk onExit addr ctx abi sig.flavor) :
    ctx ⊢ FnSpecAt onExit addr (V4CallSpec.toCallSpec sig v4Spec) := by
  let abiBupd : AbiSpec :=
    { stackNeed := abi.stackNeed
      pre := fun rb => |==> abi.pre rb
      post := abi.post }
  have hAbiBupd : AbiCallOk onExit addr ctx abiBupd sig.flavor := by
    rw [AbiCallOk.def_iff] at hok ⊢
    intro rb cap hsp hcap
    refine Reaches.bupd_left ?_ (hok rb cap hsp hcap)
    refine Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ |==> abi.pre rb)
      (by sep_perm) ?_
    exact Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm))
  exact fnSpecAt_of_abiCallOk_conseq (abi := abiBupd) hstack hpre hpost hAbiBupd

theorem abiCallOk_of_v4_noTpidr
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {target : AbiSpec}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hStack : stackNeed ≤ target.stackNeed)
    (hPre : ∀ rb, target.pre rb ⊢ spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb',
      spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ target.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx target flavor :=
  AbiCallOk.conseq hStack hPre hPost
    (abiCallOk_of_abiLowerSoundTermTpidrWith hLower hWp)

theorem abiCallOk_intro_ctx_pre
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {abi : AbiSpec} {flavor : AbiFlavor}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { abi with pre := fun rb => P ∗ abi.pre rb } flavor) :
    AbiCallOk onExit entry ctx abi flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have hdup : ctx ⊢ ctx ∗ P :=
    Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl) (sepConj_mono_right ctx hP)
  exact Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup) (by dsimp only; sep_perm))
    (hok rb cap hsp hcap)

theorem wpOps_cons_select_erased {w : W} {cVar aVar bVar : VarId} {c : Bool}
    {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hc : envGet env cVar = .bool c)
    (ha : envGet env aVar = .int w a)
    (hb : envGet env bVar = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (if c then a else b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.select (.int w)) [cVar, aVar, bVar] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .int w (if c then a else b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, hc, ha, hb, Val.asBool]
  cases c <;> simp [Val.ty]

theorem wpOps_cons_select_bool_erased {cVar aVar bVar : VarId} {c a b : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hc : envGet env cVar = .bool c)
    (ha : envGet env aVar = .bool a)
    (hb : envGet env bVar = .bool b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (if c then a else b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.select .bool) [cVar, aVar, bVar] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .bool (if c then a else b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, hc, ha, hb, Val.asBool]
  cases c <;> simp [Val.ty]

/-! ## 4. Fast Erased Pure-Op Steppers -/


theorem wpOps_cons_bin_erased {op : BinOp} {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (evalBinOp op w a b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin op w) [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .int w (evalBinOp op w a b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, h1, h2, Val.asInt, ↓reduceDIte]

theorem wpOps_cons_or_zero_erased {w : W} {v1 v2 : VarId} {b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w (BitVec.ofNat w.bits 0)) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w b :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .or w) [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .int w b) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, h1, h2, Val.asInt, ↓reduceDIte, evalBinOp]
  rw [show BitVec.ofNat w.bits 0 = 0#w.bits from rfl, BitVec.zero_or]

theorem wpOps_cons_cmp_erased {p : CmpPred} {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (evalCmpPred p w a b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.cmp p w) [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .bool (evalCmpPred p w a b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, h1, h2, Val.asInt, ↓reduceDIte]

theorem wpOps_cons_ovf_fast_erased {p : OvfPred} {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (evalOvfPred p w a b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.ovf p w) [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .bool (evalOvfPred p w a b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, h1, h2, Val.asInt, ↓reduceDIte]

theorem wpOps_cons_trunc_erased {w1 w2 : W} {v1 : VarId} {a : BitVec w1.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w1 a)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w2 (BitVec.truncate w2.bits a) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.trunc w1 w2) [v1] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .int w2 (BitVec.truncate w2.bits a)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    h1, Val.asInt, ↓reduceDIte]

theorem wpOps_cons_zext_erased {w1 w2 : W} {v1 : VarId} {a : BitVec w1.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w1 a)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w2 (BitVec.zeroExtend w2.bits a) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.zext w1 w2) [v1] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .int w2 (BitVec.zeroExtend w2.bits a)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    h1, Val.asInt, ↓reduceDIte]

theorem wpOps_cons_sext_erased {w1 w2 : W} {v1 : VarId} {a : BitVec w1.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w1 a)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w2 (BitVec.signExtend w2.bits a) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.sext w1 w2) [v1] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .int w2 (BitVec.signExtend w2.bits a)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    h1, Val.asInt, ↓reduceDIte]

theorem wpOps_cons_boolNot_erased {v1 : VarId} {a : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .bool a)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (!a) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure .boolNot [v1] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .bool (!a)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    h1, Val.asBool]

theorem wpOps_cons_boolAnd_erased {v1 v2 : VarId} {a b : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .bool a) (h2 : envGet env v2 = .bool b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (a && b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure .boolAnd [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .bool (a && b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, h1, h2, Val.asBool]

theorem wpOps_cons_boolOr_erased {v1 v2 : VarId} {a b : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .bool a) (h2 : envGet env v2 = .bool b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (a || b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure .boolOr [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .bool (a || b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, h1, h2, Val.asBool]

theorem wpOps_cons_boolXor_erased {v1 v2 : VarId} {a b : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .bool a) (h2 : envGet env v2 = .bool b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (xor a b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure .boolXor [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .bool (xor a b)) ?_ hRest
  simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil, argAt, List.getD_cons_zero,
    List.getD_cons_succ, h1, h2, Val.asBool]

theorem wpOps_cons_bin_add_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a + b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .add w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

theorem wpOps_cons_bin_sub_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a - b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .sub w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

theorem wpOps_cons_bin_and_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a &&& b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .and w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

theorem wpOps_cons_bin_or_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a ||| b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .or w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

theorem wpOps_cons_bin_xor_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a ^^^ b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .xor w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

theorem wpOps_cons_bin_shl_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a <<< (b.toNat % w.bits)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .shl w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

theorem wpOps_cons_bin_lshr_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a >>> (b.toNat % w.bits)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .lshr w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

theorem wpOps_cons_bin_ashr_erased {w : W} {v1 v2 : VarId} {a b : BitVec w.bits}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int w a) (h2 : envGet env v2 = .int w b)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a.sshiftRight (b.toNat % w.bits)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.bin .ashr w) [v1, v2] :: rest) env k :=
  wpOps_cons_bin_erased h1 h2 hRest

syntax (name := wpPureFastStepTac) "wp_pure_fast_step" : tactic

end

public meta section

open Lean Meta Elab Tactic in
@[tactic wpPureFastStepTac]
public def elabWpPureFastStep : Tactic := fun _ => do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  guard (ty.isAppOfArity ``AtomSep.Entails 2)
  let rhs := ty.appArg!.consumeMData
  guard (rhs.isAppOfArity ``ProofLib.V4.wpOps 10)
  let ops := rhs.getAppArgs[7]!.consumeMData
  guard (ops.isAppOfArity ``List.cons 3)
  let op := ops.getAppArgs[1]!.consumeMData
  guard (op.isAppOfArity ``ProofLib.V4.Op.pure 2)
  let pop := op.getAppArgs[0]!.consumeMData
  if pop.isAppOfArity ``ProofLib.V4.CorePureOp.const 2 then
    evalTactic (← `(tactic| refine wpOps_cons_const_erased ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.const128 1 then
    evalTactic (← `(tactic| refine wpOps_cons_const128_erased ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.constBool 1 then
    evalTactic (← `(tactic| refine wpOps_cons_constBool_erased ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.symAddr 2 then
    evalTactic (← `(tactic| refine wpOps_cons_symAddr_erased ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.allocaAddr 2 then
    evalTactic (← `(tactic| refine wpOps_cons_allocaAddr_erased ?_))
  else if pop.isConstOf ``ProofLib.V4.CorePureOp.tlsBase then
    evalTactic (← `(tactic| refine wpOps_cons_tlsBase_erased ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.bin 2 then
    let bop := pop.getAppArgs[0]!.consumeMData
    if bop.isConstOf ``ProofLib.V4.BinOp.add then
      evalTactic (← `(tactic| refine wpOps_cons_bin_add_erased rfl rfl ?_))
    else if bop.isConstOf ``ProofLib.V4.BinOp.sub then
      evalTactic (← `(tactic| refine wpOps_cons_bin_sub_erased rfl rfl ?_))
    else if bop.isConstOf ``ProofLib.V4.BinOp.and then
      evalTactic (← `(tactic| refine wpOps_cons_bin_and_erased rfl rfl ?_))
    else if bop.isConstOf ``ProofLib.V4.BinOp.or then
      evalTactic (← `(tactic| first
        | refine wpOps_cons_or_zero_erased rfl rfl ?_
        | refine wpOps_cons_bin_or_erased rfl rfl ?_))
    else if bop.isConstOf ``ProofLib.V4.BinOp.xor then
      evalTactic (← `(tactic| refine wpOps_cons_bin_xor_erased rfl rfl ?_))
    else if bop.isConstOf ``ProofLib.V4.BinOp.shl then
      evalTactic (← `(tactic| refine wpOps_cons_bin_shl_erased rfl rfl ?_))
    else if bop.isConstOf ``ProofLib.V4.BinOp.lshr then
      evalTactic (← `(tactic| refine wpOps_cons_bin_lshr_erased rfl rfl ?_))
    else if bop.isConstOf ``ProofLib.V4.BinOp.ashr then
      evalTactic (← `(tactic| refine wpOps_cons_bin_ashr_erased rfl rfl ?_))
    else
      evalTactic (← `(tactic| refine wpOps_cons_bin_erased rfl rfl ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.cmp 2 then
    evalTactic (← `(tactic| refine wpOps_cons_cmp_erased rfl rfl ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.ovf 2 then
    evalTactic (← `(tactic| refine wpOps_cons_ovf_fast_erased rfl rfl ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.trunc 2 then
    evalTactic (← `(tactic| refine wpOps_cons_trunc_erased rfl ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.zext 2 then
    evalTactic (← `(tactic| refine wpOps_cons_zext_erased rfl ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.sext 2 then
    evalTactic (← `(tactic| refine wpOps_cons_sext_erased rfl ?_))
  else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.select 1 then
    let selTy := pop.getAppArgs[0]!.consumeMData
    if selTy.isAppOfArity ``ProofLib.V4.Ty.int 1 then
      evalTactic (← `(tactic| refine wpOps_cons_select_erased rfl rfl rfl ?_))
    else if selTy.isConstOf ``ProofLib.V4.Ty.bool then
      evalTactic (← `(tactic| refine wpOps_cons_select_bool_erased rfl rfl rfl ?_))
    else failure
  else if pop.isConstOf ``ProofLib.V4.CorePureOp.boolNot then
    evalTactic (← `(tactic| refine wpOps_cons_boolNot_erased rfl ?_))
  else if pop.isConstOf ``ProofLib.V4.CorePureOp.boolAnd then
    evalTactic (← `(tactic| refine wpOps_cons_boolAnd_erased rfl rfl ?_))
  else if pop.isConstOf ``ProofLib.V4.CorePureOp.boolOr then
    evalTactic (← `(tactic| refine wpOps_cons_boolOr_erased rfl rfl ?_))
  else if pop.isConstOf ``ProofLib.V4.CorePureOp.boolXor then
    evalTactic (← `(tactic| refine wpOps_cons_boolXor_erased rfl rfl ?_))
  else
    failure

end


end VerifiedLibraries.Musl.Snprintf
