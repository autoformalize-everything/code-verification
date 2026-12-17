/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

import ProofLib.Pure.Align
import ProofLib.Pure.Bytes

/-!
# Flat-Environment O(1) WP Stepping Helpers for `Rt/` V4 Proofs (`V4StepHelpers`)

Thin wrappers around `ProofLib.Core.V4.Tactics` (`wpOps_*_erased`, `wpTerm_*_erased`) and
`ProofLib.Arm64.V4.Upper` that bind each evaluated pure value, store payload, call argument list,
and branch argument list to a flat term before recursing into `wpOps` / `wpBlockTerm`, preventing
exponential `env` term growth on multi-block functions.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.RtV4

open AsmCore Arm64.Process AtomSep ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

public section

theorem bv_page_lo12_add (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0x0000000000000fff#64) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

theorem wpBlockTerm_step_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop)
    (blkId : BlockId) (args : List Val) (blk : V4Block)
    (hBlk : fn.blocks[blkId]? = some blk) (P : SepProp)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hBody

theorem wpOps_pure_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {op : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} (v : Val)
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  wpOps_pure_erased_step_val (A := arm64V4Arch) hv h

theorem wpOps_skipPure_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {env env' : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hStep : stepPurePrefix envCtx.symAddr ab cfg.tlsBase ops env = (env', rest))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  wpOps_skipPure_erased_eq (A := arm64V4Arch) hStep hCont

theorem wpOps_load_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (v : Val)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hDec : Val.decodeLE w bs = v)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := addr) (dq := dq) (bs := bs) (F := P)
    hAddr hLen (by
      rw [arm64V4Arch_logic_sepConj, hDec]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) hRest)

theorem wpOps_loadAtm_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (v : Val)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hDec : Val.decodeLE w bs = v)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.loadAtm w ord addrVar :: rest) env k :=
  wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) (a := addr) (dq := dq) (bs := bs) (F := P)
    hAddr hLen (by
      rw [arm64V4Arch_logic_sepConj, hDec]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) hRest)

theorem wpOps_store_full_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (addr : BitVec 64) (oldBs newBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hRest : (P ∗ ptsTo addr .full newBs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  wpOps_store_full_erased (A := arm64V4Arch) (a := addr) (oldBs := oldBs) (F := P)
    hAddr hLen (by
      rw [arm64V4Arch_logic_sepConj, hEnc]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) hRest)

theorem wpOps_store_uninit_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (addr : BitVec 64) (newBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hRest : (P ∗ ptsTo addr .full newBs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  wpOps_store_uninit_erased (A := arm64V4Arch) (a := addr) (F := P)
    hAddr (by
      rw [arm64V4Arch_logic_sepConj, hEnc]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) hRest)

theorem wpOps_storeAtm_full_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (addr : BitVec 64) (oldBs newBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hRest : (P ∗ ptsTo addr .full newBs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.storeAtm w ord addrVar valVar :: rest) env k :=
  wpOps_storeAtm_full_erased (A := arm64V4Arch) (a := addr) (oldBs := oldBs) (F := P)
    hAddr hLen (by
      rw [arm64V4Arch_logic_sepConj, hEnc]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) hRest)

theorem wpOps_call_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (spec : V4CallSpec SepProp) (argVals : List Val)
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post argVals retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre argVals ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  wpOps_call_erased_rule (A := arm64V4Arch) (spec := spec) (F := P) (hCall := hCall)
    (hPre := by rw [arm64V4Arch_logic_sepConj, hArgs]; exact Entails.rfl)
    (hCont := fun retVals => by
      rw [arm64V4Arch_logic_sepConj, hArgs]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) (hRest retVals))

theorem wpTerm_condBr_true {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp} (tVals : List Val)
    (hCond : (envGet env cVar).asBool = true)
    (hArgs : envGetList env tArgs = tVals)
    (h : P ⊢ jump tId tVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.condBr cVar tId tArgs fId fArgs) env := by
  apply wpTerm_condBr_erased (A := arm64V4Arch)
  rw [hCond]; simp only [↓reduceIte, hArgs]
  exact h

theorem wpTerm_condBr_false {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp} (fVals : List Val)
    (hCond : (envGet env cVar).asBool = false)
    (hArgs : envGetList env fArgs = fVals)
    (h : P ⊢ jump fId fVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.condBr cVar tId tArgs fId fArgs) env := by
  apply wpTerm_condBr_erased (A := arm64V4Arch)
  rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte, hArgs]
  exact h

theorem wpTerm_br_eq {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tId : BlockId} {tArgs : List VarId} {env : List Val} {P : SepProp} (tVals : List Val)
    (hArgs : envGetList env tArgs = tVals)
    (h : P ⊢ jump tId tVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.br tId tArgs) env := by
  apply wpTerm_br_erased (A := arm64V4Arch)
  rw [hArgs]
  exact h

theorem wpTerm_ret_eq {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {retVars : List VarId} {env : List Val} {P : SepProp} (retVals : List Val)
    (hArgs : envGetList env retVars = retVals)
    (h : P ⊢ post retVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.ret retVars) env := by
  apply wpTerm_ret_erased (A := arm64V4Arch)
  rw [hArgs]
  exact h

theorem decodeLE_w64 (v : BitVec 64) : Val.decodeLE .w64 (leBytes64 v) = .int .w64 v :=
  val_decodeLE_w64 v

theorem decodeLE_w32 (v : BitVec 32) : Val.decodeLE .w32 (leBytes32 v) = .int .w32 v :=
  val_decodeLE_w32 v

theorem decodeLE_w8 (v : BitVec 8) : Val.decodeLE .w8 [v] = .int .w8 v := rfl

theorem encodeLE_w64 (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl

theorem encodeLE_w32 (v : BitVec 32) : Val.encodeLE .w32 (.int .w32 v) = leBytes32 v := rfl

theorem encodeLE_w8 (v : BitVec 8) : Val.encodeLE .w8 (.int .w8 v) = [v] := rfl

end

end VerifiedLibraries.RustStd.RtV4
