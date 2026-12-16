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

/-!
# Shared Erased-Mode V4 WP Stepping Helpers (`Io.StdoutV4Helpers`)

Lightweight `O(1)` stepping lemmas for `wpFnTerm` / `wpBlockTerm` / `wpOps` over
`arm64V4Arch` in `LeakModel.erased` mode, used across the `Io.Stdout*` V4 proofs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.StdoutV4

open AtomSep ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

public theorem wpFnTerm_unfold_blk {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {args : List Val} {blk : V4Block} {P : SepProp}
    (hBlk : fn.blocks[fn.entry]? = some blk)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx fn.entry
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit args :=
  wpFnTerm_enter_erased (A := arm64V4Arch) hBlk hBody

public theorem wpBlockTerm_unfold_blk {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId : BlockId} {args : List Val} {blk : V4Block} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hBody

public theorem wpFnTerm_unfold_mk {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {args : List Val} {params : List Ty} {ops : List Op} {term : Term} {P : SepProp}
    (hBlk : fn.blocks[fn.entry]? = some { params, ops, term })
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx fn.entry
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost term env')) :
    P ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit args :=
  wpFnTerm_unfold_blk hBlk hBody

public theorem wpBlockTerm_unfold_mk {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId : BlockId} {args : List Val} {params : List Ty} {ops : List Op} {term : Term} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some { params, ops, term })
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  wpBlockTerm_unfold_blk hBlk hBody

public theorem wp_pure_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {pop : CorePureOp} {args : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {v : Val}
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env args) = v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure pop args :: rest) env k :=
  wpOps_pure_erased_step_val (A := arm64V4Arch) hv hCont

public theorem wp_assert_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {condVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.assert condVar :: rest) env k :=
  wpOps_assert_erased (A := arm64V4Arch) hCond hCont

public theorem wp_load_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hDec : Val.decodeLE w bs = v)
    (hPre : P ⊢ ptsTo addr dq bs ∗ F)
    (hCont : (F ∗ ptsTo addr dq bs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  Entails.trans hPre (wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen
    (by rw [hDec]; exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont))

public theorem wp_loadAtm_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hDec : Val.decodeLE w bs = v)
    (hPre : P ⊢ ptsTo addr dq bs ∗ F)
    (hCont : (F ∗ ptsTo addr dq bs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.loadAtm w ord addrVar :: rest) env k :=
  Entails.trans hPre (wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) hAddr hLen
    (by rw [hDec]; exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont))

public theorem wp_store_full_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {addr : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hPre : P ⊢ ptsTo addr .full oldBs ∗ F)
    (hCont : (F ∗ ptsTo addr .full newBs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hPre (wpOps_store_full_erased (A := arm64V4Arch) hAddr hLen
    (by rw [hEnc]; exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont))

public theorem wp_store_uninit_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {addr : BitVec 64} {newBs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hEnc : Val.encodeLE w (envGet env valVar) = newBs)
    (hPre : P ⊢ ptsToUninit addr w.bytes ∗ F)
    (hCont : (F ∗ ptsTo addr .full newBs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hPre (wpOps_store_uninit_erased (A := arm64V4Arch) hAddr
    (by rw [hEnc]; exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont))

public theorem wp_call_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env argVals : List Val}
    {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp}
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre argVals ∗ F)
    (hCont : ∀ rets : List Val, (spec.post argVals rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := onExit) (F := F) (spec := spec) hCall ?_ ?_
  · change P ⊢ spec.pre (envGetList env argVars) ∗ F
    rw [hArgs]; exact hPre
  · intro rets
    change (spec.post (envGetList env argVars) rets ∗ F) ⊢ _
    rw [hArgs]; exact hCont rets

public theorem wp_callInd_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env argVals : List Val} {fnPtr : BitVec 64}
    {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp}
    (hTgt : (envGet env tgtVar).as64 = fnPtr)
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.callsInd fnPtr cc spec)
    (hPre : P ⊢ spec.pre argVals ∗ F)
    (hCont : ∀ rets : List Val, (spec.post argVals rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.callInd tgtVar cc argVars :: rest) env k := by
  refine wpOps_callInd_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := onExit) (F := F) (spec := spec)
    (by change envCtx.callsInd _ _ _; rw [hTgt]; exact hCall) ?_ ?_
  · change P ⊢ spec.pre (envGetList env argVars) ∗ F
    rw [hArgs]; exact hPre
  · intro rets
    change (spec.post (envGetList env argVars) rets ∗ F) ⊢ _
    rw [hArgs]; exact hCont rets

public theorem wp_ret_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {retVars : List VarId} {env retVals : List Val}
    {P : SepProp}
    (hRets : envGetList env retVars = retVals)
    (hPost : P ⊢ post retVals) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret retVars) env') :=
  wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_erased (A := arm64V4Arch) (by rw [hRets]; exact hPost))

public theorem wp_br_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId} {env argVals : List Val}
    {P : SepProp}
    (hArgs : envGetList env argVars = argVals)
    (hJump : P ⊢ jump tgt argVals) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt argVars) env') :=
  wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) (by rw [hArgs]; exact hJump))

public theorem wp_condBr_true_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {condVar : VarId} {tArgs eArgs : List VarId}
    {env argVals : List Val} {P : SepProp}
    (hCond : (envGet env condVar).asBool = true)
    (hArgs : envGetList env tArgs = argVals)
    (hJump : P ⊢ jump tBlk argVals) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.condBr condVar tBlk tArgs eBlk eArgs) env') :=
  wpOps_nil_erased (A := arm64V4Arch)
    (wpTerm_condBr_true_erased (A := arm64V4Arch) hCond (by rw [hArgs]; exact hJump))

public theorem wp_condBr_false_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {condVar : VarId} {tArgs eArgs : List VarId}
    {env argVals : List Val} {P : SepProp}
    (hCond : (envGet env condVar).asBool = false)
    (hArgs : envGetList env eArgs = argVals)
    (hJump : P ⊢ jump eBlk argVals) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.condBr condVar tBlk tArgs eBlk eArgs) env') :=
  wpOps_nil_erased (A := arm64V4Arch)
    (wpTerm_condBr_false_erased (A := arm64V4Arch) hCond (by rw [hArgs]; exact hJump))

public theorem wp_tailCall_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {P F : SepProp} {spec : V4CallSpec SepProp}
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre argVals ∗ F)
    (hPost : ∀ rets : List Val, (spec.post argVals rets ∗ F) ⊢ tailPost rets) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.tailCall sym cc argVars) env') := by
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_tailCall_erased (A := arm64V4Arch) (F := F) hCall ?_ ?_)
  · change P ⊢ spec.pre (envGetList env argVars) ∗ F
    rw [hArgs]; exact hPre
  · intro rets
    change (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets
    rw [hArgs]; exact hPost rets

public theorem wp_tailCallInd_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {fnPtr : BitVec 64} {P F : SepProp} {spec : V4CallSpec SepProp}
    (hTgt : (envGet env tgtVar).as64 = fnPtr)
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.callsInd fnPtr cc spec)
    (hPre : P ⊢ spec.pre argVals ∗ F)
    (hPost : ∀ rets : List Val, (spec.post argVals rets ∗ F) ⊢ tailPost rets) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.tailCallInd tgtVar cc argVars) env') := by
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_tailCallInd_erased (A := arm64V4Arch) (F := F) hTgt hCall ?_ ?_)
  · change P ⊢ spec.pre (envGetList env argVars) ∗ F
    rw [hArgs]; exact hPre
  · intro rets
    change (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets
    rw [hArgs]; exact hPost rets

public theorem decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (Arm64.leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE (w := .w64) (v := .int .w64 v) rfl

public theorem decodeLE_w32_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (Arm64.leBytes32 v) = .int .w32 v :=
  Val.decodeLE_encodeLE (w := .w32) (v := .int .w32 v) rfl

public theorem decodeLE_w16_leBytes16 (v : BitVec 16) :
    Val.decodeLE .w16 (Arm64.leBytes16 v) = .int .w16 v :=
  Val.decodeLE_encodeLE (w := .w16) (v := .int .w16 v) rfl

public theorem decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b :=
  Val.decodeLE_encodeLE (w := .w8) (v := .int .w8 b) rfl

public theorem encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v := rfl

public theorem encodeLE_w32 (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = Arm64.leBytes32 v := rfl

public theorem encodeLE_w16 (v : BitVec 16) :
    Val.encodeLE .w16 (.int .w16 v) = Arm64.leBytes16 v := rfl

public theorem sepConj_pure_intro_l {φ : Prop} {P Q F : SepProp}
    (hφ : φ) (hQF : P ⊢ Q ∗ F) : P ⊢ (⌜φ⌝ ∗ Q) ∗ F := by
  rw [sepConj_assoc]
  exact pure_sepConj_intro_left hφ hQF

public theorem sepConj_pure_elim_l {φ : Prop} {Q F R : SepProp}
    (h : φ → (Q ∗ F ⊢ R)) : (⌜φ⌝ ∗ Q) ∗ F ⊢ R := by
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left h

public theorem wp_pure_const {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : W} {c : BitVec w.bits} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w c :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.const w c) [] :: rest) env k :=
  wp_pure_step rfl hCont

public theorem wp_pure_const128 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {c : BitVec 128} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 c :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.const128 c) [] :: rest) env k :=
  wp_pure_step rfl hCont

public theorem wp_pure_constBool {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {b : Bool} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool b :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.constBool b) [] :: rest) env k :=
  wp_pure_step rfl hCont

public theorem wp_pure_allocaAddr {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {slot : AllocaId} {off : Int} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {res : BitVec 64}
    (hRes : ab slot + BitVec.ofInt 64 off = res)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.allocaAddr slot off) [] :: rest) env k :=
  wp_pure_step (by simp [evalCorePureOp, hRes]) hCont

public theorem wp_pure_symAddr {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {sym : SymId} {off : Int} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {res : BitVec 64}
    (hRes : envCtx.symAddr sym + BitVec.ofInt 64 off = res)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.symAddr sym off) [] :: rest) env k :=
  wp_pure_step (by simp [evalCorePureOp, hRes]) hCont

public theorem wp_pure_tlsBase {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 cfg.tlsBase :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure .tlsBase [] :: rest) env k :=
  wp_pure_step rfl hCont

public theorem wp_pure_bin {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {bop : BinOp} {w : W} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b res : BitVec w.bits}
    (hx : envGet env x = .int w a) (hy : envGet env y = .int w b)
    (hRes : evalBinOp bop w a b = res)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.bin bop w) [x, y] :: rest) env k :=
  wp_pure_step (by
    dsimp only [envGetList, List.map]; rw [hx, hy]; simp [evalCorePureOp, argAt, Val.asInt, hRes]) hCont

public theorem wp_pure_or_zero_l {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : W} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {b : BitVec w.bits}
    (hx : envGet env x = .int w (0#w.bits)) (hy : envGet env y = .int w b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w b :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.bin .or w) [x, y] :: rest) env k :=
  wp_pure_bin hx hy (by simp [evalBinOp, BitVec.zero_or]) hCont

public theorem wp_pure_add {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : W} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b : BitVec w.bits}
    (hx : envGet env x = .int w a) (hy : envGet env y = .int w b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a + b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.bin .add w) [x, y] :: rest) env k :=
  wp_pure_bin hx hy rfl hCont

public theorem wp_pure_sub {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : W} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b : BitVec w.bits}
    (hx : envGet env x = .int w a) (hy : envGet env y = .int w b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a - b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.bin .sub w) [x, y] :: rest) env k :=
  wp_pure_bin hx hy rfl hCont

public theorem wp_pure_and {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : W} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b : BitVec w.bits}
    (hx : envGet env x = .int w a) (hy : envGet env y = .int w b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a &&& b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.bin .and w) [x, y] :: rest) env k :=
  wp_pure_bin hx hy rfl hCont

public theorem wp_pure_or {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : W} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b : BitVec w.bits}
    (hx : envGet env x = .int w a) (hy : envGet env y = .int w b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (a ||| b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.bin .or w) [x, y] :: rest) env k :=
  wp_pure_bin hx hy rfl hCont

public theorem wp_pure_zext {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {src dst : W} {x : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a : BitVec src.bits}
    (hx : envGet env x = .int src a)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int dst (a.zeroExtend dst.bits) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.zext src dst) [x] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hx]; simp [evalCorePureOp, argAt, Val.asInt]) hCont

public theorem wp_pure_sext {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {src dst : W} {x : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a : BitVec src.bits}
    (hx : envGet env x = .int src a)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int dst (a.signExtend dst.bits) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.sext src dst) [x] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hx]; simp [evalCorePureOp, argAt, Val.asInt]) hCont

public theorem wp_pure_trunc {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {src dst : W} {x : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a : BitVec src.bits}
    (hx : envGet env x = .int src a)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int dst (a.truncate dst.bits) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.trunc src dst) [x] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hx]; simp [evalCorePureOp, argAt, Val.asInt]) hCont

public theorem wp_pure_cmp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {p : CmpPred} {w : W} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b : BitVec w.bits} {res : Bool}
    (hx : envGet env x = .int w a) (hy : envGet env y = .int w b)
    (hRes : evalCmpPred p w a b = res)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.cmp p w) [x, y] :: rest) env k :=
  wp_pure_step (by
    dsimp only [envGetList, List.map]; rw [hx, hy]; simp [evalCorePureOp, argAt, Val.asInt, hRes]) hCont

public theorem wp_pure_boolNot {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {x : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {b : Bool}
    (hx : envGet env x = .bool b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (!b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure .boolNot [x] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hx]; simp [evalCorePureOp, argAt]) hCont

public theorem wp_pure_boolAnd {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b : Bool}
    (hx : envGet env x = .bool a) (hy : envGet env y = .bool b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (a && b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure .boolAnd [x, y] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hx, hy]; simp [evalCorePureOp, argAt]) hCont

public theorem wp_pure_boolOr {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b : Bool}
    (hx : envGet env x = .bool a) (hy : envGet env y = .bool b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (a || b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure .boolOr [x, y] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hx, hy]; simp [evalCorePureOp, argAt]) hCont

public theorem wp_pure_select_true {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {ty : Ty} {c x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vx : Val}
    (hc : envGet env c = .bool true) (hx : envGet env x = vx) (hty : vx.ty = ty)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (vx :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.select ty) [c, x, y] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hc, hx]; simp [evalCorePureOp, argAt, hty]) hCont

public theorem wp_pure_select_false {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {ty : Ty} {c x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vy : Val}
    (hc : envGet env c = .bool false) (hy : envGet env y = vy) (hty : vy.ty = ty)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (vy :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.select ty) [c, x, y] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hc, hy]; simp [evalCorePureOp, argAt, hty]) hCont

public theorem wp_pure_un {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {uop : UnOp} {w : W} {x : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a res : BitVec w.bits}
    (hx : envGet env x = .int w a) (hRes : evalUnOp uop w a = res)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.un uop w) [x] :: rest) env k :=
  wp_pure_step (by dsimp only [envGetList, List.map]; rw [hx]; simp [evalCorePureOp, argAt, Val.asInt, hRes]) hCont

public theorem wp_pure_insertBits {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {w : W} {lo width : Nat} {x y : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {a b res : BitVec w.bits}
    (hx : envGet env x = .int w a) (hy : envGet env y = .int w b)
    (hRes : bvInsertBits lo width a b = res)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.insertBits w lo width) [x, y] :: rest) env k :=
  wp_pure_step (by
    dsimp only [envGetList, List.map]; rw [hx, hy]; simp [evalCorePureOp, argAt, Val.asInt, hRes]) hCont

public theorem abiCallOk_absorb_ctx {onExit : Arm64.Process.ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => P ∗ spec.pre rb
        post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hok rb cap hsp hcap)
  exact Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx)))
    (Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hP)) (by dsimp only; sep_perm))

public theorem encodeLE_w8 (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

public theorem atomLiveVeneersLoaded_of_allowed (atom : AtomSep.ObjLink.CodeAtom) (hints : Arm64AtomHints)
    (pl : AtomSep.ObjLink.LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then allowed.contains r.offset
        else true
      else true) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs ?_
  intro r hr hkind hlive
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with hk | hk <;> simp [hk]
  have hany : hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hdead, hle, hlt⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hdead, hle, hlt]⟩
  simp only [hk, hany, ↓reduceIte] at hall
  exact hnone r.offset (List.contains_iff_mem.mp hall)

@[expose] public def scrubDeadTerm (deadIds : List Nat) : Term → Term
  | .br t args => .br t (if deadIds.contains t then [] else args)
  | .condBr c t tArgs f fArgs =>
      .condBr c t (if deadIds.contains t then [] else tArgs)
        f (if deadIds.contains f then [] else fArgs)
  | t => t

@[expose] public def markDeadBlock (deadIds : List Nat) (i : Nat) (b : V4Block) : V4Block :=
  if deadIds.contains i then { params := [], ops := [], term := .unreachable }
  else { b with term := scrubDeadTerm deadIds b.term }

@[expose] public def markDeadBlocks (deadIds : List Nat) : Nat → List V4Block → List V4Block
  | _, [] => []
  | i, b :: bs => markDeadBlock deadIds i b :: markDeadBlocks deadIds (i + 1) bs

@[expose] public def markDeadFn (deadIds : List Nat) (fn : V4Fn) : V4Fn :=
  { fn with blocks := markDeadBlocks deadIds 0 fn.blocks }

end VerifiedLibraries.RustStd.StdoutV4
