/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import ProofLib.Core.V4.L2
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignumModel

/-!
# Shared ProofLib V4 Shallow Helpers for `Float/Flt2Dec`
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common`)

Placement-generic live-prefix code-atom slicing, `ProofLib.V4.Shallow` &
`ProofLib.Core.V4.Tactics.ErasedStep`-backed `wpBlockTerm`/`wpOps`/`wpTerm` stepping helpers,
and pure `readSlice`/`writeSlice` lemmas for `Big32x40` buffers.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.FloatV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd

/-! ## 1. Live-Prefix CodeAtom Slicing -/

/-- Prefix slice of `a` keeping bytes `[0, liveEnd)` and relocations strictly below `liveEnd`. -/
@[expose] def sliceCodeAtomPrefix (a : CodeAtom) (liveEnd : Nat) : CodeAtom :=
  { id := a.id
    align := a.align
    bytes := a.bytes.take liveEnd
    relocs := a.relocs.filter (fun r => r.offset < liveEnd) }

/-- Extract `CodeAtomLoaded` on the live prefix `[0, liveEnd)` of an atom (dropping trailing dead
    panic blocks and their relocations without changing `pl`). -/
theorem codeAtomLoaded_prefix {atom : CodeAtom} {pl : LinkPlacement} {liveEnd : Nat}
    (hvalid : validCodeSubrange atom 0 liveEnd = true)
    (hsub : validSlicedSubAtom atom (sliceCodeAtomPrefix atom liveEnd) 0 liveEnd = true)
    (hlen : liveEnd = (sliceCodeAtomPrefix atom liveEnd).bytes.length)
    (hlen4 : (sliceCodeAtomPrefix atom liveEnd).bytes.length % 4 = 0)
    (hrels_in : (sliceCodeAtomPrefix atom liveEnd).relocs.all
      (fun r => r.offset % 4 == 0 &&
        decide (r.offset + 4 ≤ (sliceCodeAtomPrefix atom liveEnd).bytes.length)) = true) :
    CodeAtomLoaded atom pl ⊢ CodeAtomLoaded (sliceCodeAtomPrefix atom liveEnd) pl := by
  have hrange : CodeAtomLoaded atom pl ⊢ CodeAtomRangeLoaded atom pl 0 liveEnd := by
    unfold CodeAtomLoaded CodeAtomRangeLoaded
    refine sepExists_elim fun slice => ?_
    refine pure_sepConj_elim_left fun hreal => ?_
    have hb := codeAtomRealizesSlice_bounds hreal
    have hrangeReal := codeAtomRangeRealizesSlice_of_full hvalid hreal
    have hle : liveEnd ≤ slice.length := by
      rw [hb.2.1]
      unfold validCodeSubrange at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid.1.1.2.2
    have hsplit : slice = slice.take liveEnd ++ slice.drop liveEnd :=
      (List.take_append_drop liveEnd slice).symm
    have hlen_sum : (slice.take liveEnd).length + (slice.drop liveEnd).length ≤ 2 ^ 64 := by
      simp only [List.length_take, List.length_drop]
      have : slice.length ≤ 2 ^ 48 := by omega
      omega
    have hca : codeAt (pl.atomAddr atom.id) slice =
        codeAt (pl.atomAddr atom.id) (slice.take liveEnd) ∗
          codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 (slice.take liveEnd).length) (slice.drop liveEnd) := by
      conv => lhs; rw [hsplit]
      exact codeAt_append hlen_sum
    refine Entails.trans (Entails.of_eq hca) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans ?_
      (sepExists_intro (Φ := fun s =>
        ⌜codeAtomRangeRealizesSlice atom pl 0 liveEnd s = true⌝ ∗
          codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) s)
        (slice.take liveEnd))
    have hadd0 : pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id := by bv_omega
    rw [hadd0]
    exact Entails.trans (by sep_perm : codeAt (pl.atomAddr atom.id) (slice.take liveEnd) ⊢
      emp ∗ codeAt (pl.atomAddr atom.id) (slice.take liveEnd))
      (sepConj_mono (pure_intro (by simpa [List.drop_zero, Nat.sub_zero] using hrangeReal)) Entails.rfl)
  exact Entails.trans hrange
    (Entails.trans (CodeAtomRangeLoaded.of_slicedSubAtom hsub)
      (CodeAtomRangeLoaded.zero_to_full hlen hlen4 hrels_in))

/-! ## 2. Erased-Mode WP Monotonicity -/

theorem wpOps_conseq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp} {P Q : SepProp}
    (hPQ : P ⊢ Q)
    (hQ : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  Entails.trans hPQ hQ

theorem wpBlockTerm_conseq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {blkId : BlockId} {args : List Val} {P Q : SepProp}
    (hPQ : P ⊢ Q)
    (hQ : Q ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  Entails.trans hPQ hQ

theorem val_asInt_w8 (x : BitVec 8) : Val.asInt .w8 (.int .w8 x) = x := rfl
theorem val_asInt_w16 (x : BitVec 16) : Val.asInt .w16 (.int .w16 x) = x := rfl
theorem val_asInt_w32 (x : BitVec 32) : Val.asInt .w32 (.int .w32 x) = x := rfl
theorem val_asInt_w64 (x : BitVec 64) : Val.asInt .w64 (.int .w64 x) = x := rfl
theorem val_as64_int (x : BitVec 64) : Val.as64 (.int .w64 x) = x := rfl
theorem val_as128_v128 (x : BitVec 128) : Val.as128 (.v128 x) = x := rfl
theorem val_asBool_bool (b : Bool) : Val.asBool (.bool b) = b := rfl

theorem bv64_lshr_32_norm (x : BitVec 64) : x >>> ((0x20#64 : BitVec 64).toNat % 64) = x >>> 32 := rfl
theorem bv64_shl_2_norm (x : BitVec 64) : x <<< ((0x2#64 : BitVec 64).toNat % 64) = x <<< 2 := rfl
theorem bv64_add_ofInt_0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x + 0#64 := rfl
theorem bv64_add_ofInt_16 (x : BitVec 64) : x + BitVec.ofInt 64 16 = x + 0x10#64 := rfl
theorem bv64_add_ofInt_32 (x : BitVec 64) : x + BitVec.ofInt 64 32 = x + 0x20#64 := rfl
theorem bv64_add_ofInt_64 (x : BitVec 64) : x + BitVec.ofInt 64 64 = x + 0x40#64 := rfl
theorem bv64_add_ofInt_96 (x : BitVec 64) : x + BitVec.ofInt 64 96 = x + 0x60#64 := rfl
theorem bv64_add_ofInt_128 (x : BitVec 64) : x + BitVec.ofInt 64 128 = x + 0x80#64 := rfl

theorem bv64_sub4_add_add4 (base off : BitVec 64) : base - 4#64 + off + 4#64 = base + off := by
  bv_omega

theorem bv64_sub4_add_0 (base : BitVec 64) : base - 4#64 + (0#64 <<< 2) = base - 4#64 + BitVec.ofNat 64 (4 * (0 + 0)) := by
  bv_omega

theorem bv32_zext64_toNat_eq (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  have := x.isLt; simp [BitVec.toNat_setWidth]; omega

theorem bv32_zext64_toNat_lt (x : BitVec 32) : (x.zeroExtend 64).toNat < 2 ^ 32 := by
  rw [bv32_zext64_toNat_eq]; exact x.isLt

/-! ## 2b. `ProofLib.Core.V4.Tactics` & `ProofLib.V4.Shallow`-Backed Erased Steppers -/

theorem wpBlockTerm_step_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (blkId : BlockId) (args : List Val) (blk : V4Block)
    (hBlk : fn.blocks[blkId]? = some blk) (P : SepProp)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hBody

theorem wpOps_nil_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k :=
  ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) h

theorem wpOps_cons_pure_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (op : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := arm64V4Arch) rfl h

theorem wpOps_skipPure_bind {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCont : ∀ (env' : List Val) (rest : List Op),
      (env', rest) = ProofLib.V4.Tactics.stepPurePrefix envCtx.symAddr ab cfg.tlsBase ops env →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) (hCont _ _ rfl)

theorem wpOps_cons_load_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen
    (by rw [arm64V4Arch.logic.sepConj_comm]; exact hRest)

theorem wpOps_cons_load_ro_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (dq : Dfrac) (fullBs : List (BitVec 8)) (off : Nat)
    (sliceBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hSlice : AtomSep.Pure.readSlice fullBs off w.bytes = sliceBs)
    (hRest : (ptsTo base dq fullBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w sliceBs :: env) k) :
    (ptsTo base dq fullBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_load_slice_erased (A := arm64V4Arch) hAddr hBnd (by
    have hEq : (fullBs.drop off).take w.bytes = sliceBs := hSlice
    rw [hEq]; exact hRest)

theorem wpOps_cons_store_full_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_full_erased (A := arm64V4Arch) hAddr hLen
    (by rw [arm64V4Arch.logic.sepConj_comm]; exact hRest)

theorem wpOps_cons_store_uninit_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) hAddr
    (by rw [arm64V4Arch.logic.sepConj_comm]; exact hRest)

theorem wpOps_cons_store_bupd_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P Q : SepProp) (addr : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hBupd : P ⊢ |==> (ptsToUninit addr w.bytes ∗ Q))
    (hRest : (Q ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := arm64V4Arch) hAddr hBupd
    (by rw [arm64V4Arch.logic.sepConj_comm]; exact hRest)

theorem wpOps_cons_store_slice_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (fullBs : List (BitVec 8)) (off : Nat)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hRest : (ptsTo base .full (AtomSep.Pure.writeSlice fullBs off
        (Val.encodeLE w (envGet env valVar))) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full fullBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_slice_erased (A := arm64V4Arch) hAddr hBnd (by
    have hLen : (Val.encodeLE w (envGet env valVar)).length = w.bytes := Val.encodeLE_length w _
    have hEq : fullBs.take off ++ Val.encodeLE w (envGet env valVar) ++ fullBs.drop (off + w.bytes) =
        AtomSep.Pure.writeSlice fullBs off (Val.encodeLE w (envGet env valVar)) := by
      unfold AtomSep.Pure.writeSlice; rw [hLen]
    rw [hEq]; exact hRest)

theorem wpOps_cons_call_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (spec : V4CallSpec SepProp) (P : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (Entails.refl _) (fun retVals => by rw [arm64V4Arch.logic.sepConj_comm]; exact hRest retVals)

theorem wpTerm_ret_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (retVars : List VarId) (env : List Val) (P : SepProp)
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.ret retVars) env :=
  ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) h

theorem wpTerm_br_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (tgt : BlockId) (argVars : List VarId) (env : List Val) (P : SepProp)
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.br tgt argVars) env :=
  ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) h

theorem wpTerm_condBr_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (cVar : VarId) (tId : BlockId) (tArgs : List VarId) (fId : BlockId) (fArgs : List VarId)
    (env : List Val) (P : SepProp)
    (h : P ⊢ if (envGet env cVar).asBool then jump tId (envGetList env tArgs)
             else jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) h

/-- Step a `Shallow.interp` load on a single mutable/immutable `ptsTo` buffer via `ShallowHelpers`. -/
theorem wpOps_load_shallow_single_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    (hNw : base.toNat + fullBs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hCont :
      (ptsTo base dq fullBs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (Val.decodeLE w (AtomSep.Pure.readSlice fullBs off w.bytes) :: env) k) :
    (ptsTo base dq fullBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  let st := memStateSingleImmut dq base fullBs
  have hInterp : Shallow.interp (L := arm64V4Arch.logic) st = ptsTo base dq fullBs :=
    memStateSingleImmut_interp_eq dq base fullBs
  rw [← hInterp]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0)
    (o := ⟨.immut dq, ⟨base, fullBs.length⟩⟩) (off := off)
    rfl hNw (memStateSingleImmut_wellSized dq base fullBs) hAddr hBnd ?_
  rw [hInterp]
  exact hCont

/-- Step a `Shallow.interp` store on a single mutable `ptsTo` buffer via `ShallowHelpers`. -/
theorem wpOps_store_shallow_single_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    {base : BitVec 64} {fullBs : List (BitVec 8)} {off : Nat}
    (hNw : base.toNat + fullBs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hCont :
      (ptsTo base .full (AtomSep.Pure.writeSlice fullBs off
          (Val.encodeLE w (envGet env valVar))) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full fullBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  let st := memStateSingleMut base fullBs
  have hInterp : Shallow.interp (L := arm64V4Arch.logic) st = ptsTo base .full fullBs :=
    memStateSingleMut_interp_eq base fullBs
  rw [← hInterp]
  refine wpOps_cons_store_shallow_off_erased (st := st) (oid := 0)
    (o := ⟨.mut, ⟨base, fullBs.length⟩⟩) (off := off)
    rfl rfl hNw (memStateSingleMut_wellSized base fullBs) hAddr hBnd ?_
  have hPostEq :
      Shallow.interp (L := arm64V4Arch.logic)
        (st.storeVal w ⟨0, off, w.bytes⟩ (envGet env valVar)) =
      ptsTo base .full (AtomSep.Pure.writeSlice fullBs off (Val.encodeLE w (envGet env valVar))) := by
    change (ptsTo base .full _ ∗ emp) = _
    rw [sepConj_emp]
    congr 1
    simp [st, memStateSingleMut, memStateOfEntries, MemState.storeVal, MemState.writeSlice,
      MemState.writeOrigin, spliceBytes, AtomSep.Pure.writeSlice, Val.encodeLE_length,
      List.append_assoc]
  rw [hPostEq]
  exact hCont

theorem wpTerm_condBr_eval_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (cVar : VarId) (tId : BlockId) (tArgs : List VarId) (fId : BlockId) (fArgs : List VarId)
    (env : List Val) (P : SepProp) (c : Bool) (tVals fVals : List Val)
    (hc : (envGet env cVar).asBool = c)
    (ht : envGetList env tArgs = tVals)
    (hf : envGetList env fArgs = fVals)
    (h : P ⊢ if c then jump tId tVals else jump fId fVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
          (Term.condBr cVar tId tArgs fId fArgs) env := by
  refine wpTerm_condBr_erased envCtx bid jump post tailPost cVar tId tArgs fId fArgs env P ?_
  rw [hc, ht, hf]; exact h

theorem wpTerm_condBr_true_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (cVar : VarId) (tId : BlockId) (tArgs : List VarId) (fId : BlockId) (fArgs : List VarId)
    (env : List Val) (P : SepProp) (tVals : List Val)
    (hc : (envGet env cVar).asBool = true)
    (ht : envGetList env tArgs = tVals)
    (h : P ⊢ jump tId tVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
          (Term.condBr cVar tId tArgs fId fArgs) env := by
  refine wpTerm_condBr_erased envCtx bid jump post tailPost cVar tId tArgs fId fArgs env P ?_
  rw [hc, ht]; simpa using h

theorem wpTerm_condBr_false_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (cVar : VarId) (tId : BlockId) (tArgs : List VarId) (fId : BlockId) (fArgs : List VarId)
    (env : List Val) (P : SepProp) (fVals : List Val)
    (hc : (envGet env cVar).asBool = false)
    (hf : envGetList env fArgs = fVals)
    (h : P ⊢ jump fId fVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
          (Term.condBr cVar tId tArgs fId fArgs) env := by
  refine wpTerm_condBr_erased envCtx bid jump post tailPost cVar tId tArgs fId fArgs env P ?_
  rw [hc, hf]; simpa using h

theorem wpTerm_br_eval_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (tgt : BlockId) (argVars : List VarId) (env : List Val) (P : SepProp) (argVals : List Val)
    (hargs : envGetList env argVars = argVals)
    (h : P ⊢ jump tgt argVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.br tgt argVars) env := by
  refine wpTerm_br_erased envCtx bid jump post tailPost tgt argVars env P ?_
  rwa [hargs]

/-- Evaluate concrete `stepPurePrefix` / `envGet` / `envGetList` / `Val.as*` terms cleanly via
    definitional `dsimp only` (zero proof-term overhead, never unfolds `SepProp`). -/
macro "v4_eval_simp" : tactic =>
  `(tactic| dsimp only [
      ProofLib.V4.Tactics.stepPurePrefix, ProofLib.V4.evalCorePureOp,
      ProofLib.V4.evalBinOp, ProofLib.V4.evalUnOp,
      ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred,
      ProofLib.V4.evalAdc, ProofLib.V4.evalAdcCarry, ProofLib.V4.evalAdcOvf,
      ProofLib.V4.evalSbb, ProofLib.V4.evalSbbBorrow, ProofLib.V4.evalSbbOvf,
      VerifiedLibraries.RustStd.FloatV4.val_asInt_w8,
      VerifiedLibraries.RustStd.FloatV4.val_asInt_w16,
      VerifiedLibraries.RustStd.FloatV4.val_asInt_w32,
      VerifiedLibraries.RustStd.FloatV4.val_asInt_w64,
      VerifiedLibraries.RustStd.FloatV4.val_as64_int,
      VerifiedLibraries.RustStd.FloatV4.val_as128_v128,
      VerifiedLibraries.RustStd.FloatV4.val_asBool_bool,
      VerifiedLibraries.RustStd.FloatV4.bv64_lshr_32_norm,
      VerifiedLibraries.RustStd.FloatV4.bv64_shl_2_norm,
      VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_0,
      VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_16,
      VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_32,
      VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_64,
      VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_96,
      VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_128,
      ProofLib.V4.argAt, ProofLib.V4.envGetList, ProofLib.V4.envGet,
      ProofLib.V4.W.bits, ProofLib.V4.MemW.bytes,
      List.map, List.reverse, List.reverseAux, List.append_nil, List.cons_append, List.nil_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Option.getD_none,
      BitVec.ofNat_eq_ofNat, BitVec.cast_eq,
      ↓reduceDIte])

/-- Step past all leading pure ops in `wpOps` and reduce ONLY the bound `stepPurePrefix` pair via
    definitional `dsimp only` before substituting it into the goal. -/
macro "v4_skip_pure" : tactic =>
  `(tactic| (
      refine VerifiedLibraries.RustStd.FloatV4.wpOps_skipPure_bind fun _v4_env _v4_rest _v4_h => ?_
      dsimp only [
        ProofLib.V4.Tactics.stepPurePrefix, ProofLib.V4.evalCorePureOp,
        ProofLib.V4.evalBinOp, ProofLib.V4.evalUnOp,
        ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred,
        ProofLib.V4.evalAdc, ProofLib.V4.evalAdcCarry, ProofLib.V4.evalAdcOvf,
        ProofLib.V4.evalSbb, ProofLib.V4.evalSbbBorrow, ProofLib.V4.evalSbbOvf,
        VerifiedLibraries.RustStd.FloatV4.val_asInt_w8,
        VerifiedLibraries.RustStd.FloatV4.val_asInt_w16,
        VerifiedLibraries.RustStd.FloatV4.val_asInt_w32,
        VerifiedLibraries.RustStd.FloatV4.val_asInt_w64,
        VerifiedLibraries.RustStd.FloatV4.val_as64_int,
        VerifiedLibraries.RustStd.FloatV4.val_as128_v128,
        VerifiedLibraries.RustStd.FloatV4.val_asBool_bool,
        VerifiedLibraries.RustStd.FloatV4.bv64_lshr_32_norm,
        VerifiedLibraries.RustStd.FloatV4.bv64_shl_2_norm,
        VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_0,
        VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_16,
        VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_32,
        VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_64,
        VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_96,
        VerifiedLibraries.RustStd.FloatV4.bv64_add_ofInt_128,
        ProofLib.V4.argAt, ProofLib.V4.envGetList, ProofLib.V4.envGet,
        ProofLib.V4.W.bits, ProofLib.V4.MemW.bytes,
        List.map, List.reverse, List.reverseAux, List.append_nil, List.cons_append, List.nil_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Option.getD_none,
        BitVec.ofNat_eq_ofNat, BitVec.cast_eq,
        ↓reduceDIte] at _v4_h
      injection _v4_h with _v4_he _v4_hr
      rw [_v4_he, _v4_hr]; clear _v4_env _v4_rest _v4_he _v4_hr))

/-- Reduce `envGetList` / `envGet` argument lists after `wpTerm_{br,condBr_true,condBr_false}_erased`. -/
macro "v4_norm_args" : tactic =>
  `(tactic| dsimp only [
      ProofLib.V4.envGetList, ProofLib.V4.envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Option.getD_none])

/-! ## 3. Pure `Big32x40` `readSlice` / `writeSlice` Lemmas -/

theorem readSlice_big_size {arr : List (BitVec 32)} {sz : BitVec 64}
    (hlen : arr.length = 40) :
    AtomSep.Pure.readSlice (bigBufBytes arr sz) 160 8 = Arm64.leBytes64 sz := by
  unfold AtomSep.Pure.readSlice bigBufBytes
  have hl : (u32ListBytes arr).length = 160 := by rw [u32ListBytes_length, hlen]
  rw [List.drop_append, hl, List.drop_of_length_le (by omega), List.nil_append,
      Nat.sub_self, List.drop_zero, List.take_of_length_le (by simp [Arm64.leBytes64])]

theorem writeSlice_big_size {arr : List (BitVec 32)} {sz sz' : BitVec 64}
    (hlen : arr.length = 40) :
    AtomSep.Pure.writeSlice (bigBufBytes arr sz) 160 (Arm64.leBytes64 sz') = bigBufBytes arr sz' := by
  unfold AtomSep.Pure.writeSlice bigBufBytes
  have hl : (u32ListBytes arr).length = 160 := by rw [u32ListBytes_length, hlen]
  have h8 : (Arm64.leBytes64 sz').length = 8 := by simp [Arm64.leBytes64]
  rw [h8, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_of_length_le (by simp [hl, Arm64.leBytes64]), List.append_nil]

theorem readSlice_big_limb {arr : List (BitVec 32)} {sz : BitVec 64}
    (hlen : arr.length = 40) {i : Nat} (hi : i < 40) :
    AtomSep.Pure.readSlice (bigBufBytes arr sz) (4 * i) 4 = Arm64.leBytes32 (arr[i]'(by omega)) := by
  unfold AtomSep.Pure.readSlice bigBufBytes
  have hl : (u32ListBytes arr).length = 160 := by rw [u32ListBytes_length, hlen]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hl]; omega)]
  have hsl := u32ListBytes_slice (arr := arr) (i := i) (k := 1) (by omega)
  unfold AtomSep.Pure.readSlice at hsl
  have htk : (arr.drop i).take 1 = [arr[i]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [htk] at hsl
  simpa [u32ListBytes_cons, u32ListBytes_nil] using hsl

theorem writeSlice_big_limb {arr : List (BitVec 32)} {sz : BitVec 64}
    (hlen : arr.length = 40) {i : Nat} (hi : i < 40) (v : BitVec 32) :
    AtomSep.Pure.writeSlice (bigBufBytes arr sz) (4 * i) (Arm64.leBytes32 v) =
      bigBufBytes (arr.set i v) sz := by
  unfold AtomSep.Pure.writeSlice bigBufBytes
  have hl : (u32ListBytes arr).length = 160 := by rw [u32ListBytes_length, hlen]
  have h4 : (Arm64.leBytes32 v).length = 4 := by simp [Arm64.leBytes32]
  rw [h4, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ← List.append_assoc]
  congr 1
  have hw := u32ListBytes_write (arr := arr) (i := i) (repl := [v]) (by simp; omega)
  have hset : arr.set i v = arr.take i ++ [v] ++ arr.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop]
    simp [show i < arr.length by omega]
  rw [hset]
  simpa [u32ListBytes_cons, u32ListBytes_nil] using hw

theorem readSlice_u32_limb {arr : List (BitVec 32)} {i : Nat} (hi : i < arr.length) :
    AtomSep.Pure.readSlice (u32ListBytes arr) (4 * i) 4 = Arm64.leBytes32 arr[i] := by
  have hsl := u32ListBytes_slice (arr := arr) (i := i) (k := 1) (by omega)
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero] at hsl
  simpa [u32ListBytes_cons, u32ListBytes_nil] using hsl

theorem writeSlice_u32_limb {arr : List (BitVec 32)} {i : Nat} (hi : i < arr.length)
    (v : BitVec 32) :
    AtomSep.Pure.writeSlice (u32ListBytes arr) (4 * i) (Arm64.leBytes32 v) =
      u32ListBytes (arr.set i v) := by
  unfold AtomSep.Pure.writeSlice
  have h4 : (Arm64.leBytes32 v).length = 4 := by simp [Arm64.leBytes32]
  rw [h4]
  have hw := u32ListBytes_write (arr := arr) (i := i) (repl := [v]) (by simp; omega)
  have hset : arr.set i v = arr.take i ++ [v] ++ arr.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop]
    simp [hi]
  rw [hset]
  simpa [u32ListBytes_cons, u32ListBytes_nil] using hw

theorem readSlice_u32_4limbs {arr : List (BitVec 32)} {i : Nat} (hi : i + 4 ≤ arr.length) :
    AtomSep.Pure.readSlice (u32ListBytes arr) (4 * i) 16 =
      u32ListBytes [arr[i]'(by omega), arr[i + 1]'(by omega),
                    arr[i + 2]'(by omega), arr[i + 3]'(by omega)] := by
  have hsl := u32ListBytes_slice (arr := arr) (i := i) (k := 4) hi
  have htk : (arr.drop i).take 4 =
      [arr[i]'(by omega), arr[i + 1]'(by omega),
       arr[i + 2]'(by omega), arr[i + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [htk] at hsl
  exact hsl

theorem decodeLE_w32_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (Arm64.leBytes32 v) = .int .w32 v := by
  simp [Val.decodeLE]

theorem decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (Arm64.leBytes64 v) = .int .w64 v := by
  simp [Val.decodeLE]

theorem decodeLE_w16_leBytes16 (v : BitVec 16) :
    Val.decodeLE .w16 (Arm64.leBytes16 v) = .int .w16 v := by
  simp [Val.decodeLE]

theorem decodeLE_w8_singleton (v : BitVec 8) :
    Val.decodeLE .w8 [v] = .int .w8 v := rfl

theorem encodeLE_w32_int32 (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = Arm64.leBytes32 v := rfl

theorem encodeLE_w64_int64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v := rfl

theorem encodeLE_w128_v128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = Arm64.leBytes128 v := rfl

theorem encodeLE_w16_int16 (v : BitVec 16) :
    Val.encodeLE .w16 (.int .w16 v) = Arm64.leBytes16 v := rfl

theorem encodeLE_w8_int8 (v : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 v) = [v] := rfl

theorem leBytes128_zero : Arm64.leBytes128 0#128 = u32ListBytes [0#32, 0#32, 0#32, 0#32] := by
  decide

/-! ## 4. Cert 2 Refinement Wrapper -/

theorem arm64_lower_of_checkRaise {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [hP : SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {l1 l2 : V4Fn}
    (hL1 : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor l1)
    (hCert2 : ProofLib.V4.L2.checkRaise .erased l1 ProofLib.V4.L2.L2Hints.default l2 = true)
    (hAlloc : l2.allocas = l1.allocas := by rfl) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor l2 := by
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx hP l2 l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hP l1 l2
      ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; cases h)
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
      hCert2
  exact hL1.of_refines hAlloc Entails.rfl hRef

theorem arm64_lower_with_of_checkRaise {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [hP : SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {l1 l2 : V4Fn}
    (hL1 : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred l1)
    (hCert2 : ProofLib.V4.L2.checkRaise .erased l1 ProofLib.V4.L2.L2Hints.default l2 = true)
    (hAlloc : l2.allocas = l1.allocas := by rfl) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred l2 := by
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx hP l2 l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hP l1 l2
      ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; cases h)
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
      hCert2
  exact hL1.of_refines hAlloc Entails.rfl hRef

theorem arm64_lower_noTpidr_of_checkRaise {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [hP : SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {l1 l2 : V4Fn}
    (hL1 : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor l1)
    (hCert2 : ProofLib.V4.L2.checkRaise .erased l1 ProofLib.V4.L2.L2Hints.default l2 = true)
    (hAlloc : l2.allocas = l1.allocas := by rfl) :
    Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor l2 := by
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx hP l2 l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hP l1 l2
      ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; cases h)
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
      hCert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := l2) (fnLo := l1) hAlloc Entails.rfl hRef hL1

theorem arm64_lower_noTpidrWith_of_checkRaise {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [hP : SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {l1 l2 : V4Fn}
    (hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred l1)
    (hCert2 : ProofLib.V4.L2.checkRaise .erased l1 ProofLib.V4.L2.L2Hints.default l2 = true)
    (hAlloc : l2.allocas = l1.allocas := by rfl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred l2 := by
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx hP l2 l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hP l1 l2
      ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; cases h)
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
      hCert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := l1) hAlloc Entails.rfl hRef hL1

end VerifiedLibraries.RustStd.FloatV4
