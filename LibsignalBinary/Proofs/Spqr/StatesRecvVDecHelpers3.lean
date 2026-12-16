/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrStatesRecvDecomp -- proof-setup: allow-public-import
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public meta import Lean
import ProofLib.Sep.Focus
import VerifiedLibraries.MuslRust

/-!
# Shared VDec Slice-Load Tactics, Epilogues, & Ownership Openers for `States::recv`

Shared infrastructure for all `States::recv` VDec arm proofs:
- `wpOps_loadQ_slice_off` / `wpOps_loadPairQ_slice_off` + `ir_step_slice_q` / `ir_steps_all`
  for non-destructive arbitrary-offset 128/256-bit loads from flat `ptsTo`;
- `statesRecv_lift_spec`, `statesRecv_lift_spec_mod16`, `epilogue_163_raw_ok`,
  `pack_epilogue_result_none`, `blk104_err_ok`;
- shared ownership openers (`open_spqrErrorOwn`, `open_authenticator_cap_lt`,
  `open_authMidEpochDec`, `open_chunkedEkSentCt1ReceivedOwn`, `open_noHeaderReceivedOwn`,
  `open_headerReceivedOwn`, `open_ct1AcknowledgedOwn`, `open_epochSecretOwn`,
  `messageOwn_open_tag_ne`);
- `epilogueSliceBytes` and offset-parameterized `epilogueStateBytes_take*_off` collapses;
- comparison/tag helpers (`rustOrd64_eval`, `subPState_u8_ne_true`, `subPState_u8_eq_false`)
  and prefix `Relocatable` lemmas.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails subPState
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_comm
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  PtsToFocusedRest ptsTo_focus_eq
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (
  AllocaId AllocaBaseOk Val Op CalleeEnv IRReaches wpOps envGet
  wpOps_loadQ wpOps_loadPairQ
)
open VDec.Lift (abiCallSpec FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch MlKem States Message MessagePayload EpochSecret Error
  PolyDecoder spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
  spqrStatesRecv_decompiled spqrStatesRecv_all64 spqrStatesRecv_noVen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMaxLogLevelFilterSym MessageOwn AuthenticatorOwn SpqrByteVecOwn
  PolyDecoderOwn PolyEncoderOwn SpqrErrorOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn ChunkedEkSentCt1ReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
  relocatable_polyEncoderOwn relocatable_authenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv statesRecv_lift_abi hab_4064_bnd
  EpilogueOut epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  ptsTo_discarded_elim slice_append_contig ptsTo_join_u64 ptsTo_join_u128
  spqrByteVecOwn_unpack byteVecTail_zero byteVecTail_reclaim cap_eq_zero_of_bv
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
)

/-! ## 1. Pure Comparison, Tag-Inequality, & Byte-Slice Helpers -/

theorem rustOrd64_eval (a b : BitVec 64) :
    ((if Arm64.ConditionHolds .CS (subPState a b) then
        if Arm64.ConditionHolds .LS (subPState a b) then 0#32 else 0#32 + 1#32
      else ~~~0#32) &&& 0xff#32) =
    (if a.toNat < b.toNat then 0xff#32 else if a = b then 0#32 else 1#32) := by
  by_cases hlt : a.toNat < b.toNat
  · have h1 : ¬(b.toNat ≤ a.toNat) := by omega
    simp [BitVec.le_def, hlt, h1]
  · have h1 : b.toNat ≤ a.toNat := by omega
    by_cases heq : a = b
    · subst heq; simp
    · have h2 : ¬(a.toNat ≤ b.toNat) := fun hle => heq (BitVec.eq_of_toNat_eq (by omega))
      simp [BitVec.le_def, hlt, h1, heq, h2]

theorem subPState_u8_ne_true (tag c : BitVec 8) (hne : tag ≠ c) :
    Arm64.ConditionHolds .NE
      (AtomSep.subPState (BitVec.zeroExtend 32 tag) (BitVec.zeroExtend 32 c)) = true := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h; apply hne; apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  have ht := tag.isLt; have hc := c.isLt
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_not] at h1
  omega

theorem subPState_u8_eq_false (tag c : BitVec 8) (hne : tag ≠ c) :
    Arm64.ConditionHolds .EQ
      (AtomSep.subPState (BitVec.zeroExtend 32 tag) (BitVec.zeroExtend 32 c)) = false := by
  have h := subPState_u8_ne_true tag c hne
  simp only [Arm64.ConditionHolds, Bool.not_eq_true'] at h ⊢
  exact h

theorem take_append_left {α : Type*} (a b : List α) {n m k : Nat}
    (ha : a.length = n) (h : n + m = k) : (a ++ b).take k = a ++ b.take m := by
  rw [List.take_append, ha, List.take_of_length_le (by omega), show k - n = m by omega]

theorem slice_cons_right (bs : List (BitVec 8)) {o1 n1 o2 n2 : Nat} {tl : List (BitVec 8)}
    (heq : o1 + n1 = o2) (hle : o1 + n1 + n2 ≤ bs.length) :
    (bs.drop o1).take n1 ++ ((bs.drop o2).take n2 ++ tl) =
      (bs.drop o1).take (n1 + n2) ++ tl := by
  rw [← List.append_assoc, slice_append_contig bs heq (by omega)]

theorem join_b496_528 (base : BitVec 64) (w128 : BitVec 128) (w64 : BitVec 64)
    (rem352 : List (BitVec 8)) (hrem : rem352.length = 352) :
    (ptsTo (base + 496#64) .full (leBytes128 w128) ∗
      ptsToU64 (base + 512#64) .full w64 ∗
      ptsTo (base + 520#64) .full rem352) ⊢
    ptsTo (base + 496#64) .full (leBytes128 w128 ++ (leBytes64 w64 ++ rem352)) := by
  rw [ptsTo_append (by simp [hrem]), ptsTo_append (by simp [hrem])]
  have h16 : BitVec.ofNat 64 (leBytes128 w128).length = 16#64 := by simp
  have h8 : BitVec.ofNat 64 (leBytes64 w64).length = 8#64 := by simp
  rw [h16, h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

/-! ## 2. Arbitrary-Offset `loadQ` / `loadPairQ` Slice Combinators & `ir_steps_all` Tactic -/

theorem word128OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat)
    (_h : off + 16 ≤ bs.length) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  have hlo : word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word64OfBytesLE bs off := by
    have h8 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 16) 0 8 =
        AtomSep.Pure.readSlice bs off 8 := by simp [AtomSep.Pure.readSlice, List.take_take]
    rw [← VDec.IR.word64OfBytesLE_readSlice (AtomSep.Pure.readSlice bs off 16) 0,
        h8, VDec.IR.word64OfBytesLE_readSlice bs off]
  have hhi : word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8 =
      word64OfBytesLE bs (off + 8) := by
    have h8 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 16) 8 8 =
        AtomSep.Pure.readSlice bs (off + 8) 8 := by
      simp [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
    rw [← VDec.IR.word64OfBytesLE_readSlice (AtomSep.Pure.readSlice bs off 16) 8,
        h8, VDec.IR.word64OfBytesLE_readSlice bs (off + 8)]
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem wpOps_loadQ_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.v128 (word128OfBytesLE fullBs off) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.loadQ addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 16).length = 16 :=
    AtomSep.Pure.readSlice_length hbnd
  refine wpOps_loadQ (dq := dq) hlen (R := PtsToFocusedRest base dq fullBs off 16 ∗ R) ?_ ?_
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · rw [word128OfBytesLE_readSlice fullBs off hbnd]
    refine VDec.IR.wpOps_conseq (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd).symm))) hnext

theorem wpOps_loadPairQ_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.v128 (word128OfBytesLE fullBs (off + 16)) ::
        .v128 (word128OfBytesLE fullBs off) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.loadPairQ addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 32).length = 32 :=
    AtomSep.Pure.readSlice_length hbnd
  refine wpOps_loadPairQ (dq := dq) hlen (R := PtsToFocusedRest base dq fullBs off 32 ∗ R) ?_ ?_
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have htk : (AtomSep.Pure.readSlice fullBs off 32).take 16 =
        AtomSep.Pure.readSlice fullBs off 16 := by simp [AtomSep.Pure.readSlice, List.take_take]
    have hdr : (AtomSep.Pure.readSlice fullBs off 32).drop 16 =
        AtomSep.Pure.readSlice fullBs (off + 16) 16 := by
      simp [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop]
    rw [htk, hdr, word128OfBytesLE_readSlice fullBs off (by omega),
        word128OfBytesLE_readSlice fullBs (off + 16) (by omega)]
    refine VDec.IR.wpOps_conseq (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd).symm))) hnext

private meta def qSepPropTy : Lean.Expr := Lean.mkConst ``AtomSep.SepProp
private meta def qMkSepConj (a b : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a b
private meta def qMkEqRefl (ty a : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) ty a
private meta def qMkEqSymm (ty a b h : Lean.Expr) : Lean.Expr :=
  Lean.mkApp4 (Lean.mkConst ``Eq.symm [Lean.Level.one]) ty a b h

private meta partial def qCollectAtoms (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  let e0 := e.cleanupAnnotations
  if e0.isAppOfArity ``AtomSep.sepConj 2 then
    qCollectAtoms (e0.getArg! 1) (qCollectAtoms (e0.getArg! 0) acc)
  else acc.push e

private meta partial def qPullFirstMatching (P : Lean.Expr) (pred : Lean.Expr → Bool) :
    Option (Lean.Expr × Option Lean.Expr × Lean.Expr) :=
  let P0 := P.cleanupAnnotations
  if pred P0 then some (P, none, qMkEqRefl qSepPropTy P)
  else if P0.isAppOfArity ``AtomSep.sepConj 2 then
    let a := P0.getArg! 0
    let b := P0.getArg! 1
    match qPullFirstMatching a pred with
    | some (t, none, _) => some (t, some b, qMkEqRefl qSepPropTy P)
    | some (t, some rA, hA) =>
      some (t, some (qMkSepConj rA b),
        Lean.mkApp5 (Lean.mkConst ``VDec.IR.sepConj_pull_left) a t rA b hA)
    | none =>
      match qPullFirstMatching b pred with
      | some (t, none, _) =>
        some (t, some a, Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj_comm) a t)
      | some (t, some rB, hB) =>
        some (t, some (qMkSepConj a rB),
          Lean.mkApp5 (Lean.mkConst ``VDec.IR.sepConj_pull_right_mid) a b t rB hB)
      | none => none
  else none

private meta def qGetNatLit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def qGetBv64Lit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then qGetNatLit? (e.getArg! 1)
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    match (e.getArg! 1).cleanupAnnotations with
    | .lit (.natVal n) => some (n % 2 ^ 64)
    | _ => none
  else none

private meta partial def qSplitConstOff (e : Lean.Expr) : Lean.MetaM (Lean.Expr × BitVec 64) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    if let some n := qGetBv64Lit? rhs then
      let (root, o) ← qSplitConstOff lhs
      return (root, o + BitVec.ofNat 64 n)
    if let some n := qGetBv64Lit? lhs then
      let (root, o) ← qSplitConstOff rhs
      return (root, o + BitVec.ofNat 64 n)
  return (e, 0#64)

private meta def qReduceValProj (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut thms : Lean.Meta.SimpTheorems := {}
  for decl in #[``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
      ``List.reverse, ``List.reverseAux, ``List.append] do
    thms ← thms.addDeclToUnfold decl
  let cfg : Lean.Meta.Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  let ctx ← Lean.Meta.Simp.mkContext cfg (simpTheorems := #[thms])
    (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
  let (e', _) ← Lean.Meta.dsimp e ctx
  return e'

private meta def qTrySolveProp (ty : Lean.Expr) (tac : Lean.Elab.Tactic.TacticM Unit) :
    Lean.Elab.Tactic.TacticM (Option Lean.Expr) := do
  let saved ← Lean.saveState
  try
    let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar ty
    let oldGoals ← Lean.Elab.Tactic.getGoals
    Lean.Elab.Tactic.setGoals [mvar.mvarId!]
    tac
    if (← Lean.Elab.Tactic.getGoals).isEmpty then
      let prf ← Lean.instantiateMVars mvar
      Lean.Elab.Tactic.setGoals oldGoals
      return some prf
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

private meta def stepSliceQCore : Lean.Elab.Tactic.TacticM Unit := do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt0 := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
  let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else Lean.Meta.whnfR tgt0
  let tgt := tgt.cleanupAnnotations
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then
    throwError "ir_step_slice_q: goal is not a `wpOps` judgment"
  let callees := tgt.getArg! 0
  let ab := tgt.getArg! 1
  let ops0 := (tgt.getArg! 2).cleanupAnnotations
  let ops ← if ops0.isAppOfArity ``List.cons 3 then pure ops0 else Lean.Meta.whnf ops0
  let ops := ops.cleanupAnnotations
  if !ops.isAppOfArity ``List.cons 3 then
    throwError "ir_step_slice_q: empty op list"
  let op0 := (ops.getArg! 1).cleanupAnnotations
  let op ← if op0.isAppOf ``VDec.IR.Op.loadQ || op0.isAppOf ``VDec.IR.Op.loadPairQ then
    pure op0
  else Lean.Meta.whnf op0
  let op := op.cleanupAnnotations
  let (width, thmName, addrIdx) ←
    if op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
      pure (16, ``wpOps_loadQ_slice_off, op.getArg! 0)
    else if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
      pure (32, ``wpOps_loadPairQ_slice_off, op.getArg! 0)
    else
      throwError "ir_step_slice_q: head op is not loadQ/loadPairQ"
  let rest := ops.getArg! 2
  let env := tgt.getArg! 3
  let P := tgt.getArg! 4
  let k := tgt.getArg! 5
  let rawAddr := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.as64)
    (Lean.mkApp2 (Lean.mkConst ``VDec.IR.envGet) env addrIdx)
  let targetAddr ← qReduceValProj rawAddr
  let (rootT, offT) ← qSplitConstOff targetAddr
  for atom in qCollectAtoms P do
    let a0 := atom.cleanupAnnotations
    if a0.isAppOfArity ``AtomSep.ptsTo 3 then
      let base := a0.getArg! 0
      let dq := a0.getArg! 1
      let bs := a0.getArg! 2
      let (rootC, offC) ← qSplitConstOff base
      if ← Lean.Meta.withReducible (Lean.Meta.isDefEq rootT rootC) then
        let diff := (offT - offC).toNat
        if diff < 2 ^ 32 then
          let offExpr := Lean.mkNatLit diff
          let lenExpr ← Lean.Meta.mkAppM ``List.length #[bs]
          let bndTy ← Lean.Meta.mkAppM ``LE.le
            #[← Lean.Meta.mkAppM ``HAdd.hAdd #[offExpr, Lean.mkNatLit width], lenExpr]
          if let some hbnd ← qTrySolveProp bndTy (Lean.Elab.Tactic.evalTactic (← `(tactic| (
              try simp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice,
                List.length_set, List.length_append, List.length_take, List.length_drop,
                List.length_cons, List.length_nil, List.length_replicate,
                AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
                AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
                BitVec.toNat_ofNat]
              omega)))) then
            let rhs ← Lean.Meta.mkAppM ``HAdd.hAdd
              #[base, Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) offExpr]
            let eqTy ← Lean.Meta.mkEq rawAddr rhs
            if let some haddr ← qTrySolveProp eqTy (Lean.Elab.Tactic.evalTactic (← `(tactic| (
                first
                  | rfl
                  | (try dsimp only [VDec.IR.envGet, VDec.IR.Val.as64,
                       List.reverse, List.reverseAux, List.append]
                     first | rfl | bv_addr | (simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]; try rfl) | bv_omega))))) then
              let (frameR, eqProof) ← match qPullFirstMatching P (fun e => e == a0) with
                | some (_, some frameR, eqProof) => pure (frameR, eqProof)
                | some (t, none, _) =>
                  let emp := Lean.mkConst ``AtomSep.emp
                  pure (emp, qMkEqSymm qSepPropTy (qMkSepConj t emp) t
                    (Lean.mkApp (Lean.mkConst ``AtomSep.sepConj_emp) t))
                | none => throwError "ir_step_slice_q: failed to pull atom"
              let hent := Lean.mkApp3 (Lean.mkConst ``AtomSep.Entails.of_eq) P
                (qMkSepConj atom frameR) eqProof
              let partialPrf := Lean.mkAppN (Lean.mkConst thmName)
                #[callees, ab, addrIdx, rest, env, P, frameR, base, dq, bs, offExpr, k,
                  hent, haddr, hbnd]
              let partialTy ← Lean.Meta.whnf (← Lean.Meta.inferType partialPrf)
              let nextMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar partialTy.bindingDomain!
              mvarId.assign (Lean.mkApp partialPrf nextMVar)
              Lean.Elab.Tactic.setGoals [nextMVar.mvarId!]
              return
  throwError "ir_step_slice_q: no in-bounds `ptsTo` slice cell found for {targetAddr} (width {width})"

syntax (name := irStepSliceQTac) "ir_step_slice_q" : tactic

@[tactic irStepSliceQTac]
meta def evalIrStepSliceQ : Lean.Elab.Tactic.Tactic := fun _ =>
  Lean.Elab.Tactic.withMainContext stepSliceQCore

theorem word64_take_drop (bs : List (BitVec 8)) (o n k : Nat) (h : k + 8 ≤ n) :
    word64OfBytesLE (List.take n (List.drop o bs)) k = word64OfBytesLE bs (o + k) := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (List.take n (List.drop o bs)) k,
      ← VDec.IR.word64OfBytesLE_readSlice bs (o + k)]
  congr 1
  simp only [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem word64_take0 (bs : List (BitVec 8)) (n k : Nat) (h : k + 8 ≤ n) :
    word64OfBytesLE (List.take n bs) k = word64OfBytesLE bs k := by
  simpa using word64_take_drop bs 0 n k h

theorem word64_drop_k (bs : List (BitVec 8)) (o k : Nat) :
    word64OfBytesLE (List.drop o bs) k = word64OfBytesLE bs (o + k) := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (List.drop o bs) k,
      ← VDec.IR.word64OfBytesLE_readSlice bs (o + k)]
  simp [AtomSep.Pure.readSlice, List.drop_drop]

theorem word128_take_drop_k (bs : List (BitVec 8)) (o n k : Nat) (h : k + 16 ≤ n) :
    word128OfBytesLE (List.take n (List.drop o bs)) k = word128OfBytesLE bs (o + k) := by
  have hlo := word64_take_drop bs o n k (by omega)
  have hhi := word64_take_drop bs o n (k + 8) (by omega)
  rw [← Nat.add_assoc] at hhi
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem word128_take_k (bs : List (BitVec 8)) (n k : Nat) (h : k + 16 ≤ n) :
    word128OfBytesLE (List.take n bs) k = word128OfBytesLE bs k := by
  simpa using word128_take_drop_k bs 0 n k h

theorem word128_drop_k (bs : List (BitVec 8)) (o k : Nat) :
    word128OfBytesLE (List.drop o bs) k = word128OfBytesLE bs (o + k) := by
  have hlo := word64_drop_k bs o k
  have hhi := word64_drop_k bs o (k + 8)
  rw [← Nat.add_assoc] at hhi
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem word128_take16_take32_drop (bs : List (BitVec 8)) (o : Nat) :
    word128OfBytesLE (List.take 16 (List.take 32 (List.drop o bs))) 0 = word128OfBytesLE bs o := by
  rw [List.take_take]; simpa using word128_take_drop_k bs o 16 0 (by omega)

theorem word128_drop16_take32_drop (bs : List (BitVec 8)) (o : Nat) :
    word128OfBytesLE (List.drop 16 (List.take 32 (List.drop o bs))) 0 =
      word128OfBytesLE bs (o + 16) := by
  rw [List.drop_take, List.drop_drop]
  simpa using word128_take_drop_k bs (o + 16) 16 0 (by omega)

theorem word128_take16_take32 (bs : List (BitVec 8)) :
    word128OfBytesLE (List.take 16 (List.take 32 bs)) 0 = word128OfBytesLE bs 0 := by
  simpa using word128_take16_take32_drop bs 0

theorem word128_drop16_take32 (bs : List (BitVec 8)) :
    word128OfBytesLE (List.drop 16 (List.take 32 bs)) 0 = word128OfBytesLE bs 16 := by
  simpa using word128_drop16_take32_drop bs 0

/-- Normalize `ir_step_mem` slice-load expressions into `word{64,128}OfBytesLE bs off`. -/
macro "norm_slice_words" : tactic =>
  `(tactic| (
    try simp (discharger := omega) only [
      word128_take16_take32_drop, word128_drop16_take32_drop,
      word128_take16_take32, word128_drop16_take32,
      word128_take_drop_k, word128_take_k, word128_drop_k,
      word64_take_drop, word64_take0, word64_drop_k,
      Nat.add_zero, Nat.reduceAdd]))

syntax (name := irStepsAllCoreTac) "ir_steps_all_core" : tactic

@[tactic irStepsAllCoreTac]
meta def evalIrStepsAllCore : Lean.Elab.Tactic.Tactic := fun _ => do
  let mut progress := true
  while progress do
    progress := false
    try
      Lean.Elab.Tactic.evalTactic (← `(tactic| first | ir_step_mem | ir_step_slice | ir_step_slice_q))
      progress := true
    catch _ => pure ()

/-- Step pure ops, memory ops, and arbitrary-offset slice loads (`loadQ`/`loadPairQ`). -/
macro "ir_steps_all" : tactic =>
  `(tactic| (
    try dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append]
    try ir_unfold_block_proj
    ir_steps_all_core
    try (
      (first
        | apply VDec.IR.wpOps_nil_jump_intro
        | apply VDec.IR.wpOps_nil_condBr_intro
        | apply VDec.IR.wpOps_nil_ret_intro
        | apply VDec.IR.wpOps_nil_switch_intro
        | apply VDec.IR.wpOps.nil)
      try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
        VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
        List.reverse, List.reverseAux, List.append])
    norm_slice_words))

/-- Dispatch `blk 0` jump table for tag index `idx` switching to target offset `sw`. -/
macro "ir_statesRecv_dispatch " deps:term "," contracts:term "," pl:term "," idx:num "," sw:term :
    tactic =>
  `(tactic| (
    have hjt_addr :
        (statesRecvCalleeEnv $deps $contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
          ($pl).atomAddr statesRecvJtAtom.id := BitVec.add_zero _
    ir_enter
    ir_steps
    ir_load16_u32_slice_dq .discarded, (($pl).atomAddr statesRecvJtAtom.id), $idx,
      statesRecvJtAtom.bytes,
      (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt_addr]; congr 1),
      (by rw [statesRecvJtAtom_bytes_len]; omega)
    rw [statesRecvJtAtom_entry_eq $idx (by omega)]
    ir_switch ($sw)))

theorem ptsToUninit_reclaim_self928 (selfPtr : BitVec 64) {sz tail : Nat}
    (hsum : sz + tail = 920) :
    (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) sz ∗
      ptsToUninit (selfPtr + BitVec.ofNat 64 (8 + sz)) tail) ⊢
    ptsToUninit selfPtr 928 := by
  have h1 := ptsToUninit_add (addr := selfPtr + 8#64) (m := sz) (n := tail) (by omega)
  have h2 := ptsToUninit_add (addr := selfPtr) (m := 8) (n := 920) (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [hsum] at h1
  exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit selfPtr 8 ∗
      (ptsToUninit (selfPtr + 8#64) sz ∗ ptsToUninit (selfPtr + BitVec.ofNat 64 (8 + sz)) tail))
    (Entails.trans (sepConj_mono_right _ (Entails.of_eq h1.symm)) (Entails.of_eq h2.symm))

/-! ## 3. Shared VDec Lifting, Postconditions, Epilogue `blk 163 → 166`, & Error Join `blk 104 → 166` -/

/-- Shared tail-call postcondition for `States::recv` VDec arm sub-theorems. -/
abbrev statesRecvTailPost {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgOwn extraPost : SepProp) (physAvail slotsAvail : Nat) : List Val → SepProp :=
  fun _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter ∧
        slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter⌝ ∗
      StatesRecvResultOwn (F := F) m.Block outPtr .full res ∗
      ptsToUninit selfPtr 928 ∗ msgOwn ∗ m.Heap physAfter slotsAfter ∗ extraPost

/-- Shared normal-return postcondition (`statesRecvTailPost ∗ ptsToUninit (ab 0) 4064 ∗ emp`). -/
abbrev statesRecvIrPost {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgOwn extraPost : SepProp) (physAvail slotsAvail : Nat) : List Val → SepProp :=
  fun rv =>
    statesRecvTailPost deps contracts outPtr selfPtr st res msgOwn extraPost physAvail slotsAvail rv ∗
      ptsToUninit (ab 0) 4064 ∗ AtomSep.emp

/-- Shared `IRReaches` shorthand targeting `statesRecvIrPost` / `statesRecvTailPost`. -/
abbrev StatesRecvReaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgOwn extraPost : SepProp) (physAvail slotsAvail : Nat)
    (blk : Nat) (args : List Val) (pre : SepProp) : Prop :=
  IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
    (statesRecvIrPost deps contracts ab outPtr selfPtr st res msgOwn extraPost physAvail slotsAvail)
    blk args pre
    (tailPost := statesRecvTailPost deps contracts outPtr selfPtr st res msgOwn extraPost
      physAvail slotsAvail)

theorem logFilterOff_ls2 {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    Arm64.ConditionHolds .LS (subPState logVal 2#64) = true := by
  simp [BitVec.le_def]; omega

theorem logFilterOff_cc3 {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    Arm64.ConditionHolds .CC (subPState logVal 3#64) = true := by
  have hc : logVal = 0#64 ∨ logVal = 1#64 := by
    cases h0 : logVal.toNat with
    | zero => exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    | succ _ => exact Or.inr (BitVec.eq_of_toNat_eq (by simp; omega))
  rcases hc with rfl | rfl <;> decide

theorem logFilterOff_open (pl : LinkPlacement) (dqLog : Dfrac) (logVal : BitVec 64) :
    LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal :=
  Entails.rfl

theorem logFilterOff_repack (pl : LinkPlacement) (dqLog : Dfrac) (logVal : BitVec 64)
    (h : logVal.toNat ≤ 1) :
    ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
  pure_sepConj_intro_left h Entails.rfl

macro "ir_open_log_filter " deps:term "," contracts:term "," pl:term ","
    dqLog:term "," logVal:term "," hlog_le:ident : tactic =>
  `(tactic| (
    have _hlog_sym : (statesRecvCalleeEnv $deps $contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
        ($pl).symAddr extMaxLogLevelFilterSym := rfl
    ir_sep_apply (logFilterOff_open $pl $dqLog $logVal)
    ir_pure_left $hlog_le))

theorem statesRecv_lift_spec_mod16 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab → (ab 0).toNat % 16 = 0 →
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ emp)
        0 [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        (tailPost := fun _ => abiSpec.post {} {})) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec :=
  statesRecv_lift_abi deps contracts spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
    hctx spqrStatesRecv_decompiled spqrStatesRecv_all64 rfl (by decide) (by decide)
    rfl rfl (by decide)
    (fun _ r hr hk ht => spqrStatesRecv_noVen pl hpl.ven_states_recv r hr hk ht)
    (by decide)
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    abiSpec hstack hpre_args hpost_indep hok

theorem statesRecv_lift_spec {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab →
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ emp)
        0 [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        (tailPost := fun _ => abiSpec.post {} {})) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec :=
  statesRecv_lift_spec_mod16 deps contracts hctx hpl abiSpec hstack hpre_args hpost_indep
    (fun ab x0 x1 x2 v2 v3 hab _ => hok ab x0 x1 x2 v2 v3 hab)

theorem epilogue_163_raw_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    {outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    (w400 w408 w416 w424 w480 : BitVec 64)
    {b432 b448 b496 b880 : List (BitVec 8)}
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16)
    (hpost :
      (ptsTo outPtr .full (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
          p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
          p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
          w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 163
      [.i64 outPtr, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .v128 p6, .i64 p7, .v128 p8,
       .v128 p9, .i64 p10, .v128 p11, .i64 p12, .v128 p13, .v128 p14, .v128 p15, .v128 p16,
       .v128 p17, .v128 p18, .v128 p19, .v128 p20, .i64 (outPtr + 0x108#64),
       .v128 p22, .v128 p23, .v128 p24, .v128 p25, .v128 p26, .v128 p27, .v128 p28, .v128 p29,
       .v128 p30, .v128 p31, .v128 p32, .v128 p33, .i64 p34, .i64 p35, .i64 p36]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
        ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
        ptsTo (ab 0 + 432#64) .full b432 ∗ ptsTo (ab 0 + 448#64) .full b448 ∗
        ptsToU64 (ab 0 + 480#64) .full w480 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
        ptsTo (ab 0 + 496#64) .full b496 ∗ ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full b880 ∗ ptsToUninit (ab 0 + 896#64) 3168 ∗
        frame)
      (tailPost := tailPost) := by
  have hab_bnd := hab_4064_bnd hab
  ir_enter
  ir_alloca_split outPtr [16, 16, 8, 16, 8, 16, 8, 16, 8, 16, 232, 96, 16, 32, 8, 448]
  ir_steps
  ir_enter
  ir_alloca_split (outPtr + 0x80#64) [8, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_enter
  ir_alloca_split (outPtr + 0x168#64) [32, 32, 32]
  ir_alloca_split (outPtr + 0x1d8#64) [16, 16]
  ir_alloca_split (outPtr + 0x200#64) [376, 32, 8, 8, 8, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full b496)) with _rvMc
  rotate_left 1
  · exact ⟨.full, b496, rfl⟩
  · exact ⟨by simp [h496],
      add_ofNat_bound (ptr := outPtr) (n1 := 512) (n2 := 376) (by omega),
      add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega)⟩
  ir_steps
  ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 16, 32, 8, 8, 376, 8, 16, 3168]
  refine VDec.IR.IRReaches.bupd (Entails.trans ?_ hpost) (by ir_enter; ir_ret)
  have hraw := epilogueOut_to_raw outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
    p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
    w400 w408 w416 w424 w480 b432 b448 b496 b880 h432 h448 h496 h880
  conv_rhs => rw [← sepConj_assoc, ← hraw]; unfold EpilogueOut
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b880.length),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b432.length),
    List.drop_zero, List.take_of_length_le (by omega : b880.length ≤ 16),
    List.take_of_length_le (by omega : b432.length ≤ 16)]
  sep_perm

/-- Pack `StatesRecvResultOwn (.ok { key := none, state := stOut })` from `epilogue_163_raw_ok`
output bytes + payload heap `Hpay`. -/
theorem pack_epilogue_result_none {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (tag : BitVec 64) (payLen : Nat) (stOut : States spqrPolyApi (spqrAuthApi F))
    (stBytes payBs b432 : List (BitVec 8)) (Hpay : SepProp) (p35 : BitVec 64)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hst_len : stBytes.length = 928) (hpay_bnd : 8 + payLen ≤ 928)
    (hpay_len : payBs.length = payLen) (hb432 : b432.length = 16)
    (hpref : stBytes.take (8 + payLen) = leBytes64 tag ++ payBs)
    (hbuild : ∀ tail : List (BitVec 8), tail.length = 928 - (8 + payLen) →
      (ptsToU64 outPtr .full tag ∗ (ptsTo (outPtr + 8#64) .full payBs ∗ Hpay) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (8 + payLen)) .full tail) ⊢
      StatesOwn block outPtr .full stOut) :
    (ptsTo outPtr .full stBytes ∗
      ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 p35 ++ b432)) ∗
      Hpay) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full (.ok { key := none, state := stOut }) := by
  have hst := pack_tagged_statesOwn block outPtr tag payLen stOut stBytes payBs Hpay
    hst_len hpay_bnd hpay_len hpref (hbuild _ (by simp [hst_len]))
  have hopt := pack_optEpochSecret_none block (outPtr + 0x3a0#64) p35 b432
    (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
  dsimp only [StatesRecvResultOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo outPtr .full stBytes ∗ Hpay) ∗
    ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 p35 ++ b432))) ?_
  exact sepConj_mono hst hopt

/-- Finish an `epilogue_163_raw_ok` postcondition obligation once `hpack` packs `StatesRecvResultOwn`. -/
theorem finish_epilogue_ok {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (stBytes optBytes : List (BitVec 8))
    (Hpay msgFull extraPost abUninit : SepProp)
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpack : (ptsTo outPtr .full stBytes ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ Hpay) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full res) :
    (ptsTo outPtr .full stBytes ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
      abUninit ∗ ptsToUninit selfPtr 928 ∗ Hpay ∗ msgFull ∗
      heap physAfter slotsAfter ∗ extraPost) ⊢
      |==> ((∃ₛ pa sa : Nat,
        ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        StatesRecvResultOwn (F := F) block outPtr .full res ∗
        ptsToUninit selfPtr 928 ∗ msgFull ∗ heap pa sa ∗ extraPost) ∗
      abUninit ∗ AtomSep.emp) := by
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
  refine Entails.trans ?_
    (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
  refine Entails.trans (sepConj_mono_right _ (by sep_perm :
    (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ abUninit ∗
      ptsToUninit selfPtr 928 ∗ Hpay ∗ msgFull ∗ heap physAfter slotsAfter ∗ extraPost) ⊢
    ((ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ Hpay) ∗
      ptsToUninit selfPtr 928 ∗ msgFull ∗ heap physAfter slotsAfter ∗ extraPost ∗ abUninit))) ?_
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ hpack) ?_
  sep_cancel

/-- Combined `blk 163 → 166` epilogue + `finish_epilogue_ok` directly targeting `statesRecvIrPost`. -/
theorem epilogue_163_finish_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    {outPtr selfPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    (w400 w408 w416 w424 w480 : BitVec 64)
    {b432 b448 b496 b880 : List (BitVec 8)}
    (st : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (Hpay msgOwn extraPost : SepProp)
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16)
    (hpa : physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter)
    (hpack :
      (ptsTo outPtr .full (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
          p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
          p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
          w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) ∗ Hpay) ⊢
      StatesRecvResultOwn (F := F) m.Block outPtr .full res) :
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      (statesRecvIrPost deps contracts ab outPtr selfPtr st res msgOwn extraPost physAvail slotsAvail)
      163
      [.i64 outPtr, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .v128 p6, .i64 p7, .v128 p8,
       .v128 p9, .i64 p10, .v128 p11, .i64 p12, .v128 p13, .v128 p14, .v128 p15, .v128 p16,
       .v128 p17, .v128 p18, .v128 p19, .v128 p20, .i64 (outPtr + 0x108#64),
       .v128 p22, .v128 p23, .v128 p24, .v128 p25, .v128 p26, .v128 p27, .v128 p28, .v128 p29,
       .v128 p30, .v128 p31, .v128 p32, .v128 p33, .i64 p34, .i64 p35, .i64 p36]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
        ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
        ptsTo (ab 0 + 432#64) .full b432 ∗ ptsTo (ab 0 + 448#64) .full b448 ∗
        ptsToU64 (ab 0 + 480#64) .full w480 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
        ptsTo (ab 0 + 496#64) .full b496 ∗ ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full b880 ∗ ptsToUninit (ab 0 + 896#64) 3168 ∗
        (ptsToUninit selfPtr 928 ∗ Hpay ∗ msgOwn ∗ m.Heap physAfter slotsAfter ∗ extraPost))
      (tailPost := statesRecvTailPost deps contracts outPtr selfPtr st res msgOwn extraPost
        physAvail slotsAvail) :=
  epilogue_163_raw_ok deps contracts ab hab _ _
    (ptsToUninit selfPtr 928 ∗ Hpay ∗ msgOwn ∗ m.Heap physAfter slotsAfter ∗ extraPost)
    w400 w408 w416 w424 w480 hbndOut h432 h448 h496 h880
    (finish_epilogue_ok m.Block m.Heap outPtr selfPtr res _ _ Hpay msgOwn extraPost
      (ptsToUninit (ab 0) 4064) physAvail slotsAvail
      (statesRecvPhysNeed deps contracts st) (statesRecvSlotsNeed deps contracts st)
      physAfter slotsAfter hpa hsa hpack)

/-- Shared error-return join block `blk 104 → blk 166`. -/
theorem blk104_err_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    (outPtr w0 w1 w2 : BitVec 64) (err : Error)
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (Rerr : SepProp)
    (hpackErr : (ptsToU64 (outPtr + 8#64) .full w0 ∗ ptsToU64 (outPtr + 16#64) .full w1 ∗
      ptsToU64 (outPtr + 24#64) .full w2 ∗ Rerr) ⊢ SpqrErrorOwn (outPtr + 8#64) .full err)
    (hpost :
      (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 104
      [.i64 outPtr, .i64 w2, .i64 w0]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 424 ∗ ptsToU64 (ab 0 + 424#64) .full w1 ∗
        ptsToUninit (ab 0 + 432#64) 3632 ∗ Rerr ∗ frame)
      (tailPost := tailPost) := by
  ir_enter
  ir_alloca_split outPtr [8, 8, 8, 8, 928]
  ir_steps
  ir_alloca_reclaim (ab 0) 4064 [424, 8, 3632]
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  refine VDec.IR.IRReaches.bupd (Entails.trans ?_ hpost) ?_
  · dsimp only [StatesRecvResultOwn]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail928))
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hbndOut, htail928⟩ Entails.rfl))
    have hv : vecNoneNicheWord = 0xffffffffffffffff#64 := rfl
    rw [hv]
    sep_rw [hpackErr]
    sep_cancel
  · ir_enter; ir_ret

/-! ## 4. Cap-Bound & Niche-Word Openers, Prefix Relocatability, & Pure Flag Helpers -/

theorem addPState_eq_false_of_lt63 (w : BitVec 64) (hw : w.toNat < 2 ^ 63)
    (k : BitVec 64) (hk1 : 0 < k.toNat) (hk2 : k.toNat ≤ 2) :
    Arm64.ConditionHolds .EQ (AtomSep.addPState w k) = false := by
  simp only [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, beq_eq_false_iff_ne]
  intro h; have h1 := congrArg BitVec.toNat h; simp [BitVec.toNat_add] at h1; omega

theorem addPState_ne_true_of_lt63 (w : BitVec 64) (hw : w.toNat < 2 ^ 63)
    (k : BitVec 64) (hk1 : 0 < k.toNat) (hk2 : k.toNat ≤ 2) :
    Arm64.ConditionHolds .NE (AtomSep.addPState w k) = true := by
  have h := addPState_eq_false_of_lt63 w hw k hk1 hk2
  simp only [Arm64.ConditionHolds, Bool.not_eq_true'] at h ⊢
  exact h

/-- Open `SpqrErrorOwn` (`24` B) into 3 `u64` words + frame `Rerr` with a relocatable re-packer. -/
theorem open_spqrErrorOwn (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢
      ∃ₛ (w0 w1 w2 : BitVec 64) (Rerr : SepProp),
        ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
            ptsToU64 (dst + 16#64) .full w2 ∗ Rerr ⊢ SpqrErrorOwn dst .full err)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
        ptsToU64 (ptr + 16#64) .full w2 ∗ Rerr := by
  dsimp only [SpqrErrorOwn]
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨hbnd, hmatch⟩ => ?_
  have hlen : bs.length = 24 := hmatch.1
  have hbs : bs = leBytes64 (word64OfBytesLE bs 0) ++
      (leBytes64 (word64OfBytesLE bs 8) ++ leBytes64 (word64OfBytesLE bs 16)) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)]
    simp only [AtomSep.Pure.readSlice]
    rw [slice_append_contig bs (by omega) (by omega), slice_append_contig bs (by omega) (by omega)]
    simpa using (List.take_of_length_le (by omega : bs.length ≤ 24)).symm
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16)) := by
    intro p; conv_lhs => rw [hbs]
    rw [ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hsplit_any ptr]
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 8))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 16))
  let Rerr : SepProp := match err with
    | .invalidParams msg =>
      ∃ₛ sPtr : BitVec 64,
        ⌜bs.extract 8 16 = leBytes64 sPtr ∧
          bs.extract 16 24 =
            leBytes64 (BitVec.ofNat 64 (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat).length) ∧
          sPtr.toNat + (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat).length ≤ 2 ^ 64⌝ ∗
        ptsTo sPtr .discarded (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat)
    | _ => emp
  refine Entails.trans ?_ (sepExists_intro _ Rerr)
  cases err <;> (
    dsimp only [Rerr] at hmatch ⊢
    refine pure_sepConj_intro_left ?_ (by rw [sepConj_assoc, sepConj_assoc]; exact Entails.rfl)
    intro dst hdst
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_intro_left ⟨hdst, hmatch⟩ ?_
    rw [hsplit_any dst, sepConj_assoc, sepConj_assoc]; exact Entails.rfl)

/-- Open `AuthenticatorOwn` (`48` B) exposing `(word64OfBytesLE bs 0).toNat < 2 ^ 63`. -/
theorem open_authenticator_cap_lt (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) (ptr : BitVec 64) :
    AuthenticatorOwn block ptr .full auth ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 48 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ AuthenticatorOwn block dst .full auth)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [AuthenticatorOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hopen24 := relocatable_spqrByteVecOwn block auth.macKey (ptr + 24#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 24) (n2 := 24) (by omega))
  dsimp only at hopen24
  have hopen_root : SpqrByteVecOwn block ptr .full auth.rootKey ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (Hroot : SepProp),
        ⌜cap < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
              ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗ Hroot ⊢
              SpqrByteVecOwn block dst .full auth.rootKey)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗ Hroot := by
    dsimp only [SpqrByteVecOwn]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
      pure_sepConj_elim_left fun ⟨_, hle, hcap, hbuf_nn, hbuf_bnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (if cap = 0 then emp else
      ptsTo bufPtr .full auth.rootKey ∗
        (if Dfrac.full = Dfrac.full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 auth.rootKey.length) (cap - auth.rootKey.length) ∗
          block bufPtr cap
        else emp)))
    refine pure_sepConj_intro_left ⟨hcap, fun dst hdst => ?_⟩ Entails.rfl
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdst, hle, hcap, hbuf_nn, hbuf_bnd⟩ Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hopen_root) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hroot => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hcap, hrec_root⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn block (ptr + 24#64) .full auth.macKey ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen24) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs24 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H24 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs24, hrec24⟩ => ?_
  let bs48 := leBytes64 (BitVec.ofNat 64 cap) ++
    (leBytes64 bufPtr ++ (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ bs24))
  refine Entails.trans ?_ (sepExists_intro _ bs48)
  refine Entails.trans ?_ (sepExists_intro _ (Hroot ∗ H24))
  have hw0 : word64OfBytesLE bs48 0 = BitVec.ofNat 64 cap := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bs48 0 8 = leBytes64 (BitVec.ofNat 64 cap) := by
      dsimp only [bs48, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  have hcap_lt : (word64OfBytesLE bs48 0).toNat < 2 ^ 63 := by
    rw [hw0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcap
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full bs48 =
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
        ptsTo (p + 24#64) .full bs24) := fun p => by
    dsimp only [bs48]
    rw [ptsTo_append (by simp [hbs24]), ptsTo_append (by simp [hbs24]),
        ptsTo_append (by simp [hbs24])]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  refine pure_sepConj_intro_left ⟨by simp [bs48, hbs24], hcap_lt, fun dst hdst => ?_⟩ ?_
  · rw [hsplit_any dst]
    refine pure_sepConj_intro_left hdst ?_
    have hr1 := hrec_root dst (by omega)
    have hr2 := hrec24 (dst + 24#64) (add_ofNat_bound (ptr := dst) (n1 := 24) (n2 := 24) (by omega))
    sep_rw [hr1, hr2]; sep_perm
  · rw [hsplit_any ptr]; sep_perm

private theorem polyDecoderOwn_bound (block : BitVec 64 → Nat → SepProp)
    (dec : PolyDecoder) (ptr : BitVec 64) :
    PolyDecoderOwn block ptr .full dec ⊢
      ⌜ptr.toNat + 400 ≤ 2 ^ 64⌝ ∗ PolyDecoderOwn block ptr .full dec := by
  dsimp only [PolyDecoderOwn]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun h => ?_
  refine pure_sepConj_intro_left h.1 (Entails.trans ?_ (sepExists_intro _ pad))
  exact pure_sepConj_intro_left h Entails.rfl

/-- Generic opener for `AuthenticatorOwn (48 B) + Pmid (midSz B) + epoch (8 B) + PolyDecoderOwn (400 B)`. -/
theorem open_authMidEpochDec (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (midSz : Nat) (Pmid : BitVec 64 → SepProp) (hrelMid : Relocatable midSz Pmid)
    (ep : Epoch) (dec : PolyDecoder) (ptr : BitVec 64)
    (hbnd_pre : ptr.toNat + (48 + midSz + 8) ≤ 2 ^ 64)
    (hmid_bnd : 48 + midSz + 8 + 400 ≤ 2 ^ 64 := by omega) :
    (AuthenticatorOwn block ptr .full auth ∗
      Pmid (ptr + 48#64) ∗
      ptsToU64 (ptr + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
      PolyDecoderOwn block (ptr + BitVec.ofNat 64 (48 + midSz + 8)) .full dec) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 48 + midSz + 8 + 400 ∧
          (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs (48 + midSz) = ep ∧
          ∀ dst : BitVec 64, dst.toNat + (48 + midSz + 8 + 400) ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              AuthenticatorOwn block dst .full auth ∗
              Pmid (dst + 48#64) ∗
              ptsToU64 (dst + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
              PolyDecoderOwn block (dst + BitVec.ofNat 64 (48 + midSz + 8)) .full dec)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  have hmid := hrelMid (ptr + 48#64) (add_ofNat_bound (ptr := ptr) (n1 := 48) (n2 := midSz) (by omega))
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ Pmid (ptr + 48#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hmid) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsMid => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hm => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbsMid, hrecm⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    PolyDecoderOwn block (ptr + BitVec.ofNat 64 (48 + midSz + 8)) .full dec ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (polyDecoderOwn_bound block dec _)) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hdbnd => ?_
  refine Entails.trans (sepConj_mono_left _ (relocatable_polyDecoderOwn block dec _ hdbnd)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs400, hrecd⟩ => ?_
  let bsAll := bs48 ++ (bsMid ++ (leBytes64 ep ++ bs400))
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ Hm ∗ Hd))
  have hlen : bsAll.length = 48 + midSz + 8 + 400 := by simp [bsAll, hbs48, hbsMid, hbs400]; omega
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0, ← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    congr 1; simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
  have hwEp : word64OfBytesLE bsAll (48 + midSz) = ep := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll (48 + midSz)]
    have htk : AtomSep.Pure.readSlice bsAll (48 + midSz) 8 = leBytes64 ep := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 48 + midSz - bs48.length = midSz by omega,
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show midSz - bsMid.length = 0 by omega, List.drop_zero]
      exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full bsAll =
      (ptsTo p .full bs48 ∗ ptsTo (p + 48#64) .full bsMid ∗
        ptsToU64 (p + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
        ptsTo (p + BitVec.ofNat 64 (48 + midSz + 8)) .full bs400) := fun p => by
    dsimp only [bsAll]
    have h1 : bs48.length + (bsMid ++ (leBytes64 ep ++ bs400)).length ≤ 2 ^ 64 := by
      simp only [List.length_append, AtomSep.Pure.leBytes64_length, hbs48, hbsMid, hbs400]
      exact (Nat.add_assoc _ _ _ ▸ Nat.add_assoc _ _ _ ▸ hmid_bnd)
    have h2 : bsMid.length + (leBytes64 ep ++ bs400).length ≤ 2 ^ 64 := by
      simp only [List.length_append, AtomSep.Pure.leBytes64_length, hbsMid, hbs400]
      exact Nat.le_trans (Nat.le_add_left _ 48)
        (Nat.add_assoc _ _ _ ▸ Nat.add_assoc _ _ _ ▸ hmid_bnd)
    have h3 : (leBytes64 ep).length + bs400.length ≤ 2 ^ 64 := by
      simp only [AtomSep.Pure.leBytes64_length, hbs400]; decide
    rw [ptsTo_append h1, ptsTo_append h2, ptsTo_append h3]
    have h48 : BitVec.ofNat 64 bs48.length = 48#64 := by rw [hbs48]
    have hm : BitVec.ofNat 64 bsMid.length = BitVec.ofNat 64 midSz := by rw [hbsMid]
    have h8 : BitVec.ofNat 64 (leBytes64 ep).length = 8#64 := by simp
    rw [h48, hm, h8]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hwEp, ?_⟩ ?_
  · intro dst hdst
    rw [hsplit_any dst]
    have hra := hreca dst (by omega)
    have hrm := hrecm (dst + 48#64) (add_ofNat_bound (ptr := dst) (n1 := 48) (n2 := midSz) (by omega))
    have hrd := hrecd (dst + BitVec.ofNat 64 (48 + midSz + 8))
      (add_ofNat_bound (ptr := dst) (n1 := 48 + midSz + 8) (n2 := 400) (by omega))
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo dst .full bs48 ∗ Ha) ∗ (ptsTo (dst + 48#64) .full bsMid ∗ Hm) ∗
      ptsToU64 (dst + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
      (ptsTo (dst + BitVec.ofNat 64 (48 + midSz + 8)) .full bs400 ∗ Hd)) ?_
    exact sepConj_mono hra (sepConj_mono hrm (sepConj_mono_right _ hrd))
  · rw [hsplit_any ptr]; sep_perm

private theorem open_authMidEpochDec_wrap
    (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator)
    {midSz : Nat} {Pmid : BitVec 64 → SepProp} (hrelMid : Relocatable midSz Pmid)
    (ep : Epoch) (dec : PolyDecoder) (ptr : BitVec 64) (Pfull : BitVec 64 → SepProp)
    (hfrom : Pfull ptr ⊢
      ⌜ptr.toNat + (48 + midSz + 8) ≤ 2 ^ 64⌝ ∗
      AuthenticatorOwn block ptr .full auth ∗ Pmid (ptr + 48#64) ∗
      ptsToU64 (ptr + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
      PolyDecoderOwn block (ptr + BitVec.ofNat 64 (48 + midSz + 8)) .full dec)
    (hto : ∀ dst : BitVec 64, dst.toNat + (48 + midSz + 8 + 400) ≤ 2 ^ 64 →
      (AuthenticatorOwn block dst .full auth ∗ Pmid (dst + 48#64) ∗
        ptsToU64 (dst + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
        PolyDecoderOwn block (dst + BitVec.ofNat 64 (48 + midSz + 8)) .full dec) ⊢ Pfull dst)
    (hmid_bnd : 48 + midSz + 8 + 400 ≤ 2 ^ 64 := by omega) :
    Pfull ptr ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 48 + midSz + 8 + 400 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs (48 + midSz) = ep ∧
          ∀ dst : BitVec 64, dst.toNat + (48 + midSz + 8 + 400) ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ Pfull dst)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  refine Entails.trans hfrom (pure_sepConj_elim_left fun hbnd_pre => ?_)
  refine Entails.trans (open_authMidEpochDec block auth midSz Pmid hrelMid ep dec ptr hbnd_pre hmid_bnd) ?_
  refine sepExists_elim fun bs => sepExists_elim fun H =>
    pure_sepConj_elim_left fun ⟨hl, hc, he, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left ⟨hl, hc, he, fun dst hdst => Entails.trans (hr dst hdst) (hto dst hdst)⟩
    Entails.rfl

theorem open_chunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    ChunkedEkSentCt1ReceivedOwn block ptr .full s ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 504 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 96 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 504 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ ChunkedEkSentCt1ReceivedOwn block dst .full s)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authMidEpochDec_wrap block s.uc.auth
    (Relocatable.seq (relocatable_spqrByteVecOwn block s.uc.dk)
      (relocatable_spqrByteVecOwn block s.uc.ct1))
    s.uc.epoch s.receiving_ct2 ptr (fun p => ChunkedEkSentCt1ReceivedOwn block p .full s)
    (by
      dsimp only [ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun hbnd =>
          pure_sepConj_intro_left (by omega)
            (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)))
    (fun dst hdst => by
      dsimp only [ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
      refine pure_sepConj_intro_left hdst ?_
      refine Entails.trans (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗
          SpqrByteVecOwn block (dst + 48#64) .full s.uc.dk ∗
          SpqrByteVecOwn block (dst + 72#64) .full s.uc.ct1 ∗
          ptsToU64 (dst + 96#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 104#64) .full s.receiving_ct2) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

theorem open_noHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedNoHeaderReceivedOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x38#64) .full s.receiving_hdr) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 456 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 48 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedNoHeaderReceivedOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x38#64) .full s.receiving_hdr)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  have hrel0 : Relocatable 0 (fun _ => emp) := fun _ _ => by
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left
      ⟨rfl, fun _ _ => by rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl⟩ ?_
    rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl
  exact open_authMidEpochDec_wrap block s.uc.auth hrel0 s.uc.epoch s.receiving_hdr ptr
    (fun p => UnchunkedNoHeaderReceivedOwn block p .full s.uc ∗
      PolyDecoderOwn block (p + 0x38#64) .full s.receiving_hdr)
    (by
      dsimp only [UnchunkedNoHeaderReceivedOwn]; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hbnd56 =>
        pure_sepConj_intro_left (by omega) ?_
      rw [← AtomSep.sepConj_emp (AuthenticatorOwn block ptr .full s.uc.auth)]
      simp only [Nat.reduceAdd]; sep_perm)
    (fun dst hdst => by
      dsimp only [UnchunkedNoHeaderReceivedOwn]
      refine Entails.trans (by simp only [Nat.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗ ptsToU64 (dst + 0x30#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 0x38#64) .full s.receiving_hdr ∗ emp) ?_
      rw [AtomSep.sepConj_emp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

theorem open_headerReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedHeaderReceivedOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x50#64) .full s.receiving_ek) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 480 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 72 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 480 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedHeaderReceivedOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x50#64) .full s.receiving_ek)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authMidEpochDec_wrap block s.uc.auth (relocatable_spqrByteVecOwn block s.uc.hdr)
    s.uc.epoch s.receiving_ek ptr
    (fun p => UnchunkedHeaderReceivedOwn block p .full s.uc ∗
      PolyDecoderOwn block (p + 0x50#64) .full s.receiving_ek)
    (by
      dsimp only [UnchunkedHeaderReceivedOwn]; rw [sepConj_assoc]
      exact pure_sepConj_elim_left fun hbnd80 =>
        pure_sepConj_intro_left (by omega) (by simp only [Nat.reduceAdd]; sep_perm))
    (fun dst hdst => by
      dsimp only [UnchunkedHeaderReceivedOwn]
      refine Entails.trans (by simp only [Nat.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗
          SpqrByteVecOwn block (dst + 0x30#64) .full s.uc.hdr ∗
          ptsToU64 (dst + 0x48#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 0x50#64) .full s.receiving_ek) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

theorem open_ct1AcknowledgedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedCt1SentOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x80#64) .full s.receiving_ek) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 528 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedCt1SentOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x80#64) .full s.receiving_ek)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authMidEpochDec_wrap block s.uc.auth
    (Relocatable.seq (Relocatable.seq (relocatable_spqrByteVecOwn block s.uc.hdr)
      (relocatable_spqrByteVecOwn block s.uc.es)) (relocatable_spqrByteVecOwn block s.uc.ct1))
    s.uc.epoch s.receiving_ek ptr
    (fun p => UnchunkedCt1SentOwn block p .full s.uc ∗
      PolyDecoderOwn block (p + 0x80#64) .full s.receiving_ek)
    (by
      dsimp only [UnchunkedCt1SentOwn]; rw [sepConj_assoc]
      exact pure_sepConj_elim_left fun hbnd128 =>
        pure_sepConj_intro_left (by omega)
          (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm))
    (fun dst hdst => by
      dsimp only [UnchunkedCt1SentOwn]
      refine Entails.trans (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗
          SpqrByteVecOwn block (dst + 0x30#64) .full s.uc.hdr ∗
          SpqrByteVecOwn block (dst + 0x48#64) .full s.uc.es ∗
          SpqrByteVecOwn block (dst + 0x60#64) .full s.uc.ct1 ∗
          ptsToU64 (dst + 0x78#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 0x80#64) .full s.receiving_ek) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

/-- Open `EpochSecretOwn` (`32` B) into `bs32` + `Hsec` with a relocatable re-packer. -/
theorem open_epochSecretOwn (block : BitVec 64 → Nat → SepProp)
    (es : EpochSecret) (ptr : BitVec 64) :
    EpochSecretOwn block ptr .full es ⊢
      ∃ₛ (bs32 : List (BitVec 8)) (Hsec : SepProp),
        ⌜bs32.length = 32 ∧
          ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
            (ptsTo dst .full bs32 ∗ Hsec ⊢ OptEpochSecretOwn block dst .full (some es))⌝ ∗
        ptsTo ptr .full bs32 ∗ Hsec := by
  dsimp only [EpochSecretOwn, OptEpochSecretOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hopen24 := relocatable_spqrByteVecOwn block es.secret ptr (by omega)
  dsimp only at hopen24
  refine Entails.trans (sepConj_mono_left _ hopen24) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs24 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hsec => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs24, hrec24⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ (bs24 ++ leBytes64 es.epoch))
  refine Entails.trans ?_ (sepExists_intro _ Hsec)
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full (bs24 ++ leBytes64 es.epoch) =
      (ptsTo p .full bs24 ∗ ptsToU64 (p + 0x18#64) .full es.epoch) := fun p => by
    rw [ptsTo_append (by simp [hbs24]), hbs24]; rfl
  refine pure_sepConj_intro_left ⟨by simp [hbs24], fun dst hdst => ?_⟩ ?_
  · rw [hsplit_any dst]
    refine pure_sepConj_intro_left hdst ?_
    have hr := hrec24 dst (by omega)
    sep_rw [hr]; sep_perm
  · rw [hsplit_any ptr]; sep_perm

/-- Open `MessageOwn` when `msg.payload` satisfies predicate `P` on its discriminant byte. -/
theorem messageOwn_open_tag_ne (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    (P : BitVec 8 → Prop)
    (hP : match msg.payload with
      | .none => P 0#8
      | .hdr _ => P 1#8
      | .ek _ => P 2#8
      | .ekCt1Ack _ => P 3#8
      | .ct1Ack _ => P 4#8
      | .ct1 _ => P 5#8
      | .ct2 _ => P 6#8) :
    MessageOwn msgPtr dqMsg msg ⊢
      ∃ₛ (tag : BitVec 8) (R : SepProp),
        ⌜P tag ∧ (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢
          MessageOwn msgPtr dqMsg msg)⌝ ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R := by
  let Goal := ∃ₛ (tag : BitVec 8) (R : SepProp),
    ⌜P tag ∧ (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢
      MessageOwn msgPtr dqMsg msg)⌝ ∗
    ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R
  change MessageOwn msgPtr dqMsg msg ⊢ Goal
  unfold MessageOwn
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hTail : ∀ (t : BitVec 8), P t →
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ pad : List (BitVec 8), ⌜pad.length = 39⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg pad) ⊢
        MessageOwn msgPtr dqMsg msg) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ pad : List (BitVec 8), ⌜pad.length = 39⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg pad) ⊢ Goal := by
    intro t ht hrec
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun pad => ?_
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    refine pure_sepConj_elim_left fun hpad => ?_; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg pad))
    refine pure_sepConj_intro_left ⟨ht, ?_⟩ (by sep_perm)
    refine Entails.trans (sepConj_mono_right _ ?_) hrec
    refine Entails.trans ?_ (sepExists_intro _ pad)
    exact pure_sepConj_intro_left hpad Entails.rfl
  have hChunk : ∀ (t : BitVec 8) (c : CryptoVerification.LibsignalSpqrV1.Chunk), P t →
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
        MessageOwn msgPtr dqMsg msg) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ Goal := by
    intro t c ht hrec
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p1 => ?_
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    refine pure_sepConj_elim_left fun hp => ?_; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨ht, ?_⟩ (by sep_perm)
    refine Entails.trans (sepConj_mono_right _ ?_) hrec
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp Entails.rfl
  have hmk : ∀ (P : SepProp),
      (MessageOwn msgPtr dqMsg msg = (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ P)) →
      P ⊢ MessageOwn msgPtr dqMsg msg := fun _ h => h ▸ pure_sepConj_intro_left hbnd Entails.rfl
  rcases msg with ⟨ep, pay⟩
  cases pay with
  | none => exact hTail 0#8 hP (hmk _ rfl)
  | ct1Ack _ => exact hTail 4#8 hP (hmk _ rfl)
  | hdr c => exact hChunk 1#8 c hP (hmk _ rfl)
  | ek c => exact hChunk 2#8 c hP (hmk _ rfl)
  | ekCt1Ack c => exact hChunk 3#8 c hP (hmk _ rfl)
  | ct1 c => exact hChunk 5#8 c hP (hmk _ rfl)
  | ct2 c => exact hChunk 6#8 c hP (hmk _ rfl)

/-! ## 5. Split Prefix `Relocatable` Lemmas (Keeping `epoch` Explicit) -/

theorem relocatable_chunkedCt2Sampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 448 (fun p =>
      PolyEncoderOwn block p .full s.sending_ct2 ∗
      AuthenticatorOwn block (p + 0x190#64) .full s.uc.auth) :=
  ((relocatable_polyEncoderOwn block s.sending_ct2).seq
    (relocatable_authenticatorOwn block s.uc.auth)).congr (fun _ _ => ⟨Entails.rfl, Entails.rfl⟩)

theorem relocatable_chunkedEkRecvCt1Sampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 520 (fun p =>
      PolyEncoderOwn block p .full s.sending_ct1 ∗
      AuthenticatorOwn block (p + 0x190#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 0x1c0#64) .full s.uc.es ∗
      SpqrByteVecOwn block (p + 0x1d8#64) .full s.uc.ek ∗
      SpqrByteVecOwn block (p + 0x1f0#64) .full s.uc.ct1) := by
  have h := ((((relocatable_polyEncoderOwn block s.sending_ct1).seq
    (relocatable_authenticatorOwn block s.uc.auth)).seq
    (relocatable_spqrByteVecOwn block s.uc.es)).seq
    (relocatable_spqrByteVecOwn block s.uc.ek)).seq
    (relocatable_spqrByteVecOwn block s.uc.ct1)
  exact h.congr fun _ _ => ⟨by simp only [sepConj_assoc]; exact Entails.rfl,
    by simp only [sepConj_assoc]; exact Entails.rfl⟩

private theorem relocatable_encAuthVec2 (block : BitVec 64 → Nat → SepProp)
    (enc : CryptoVerification.LibsignalSpqrV1.PolyEncoder)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) (v1 v2 : List (BitVec 8)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full enc ∗
      AuthenticatorOwn block (p + 400#64) .full auth ∗
      SpqrByteVecOwn block (p + 448#64) .full v1 ∗
      SpqrByteVecOwn block (p + 472#64) .full v2) := by
  have h := (((relocatable_polyEncoderOwn block enc).seq
    (relocatable_authenticatorOwn block auth)).seq
    (relocatable_spqrByteVecOwn block v1)).seq
    (relocatable_spqrByteVecOwn block v2)
  exact h.congr fun _ _ => ⟨by simp only [sepConj_assoc]; exact Entails.rfl,
    by simp only [sepConj_assoc]; exact Entails.rfl⟩

theorem relocatable_chunkedKeysSampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full s.sending_hdr ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.ek ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.dk) :=
  relocatable_encAuthVec2 block s.sending_hdr s.uc.auth s.uc.ek s.uc.dk

theorem relocatable_chunkedCt1Received_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full s.sending_ek ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.dk ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.ct1) :=
  relocatable_encAuthVec2 block s.sending_ek s.uc.auth s.uc.dk s.uc.ct1

/-! ## 6. Offset-Parameterized `epilogueStateBytes` Slice Collapses -/

theorem leBytes128_word128OfBytesLE_eq_readSlice (bs : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = List.take 16 (List.drop off bs) :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off) h

theorem leBytes64_word64OfBytesLE_eq_take_drop (bs : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE bs off) = List.take 8 (List.drop off bs) :=
  AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h

/-- Reducible shorthand for `epilogueStateBytes` whose first 448 B of payload words are loaded
from `bs` starting at `off0`, with `w416` (offset `+448`) parameterized separately. -/
abbrev epilogueSliceBytes (p1 tag p34 p35 w400 w416 w480 : BitVec 64)
    (bs b448 b496 b880 : List (BitVec 8)) (off0 : Nat) : List (BitVec 8) :=
  epilogueStateBytes p1
    (word64OfBytesLE bs (off0 + 16)) tag
    (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
    (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
    (word64OfBytesLE bs (off0 + 120)) p34 p35
    (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
    (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
    (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
    (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
    (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
    (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
    (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
    (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
    (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
    (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
    (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
    (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
    w400 (word64OfBytesLE bs (off0 + 72)) w416
    (word64OfBytesLE bs (off0 + 8)) w480 b448 b496 b880

local macro "epilogue_take_core " tag:term "," bs:term "," payLen:num "," totalLen:num : tactic =>
  `(tactic| (
    unfold epilogueSliceBytes epilogueStateBytes
    simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop $bs,
      leBytes128_word128OfBytesLE_eq_readSlice $bs, List.append_assoc]
    rw [take_append_left (leBytes64 $tag) _ (by simp) (by rfl : 8 + $payLen = $totalLen)]
    congr 1
    repeat rw [slice_cons_right $bs (by omega) (by omega)]
    simp only [Nat.add_zero]))

theorem epilogueStateBytes_take64_direct
    {p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    {w400 w408 w416 w424 w480 : BitVec 64}
    {b448 b496 b880 : List (BitVec 8)} :
    (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b448 b496 b880).take 64 =
    leBytes64 p3 ++ (leBytes64 p4 ++ leBytes64 w424 ++ leBytes64 p2 ++
      leBytes64 p5 ++ leBytes128 p6 ++ leBytes64 p7) := by
  unfold epilogueStateBytes
  have htake64 : ∀ (w : BitVec 64) {n : Nat}, 8 ≤ n → (leBytes64 w).take n = leBytes64 w :=
    fun _ _ hn => List.take_of_length_le (by rw [AtomSep.Pure.leBytes64_length]; exact hn)
  have htake128 : ∀ (w : BitVec 128) {n : Nat}, 16 ≤ n → (leBytes128 w).take n = leBytes128 w :=
    fun _ _ hn => List.take_of_length_le (by rw [AtomSep.Pure.leBytes128_length]; exact hn)
  simp only [List.take_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
    List.take_zero, Nat.reduceSub, Nat.zero_sub]
  simp (discharger := omega) only [htake64, htake128, List.append_nil, List.append_assoc]

theorem epilogueStateBytes_take464_split
    (tag p1 p34 p35 w400 w448 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 448 ≤ bs.length) :
    (epilogueSliceBytes p1 tag p34 p35 w400 w448 w480 bs b448 b496 b880 off0).take 464 =
      leBytes64 tag ++ (List.take 448 (List.drop off0 bs) ++ leBytes64 w448) := by
  epilogue_take_core tag, bs, 456, 464
  rw [take_append_left _ _ (by simp; omega) (by rfl : 448 + 8 = 456),
      take_append_left (leBytes64 w448) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

theorem epilogueStateBytes_take464_off
    (tag p1 p34 p35 w400 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 456 ≤ bs.length) :
    (epilogueSliceBytes p1 tag p34 p35 w400 (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 b880 off0).take 464 =
      leBytes64 tag ++ List.take 456 (List.drop off0 bs) := by
  rw [epilogueStateBytes_take464_split tag p1 p34 p35 w400 _ w480 bs b448 b496 b880 off0 (by omega),
      leBytes64_word64OfBytesLE_eq_take_drop bs (off0 + 448) (by omega),
      slice_append_contig bs rfl (by omega)]

theorem epilogueStateBytes_take488_off
    (tag p1 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 480 ≤ bs.length) :
    (epilogueSliceBytes p1 tag (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 b880 off0).take 488 =
      leBytes64 tag ++ List.take 480 (List.drop off0 bs) := by
  epilogue_take_core tag, bs, 480, 488
  exact List.take_left' (by simp; omega)

theorem epilogueStateBytes_take512_split
    (tag w496 w480 : BitVec 64) (bs b448 b496 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 496 ≤ bs.length) :
    (epilogueSliceBytes w496 tag (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 512 =
      leBytes64 tag ++ (List.take 496 (List.drop off0 bs) ++ leBytes64 w496) := by
  epilogue_take_core tag, bs, 504, 512
  rw [take_append_left _ _ (by simp; omega) (by rfl : 496 + 8 = 504),
      take_append_left (leBytes64 w496) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

theorem epilogueStateBytes_take512_off
    (tag w480 : BitVec 64) (bs b448 b496 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 504 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 512 =
      leBytes64 tag ++ List.take 504 (List.drop off0 bs) := by
  rw [epilogueStateBytes_take512_split tag _ w480 bs b448 b496 off0 (by omega),
      leBytes64_word64OfBytesLE_eq_take_drop bs (off0 + 496) (by omega),
      slice_append_contig bs rfl (by omega)]

theorem epilogueStateBytes_take536_split
    (tag w520 w480 : BitVec 64) (bs b448 rem352 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 520 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448
      (leBytes128 (word128OfBytesLE bs (off0 + 504)) ++ (leBytes64 w520 ++ rem352))
      (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 536 =
      leBytes64 tag ++ (List.take 520 (List.drop off0 bs) ++ leBytes64 w520) := by
  epilogue_take_core tag, bs, 528, 536
  rw [take_append_left _ _ (by simp; omega) (by rfl : 520 + 8 = 528),
      take_append_left (leBytes64 w520) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

theorem epilogueStateBytes_take536_off
    (tag w480 : BitVec 64) (bs b448 rem352 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 528 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448
      (leBytes128 (word128OfBytesLE bs (off0 + 504)) ++
        (leBytes64 (word64OfBytesLE bs (off0 + 520)) ++ rem352))
      (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 536 =
      leBytes64 tag ++ List.take 528 (List.drop off0 bs) := by
  rw [epilogueStateBytes_take536_split tag _ w480 bs b448 rem352 off0 (by omega),
      leBytes64_word64OfBytesLE_eq_take_drop bs (off0 + 520) (by omega),
      slice_append_contig bs rfl (by omega)]

theorem epilogueStateBytes_take888_off
    (tag w480 : BitVec 64) (bs b448 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 880 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 (List.take 376 (List.drop (off0 + 504) bs))
      (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 888 =
      leBytes64 tag ++ List.take 880 (List.drop off0 bs) := by
  epilogue_take_core tag, bs, 880, 888
  exact List.take_left' (by simp; omega)

theorem epilogueStateBytes_eq_928 (bs : List (BitVec 8)) (hbs : bs.length = 928) :
    epilogueSliceBytes (word64OfBytesLE bs 504) (word64OfBytesLE bs 0)
      (word64OfBytesLE bs 472) (word64OfBytesLE bs 480)
      (word64OfBytesLE bs 464) (word64OfBytesLE bs 456) (word64OfBytesLE bs 920)
      bs (leBytes128 (word128OfBytesLE bs 888) ++ leBytes128 (word128OfBytesLE bs 904))
      (List.take 376 (List.drop 512 bs))
      (leBytes128 (word128OfBytesLE bs 488)) 8 = bs := by
  unfold epilogueSliceBytes epilogueStateBytes
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs, List.append_assoc]
  rw [slice_append_contig bs rfl (by omega)]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs rfl (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 928)]

/-! ## 7. Direct-Offset SSA-Store Cell Rejoiners & Optional-Free Drop Macros -/

theorem ptsTo_join_take_drop (base : BitVec 64) (bs : List (BitVec 8)) {n m : Nat}
    (h : n + m ≤ bs.length) (h64 : n + m ≤ 2 ^ 64 := by omega) :
    (ptsTo base .full (bs.take n) ∗
      ptsTo (base + BitVec.ofNat 64 n) .full ((bs.drop n).take m)) =
      ptsTo base .full (bs.take (n + m)) := by
  have h1 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := bs.take n) (bs2 := (bs.drop n).take m) (by simp; omega)
  have hlen : (bs.take n).length = n := by simp; omega
  have h0 : bs.take n = (bs.drop 0).take n := rfl
  rw [hlen, h0, slice_append_contig bs (by omega) (by omega), List.drop_zero] at h1
  exact h1.symm

theorem ptsTo_join_cells448_lo (base : BitVec 64) (bs : List (BitVec 8)) (h : 192 ≤ bs.length) :
    (ptsToU64 base .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE bs 8) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE bs 16) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE bs 24) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE bs 48) ∗
      ptsTo (base + 56#64) .full (leBytes128 (word128OfBytesLE bs 56)) ∗
      ptsToU64 (base + 72#64) .full (word64OfBytesLE bs 72) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsToU64 (base + 96#64) .full (word64OfBytesLE bs 96) ∗
      ptsTo (base + 104#64) .full (leBytes128 (word128OfBytesLE bs 104)) ∗
      ptsToU64 (base + 120#64) .full (word64OfBytesLE bs 120) ∗
      ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE bs 128)) ∗
      ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE bs 144)) ∗
      ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE bs 160)) ∗
      ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE bs 176))) =
      ptsTo base .full (bs.take 192) := by
  rw [ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  have h0 : ∀ (w : BitVec 64) (tl : List (BitVec 8)), tl.length = 184 →
      (ptsToU64 base .full w ∗ ptsTo (base + 8#64) .full tl) =
        ptsTo base .full (leBytes64 w ++ tl) := fun w tl htl => by
    simpa only [BitVec.add_zero] using
      ptsTo_join_u64 base (o1 := 0#64) (o2 := 8#64) (bs := tl) w (by decide) (by omega)
  rw [h0 _ _ (by simp)]
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega), List.drop_zero]

theorem ptsTo_join_cells448_hi (base : BitVec 64) (bs : List (BitVec 8)) (h : 448 ≤ bs.length) :
    (ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE bs 192)) ∗
      ptsTo (base + 208#64) .full (leBytes128 (word128OfBytesLE bs 208)) ∗
      ptsTo (base + 224#64) .full (leBytes128 (word128OfBytesLE bs 224)) ∗
      ptsTo (base + 240#64) .full (leBytes128 (word128OfBytesLE bs 240)) ∗
      ptsTo (base + 256#64) .full (leBytes128 (word128OfBytesLE bs 256)) ∗
      ptsTo (base + 272#64) .full (leBytes128 (word128OfBytesLE bs 272)) ∗
      ptsTo (base + 288#64) .full (leBytes128 (word128OfBytesLE bs 288)) ∗
      ptsTo (base + 304#64) .full (leBytes128 (word128OfBytesLE bs 304)) ∗
      ptsTo (base + 320#64) .full (leBytes128 (word128OfBytesLE bs 320)) ∗
      ptsTo (base + 336#64) .full (leBytes128 (word128OfBytesLE bs 336)) ∗
      ptsTo (base + 352#64) .full (leBytes128 (word128OfBytesLE bs 352)) ∗
      ptsTo (base + 368#64) .full (leBytes128 (word128OfBytesLE bs 368)) ∗
      ptsTo (base + 384#64) .full (leBytes128 (word128OfBytesLE bs 384)) ∗
      ptsTo (base + 400#64) .full (leBytes128 (word128OfBytesLE bs 400)) ∗
      ptsTo (base + 416#64) .full (leBytes128 (word128OfBytesLE bs 416)) ∗
      ptsTo (base + 432#64) .full (leBytes128 (word128OfBytesLE bs 432))) =
      ptsTo (base + 192#64) .full ((bs.drop 192).take 256) := by
  repeat rw [ptsTo_join_u128 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]

theorem ptsTo_join_cells48_tail (base : BitVec 64) (bs : List (BitVec 8)) (h : 496 ≤ bs.length) :
    (ptsToU64 (base + 448#64) .full (word64OfBytesLE bs 448) ∗
      ptsToU64 (base + 456#64) .full (word64OfBytesLE bs 456) ∗
      ptsToU64 (base + 464#64) .full (word64OfBytesLE bs 464) ∗
      ptsToU64 (base + 472#64) .full (word64OfBytesLE bs 472) ∗
      ptsTo (base + 480#64) .full (leBytes128 (word128OfBytesLE bs 480))) =
      ptsTo (base + 448#64) .full ((bs.drop 448).take 48) := by
  repeat rw [ptsTo_join_u64 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]

theorem ptsTo_join_cells72_tail (base : BitVec 64) (bs : List (BitVec 8)) (h : 520 ≤ bs.length) :
    (ptsToU64 (base + 448#64) .full (word64OfBytesLE bs 448) ∗
      ptsToU64 (base + 456#64) .full (word64OfBytesLE bs 456) ∗
      ptsToU64 (base + 464#64) .full (word64OfBytesLE bs 464) ∗
      ptsToU64 (base + 472#64) .full (word64OfBytesLE bs 472) ∗
      ptsTo (base + 480#64) .full (leBytes128 (word128OfBytesLE bs 480)) ∗
      ptsToU64 (base + 496#64) .full (word64OfBytesLE bs 496) ∗
      ptsTo (base + 504#64) .full (leBytes128 (word128OfBytesLE bs 504))) =
      ptsTo (base + 448#64) .full ((bs.drop 448).take 72) := by
  rw [ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp)]
  repeat rw [ptsTo_join_u64 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]

/-- Discharge an optional-`__rust_dealloc` branch (`cap == 0` vs `cap ≠ 0`) after stepping to the
branch, reclaiming the vector header slots and closing via `hnext`. -/
macro "ir_opt_free_vec " m:term "," deps:term "," phys:term "," slots:term ","
    cap:term "," ptr:term "," hcap:term "," hle:term "," hnext:term ","
    reclaimBase:term "," reclaimSz:term "," reclaimParts:term : tactic =>
  `(tactic| (
    ir_branch_bv h0
    · have hz : $cap = 0 := cap_eq_zero_of_bv $hcap (beq_iff_eq.mp h0)
      subst hz
      ir_sep_apply (byteVecTail_zero (block := ($m).Block) (bufPtr := $ptr) $hle)
      ir_alloca_reclaim $reclaimBase $reclaimSz $reclaimParts
      exact VDec.IR.IRReaches.conseq (by sep_cancel) $hnext
    · have hnz : $cap ≠ 0 := fun h => by subst h; simp at h0
      ir_sep_apply (byteVecTail_reclaim $m hnz $hle $hcap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec ($m).Heap ($m).Block
        $ptr $cap $phys $slots ($deps).deallocSN))
      rotate_left 1
      · exact ⟨$ptr, $cap, $phys, $slots, rfl⟩
      ir_steps
      ir_alloca_reclaim $reclaimBase $reclaimSz $reclaimParts
      exact VDec.IR.IRReaches.conseq (by sep_cancel) $hnext))

/-- Unpack `SpqrByteVecOwn` at `vecAddr`, step into the optional-dealloc block, and dispatch via
`ir_opt_free_vec`. -/
macro "ir_opt_free_vec_blk " m:term "," deps:term "," phys:term "," slots:term ","
    vecAddr:term "," bs:term "," hnext:term ","
    reclaimBase:term "," reclaimSz:term "," reclaimParts:term : tactic =>
  `(tactic| (
    ir_sep_apply (spqrByteVecOwn_unpack ($m).Block $vecAddr $bs)
    ir_exists cap; ir_exists ptr
    ir_pure_left ⟨_, hle, hcap, _, _⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_enter; ir_steps
    ir_opt_free_vec $m, $deps, $phys, $slots, cap, ptr, hcap, hle, $hnext,
      $reclaimBase, $reclaimSz, $reclaimParts))

/-- Call `memcpyUninitSpec .full bs` with explicit length/destination/source bounds. -/
macro "ir_memcpy_uninit " bs:term "," hlen:term "," hdst:term "," hsrc:term : tactic =>
  `(tactic| (
    ir_call (abiCallSpec 3 1 (VerifiedLibraries.MuslRust.memcpyUninitSpec .full $bs)) with _rvMc
    rotate_left 1
    · exact ⟨.full, $bs, rfl⟩
    · exact ⟨$hlen, $hdst, $hsrc⟩
    ir_pure_left _))

/-- Call `dropGlueSpec` for `SortedSetSliceOwn` (`0x180` B) using `deps.dropSortedSet16SN`. -/
macro "ir_drop_sorted16 " m:term "," deps:term "," addr:term "," pts:term ","
    phys:term "," slots:term "," hpts16:term "," hbnd:term ","
    pOut:ident "," hpOut:ident : tactic =>
  `(tactic| (
    ir_call (abiCallSpec 1 0 (LibsignalBinary.Proofs.Spqr.StatesDefs.dropGlueSpec ($m).Heap $addr 0x180
      (LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn ($m).Block $addr .full $pts) $phys $slots
      ($deps).dropSortedSet16SN))
    rotate_left 1
    · exact ⟨$addr, $pts, $phys, $slots, $hpts16, rfl⟩
    · exact ⟨rfl, $hbnd⟩
    ir_exists $pOut; ir_pure_left $hpOut))

/-- Split `ab 0 + 432` (464 B) and materialize all 5 epilogue scratch slots (`432,448,480,496,880`). -/
macro "ir_prep_epilogue464 " ab:term "," b432:ident "," hb432:ident ","
    b448:ident "," hb448:ident "," b480:ident "," hb480:ident ","
    b496:ident "," hb496:ident "," b880:ident "," hb880:ident : tactic =>
  `(tactic| (
    ir_alloca_split ($ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16]
    ir_materialize_uninit ($ab 0 + 432#64) $b432 $hb432
    ir_materialize_uninit ($ab 0 + 448#64) $b448 $hb448
    ir_materialize_uninit ($ab 0 + 480#64) $b480 $hb480
    ir_materialize_uninit ($ab 0 + 496#64) $b496 $hb496
    ir_materialize_uninit ($ab 0 + 880#64) $b880 $hb880
    ir_sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_bytes8_eq_u64 ($ab 0 + 480#64) $b480 $hb480]))

/-- Split `ab 0 + 432` (448 B) and materialize 4 scratch slots (`432,448,480,496`; `880` live). -/
macro "ir_prep_epilogue448 " ab:term "," b432:ident "," hb432:ident ","
    b448:ident "," hb448:ident "," b480:ident "," hb480:ident ","
    b496:ident "," hb496:ident : tactic =>
  `(tactic| (
    ir_alloca_split ($ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
    ir_materialize_uninit ($ab 0 + 432#64) $b432 $hb432
    ir_materialize_uninit ($ab 0 + 448#64) $b448 $hb448
    ir_materialize_uninit ($ab 0 + 480#64) $b480 $hb480
    ir_materialize_uninit ($ab 0 + 496#64) $b496 $hb496
    ir_sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_bytes8_eq_u64 ($ab 0 + 480#64) $b480 $hb480]))

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
