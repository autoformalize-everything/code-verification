/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSim -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import

/-!
# Expression and Coin-Computation Lifter to `atomicE2EOps`

Provides a cost- and size-preserving lifter for expressions and coin-only computations from
`e2eOps` into `atomicE2EOps`, together with bounded list lookup and update combinators.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp UniformSamplerTag
  atomicSig atomicE2EOps atomicBaseSamplers AtomicPureOp AtomicCurveCheckOp AtomicSpqrKemOp
  bits iterM findML anyML mapML consumeFirstML foldML)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (E2EPureOp E2ECurveCheckOp E2ECryptoOp E2EUnifBase
  e2eSig e2eOps e2eSamplers)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (liftTy liftCtx liftVal liftVal_heq liftTy_denote_eq liftVar liftEnv liftEnv_get
   readProstVarint_eq splitSpqrPrev_eq)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.DrSessionSim (E2ECoinSamplers e2eStepACoinSamplers)

/-! ## Lifting from `e2eOps` to `atomicE2EOps` -/

@[expose] def liftPureOp : E2EPureOp → AtomicPureOp
  | .pbytesLit w v => .pbytesLit w v | .pbytesCat m n => .pbytesCat m n
  | .pbytesCons b w => .pbytesCons b w | .pbytesWiden w d => .pbytesWiden w d
  | .pbytesTakeK w k => .pbytesTakeK w k | .pbytesTake w => .pbytesTake w
  | .pbytesDrop w => .pbytesDrop w | .pbytesLen w => .pbytesLen w | .pbytesEq m n => .pbytesEq m n
  | .bytesLit w v => .bytesLit w v | .bytesCat m n => .bytesCat m n
  | .bytesCons b w => .bytesCons b w | .bytesWiden w d => .bytesWiden w d
  | .bytesTakeK w k => .bytesTakeK w k | .bytesTake w => .bytesTake w
  | .bytesDrop w => .bytesDrop w | .bytesLen w => .bytesLen w | .bytesEq m n => .bytesEq m n
  | .bytesLtOp m n => .bytesLtOp m n | .pbytesToBytes w => .pbytesToBytes w
  | .bytesToPbytes w => .bytesToPbytes w | .pu32Lit k => .pu32Lit k | .pu32OfNat => .pu32OfNat
  | .pu32ToNat => .pu32ToNat | .pu32Eq => .pu32Eq | .pu32ToU32 => .pu32ToU32
  | .u32ToPu32 => .u32ToPu32 | .u8Lit v => .u8Lit v | .u8OfNat => .u8OfNat | .u8ToNat => .u8ToNat
  | .u8Eq => .u8Eq | .u8Lt => .u8Lt | .u32Lit v => .u32Lit v | .u32OfNat => .u32OfNat
  | .u32ToNat => .u32ToNat | .u32Eq => .u32Eq | .u32Lt => .u32Lt | .u32Add => .u32Add
  | .u32Sub => .u32Sub | .u32BeBytes => .u32BeBytes | .u64Lit v => .u64Lit v
  | .u64OfNat => .u64OfNat | .u64ToNat => .u64ToNat | .u64Eq => .u64Eq | .u64Lt => .u64Lt
  | .u64Add => .u64Add | .u64Sub => .u64Sub | .u64Trunc8 => .u64Trunc8 | .finVal n => .finVal n
  | .finEq n => .finEq n | .bv128Eq => .bv128Eq | .bv256Lit v => .bv256Lit v
  | .bv256Eq => .bv256Eq | .bv256ToPbytes32 => .bv256ToPbytes32
  | .pbytesToBv256 => .pbytesToBv256 | .bv256ToBytes32 => .bv256ToBytes32
  | .bytesToBv256 => .bytesToBv256 | .bv512Lit v => .bv512Lit v
  | .bv512ToBytes64 => .bv512ToBytes64 | .idKeyOfPbytes => .idKeyOfPbytes
  | .idKeySerialize => .idKeySerialize | .idKeyEq => .idKeyEq | .pkOfPbytes => .pkOfPbytes
  | .pkDeserialize => .pkDeserialize | .pkSerialize => .pkSerialize | .pkEq => .pkEq
  | .plainDefault => .plainDefault | .plainToBytes => .plainToBytes
  | .bytesToPlain => .bytesToPlain | .plainEq => .plainEq
  | .checkShortCiphertext => .checkShortCiphertext | .parsePreKeyWire => .parsePreKeyWire
  | .partneredInnerBytes => .partneredInnerBytes | .wireInnerBytes => .wireInnerBytes
  | .splitWhisperWire => .splitWhisperWire | .isValidSignalWire => .isValidSignalWire
  | .signalMsgParse => .signalMsgParse | .wrapWhisperWire => .wrapWhisperWire
  | .wrapPreKeyWire => .wrapPreKeyWire | .spqrParsePreamble => .spqrParsePreamble
  | .spqrAssembleMsg => .spqrAssembleMsg | .spqrStateSplit => .spqrStateSplit
  | .spqrStateJoin => .spqrStateJoin | .ghostStateSplit => .ghostStateSplit
  | .ghostStateJoin => .ghostStateJoin | .encodeSessionRecord => .encodeSessionRecord

@[expose] def liftCurveCheckOp : E2ECurveCheckOp → AtomicCurveCheckOp
  | .decEncCheck => .decEncCheck
  | .checkRatchetKeyOnCurve => .checkRatchetKeyOnCurve

section CastExpr

variable {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t u : Ty S₀}

@[expose] def castExprTy (h : t = u) (e : Expr O Γ t) : Expr O Γ u := h ▸ e

@[simp] theorem castExprTy_cost (h : t = u) (e : Expr O Γ t) :
    (castExprTy h e).cost = e.cost := by cases h; rfl

@[simp] theorem castExprTy_size (h : t = u) (e : Expr O Γ t) :
    (castExprTy h e).size = e.size := by cases h; rfl

private theorem castExprTy_eval_heq (h : t = u) (e : Expr O Γ t) (ρ : Env Γ) :
    HEq ((castExprTy h e).eval ρ) (e.eval ρ) := by cases h; rfl

end CastExpr

section OpAndExprLift

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "EOps" => e2eOps ℓ P C K decT encT
local notation "AOps" => atomicE2EOps ℓ P C K decT encT

@[expose] def liftE2EOp : Ops.Op EOps → Ops.Op AOps
  | .inl o => .inl (.inl (liftPureOp o))
  | .inr (.inl cc) => .inl (.inr (liftCurveCheckOp cc))
  | .inr (.inr c) =>
    match c with
    | .x25519 => .inr (.inr (.inr (.inr .x25519))) | .x25519Base => .inr (.inr (.inr (.inr .x25519Base)))
    | .pow8 => .inr (.inr (.inr (.inr .pow8))) | .isCanonical => .inr (.inr (.inr (.inr .isCanonical)))
    | .sigSign => .inr (.inr (.inr (.inr .sigSign))) | .sigVerify => .inr (.inr (.inr (.inr .sigVerify)))
    | .kemKeyGen => .inr (.inr (.inr (.inr .kemKeyGen))) | .kemEncaps => .inr (.inr (.inr (.inr .kemEncaps)))
    | .kemDecaps => .inr (.inr (.inr (.inr .kemDecaps))) | .hkdfDerive96 => .inr (.inr (.inr (.inr .hkdfDerive96)))
    | .sessionKeyPairGen => .inr (.inr (.inl .sessionKeyPairGen))
    | .sessionRootCreateChain => .inr (.inr (.inl .sessionRootCreateChain))
    | .chainStep => .inr (.inr (.inl .chainStep)) | .deriveMsgKeys => .inr (.inr (.inl .deriveMsgKeys))
    | .aes256CbcEnc => .inr (.inr (.inl .aes256CbcEnc)) | .aes256CbcDec => .inr (.inr (.inl .aes256CbcDec))
    | .signalMsgEncode => .inr (.inr (.inl .signalMsgEncode))
    | .signalMsgVerifyMac => .inr (.inr (.inl .signalMsgVerifyMac))
    | .spqrV1InitOp => .inr (.inr (.inr (.inl .spqrV1InitOp)))
    | .spqrNegotiateInit => .inr (.inr (.inr (.inl .spqrNegotiateInit)))
    | .spqrBraidSend => .inr (.inr (.inr (.inl .spqrBraidSend)))
    | .spqrBraidRecv => .inr (.inr (.inr (.inl .spqrBraidRecv)))
    | .spqrChainFromVn => .inr (.inr (.inr (.inl .spqrChainFromVn)))
    | .spqrChainAddEpoch => .inr (.inr (.inr (.inl .spqrChainAddEpoch)))
    | .spqrChainNextKey => .inr (.inr (.inr (.inl .spqrChainNextKey)))

@[simp] theorem liftE2EOp_dom (o : Ops.Op EOps) :
    Ops.dom AOps (liftE2EOp (Pt := Pt) o) = liftTy (Pt := Pt) (Ops.dom EOps o) := by
  rcases o with o | cc | c <;> first | cases o <;> rfl | cases cc <;> rfl | cases c <;> rfl

@[simp] theorem liftE2EOp_cod (o : Ops.Op EOps) :
    Ops.cod AOps (liftE2EOp (Pt := Pt) o) = liftTy (Pt := Pt) (Ops.cod EOps o) := by
  rcases o with o | cc | c <;> first | cases o <;> rfl | cases cc <;> rfl | cases c <;> rfl

@[simp] theorem liftE2EOp_cost (o : Ops.Op EOps) :
    Ops.cost AOps (liftE2EOp (Pt := Pt) o) = Ops.cost EOps o := by
  rcases o with o | cc | c <;> first | cases o <;> rfl | cases cc <;> rfl | cases c <;> rfl

private theorem liftE2EOp_opSize (o : Ops.Op EOps) :
    Ops.opSize AOps (liftE2EOp (Pt := Pt) o) = Ops.opSize EOps o := by
  rcases o with o | cc | c <;> first | cases o <;> rfl | cases cc <;> rfl | cases c <;> rfl

/-- Lift an `e2eOps` expression into `atomicE2EOps`. -/
@[expose] def liftE2EExpr :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    Expr EOps Γ t → Expr AOps (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t)
  | _, _, .var v => .var (liftVar v)
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .sub a b => .sub (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .mulK k e => .mulK k (liftE2EExpr e)
  | _, _, .divK k e => .divK k (liftE2EExpr e)
  | _, _, .modK k e => .modK k (liftE2EExpr e)
  | _, _, .lt a b => .lt (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .eqN a b => .eqN (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .not e => .not (liftE2EExpr e)
  | _, _, .and a b => .and (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .ite c t f => .ite (liftE2EExpr c) (liftE2EExpr t) (liftE2EExpr f)
  | _, _, .pair a b => .pair (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .fst e => .fst (liftE2EExpr e)
  | _, _, .snd e => .snd (liftE2EExpr e)
  | _, _, .inl e => .inl (liftE2EExpr e)
  | _, _, .inr e => .inr (liftE2EExpr e)
  | _, _, .none => .none
  | _, _, .some e => .some (liftE2EExpr e)
  | _, _, .caseOpt e n s => .caseOpt (liftE2EExpr e) (liftE2EExpr n) (liftE2EExpr s)
  | _, _, .caseSum e l r => .caseSum (liftE2EExpr e) (liftE2EExpr l) (liftE2EExpr r)
  | _, _, .letE a b => .letE (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .op o e =>
    castExprTy (liftE2EOp_cod (Pt := Pt) o)
      (.op (liftE2EOp (Pt := Pt) o)
        (castExprTy (liftE2EOp_dom (Pt := Pt) o).symm (liftE2EExpr e)))
  | _, _, .nil => .nil
  | _, _, .cons x xs => .cons (liftE2EExpr x) (liftE2EExpr xs)
  | _, _, .len xs => .len (liftE2EExpr xs)
  | _, _, .take n xs => .take (liftE2EExpr n) (liftE2EExpr xs)
  | _, _, .appendL K xs ys => .appendL K (liftE2EExpr xs) (liftE2EExpr ys)
  | _, _, .findB K xs p => .findB K (liftE2EExpr xs) (liftE2EExpr p)
  | _, _, .anyB K xs p => .anyB K (liftE2EExpr xs) (liftE2EExpr p)
  | _, _, .mapB K xs f => .mapB K (liftE2EExpr xs) (liftE2EExpr f)
  | _, _, .foldrB K xs z f => .foldrB K (liftE2EExpr xs) (liftE2EExpr z) (liftE2EExpr f)
  | _, _, .tconst d => .tconst (liftE2EExpr d)
  | _, _, .tget m i => .tget (liftE2EExpr m) (liftE2EExpr i)
  | _, _, .tset m i v => .tset (liftE2EExpr m) (liftE2EExpr i) (liftE2EExpr v)

@[simp] theorem liftE2EExpr_cost :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (e : Expr EOps Γ t) → (liftE2EExpr (Pt := Pt) e).cost = e.cost := by
  intro Γ t e; induction e <;> simp_all [liftE2EExpr, Expr.cost]

@[simp] theorem liftE2EExpr_size :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (e : Expr EOps Γ t) → (liftE2EExpr (Pt := Pt) e).size = e.size := by
  intro Γ t e; induction e <;> simp_all [liftE2EExpr, Expr.size, liftE2EOp_opSize]

end OpAndExprLift

private theorem list_find_map {α β : Type} (g : α → β) (q : β → Bool) (p : α → Bool)
    (hpq : ∀ x, q (g x) = p x) : ∀ xs : List α, (xs.map g).find? q = (xs.find? p).map g
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.find?_cons, hpq x]
    cases p x
    · exact list_find_map g q p hpq xs
    · rfl

private theorem list_any_map_eq {α β : Type} (g : α → β) (q : β → Bool) (p : α → Bool)
    (hpq : ∀ x, q (g x) = p x) : ∀ xs : List α, (xs.map g).any q = xs.any p
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.any_cons, hpq x, list_any_map_eq g q p hpq xs]

private theorem list_map_map_eq {α β γ δ : Type} (g : α → β) (h : γ → δ)
    (f' : β → δ) (f : α → γ) (hfg : ∀ x, f' (g x) = h (f x)) :
    ∀ xs : List α, (xs.map g).map f' = (xs.map f).map h
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, hfg x, list_map_map_eq g h f' f hfg xs]

private theorem list_foldr_map_eq {α β γ δ : Type} (g : α → β) (h : γ → δ)
    (f' : β → δ → δ) (f : α → γ → γ) (hf : ∀ x acc, f' (g x) (h acc) = h (f x acc)) (z : γ) :
    ∀ xs : List α, (xs.map g).foldr f' (h z) = h (xs.foldr f z)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.foldr_cons, list_foldr_map_eq g h f' f hf z xs, hf x]

section OpEquivHelpers

private theorem e2eDecodePreKeyMsg_eq :
    ReductionDsl.e2eDecodePreKeyMsg =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eDecodePreKeyMsg := by
  have hOpt : ReductionDsl.e2eParseOptPreKeyId =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eParseOptPreKeyId := by
    funext xs; cases xs with
    | nil => rfl
    | cons _ _ =>
      dsimp only [ReductionDsl.e2eParseOptPreKeyId,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eParseOptPreKeyId]
      rw [readProstVarint_eq]
  have hU32 : ReductionDsl.e2eParseUint32Field =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eParseUint32Field := by
    funext _ xs; cases xs with
    | nil => rfl
    | cons _ _ =>
      dsimp only [ReductionDsl.e2eParseUint32Field,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eParseUint32Field]
      rw [readProstVarint_eq]
  have hInner : ReductionDsl.e2eParseInnerMsgField =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eParseInnerMsgField := by
    funext xs; cases xs with
    | nil => rfl
    | cons b _ =>
      by_cases h : b = 0x22#8 <;>
        simp [ReductionDsl.e2eParseInnerMsgField,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eParseInnerMsgField,
          readProstVarint_eq, h]
  funext c
  dsimp only [ReductionDsl.e2eDecodePreKeyMsg,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eDecodePreKeyMsg]
  rcases c with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · dsimp only [ReductionDsl.e2eDecodePreKeyRaw,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eDecodePreKeyRaw]
    rw [hOpt, hInner, hU32]; rfl

private theorem spqrChainToV_eq {ℓ : ℕ} {Pt : Type} (c : CryptoVerification.LibsignalSpqrV1.ChainPB) :
    ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt) c =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainToV (ℓ := ℓ) c := by
  have hd : ReductionDsl.spqrDirToV (ℓ := ℓ) (Pt := Pt) =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrDirToV (ℓ := ℓ) := by
    funext d
    dsimp only [ReductionDsl.spqrDirToV,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrDirToV]
    rw [splitSpqrPrev_eq]
  have hp : ReductionDsl.spqrParamsToV (ℓ := ℓ) (Pt := Pt) =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsToV (ℓ := ℓ) := rfl
  dsimp only [ReductionDsl.spqrChainToV,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainToV]
  rw [hd, hp]

private theorem heq_app_of_heq_fn {A' A B' B : Type} {f' : A' → B'} {f : A → B}
    (hA : A' = A) (hB : B' = B) (hf : HEq f' f) {x' : A'} {x : A} (hx : HEq x' x) :
    HEq (f' x') (f x) := by subst hA; subst hB; cases hf; cases hx; rfl

private theorem liftPureOp_eval_fn_heq_wire {ℓ : ℕ} {Pt : Type} {o : E2EPureOp}
    (h : o = .parsePreKeyWire ∨ o = .partneredInnerBytes ∨ o = .wireInnerBytes ∨ o = .wrapPreKeyWire) :
    HEq (AtomicPureOp.eval ℓ Pt (liftPureOp o))
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval ℓ o) := by
  rcases h with rfl | rfl | rfl | rfl
  · apply heq_of_eq; funext x
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.hdrV, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV]
    rw [e2eDecodePreKeyMsg_eq]; rfl
  · apply heq_of_eq; funext ⟨_, _, _, _⟩
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.hdrOfV, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrOfV,
      ReductionDsl.e2ePartneredInnerBytes,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePartneredInnerBytes]
    rw [e2eDecodePreKeyMsg_eq]; rfl
  · apply heq_of_eq; funext x
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.e2eWireInnerBytes,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eWireInnerBytes]
    rw [e2eDecodePreKeyMsg_eq]; rfl
  · apply heq_of_eq; funext ⟨_, _, _⟩; rfl

private theorem liftPureOp_eval_fn_heq_state {ℓ : ℕ} {Pt : Type} {o : E2EPureOp}
    (h : o = .spqrStateSplit ∨ o = .spqrStateJoin ∨ o = .checkShortCiphertext ∨
      o = .splitWhisperWire ∨ o = .ghostStateSplit ∨ o = .ghostStateJoin ∨
      o = .encodeSessionRecord) :
    HEq (AtomicPureOp.eval ℓ Pt (liftPureOp o))
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval ℓ o) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply heq_of_eq; funext x
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.spqrSplitEval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrSplitEval]
    have hvn : ReductionDsl.spqrVnToV (ℓ := ℓ) (Pt := Pt) =
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrVnToV (ℓ := ℓ) := rfl
    have hch : ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt) =
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainToV (ℓ := ℓ) :=
      funext spqrChainToV_eq
    rw [hvn, hch]
    cases CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState x <;> rfl
  · apply heq_of_eq; funext ⟨v1?, _, _⟩
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.spqrJoinEval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrJoinEval]
    have hvn : ReductionDsl.spqrVnOfV (ℓ := ℓ) (Pt := Pt) =
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrVnOfV (ℓ := ℓ) := rfl
    have hch : ReductionDsl.spqrChainOfV (ℓ := ℓ) (Pt := Pt) =
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainOfV (ℓ := ℓ) := rfl
    rw [hvn, hch]; cases v1? <;> rfl
  · apply heq_of_eq; funext ⟨_, inner?⟩
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval]
    cases inner? <;> rfl
  · apply heq_of_eq; funext x
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval]
    cases x <;> rfl
  · apply heq_of_eq; funext x
    have hp : @ReductionDsl.partyToBool =
        @Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.partyToBool := by
      funext p; cases p <;> rfl
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.ghostSplitEval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.ghostSplitEval]
    rw [hp]
  · apply heq_of_eq; funext ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
    have hb : @ReductionDsl.boolToParty =
        @Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.boolToParty := by
      funext b; cases b <;> rfl
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.ghostJoinEval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.ghostJoinEval]
    rw [hb]
  · apply heq_of_eq; funext ⟨⟨_, _, _, _⟩, _⟩
    have he : ReductionDsl.e2eRecordExtras =
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eRecordExtras := by
      funext _ _ _ _ p; cases p <;> rfl
    dsimp only [liftPureOp, AtomicPureOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      ReductionDsl.e2eEncodeSessionRecord,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eEncodeSessionRecord,
      ReductionDsl.hdrOfV, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrOfV]
    rw [he]

private theorem liftPureOp_eval_fn_heq_lo {ℓ : ℕ} {Pt : Type} (o : E2EPureOp) (h : o.ctorIdx < 40) :
    HEq (AtomicPureOp.eval ℓ Pt (liftPureOp o))
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval ℓ o) := by
  cases o <;> first
    | (dsimp only [E2EPureOp.ctorIdx] at h; exact absurd h (by decide))
    | (apply heq_of_eq; dsimp only [liftPureOp, AtomicPureOp.eval,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval]; rfl)

private theorem liftPureOp_eval_fn_heq_mid {ℓ : ℕ} {Pt : Type} (o : E2EPureOp)
    (h1 : 40 ≤ o.ctorIdx) (h2 : o.ctorIdx < 70) :
    HEq (AtomicPureOp.eval ℓ Pt (liftPureOp o))
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval ℓ o) := by
  cases o <;> first
    | (dsimp only [E2EPureOp.ctorIdx] at h1; exact absurd h1 (by decide))
    | (dsimp only [E2EPureOp.ctorIdx] at h2; exact absurd h2 (by decide))
    | (apply heq_of_eq; dsimp only [liftPureOp, AtomicPureOp.eval,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval]; rfl)

private theorem liftPureOp_eval_fn_heq_hi {ℓ : ℕ} {Pt : Type} (o : E2EPureOp) (h : 70 ≤ o.ctorIdx) :
    HEq (AtomicPureOp.eval ℓ Pt (liftPureOp o))
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval ℓ o) := by
  cases o
  case parsePreKeyWire => exact liftPureOp_eval_fn_heq_wire (Or.inl rfl)
  case partneredInnerBytes => exact liftPureOp_eval_fn_heq_wire (Or.inr (Or.inl rfl))
  case wireInnerBytes => exact liftPureOp_eval_fn_heq_wire (Or.inr (Or.inr (Or.inl rfl)))
  case wrapPreKeyWire => exact liftPureOp_eval_fn_heq_wire (Or.inr (Or.inr (Or.inr rfl)))
  case spqrStateSplit => exact liftPureOp_eval_fn_heq_state (Or.inl rfl)
  case spqrStateJoin => exact liftPureOp_eval_fn_heq_state (Or.inr (Or.inl rfl))
  case checkShortCiphertext => exact liftPureOp_eval_fn_heq_state (Or.inr (Or.inr (Or.inl rfl)))
  case splitWhisperWire => exact liftPureOp_eval_fn_heq_state (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  case ghostStateSplit => exact liftPureOp_eval_fn_heq_state (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  case ghostStateJoin => exact liftPureOp_eval_fn_heq_state (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  case encodeSessionRecord => exact liftPureOp_eval_fn_heq_state (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  all_goals first
    | (dsimp only [E2EPureOp.ctorIdx] at h; exact absurd h (by decide))
    | (apply heq_of_eq; dsimp only [liftPureOp, AtomicPureOp.eval,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval]; rfl)

private theorem liftPureOp_eval_fn_heq {ℓ : ℕ} {Pt : Type} (o : E2EPureOp) :
    HEq (AtomicPureOp.eval ℓ Pt (liftPureOp o))
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval ℓ o) := by
  by_cases h1 : o.ctorIdx < 40
  · exact liftPureOp_eval_fn_heq_lo o h1
  · by_cases h2 : o.ctorIdx < 70
    · exact liftPureOp_eval_fn_heq_mid o (Nat.le_of_not_lt h1) h2
    · exact liftPureOp_eval_fn_heq_hi o (Nat.le_of_not_lt h2)

private theorem liftCryptoOp_eval_fn_heq {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (c : E2ECryptoOp) :
    HEq ((atomicE2EOps ℓ P C K decT encT).eval (liftE2EOp (Pt := Pt) (.inr (.inr c))))
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.eval ℓ P C K c) := by
  cases c
  case spqrChainFromVn =>
    dsimp only [atomicE2EOps, Ops.sum, liftE2EOp, ReductionDsl.atomicSpqrKemOps]
    apply heq_of_eq; funext vn
    dsimp only [AtomicSpqrKemOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.eval,
      ReductionDsl.spqrChainFromVnEval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainFromVnEval]
    have hvn : ReductionDsl.spqrVnOfV (ℓ := ℓ) (Pt := Pt) vn =
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrVnOfV (ℓ := ℓ) vn := rfl
    rw [hvn]
    cases CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F)
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrVnOfV (ℓ := ℓ) vn) with
    | error _ => rfl
    | ok c0 => exact congrArg some (spqrChainToV_eq c0.intoPb)
  case spqrChainAddEpoch =>
    dsimp only [atomicE2EOps, Ops.sum, liftE2EOp, ReductionDsl.atomicSpqrKemOps]
    apply heq_of_eq; funext ⟨ch, ep, sec⟩
    dsimp only [AtomicSpqrKemOp.eval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.eval,
      ReductionDsl.spqrChainAddEpochEval,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainAddEpochEval]
    have hch : ReductionDsl.spqrChainOfV (ℓ := ℓ) (Pt := Pt) ch =
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainOfV (ℓ := ℓ) ch := rfl
    rw [hch]
    cases CryptoVerification.LibsignalSpqrV1.Chain.fromPb
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainOfV (ℓ := ℓ) ch) with
    | error _ => rfl
    | ok c0 =>
      dsimp only
      cases c0.addEpoch (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F)
          ⟨ep, CryptoGames.HMAC.keyToBytes32 sec⟩ with
      | error _ => rfl
      | ok c1 => exact congrArg (Prod.mk false) (congrArg some (spqrChainToV_eq c1.intoPb))
  all_goals exact HEq.rfl

private theorem liftE2EOp_eval_heq {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op)
    (x' : ((atomicE2EOps ℓ P C K decT encT).dom (liftE2EOp (Pt := Pt) o)).denote)
    (x : ((e2eOps ℓ P C K decT encT).dom o).denote) (hx : HEq x' x) :
    HEq ((atomicE2EOps ℓ P C K decT encT).eval (liftE2EOp (Pt := Pt) o) x')
        ((e2eOps ℓ P C K decT encT).eval o x) := by
  refine heq_app_of_heq_fn (by rw [liftE2EOp_dom, liftTy_denote_eq])
    (by rw [liftE2EOp_cod, liftTy_denote_eq]) ?_ hx
  rcases o with o | cc | c
  · exact liftPureOp_eval_fn_heq o
  · cases cc <;> rfl
  · exact liftCryptoOp_eval_fn_heq c

end OpEquivHelpers

theorem liftE2EExpr_eval {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) → (ρ : Env Γ) →
    (liftE2EExpr (Pt := Pt) e).eval (liftEnv (Pt := Pt) ρ) = liftVal (Pt := Pt) (e.eval ρ) := by
  intro Γ t e
  induction e with
  | var v => intro ρ; exact liftEnv_get ρ v
  | unit | bool _ | nat _ | none | nil => intro _; rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | inl _ ih | inr _ ih | some _ ih
  | tconst _ ih =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ih ρ]; rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ih1 ρ, ih2 ρ]; rfl
  | fst a iha | snd a iha =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, iha ρ]; rcases a.eval ρ with ⟨_, _⟩; rfl
  | ite c _ _ ihc iha ihb =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihc ρ]; cases c.eval ρ <;> [exact ihb ρ; exact iha ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihe ρ]
    rcases e.eval ρ with _ | x <;> [exact ihn ρ; exact ihs (.cons x ρ)]
  | caseSum e _ _ ihe ihl ihr =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihe ρ]
    rcases e.eval ρ with x | y <;> [exact ihl (.cons x ρ); exact ihr (.cons y ρ)]
  | letE e _ ihe ihb =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihe ρ]; exact ihb (.cons (e.eval ρ) ρ)
  | op o a iha =>
    intro ρ; dsimp only [liftE2EExpr]; apply eq_of_heq
    have h1 := castExprTy_eval_heq (liftE2EOp_cod (Pt := Pt) o)
      (.op (liftE2EOp (Pt := Pt) o)
        (castExprTy (liftE2EOp_dom (Pt := Pt) o).symm (liftE2EExpr (Pt := Pt) a)))
      (liftEnv (Pt := Pt) ρ)
    have hdom := (castExprTy_eval_heq (liftE2EOp_dom (Pt := Pt) o).symm
      (liftE2EExpr (Pt := Pt) a) (liftEnv (Pt := Pt) ρ)).trans
      ((heq_of_eq (iha ρ)).trans (liftVal_heq (Pt := Pt) (a.eval ρ)))
    exact (h1.trans (liftE2EOp_eval_heq (Pt := Pt) o _ (a.eval ρ) hdom)).trans
      (liftVal_heq (Pt := Pt) ((e2eOps ℓ P C K decT encT).eval o (a.eval ρ))).symm
  | len _ ihl => intro ρ; simp only [liftE2EExpr, Expr.eval, ihl ρ, liftVal, List.length_map]
  | take _ _ ihn ihl =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihn ρ, ihl ρ, liftVal, List.map_take]
  | appendL _ _ _ iha ihb =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, iha ρ, ihb ρ, liftVal, ← List.map_append, List.map_take]
  | findB Kb l p ihl ihp =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihl ρ, liftVal, ← List.map_take]
    exact list_find_map liftVal _ (fun x => p.eval (.cons x ρ)) (fun x => ihp (.cons x ρ)) ((l.eval ρ).take Kb)
  | anyB Kb l p ihl ihp =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihl ρ, liftVal, ← List.map_take]
    exact list_any_map_eq liftVal _ (fun x => p.eval (.cons x ρ)) (fun x => ihp (.cons x ρ)) ((l.eval ρ).take Kb)
  | mapB Kb l f ihl ihf =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihl ρ, liftVal, ← List.map_take]
    exact list_map_map_eq liftVal liftVal _ (fun x => f.eval (.cons x ρ)) (fun x => ihf (.cons x ρ)) ((l.eval ρ).take Kb)
  | foldrB Kb l z f ihl ihz ihf =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihl ρ, ihz ρ]
    change (((l.eval ρ).map liftVal).take Kb).foldr _ (liftVal (z.eval ρ)) = _
    rw [← List.map_take]
    exact list_foldr_map_eq liftVal liftVal _ (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => ihf (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take Kb)
  | tset _ i _ ihm ihi iha =>
    intro ρ; simp only [liftE2EExpr, Expr.eval, ihm ρ, ihi ρ, iha ρ]
    funext j; by_cases hj : j = i.eval ρ <;> simp [hj, liftVal]

@[expose] def emptyTargetE2EIface (ℓ : ℕ) : Iface (e2eSig ℓ) unifSpec where
  fwdU n := query (spec := unifSpec) n
  uCost := 8
  Tag := Empty
  dom := Empty.elim
  cod := Empty.elim
  enc g := g.elim
  dec g := g.elim
  qCost := Empty.elim
  smp := e2eSamplers ℓ

private theorem stepAIface_emptyTarget_liftP_eq {ℓ : ℕ} {α : Type} (p : ProbComp α) :
    (stepAIface ℓ (emptyTargetE2EIface ℓ)).liftP p = p :=
  simulateQ_id' p

section CoinCompLiftHelpers

variable {S₀ : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S₀ T)

private theorem iterM_liftP_eq {α β : Type} (g : α → β) (f' : β → OracleComp T β)
    (f : α → ProbComp α) (hf : ∀ a, f' (g a) = I.liftP (g <$> f a)) :
    ∀ (n : ℕ) (a : α), iterM f' n (g a) = I.liftP (g <$> iterM f n a)
  | 0, _ => by unfold iterM Iface.liftP; simp
  | n + 1, a => by
    simp only [iterM, hf a, Iface.liftP, map_eq_bind_pure_comp, Function.comp_def,
      simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    refine bind_congr fun a' => ?_
    simpa only [Iface.liftP, map_eq_bind_pure_comp, Function.comp_def,
      simulateQ_bind, simulateQ_pure] using iterM_liftP_eq g f' f hf n a'

private theorem findML_liftP_eq {α β : Type} (g : α → β) (q : β → OracleComp T Bool)
    (p : α → ProbComp Bool) (hpq : ∀ x, q (g x) = I.liftP (p x)) :
    ∀ xs : List α, findML q (xs.map g) = I.liftP (Option.map g <$> findML p xs)
  | [] => by unfold findML Iface.liftP; simp
  | x :: xs => by
    simp only [List.map_cons, findML, hpq x, Iface.liftP, map_eq_bind_pure_comp,
      Function.comp_def, simulateQ_bind, bind_assoc]
    refine bind_congr fun b => ?_
    cases b
    · have ih := findML_liftP_eq g q p hpq xs
      simp only [Iface.liftP, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure] at ih ⊢
      exact ih
    · simp

private theorem anyML_liftP_eq {α β : Type} (g : α → β) (q : β → OracleComp T Bool)
    (p : α → ProbComp Bool) (hpq : ∀ x, q (g x) = I.liftP (p x)) :
    ∀ xs : List α, anyML q (xs.map g) = I.liftP (anyML p xs)
  | [] => by unfold anyML Iface.liftP; simp
  | x :: xs => by
    simp only [List.map_cons, anyML, hpq x, Iface.liftP, simulateQ_bind]
    refine bind_congr fun b => ?_
    cases b
    · simpa [Iface.liftP] using anyML_liftP_eq g q p hpq xs
    · simp

private theorem mapML_liftP_eq {α β γ δ : Type} (g : α → β) (h : γ → δ)
    (f' : β → OracleComp T δ) (f : α → ProbComp γ) (hf : ∀ x, f' (g x) = I.liftP (h <$> f x)) :
    ∀ xs : List α, mapML f' (xs.map g) = I.liftP (List.map h <$> mapML f xs)
  | [] => by unfold mapML Iface.liftP; simp
  | x :: xs => by
    simp only [List.map_cons, mapML, hf x, Iface.liftP, map_eq_bind_pure_comp,
      Function.comp_def, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    refine bind_congr fun _ => ?_
    have ih := mapML_liftP_eq g h f' f hf xs
    simp only [Iface.liftP, map_eq_bind_pure_comp, Function.comp_def,
      simulateQ_bind, simulateQ_pure] at ih
    rw [ih, bind_assoc]; simp

private theorem consumeFirstML_liftP_eq {α β : Type} (g : α → β)
    (q : β → OracleComp T Bool) (p : α → ProbComp Bool) (mk' : β → β) (mk : α → α)
    (hpq : ∀ x, q (g x) = I.liftP (p x)) (hmk : ∀ x, mk' (g x) = g (mk x)) :
    ∀ xs : List α, consumeFirstML q mk' (xs.map g) =
      I.liftP ((fun r => (r.1, r.2.map g)) <$> consumeFirstML p mk xs)
  | [] => by unfold consumeFirstML Iface.liftP; simp
  | x :: xs => by
    simp only [List.map_cons, consumeFirstML, hpq x, Iface.liftP, map_eq_bind_pure_comp,
      Function.comp_def, simulateQ_bind, bind_assoc]
    refine bind_congr fun b => ?_
    cases b
    · have ih := consumeFirstML_liftP_eq g q p mk' mk hpq hmk xs
      simp only [Iface.liftP, map_eq_bind_pure_comp, Function.comp_def,
        simulateQ_bind, simulateQ_pure] at ih
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih]; simp
    · rw [hmk x]; simp

private theorem foldML_liftP_eq {α β γ δ : Type} (g : α → β) (h : γ → δ)
    (f' : β → δ → OracleComp T δ) (f : α → γ → ProbComp γ)
    (hf : ∀ x acc, f' (g x) (h acc) = I.liftP (h <$> f x acc)) :
    ∀ (xs : List α) (z : γ), foldML f' (h z) (xs.map g) = I.liftP (h <$> foldML f z xs)
  | [], _ => by unfold foldML Iface.liftP; simp
  | x :: xs, z => by
    simp only [List.map_cons, foldML, hf x z, Iface.liftP, map_eq_bind_pure_comp,
      Function.comp_def, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    refine bind_congr fun z' => ?_
    simpa only [Iface.liftP, map_eq_bind_pure_comp, Function.comp_def,
      simulateQ_bind, simulateQ_pure] using foldML_liftP_eq g h f' f hf xs z'

end CoinCompLiftHelpers

section CoinCompLift

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}

local notation "EOps" => e2eOps ℓ P C K decT encT
local notation "AOps" => atomicE2EOps ℓ P C K decT encT

@[expose] def liftSampleComp :
    (I : Iface (atomicSig ℓ Pt) T) → (hsmp : I.smp = atomicBaseSamplers ℓ Pt) →
    {Γ : List (Ty (atomicSig ℓ Pt))} → (s : UniformSamplerTag E2EUnifBase) →
    Expr AOps Γ .unit → Comp AOps I Γ (liftTy (Pt := Pt) ((e2eSamplers ℓ).sTy s))
  | ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, _⟩, rfl, _, .bool, a =>
    .sample (I := ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, atomicBaseSamplers ℓ Pt⟩) .bool a
  | ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, _⟩, rfl, _, .index N, a =>
    .sample (I := ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, atomicBaseSamplers ℓ Pt⟩) (.index N) a
  | ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, _⟩, rfl, _, .base .bv256, a =>
    .sample (I := ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, atomicBaseSamplers ℓ Pt⟩) (.base .bv256) a
  | ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, _⟩, rfl, _, .base .bv512, a =>
    .sample (I := ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, atomicBaseSamplers ℓ Pt⟩) (.base .bv512) a

private theorem liftSampleComp_props (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag E2EUnifBase) (a : Expr AOps Γ .unit) (w : I.Tag → ℕ) :
    (liftSampleComp I hsmp s a).queries w (fun _ => 0) = 0 ∧
    (liftSampleComp I hsmp s a).cost = a.cost + (e2eSamplers ℓ).sCost s ∧
    (liftSampleComp I hsmp s a).size = a.size + 1 := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at hsmp; subst hsmp
  rcases s with _ | N | (_ | _) <;> exact ⟨rfl, rfl, rfl⟩

/-- Lift a coin-only `e2eOps` computation into any `atomicSig ℓ Pt` interface with `atomicBaseSamplers`. -/
@[expose] def liftE2ECoinComp (I : Iface (atomicSig ℓ Pt) T) (hsmp : I.smp = atomicBaseSamplers ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    Comp EOps (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t →
    Comp AOps I (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t)
  | _, _, .ret e => .ret (liftE2EExpr e)
  | _, _, .bind c k => .bind (liftE2ECoinComp I hsmp c) (liftE2ECoinComp I hsmp k)
  | _, _, .ite b t f => .ite (liftE2EExpr b) (liftE2ECoinComp I hsmp t) (liftE2ECoinComp I hsmp f)
  | _, _, .caseOpt e n s => .caseOpt (liftE2EExpr e) (liftE2ECoinComp I hsmp n) (liftE2ECoinComp I hsmp s)
  | _, _, .caseSum e l r => .caseSum (liftE2EExpr e) (liftE2ECoinComp I hsmp l) (liftE2ECoinComp I hsmp r)
  | _, _, .query q _ => Empty.elim q
  | _, _, .sample s a => liftSampleComp I hsmp s (liftE2EExpr a)
  | _, _, .iter K init step => .iter K (liftE2EExpr init) (liftE2ECoinComp I hsmp step)
  | _, _, .findM K xs p => .findM K (liftE2EExpr xs) (liftE2ECoinComp I hsmp p)
  | _, _, .anyM K xs p => .anyM K (liftE2EExpr xs) (liftE2ECoinComp I hsmp p)
  | _, _, .mapM K xs f => .mapM K (liftE2EExpr xs) (liftE2ECoinComp I hsmp f)
  | _, _, .consumeFirstM K xs p mk =>
    .consumeFirstM K (liftE2EExpr xs) (liftE2ECoinComp I hsmp p) (liftE2EExpr mk)
  | _, _, .foldM K xs init step =>
    .foldM K (liftE2EExpr xs) (liftE2EExpr init) (liftE2ECoinComp I hsmp step)

@[simp] theorem liftE2ECoinComp_queries_zero (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (w : I.Tag → ℕ) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (c : Comp EOps (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t) →
    (liftE2ECoinComp (Pt := Pt) I hsmp c).queries w (fun _ => 0) = 0 := by
  intro Γ t c
  induction c with
  | ret _ => rfl
  | query q _ => exact Empty.elim q
  | sample s a => exact (liftSampleComp_props I hsmp s (liftE2EExpr a) w).1
  | _ => simp_all [liftE2ECoinComp, Comp.queries]

@[simp] theorem liftE2ECoinComp_cost (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (c : Comp EOps (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t) →
    (liftE2ECoinComp (Pt := Pt) I hsmp c).cost = c.cost := by
  intro Γ t c
  induction c with
  | query q _ => exact Empty.elim q
  | sample s a =>
    dsimp only [liftE2ECoinComp, Comp.cost, stepAIface]
    rw [(liftSampleComp_props I hsmp s (liftE2EExpr a) (fun _ => 0)).2.1, liftE2EExpr_cost]
  | _ => simp_all [liftE2ECoinComp, Comp.cost]

@[simp] theorem liftE2ECoinComp_size (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (c : Comp EOps (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t) →
    (liftE2ECoinComp (Pt := Pt) I hsmp c).size = c.size := by
  intro Γ t c
  induction c with
  | query q _ => exact Empty.elim q
  | sample s a =>
    dsimp only [liftE2ECoinComp, Comp.size]
    rw [(liftSampleComp_props I hsmp s (liftE2EExpr a) (fun _ => 0)).2.2, liftE2EExpr_size]
  | _ => simp_all [liftE2ECoinComp, Comp.size]

private theorem liftSampleComp_eval (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) {Γ : List (Ty (e2eSig ℓ))}
    (s : UniformSamplerTag E2EUnifBase) (a : Expr EOps Γ .unit) (ρ : Env Γ) :
    (liftSampleComp (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I hsmp s (liftE2EExpr a)).eval (liftEnv (Pt := Pt) ρ) =
      I.liftP (liftVal (Pt := Pt) <$>
        (Comp.sample (I := stepAIface ℓ (emptyTargetE2EIface ℓ)) s a).eval ρ) := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at hsmp; subst hsmp
  rw [Comp.eval, stepAIface_emptyTarget_liftP_eq]
  rcases s with _ | N | (_ | _) <;>
    exact congrArg
      (Iface.liftP ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, atomicBaseSamplers ℓ Pt⟩)
      (id_map _).symm

theorem liftE2ECoinComp_eval (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (c : Comp EOps (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t) → (ρ : Env Γ) →
    (liftE2ECoinComp (Pt := Pt) I hsmp c).eval (liftEnv (Pt := Pt) ρ) =
      I.liftP (liftVal (Pt := Pt) <$> c.eval ρ) := by
  intro Γ t c
  induction c with
  | ret e => intro ρ; dsimp only [liftE2ECoinComp, Comp.eval]; rw [liftE2EExpr_eval e ρ]; unfold Iface.liftP; simp
  | bind _ _ ihc ihk =>
    intro ρ
    simp only [liftE2ECoinComp, Comp.eval, ihc ρ, Iface.liftP, map_eq_bind_pure_comp,
      Function.comp_def, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    refine bind_congr fun x => ?_
    simpa only [liftEnv, Iface.liftP, map_eq_bind_pure_comp, Function.comp_def,
      simulateQ_bind, simulateQ_pure] using ihk (.cons x ρ)
  | ite b _ _ iht ihf =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval b ρ]
    cases b.eval ρ <;> [exact ihf ρ; exact iht ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval e ρ]
    rcases e.eval ρ with _ | x <;> [exact ihn ρ; exact ihs (.cons x ρ)]
  | caseSum e _ _ ihl ihr =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval e ρ]
    rcases e.eval ρ with x | y <;> [exact ihl (.cons x ρ); exact ihr (.cons y ρ)]
  | query q _ => exact Empty.elim q
  | sample s a => intro ρ; exact liftSampleComp_eval I hsmp s a ρ
  | iter K init step ih =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval init ρ]
    exact iterM_liftP_eq I liftVal _ (fun x => step.eval (.cons x ρ)) (fun x => ih (.cons x ρ)) K (init.eval ρ)
  | findM K xs p ih =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval xs ρ, liftVal, ← List.map_take]
    exact findML_liftP_eq I liftVal _ (fun x => p.eval (.cons x ρ))
      (fun x => (ih (.cons x ρ)).trans (congrArg I.liftP (id_map _))) ((xs.eval ρ).take K)
  | anyM K xs p ih =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval xs ρ, liftVal, ← List.map_take]
    exact (anyML_liftP_eq I liftVal _ (fun x => p.eval (.cons x ρ))
      (fun x => (ih (.cons x ρ)).trans (congrArg I.liftP (id_map _))) ((xs.eval ρ).take K)).trans
      (congrArg I.liftP (id_map _).symm)
  | mapM K xs f ih =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval xs ρ, liftVal, ← List.map_take]
    exact mapML_liftP_eq I liftVal liftVal _ (fun x => f.eval (.cons x ρ))
      (fun x => ih (.cons x ρ)) ((xs.eval ρ).take K)
  | consumeFirstM K xs p mk ih =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval xs ρ, liftVal, ← List.map_take]
    exact consumeFirstML_liftP_eq I liftVal _ (fun x => p.eval (.cons x ρ)) _ (fun x => mk.eval (.cons x ρ))
      (fun x => (ih (.cons x ρ)).trans (congrArg I.liftP (id_map _)))
      (fun x => liftE2EExpr_eval mk (.cons x ρ)) ((xs.eval ρ).take K)
  | foldM K xs init step ih =>
    intro ρ; simp only [liftE2ECoinComp, Comp.eval, liftE2EExpr_eval xs ρ, liftE2EExpr_eval init ρ]
    change foldML _ (liftVal (init.eval ρ)) (((xs.eval ρ).map liftVal).take K) = _
    rw [← List.map_take]
    exact foldML_liftP_eq I liftVal liftVal _ (fun x acc => step.eval (.cons x (.cons acc ρ)))
      (fun x acc => ih (.cons x (.cons acc ρ))) ((xs.eval ρ).take K) (init.eval ρ)

theorem liftE2ECoinComp_eval_prob (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp EOps (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t)
    (ρ : Env Γ) (m : ProbComp t.denote)
    (hc : c.eval ρ = (stepAIface ℓ (emptyTargetE2EIface ℓ)).liftP m) :
    (liftE2ECoinComp (Pt := Pt) I hsmp c).eval (liftEnv (Pt := Pt) ρ) =
      I.liftP (liftVal (Pt := Pt) <$> m) := by
  rw [liftE2ECoinComp_eval I hsmp c ρ, hc, stepAIface_emptyTarget_liftP_eq]

end CoinCompLift

/-! ## Bounded list combinators -/

section BoundedListCombinators

variable {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}

@[expose] def atomicListGetOptE (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) :
    Expr O Γ (.opt t) :=
  .letE (.pair lE iE) (.letE (.len (.fst .v0)) (.snd
    (.foldrB K (.fst .v1) (.pair (.nat 0) .none)
      (.pair (.add (.fst .v1) (.nat 1))
        (.ite (.eqN (.add (.add (.fst .v1) (.nat 1)) (.snd .v3)) .v2) (.some .v0) (.snd .v1))))))

@[expose] def atomicListSetE (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t) :
    Expr O Γ (.list t) :=
  .letE (.pair lE (.pair iE xE)) (.letE (.len (.fst .v0)) (.snd
    (.foldrB K (.fst .v1) (.pair (.nat 0) .nil)
      (.pair (.add (.fst .v1) (.nat 1))
        (.cons (.ite (.eqN (.add (.add (.fst .v1) (.nat 1)) (.fst (.snd .v3))) .v2)
          (.snd (.snd .v3)) .v0) (.snd .v1))))))

private theorem foldr_idx_fst {α β : Type} (g : ℕ → α → β → β) (z : β) :
    ∀ xs : List α, (xs.foldr (fun x acc => (acc.1 + 1, g acc.1 x acc.2)) (0, z)).1 = xs.length
  | [] => rfl
  | _ :: xs => by simp [foldr_idx_fst g z xs]

private theorem foldr_get_snd {α : Type} (L i : ℕ) :
    ∀ (xs : List α) (off : ℕ), off + xs.length = L →
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2)) (0, none)).2 =
        if off ≤ i then xs[i - off]? else none
  | [], _, _ => by split_ifs <;> rfl
  | x :: xs, off, hL => by
    simp only [List.length_cons] at hL
    rw [List.foldr_cons,
      foldr_idx_fst (g := fun a x b => if decide (a + 1 + i = L) = true then some x else b),
      foldr_get_snd L i xs (off + 1) (by omega)]
    by_cases hi : i = off
    · subst hi; simp [show xs.length + 1 + i = L by omega]
    · simp only [decide_eq_false (show ¬(xs.length + 1 + i = L) by omega), Bool.false_eq_true, ↓reduceIte]
      by_cases hle : off ≤ i
      · simp [hle, show off + 1 ≤ i by omega, show i - off = (i - (off + 1)) + 1 by omega]
      · simp [hle, show ¬(off + 1 ≤ i) by omega]

private theorem foldr_set_snd {α : Type} (L i : ℕ) (val : α) :
    ∀ (xs : List α) (off : ℕ), off + xs.length = L →
      (xs.foldr (fun x (acc : ℕ × List α) =>
        (acc.1 + 1, (if decide (acc.1 + 1 + i = L) = true then val else x) :: acc.2)) (0, [])).2 =
        if off ≤ i then xs.set (i - off) val else xs
  | [], _, _ => by split_ifs <;> rfl
  | x :: xs, off, hL => by
    simp only [List.length_cons] at hL
    rw [List.foldr_cons,
      foldr_idx_fst (g := fun a x b => (if decide (a + 1 + i = L) = true then val else x) :: b),
      foldr_set_snd L i val xs (off + 1) (by omega)]
    by_cases hi : i = off
    · subst hi; simp [show xs.length + 1 + i = L by omega, show ¬(i + 1 ≤ i) by omega]
    · simp only [decide_eq_false (show ¬(xs.length + 1 + i = L) by omega), Bool.false_eq_true, ↓reduceIte]
      by_cases hle : off ≤ i
      · simp [hle, show off + 1 ≤ i by omega, show i - off = (i - (off + 1)) + 1 by omega]
      · simp [hle, show ¬(off + 1 ≤ i) by omega]

private theorem env_get_zero' {τ : Ty S₀} (x : τ.denote) (ρ : Env Γ) :
    Env.get (.cons x ρ) .zero = x := rfl

private theorem env_get_succ' {σ τ : Ty S₀} (x : σ.denote) (ρ : Env Γ) (i : Var Γ τ) :
    Env.get (.cons x ρ) (.succ i) = Env.get ρ i := rfl

theorem atomicListGetOptE_eval (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ)
    (hlen : (lE.eval ρ).length ≤ K) :
    (atomicListGetOptE K lE iE).eval ρ = (lE.eval ρ)[iE.eval ρ]? := by
  dsimp only [atomicListGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero', env_get_succ']
  rw [List.take_of_length_le hlen]
  exact foldr_get_snd (lE.eval ρ).length (iE.eval ρ) (lE.eval ρ) 0 (Nat.zero_add _)

theorem atomicListSetE_eval (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat)
    (xE : Expr O Γ t) (ρ : Env Γ) (hlen : (lE.eval ρ).length ≤ K) :
    (atomicListSetE K lE iE xE).eval ρ = (lE.eval ρ).set (iE.eval ρ) (xE.eval ρ) := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero', env_get_succ']
  rw [List.take_of_length_le hlen]
  exact foldr_set_snd (lE.eval ρ).length (iE.eval ρ) (xE.eval ρ) (lE.eval ρ) 0 (Nat.zero_add _)

theorem atomicListGetOptE_cost (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) :
    (atomicListGetOptE K lE iE).cost ≤ lE.cost + iE.cost + 18 * K + 15 := by
  dsimp only [atomicListGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.cost]
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl; rw [hb0, hb1]
  have hmul : K * (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1 + (1 + 1) + 1 + 1 + 1 + max (1 + 1) (1 + 1) + 1) + 1 + 1) ≤
      K * 18 := Nat.mul_le_mul_left K (by decide)
  omega

theorem atomicListSetE_cost (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t) :
    (atomicListSetE K lE iE xE).cost ≤ lE.cost + iE.cost + xE.cost + 23 * K + 15 := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.cost]
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl; rw [hb0, hb1]
  have hmul : K * (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1 + (1 + 1 + 1) + 1 + 1 + 1 + max (1 + 1 + 1) 1 + 1 + (1 + 1) + 1) + 1 + 1) ≤
      K * 23 := Nat.mul_le_mul_left K (by decide)
  omega

theorem atomicListGetOptE_size (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) :
    (atomicListGetOptE K lE iE).size ≤ lE.size + iE.size + 40 + bits K := by
  dsimp only [atomicListGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.size]
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl; rw [hb0, hb1]; omega

theorem atomicListSetE_size (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t) :
    (atomicListSetE K lE iE xE).size ≤ lE.size + iE.size + xE.size + 45 + bits K := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.size]
  have hb0 : bits 0 = 1 := rfl; have hb1 : bits 1 = 1 := rfl; rw [hb0, hb1]; omega

end BoundedListCombinators

end Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
