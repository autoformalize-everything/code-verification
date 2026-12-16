/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# Auxiliary Lifters and Encodings for `HaltedPrefixSubprogs`

Defines per-session `KemFailSessionTrack` DSL encodings and exact `e2eOps → atomicE2EOps` and
`e2eSessionTargetIface` expression and computation lifters for `HaltedPrefixSubprogs`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp UniformSamplerTag bits iterM
  findML anyML mapML consumeFirstML foldML
  partyToBool bytesToWordLE spqrMsgPayloadSuffix atomicSig atomicE2EOps atomicBaseSamplers
  e2eSessionTargetIface AtomicPureOp AtomicCurveCheckOp AtomicSpqrKemOp
  B BV256 BV512 U32 U64 recvResultEnc)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto PublicKey GhostState ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem V1State)
open CryptoVerification.E2E (Bytes BHE2EDrvState bhE2EGuard bhE2EFinishStartSpk)
open CryptoVerification.E2E.Costed (E2EPureOp E2ECurveCheckOp E2EUnifBase E2ESessionTag
  e2eSig e2eOps e2eSamplers)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (liftTy liftCtx liftVal liftVal_heq liftVar liftEnv
   renExpr renComp wk1Ren wk1Expr wk1Expr_cost wk1Expr_eval
   wk1Comp wk1Comp_cost wk1Comp_eval)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (KemFailTrackState KemFailSessionTrack)

/-! ## `KemFailSessionTrack` types and encodings -/

@[expose, reducible] def kemCoinsT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum .unit (.sum (BV512 (ℓ := ℓ) (Pt := Pt))
    (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))

@[expose, reducible] def kemSentEntryT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (B (ℓ := ℓ) (Pt := Pt) 64)) (U32 (ℓ := ℓ) (Pt := Pt))

@[expose, reducible] def kemTrackT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (U64 (ℓ := ℓ) (Pt := Pt))
    (.prod (kemCoinsT ℓ Pt)
      (.prod (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32))
        (.prod (.list (kemSentEntryT ℓ Pt))
          (.prod (.prod (.tbl .nat) (.tbl .nat))
            (.opt (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))))))

@[expose, reducible] def honestWireEntryT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (B (ℓ := ℓ) (Pt := Pt) 32) .bool

@[expose, reducible] def sessHTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.list (honestWireEntryT ℓ Pt))

@[expose, reducible] def kemCoinsBridgeAtomicEnc {ℓ : ℕ} {Pt : Type} :
    CryptoVerification.SpqrV1Sync.Braid.Coins → (kemCoinsT ℓ Pt).denote
  | .init => .inl ()
  | .seed s => .inr (.inl (bytesToWordLE 512 s.toList))
  | .both s r => .inr (.inr (bytesToWordLE 512 s.toList, bytesToWordLE 256 r.toList))

@[expose, reducible] def kemTrackBridgeAtomicEnc {ℓ : ℕ} {Pt : Type} {F : ShaCompress}
    (tr : KemFailTrackState F) : (kemTrackT ℓ Pt).denote :=
  (tr.e,
   (kemCoinsBridgeAtomicEnc tr.c,
    ((V1State.encodeRaw (tr.st .A).into_pb, V1State.encodeRaw (tr.st .B).into_pb),
     (tr.sentB.map (fun (m, ctr) => ((m.epoch, spqrMsgPayloadSuffix m), ctr)),
      ((tr.sendCtr .A, tr.sendCtr .B),
       tr.cand.map fun p => (bytesToWordLE 512 p.1.toList, bytesToWordLE 256 p.2.toList))))))

@[expose, reducible] def sessHEnc {ℓ : ℕ} {Pt : Type} {F : ShaCompress}
    (st : KemFailSessionTrack F Bytes) : (sessHTy ℓ Pt).denote :=
  (kemTrackBridgeAtomicEnc st.1, st.2.map fun (w, P) => (w, partyToBool P))

/-! ## Renaming and cast helpers -/

section RenCast

variable {S₀ : Sig} {O₀ : Ops S₀}

private theorem renExpr_size {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O₀ Γ₁ t) : (renExpr f e).size = e.size := by
  induction e generalizing Γ₂ <;> simp [renExpr, Expr.size, *]

@[simp] theorem wk1Expr_size {a b : Ty S₀} {Γ : List (Ty S₀)}
    (e : Expr O₀ [a] b) : (wk1Expr (Γ := Γ) e).size = e.size := renExpr_size wk1Ren e

private theorem renComp_size {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O₀ I₀ Γ₁ t) : (renComp f c).size = c.size := by
  induction c generalizing Γ₂ <;> simp [renComp, Comp.size, renExpr_size, *]

@[simp] theorem wk1Comp_size {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {a b : Ty S₀} {Γ : List (Ty S₀)}
    (c : Comp O₀ I₀ [a] b) : (wk1Comp (Γ := Γ) c).size = c.size := renComp_size wk1Ren c

private theorem renComp_queries_any {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O₀ I₀ Γ₁ t)
    (w : I₀.Tag → ℕ) (ws : I₀.smp.Samp → ℕ) :
    (renComp f c).queries w ws = c.queries w ws := by
  induction c generalizing Γ₂ <;> simp [renComp, Comp.queries, *]

@[simp] theorem wk1Comp_queries_any {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {a b : Ty S₀} {Γ : List (Ty S₀)}
    (c : Comp O₀ I₀ [a] b) (w : I₀.Tag → ℕ) (ws : I₀.smp.Samp → ℕ) :
    (wk1Comp (Γ := Γ) c).queries w ws = c.queries w ws := renComp_queries_any wk1Ren c w ws

@[expose] def castDen {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (x : t₁.denote) : t₂.denote := h ▸ x

@[simp] private theorem castDen_symm_castDen {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (x : t₁.denote) : castDen h.symm (castDen h x) = x := by cases h; rfl

@[expose] def castExpr {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (e : Expr O₀ Γ t₁) : Expr O₀ Γ t₂ := h ▸ e

@[simp] theorem castExpr_cost {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (e : Expr O₀ Γ t₁) : (castExpr h e).cost = e.cost := by cases h; rfl

@[simp] theorem castExpr_size {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (e : Expr O₀ Γ t₁) : (castExpr h e).size = e.size := by cases h; rfl

private theorem castExpr_eval {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (e : Expr O₀ Γ t₁) (ρ : Env Γ) :
    (castExpr h e).eval ρ = castDen h (e.eval ρ) := by cases h; rfl

@[expose] def castComp {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) : Comp O₀ I₀ Γ t₂ :=
  h ▸ c

@[simp] theorem castComp_cost {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) :
    (castComp h c).cost = c.cost := by cases h; rfl

@[simp] theorem castComp_size {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) :
    (castComp h c).size = c.size := by cases h; rfl

@[simp] theorem castComp_queries {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁)
    (w : I₀.Tag → ℕ) (ws : I₀.smp.Samp → ℕ) :
    (castComp h c).queries w ws = c.queries w ws := by cases h; rfl

private theorem castComp_eval {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) (ρ : Env Γ) :
    (castComp h c).eval ρ = castDen h <$> c.eval ρ := by
  cases h; exact (id_map (c.eval ρ)).symm

end RenCast

private theorem castDen_liftVal_eq {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    {t' : Ty (atomicSig ℓ Pt)} (h : liftTy (Pt := Pt) t = t')
    (hD : t'.denote = t.denote) (x : t.denote) :
    castDen h (liftVal (Pt := Pt) x) = cast hD.symm x := by
  have h1 : HEq (castDen h (liftVal (Pt := Pt) x)) (liftVal (Pt := Pt) x) := by cases h; rfl
  exact eq_of_heq ((h1.trans (liftVal_heq (Pt := Pt) x)).trans (cast_heq hD.symm x).symm)

/-! ## Expression and session-computation lifters -/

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
  | .decEncCheck => .decEncCheck | .checkRatchetKeyOnCurve => .checkRatchetKeyOnCurve

section LiftOpsAndExpr

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "EOps" => e2eOps ℓ P C K decT encT
local notation "AOps" => atomicE2EOps ℓ P C K decT encT
local notation "ETgt" => CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ
local notation "ATgt" => e2eSessionTargetIface ℓ Pt

@[expose] def liftE2EOp : Ops.Op EOps → Ops.Op AOps
  | .inl o => .inl (.inl (liftPureOp o))
  | .inr (.inl cc) => .inl (.inr (liftCurveCheckOp cc))
  | .inr (.inr c) => match c with
    | .x25519 => .inr (.inr (.inr (.inr .x25519)))
    | .x25519Base => .inr (.inr (.inr (.inr .x25519Base)))
    | .pow8 => .inr (.inr (.inr (.inr .pow8)))
    | .isCanonical => .inr (.inr (.inr (.inr .isCanonical)))
    | .sigSign => .inr (.inr (.inr (.inr .sigSign)))
    | .sigVerify => .inr (.inr (.inr (.inr .sigVerify)))
    | .kemKeyGen => .inr (.inr (.inr (.inr .kemKeyGen)))
    | .kemEncaps => .inr (.inr (.inr (.inr .kemEncaps)))
    | .kemDecaps => .inr (.inr (.inr (.inr .kemDecaps)))
    | .hkdfDerive96 => .inr (.inr (.inr (.inr .hkdfDerive96)))
    | .sessionKeyPairGen => .inr (.inr (.inl .sessionKeyPairGen))
    | .sessionRootCreateChain => .inr (.inr (.inl .sessionRootCreateChain))
    | .chainStep => .inr (.inr (.inl .chainStep))
    | .deriveMsgKeys => .inr (.inr (.inl .deriveMsgKeys))
    | .aes256CbcEnc => .inr (.inr (.inl .aes256CbcEnc))
    | .aes256CbcDec => .inr (.inr (.inl .aes256CbcDec))
    | .signalMsgEncode => .inr (.inr (.inl .signalMsgEncode))
    | .signalMsgVerifyMac => .inr (.inr (.inl .signalMsgVerifyMac))
    | .spqrV1InitOp => .inr (.inr (.inr (.inl .spqrV1InitOp)))
    | .spqrNegotiateInit => .inr (.inr (.inr (.inl .spqrNegotiateInit)))
    | .spqrBraidSend => .inr (.inr (.inr (.inl .spqrBraidSend)))
    | .spqrBraidRecv => .inr (.inr (.inr (.inl .spqrBraidRecv)))
    | .spqrChainFromVn => .inr (.inr (.inr (.inl .spqrChainFromVn)))
    | .spqrChainAddEpoch => .inr (.inr (.inr (.inl .spqrChainAddEpoch)))
    | .spqrChainNextKey => .inr (.inr (.inr (.inl .spqrChainNextKey)))

private theorem liftE2EOp_eq_lifter (o : Ops.Op EOps) :
    liftE2EOp (Pt := Pt) o = HaltedDrSessionLifter.liftE2EOp (Pt := Pt) o := by
  rcases o with o | cc | c <;> first | cases o <;> rfl | cases cc <;> rfl | cases c <;> rfl

theorem liftE2EOp_dom (o : Ops.Op EOps) :
    liftTy (Pt := Pt) (Ops.dom EOps o) = Ops.dom AOps (liftE2EOp (Pt := Pt) o) := by
  rw [liftE2EOp_eq_lifter]; exact (HaltedDrSessionLifter.liftE2EOp_dom (Pt := Pt) o).symm

theorem liftE2EOp_cod (o : Ops.Op EOps) :
    liftTy (Pt := Pt) (Ops.cod EOps o) = Ops.cod AOps (liftE2EOp (Pt := Pt) o) := by
  rw [liftE2EOp_eq_lifter]; exact (HaltedDrSessionLifter.liftE2EOp_cod (Pt := Pt) o).symm

theorem liftE2EOp_cost (o : Ops.Op EOps) :
    Ops.cost AOps (liftE2EOp (Pt := Pt) o) = Ops.cost EOps o := by
  rw [liftE2EOp_eq_lifter]; exact HaltedDrSessionLifter.liftE2EOp_cost (Pt := Pt) o

@[expose] def liftE2EExpr :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      Expr EOps Γ t → Expr AOps (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t)
  | _, _, .var v => .var (liftVar v) | _, _, .unit => .unit
  | _, _, .bool b => .bool b | _, _, .nat n => .nat n
  | _, _, .add a b => .add (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .sub a b => .sub (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .mulK k a => .mulK k (liftE2EExpr a) | _, _, .divK k a => .divK k (liftE2EExpr a)
  | _, _, .modK k a => .modK k (liftE2EExpr a) | _, _, .not a => .not (liftE2EExpr a)
  | _, _, .lt a b => .lt (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .eqN a b => .eqN (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .and a b => .and (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .ite c a b => .ite (liftE2EExpr c) (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .pair a b => .pair (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .fst a => .fst (liftE2EExpr a) | _, _, .snd a => .snd (liftE2EExpr a)
  | _, _, .inl a => .inl (liftE2EExpr a) | _, _, .inr a => .inr (liftE2EExpr a)
  | _, _, .none => .none | _, _, .some a => .some (liftE2EExpr a)
  | _, _, .caseOpt e n s => .caseOpt (liftE2EExpr e) (liftE2EExpr n) (liftE2EExpr s)
  | _, _, .caseSum e l r => .caseSum (liftE2EExpr e) (liftE2EExpr l) (liftE2EExpr r)
  | _, _, .letE e b => .letE (liftE2EExpr e) (liftE2EExpr b)
  | _, _, .op o a =>
    castExpr (liftE2EOp_cod (Pt := Pt) o).symm
      (.op (liftE2EOp (Pt := Pt) o) (castExpr (liftE2EOp_dom (Pt := Pt) o) (liftE2EExpr a)))
  | _, _, .nil => .nil | _, _, .cons x l => .cons (liftE2EExpr x) (liftE2EExpr l)
  | _, _, .len l => .len (liftE2EExpr l) | _, _, .take n l => .take (liftE2EExpr n) (liftE2EExpr l)
  | _, _, .appendL Kb a b => .appendL Kb (liftE2EExpr a) (liftE2EExpr b)
  | _, _, .findB Kb l p => .findB Kb (liftE2EExpr l) (liftE2EExpr p)
  | _, _, .anyB Kb l p => .anyB Kb (liftE2EExpr l) (liftE2EExpr p)
  | _, _, .mapB Kb l f => .mapB Kb (liftE2EExpr l) (liftE2EExpr f)
  | _, _, .foldrB Kb l z f => .foldrB Kb (liftE2EExpr l) (liftE2EExpr z) (liftE2EExpr f)
  | _, _, .tconst a => .tconst (liftE2EExpr a)
  | _, _, .tget m i => .tget (liftE2EExpr m) (liftE2EExpr i)
  | _, _, .tset m i a => .tset (liftE2EExpr m) (liftE2EExpr i) (liftE2EExpr a)

private theorem op_cast_eq {Γ : List (Ty (atomicSig ℓ Pt))} {d c : Ty (atomicSig ℓ Pt)}
    {o1 o2 : Ops.Op AOps} (ho : o1 = o2) (e : Expr AOps Γ d)
    (hd1 : d = Ops.dom AOps o1) (hc1 : Ops.cod AOps o1 = c)
    (hd2 : d = Ops.dom AOps o2) (hc2 : Ops.cod AOps o2 = c) :
    castExpr hc1 (.op o1 (castExpr hd1 e)) =
      HaltedDrSessionLifter.castExprTy hc2 (.op o2 (HaltedDrSessionLifter.castExprTy hd2 e)) := by
  subst ho; rfl

private theorem liftE2EExpr_eq_lifter {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr EOps Γ t) :
    liftE2EExpr (Pt := Pt) e = HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e := by
  induction e with
  | op o a iha =>
    simp only [liftE2EExpr, HaltedDrSessionLifter.liftE2EExpr, iha]
    exact op_cast_eq (liftE2EOp_eq_lifter (Pt := Pt) o) _ _ _ _ _
  | _ => simp_all [liftE2EExpr, HaltedDrSessionLifter.liftE2EExpr]

@[simp] theorem liftE2EExpr_cost {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr EOps Γ t) : (liftE2EExpr (Pt := Pt) e).cost = e.cost := by
  rw [liftE2EExpr_eq_lifter]; exact HaltedDrSessionLifter.liftE2EExpr_cost e

@[simp] theorem liftE2EExpr_size {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr EOps Γ t) : (liftE2EExpr (Pt := Pt) e).size = e.size := by
  rw [liftE2EExpr_eq_lifter]; exact HaltedDrSessionLifter.liftE2EExpr_size e

theorem liftE2EExpr_eval {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr EOps Γ t) (ρ : Env Γ) :
    (liftE2EExpr (Pt := Pt) e).eval (liftEnv (Pt := Pt) ρ) = liftVal (Pt := Pt) (e.eval ρ) := by
  rw [liftE2EExpr_eq_lifter]; exact HaltedDrSessionLifter.liftE2EExpr_eval e ρ

end LiftOpsAndExpr

@[expose] def liftSamp : UniformSamplerTag E2EUnifBase →
    UniformSamplerTag _root_.ReductionDsl.AtomicBaseUnif
  | .bool => .bool | .index n => .index n
  | .base .bv256 => .base .bv256 | .base .bv512 => .base .bv512

@[expose] def liftSessionTag : E2ESessionTag → _root_.ReductionDsl.E2ESessionTag
  | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

theorem liftSamp_sDom {ℓ : ℕ} {Pt : Type} (s : UniformSamplerTag E2EUnifBase) :
    liftTy (Pt := Pt) ((e2eSamplers ℓ).sDom s) =
      (e2eSessionTargetIface ℓ Pt).smp.sDom (liftSamp s) := by
  cases s <;> rfl

theorem liftSamp_sTy {ℓ : ℕ} {Pt : Type} (s : UniformSamplerTag E2EUnifBase) :
    liftTy (Pt := Pt) ((e2eSamplers ℓ).sTy s) =
      (e2eSessionTargetIface ℓ Pt).smp.sTy (liftSamp s) := by
  cases s with | bool | index _ => rfl | base b => cases b <;> rfl

theorem liftSessionTag_dom {ℓ : ℕ} {Pt : Type} (g : E2ESessionTag) :
    liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom g) =
      (e2eSessionTargetIface ℓ Pt).dom (liftSessionTag g) := by
  cases g <;> rfl

theorem liftSessionTag_cod {ℓ : ℕ} {Pt : Type} (g : E2ESessionTag) :
    liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).cod g) =
      (e2eSessionTargetIface ℓ Pt).cod (liftSessionTag g) := by
  cases g <;> rfl

section LiftSessionComp

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "EOps" => e2eOps ℓ P C K decT encT
local notation "AOps" => atomicE2EOps ℓ P C K decT encT
local notation "ETgt" => CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ
local notation "ATgt" => e2eSessionTargetIface ℓ Pt

/-- Lifts a `Comp` from `Costed.e2eSessionTargetIface ℓ` into `e2eSessionTargetIface ℓ Pt`. -/
@[expose] def liftSessionComp :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      Comp EOps ETgt Γ t → Comp AOps ATgt (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t)
  | _, _, .ret e => .ret (liftE2EExpr e)
  | _, _, .bind c k => .bind (liftSessionComp c) (liftSessionComp k)
  | _, _, .ite b c d => .ite (liftE2EExpr b) (liftSessionComp c) (liftSessionComp d)
  | _, _, .caseOpt e n s => .caseOpt (liftE2EExpr e) (liftSessionComp n) (liftSessionComp s)
  | _, _, .caseSum e l r => .caseSum (liftE2EExpr e) (liftSessionComp l) (liftSessionComp r)
  | _, _, .sample s e =>
    castComp (I₀ := ATgt) (liftSamp_sTy (Pt := Pt) s).symm
      (.sample (I := ATgt) (liftSamp s) (castExpr (liftSamp_sDom (Pt := Pt) s) (liftE2EExpr e)))
  | _, _, .query g e =>
    castComp (I₀ := ATgt) (liftSessionTag_cod (Pt := Pt) g).symm
      (.query (I := ATgt) (liftSessionTag g)
        (castExpr (liftSessionTag_dom (Pt := Pt) g) (liftE2EExpr e)))
  | _, _, .iter n e body => .iter n (liftE2EExpr e) (liftSessionComp body)
  | _, _, .findM Kb l p => .findM Kb (liftE2EExpr l) (liftSessionComp p)
  | _, _, .anyM Kb l p => .anyM Kb (liftE2EExpr l) (liftSessionComp p)
  | _, _, .mapM Kb l f => .mapM Kb (liftE2EExpr l) (liftSessionComp f)
  | _, _, .consumeFirstM Kb l p mk =>
    .consumeFirstM Kb (liftE2EExpr l) (liftSessionComp p) (liftE2EExpr mk)
  | _, _, .foldM Kb l z f => .foldM Kb (liftE2EExpr l) (liftE2EExpr z) (liftSessionComp f)

@[simp] theorem liftSessionComp_cost {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp EOps ETgt Γ t) : (liftSessionComp (Pt := Pt) c).cost = c.cost := by
  induction c <;> simp [liftSessionComp, Comp.cost, *]
  case sample s _ => cases s with | bool | index _ => rfl | base b => cases b <;> rfl
  case query g _ => cases g <;> rfl

@[simp] theorem liftSessionComp_size {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp EOps ETgt Γ t) : (liftSessionComp (Pt := Pt) c).size = c.size := by
  induction c <;> simp [liftSessionComp, Comp.size, *]

theorem liftSessionComp_queries (w : _root_.ReductionDsl.E2ESessionTag → ℕ)
    (ws : UniformSamplerTag _root_.ReductionDsl.AtomicBaseUnif → ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (c : Comp EOps ETgt Γ t) :
    (liftSessionComp (Pt := Pt) c).queries w ws =
      c.queries (fun g => w (liftSessionTag g)) (fun s => ws (liftSamp s)) := by
  induction c <;> simp [liftSessionComp, Comp.queries, *]

private theorem atomic_recvResultEnc_eq :
    recvResultEnc (ℓ := ℓ) (Pt := Pt) = CryptoVerification.E2E.Costed.recvResultEnc (ℓ := ℓ) := by
  funext rr; cases rr <;> rfl

private theorem cast_oracleComp_eq_map {ι : Type} {T : OracleSpec ι} {α β : Type}
    (h : α = β) (m : OracleComp T α) :
    cast (congrArg (OracleComp T) h) m = (cast h) <$> m := by
  subst h; exact (id_map m).symm

private theorem sessionQuery_bridge {ι : Type} {T : OracleSpec ι}
    {dom₁ cod₁ : Ty (e2eSig ℓ)} {dom₂ cod₂ : Ty (atomicSig ℓ Pt)}
    (hdom : liftTy (Pt := Pt) dom₁ = dom₂) (hcod : liftTy (Pt := Pt) cod₁ = cod₂)
    (hdomD : dom₂.denote = dom₁.denote) (hcodD : cod₂.denote = cod₁.denote)
    (q₁ : dom₁.denote → OracleComp T cod₁.denote)
    (q₂ : dom₂.denote → OracleComp T cod₂.denote) (x : dom₁.denote)
    (hq : q₂ (cast hdomD.symm x) = cast (congrArg (OracleComp T) hcodD.symm) (q₁ x)) :
    q₂ (castDen hdom (liftVal (Pt := Pt) x)) =
      (fun y => castDen hcod (liftVal (Pt := Pt) y)) <$> q₁ x := by
  rw [castDen_liftVal_eq hdom hdomD x, hq]
  have hFun : (fun y => castDen hcod (liftVal (Pt := Pt) y)) = cast hcodD.symm :=
    funext fun y => castDen_liftVal_eq hcod hcodD y
  rw [hFun]; exact cast_oracleComp_eq_map hcodD.symm (q₁ x)

private abbrev SessionTargetSpec (ℓ : ℕ) :=
  unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes

private theorem liftSessionTag_eval (g : E2ESessionTag) (x : (Iface.dom ETgt g).denote) :
    (let I₂ := e2eSessionTargetIface ℓ Pt
     let x' := castDen (liftSessionTag_dom (Pt := Pt) g) (liftVal (Pt := Pt) x)
     I₂.dec (liftSessionTag g) x' <$>
       (liftM ((SessionTargetSpec ℓ).query (I₂.enc (liftSessionTag g) x')) :
         OracleComp (SessionTargetSpec ℓ) _)) =
      (fun y => castDen (liftSessionTag_cod (Pt := Pt) g) (liftVal (Pt := Pt) y)) <$>
        (let I₁ := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ
         I₁.dec g x <$>
          (liftM ((SessionTargetSpec ℓ).query (I₁.enc g x)) :
            OracleComp (SessionTargetSpec ℓ) _)) := by
  let I₁ := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ
  let I₂ := e2eSessionTargetIface ℓ Pt
  cases g <;>
    refine sessionQuery_bridge (liftSessionTag_dom _) (liftSessionTag_cod _) rfl rfl
      (fun z => I₁.dec _ z <$>
        (liftM ((SessionTargetSpec ℓ).query (I₁.enc _ z)) : OracleComp (SessionTargetSpec ℓ) _))
      (fun z => I₂.dec (liftSessionTag _) z <$>
        (liftM ((SessionTargetSpec ℓ).query (I₂.enc (liftSessionTag _) z)) :
          OracleComp (SessionTargetSpec ℓ) _)) x ?_
  case tr => rcases x with ⟨p, _, _⟩; cases p <;> rfl
  case ch => rcases x with ⟨p, _, _, _⟩; cases p <;> rfl
  case dl | ij =>
    rcases x with ⟨p, _⟩
    cases p <;> exact congrArg (fun f => Option.map f <$> _) (atomic_recvResultEnc_eq (ℓ := ℓ) (Pt := Pt))
  case cr => cases x <;> rfl

private theorem iterM_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (f₁ : α₁ → m α₁) (f₂ : α₂ → m α₂) (hf : ∀ a, f₂ (g a) = g <$> f₁ a) :
    ∀ (n : ℕ) (a : α₁), iterM f₂ n (g a) = g <$> iterM f₁ n a
  | 0, _ => by simp [iterM]
  | n + 1, a => by
    simp only [iterM, hf a, bind_map_left, map_bind]
    exact bind_congr fun a' => iterM_map_hom g f₁ f₂ hf n a'

private theorem findML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (p₁ : α₁ → m Bool) (p₂ : α₂ → m Bool) (hp : ∀ x, p₂ (g x) = p₁ x) :
    ∀ xs : List α₁, findML p₂ (xs.map g) = Option.map g <$> findML p₁ xs
  | [] => by simp [findML]
  | x :: xs => by
    simp only [List.map_cons, findML, hp x, map_bind]
    exact bind_congr fun b => by cases b; exact findML_map_hom g p₁ p₂ hp xs; simp

private theorem anyML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (p₁ : α₁ → m Bool) (p₂ : α₂ → m Bool) (hp : ∀ x, p₂ (g x) = p₁ x) :
    ∀ xs : List α₁, anyML p₂ (xs.map g) = anyML p₁ xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, anyML, hp x]
    exact bind_congr fun b => by cases b; exact anyML_map_hom g p₁ p₂ hp xs; rfl

private theorem mapML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m]
    {α₁ α₂ β₁ β₂ : Type} (g : α₁ → α₂) (h : β₁ → β₂)
    (f₁ : α₁ → m β₁) (f₂ : α₂ → m β₂) (hf : ∀ x, f₂ (g x) = h <$> f₁ x) :
    ∀ xs : List α₁, mapML f₂ (xs.map g) = List.map h <$> mapML f₁ xs
  | [] => by simp [mapML]
  | x :: xs => by
    simp only [List.map_cons, mapML, hf x, bind_map_left, map_bind]
    exact bind_congr fun _ => by rw [mapML_map_hom g h f₁ f₂ hf xs, bind_map_left]; simp

private theorem consumeFirstML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m]
    {α₁ α₂ : Type} (g : α₁ → α₂) (p₁ : α₁ → m Bool) (p₂ : α₂ → m Bool)
    (mk₁ : α₁ → α₁) (mk₂ : α₂ → α₂)
    (hp : ∀ x, p₂ (g x) = p₁ x) (hmk : ∀ x, mk₂ (g x) = g (mk₁ x)) :
    ∀ xs : List α₁, consumeFirstML p₂ mk₂ (xs.map g) =
      (fun r : Bool × List α₁ => (r.1, r.2.map g)) <$> consumeFirstML p₁ mk₁ xs
  | [] => by simp [consumeFirstML]
  | x :: xs => by
    simp only [List.map_cons, consumeFirstML, hp x, map_bind]
    exact bind_congr fun b => by
      cases b
      · rw [consumeFirstML_map_hom g p₁ p₂ mk₁ mk₂ hp hmk xs, bind_map_left]; simp
      · simp [hmk x]

private theorem foldML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m]
    {α₁ α₂ β₁ β₂ : Type} (g : α₁ → α₂) (h : β₁ → β₂)
    (f₁ : α₁ → β₁ → m β₁) (f₂ : α₂ → β₂ → m β₂)
    (hf : ∀ x acc, f₂ (g x) (h acc) = h <$> f₁ x acc) :
    ∀ (xs : List α₁) (acc : β₁), foldML f₂ (h acc) (xs.map g) = h <$> foldML f₁ acc xs
  | [], _ => by simp [foldML]
  | x :: xs, acc => by
    simp only [List.map_cons, foldML, hf x acc, bind_map_left, map_bind]
    exact bind_congr fun acc' => foldML_map_hom g h f₁ f₂ hf xs acc'

theorem liftSessionComp_eval {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp EOps ETgt Γ t) (ρ : Env Γ) :
    (liftSessionComp (Pt := Pt) c).eval (liftEnv (Pt := Pt) ρ) =
      liftVal (Pt := Pt) <$> c.eval ρ := by
  have hLift : ∀ {α : Type} (p : ProbComp α), Iface.liftP ATgt p = Iface.liftP ETgt p :=
    fun _ => rfl
  induction c with
  | ret e => simp [liftSessionComp, Comp.eval, liftE2EExpr_eval]
  | bind c k ihc ihk =>
    simp only [liftSessionComp, Comp.eval, ihc ρ, bind_map_left, map_bind]
    exact bind_congr fun x => ihk (.cons x ρ)
  | ite b c d ihc ihd =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval b ρ]
    change (if b.eval ρ then _ else _) = _
    split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e n s ihn ihs =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval e ρ]
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e l r ihl ihr =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval e ρ]
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | sample s e =>
    simp only [liftSessionComp, castComp_eval, Comp.eval, hLift]
    rcases s with _ | _ | (_ | _) <;> rfl
  | query g e =>
    dsimp only [liftSessionComp]
    rw [castComp_eval]
    have hx : (castExpr (liftSessionTag_dom (Pt := Pt) g) (liftE2EExpr e)).eval (liftEnv ρ) =
        castDen (liftSessionTag_dom (Pt := Pt) g) (liftVal (Pt := Pt) (e.eval ρ)) := by
      rw [castExpr_eval, liftE2EExpr_eval]
    have hq : (Comp.query (I := ATgt) (liftSessionTag g)
          (castExpr (liftSessionTag_dom (Pt := Pt) g) (liftE2EExpr e))).eval (liftEnv ρ) =
        (fun y => castDen (liftSessionTag_cod (Pt := Pt) g) (liftVal (Pt := Pt) y)) <$>
          (Comp.query g e).eval ρ :=
      Eq.trans (congrArg (fun x' => (e2eSessionTargetIface ℓ Pt).dec (liftSessionTag g) x' <$>
        (liftM ((SessionTargetSpec ℓ).query ((e2eSessionTargetIface ℓ Pt).enc (liftSessionTag g) x')) :
          OracleComp (SessionTargetSpec ℓ) _)) hx)
        (liftSessionTag_eval (ℓ := ℓ) (Pt := Pt) g (e.eval ρ))
    rw [hq, ← comp_map]
    simp only [Function.comp_def, castDen_symm_castDen]
  | iter n e body ih =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval e ρ]
    exact iterM_map_hom liftVal (fun a => body.eval (.cons a ρ))
      (fun a => (liftSessionComp body).eval (.cons a (liftEnv ρ)))
      (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM Kb l p ih =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval l ρ, liftVal, ← List.map_take]
    exact findML_map_hom liftVal (fun x => p.eval (.cons x ρ))
      (fun x => (liftSessionComp p).eval (.cons x (liftEnv ρ)))
      (fun x => (ih (.cons x ρ)).trans (id_map _)) ((l.eval ρ).take Kb)
  | anyM Kb l p ih =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval l ρ, liftVal, ← List.map_take]
    exact (anyML_map_hom liftVal (fun x => p.eval (.cons x ρ))
      (fun x => (liftSessionComp p).eval (.cons x (liftEnv ρ)))
      (fun x => (ih (.cons x ρ)).trans (id_map _)) ((l.eval ρ).take Kb)).trans (id_map _).symm
  | mapM Kb l f ih =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval l ρ, liftVal, ← List.map_take]
    exact mapML_map_hom liftVal liftVal (fun x => f.eval (.cons x ρ))
      (fun x => (liftSessionComp f).eval (.cons x (liftEnv ρ)))
      (fun x => ih (.cons x ρ)) ((l.eval ρ).take Kb)
  | consumeFirstM Kb l p mk ih =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval l ρ, liftVal, ← List.map_take]
    exact consumeFirstML_map_hom liftVal (fun x => p.eval (.cons x ρ))
      (fun x => (liftSessionComp p).eval (.cons x (liftEnv ρ)))
      (fun x => mk.eval (.cons x ρ))
      (fun x => (liftE2EExpr mk).eval (.cons x (liftEnv ρ)))
      (fun x => (ih (.cons x ρ)).trans (id_map _))
      (fun x => liftE2EExpr_eval mk (.cons x ρ)) ((l.eval ρ).take Kb)
  | foldM Kb l z f ih =>
    simp only [liftSessionComp, Comp.eval, liftE2EExpr_eval l ρ, liftE2EExpr_eval z ρ,
      liftVal, ← List.map_take]
    exact foldML_map_hom liftVal liftVal (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => (liftSessionComp f).eval (.cons x (.cons acc (liftEnv ρ))))
      (fun x acc => ih (.cons x (.cons acc ρ))) ((l.eval ρ).take Kb) (z.eval ρ)

end LiftSessionComp

section SnocAndStart

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

@[expose] def snocAtomicE (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (xsE : Expr O Γ (.list τ)) (xE : Expr O Γ τ) : Expr O Γ (.list τ) :=
  .appendL (qStart + 1) xsE (.cons xE .nil)

theorem snocAtomicE_cost (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (xsE : Expr O Γ (.list τ)) (xE : Expr O Γ τ) :
    (snocAtomicE qStart xsE xE).cost ≤ xsE.cost + xE.cost + qStart + 4 := by
  unfold snocAtomicE; simp only [Expr.cost]; omega

theorem snocAtomicE_size (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (xsE : Expr O Γ (.list τ)) (xE : Expr O Γ τ) :
    (snocAtomicE qStart xsE xE).size ≤ xsE.size + xE.size + bits qStart + 6 := by
  have hk := bits_succ_le qStart
  unfold snocAtomicE; simp only [Expr.size]; omega

@[simp] theorem snocAtomicE_eval (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {τ : Ty (atomicSig ℓ Pt)} (xsE : Expr O Γ (.list τ)) (xE : Expr O Γ τ) (ρ : Env Γ)
    (hlen : (xsE.eval ρ).length ≤ qStart) :
    (snocAtomicE qStart xsE xE).eval ρ = xsE.eval ρ ++ [xE.eval ρ] := by
  have h1 : (xsE.eval ρ ++ [xE.eval ρ]).length ≤ qStart + 1 := by simp; omega
  simp only [snocAtomicE, Expr.eval, List.take_of_length_le h1]

end SnocAndStart

theorem bhE2EFinishStartSpk_some_drKey {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256)
    {idx : ℕ} {σ' : BHE2EDrvState S ℓ}
    (h : bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac = (some idx, σ')) :
    ∃ dk, kr1 = .drKeyResp dk ∧
      dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 := by
  unfold bhE2EFinishStartSpk at h
  rcases hg : bhE2EGuard σ sid with _ | ⟨hdr, bnd, ⟨u, j⟩⟩
  · simp [hg] at h
  · cases kr1 with
    | drKeyResp dk =>
      cases kr2 with
      | spkSkResp spkSk =>
        simp only [hg] at h
        split_ifs at h with hlen
        · simp only [Bool.and_eq_true, beq_iff_eq] at hlen
          exact ⟨dk, rfl, hlen.1.1.1, hlen.1.1.2, hlen.1.2⟩
        · cases h
      | _ => simp [hg] at h
    | _ => simp [hg] at h

section Lift1Helpers

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "EOps" => e2eOps ℓ P C K decT encT
local notation "AOps" => atomicE2EOps ℓ P C K decT encT
local notation "ETgt" => CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ
local notation "ATgt" => e2eSessionTargetIface ℓ Pt

@[expose] def lift1Expr {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Expr EOps [a] b) :
    Expr AOps Γ (liftTy (Pt := Pt) b) :=
  .letE argE (wk1Expr (liftE2EExpr (Pt := Pt) body))

theorem lift1Expr_cost {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Expr EOps [a] b) :
    (lift1Expr argE body).cost = argE.cost + body.cost + 1 := by
  simp only [lift1Expr, Expr.cost, wk1Expr_cost, liftE2EExpr_cost]

theorem lift1Expr_size {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Expr EOps [a] b) :
    (lift1Expr argE body).size = argE.size + body.size + 1 := by
  simp only [lift1Expr, Expr.size, wk1Expr_size, liftE2EExpr_size]

theorem lift1Expr_eval {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Expr EOps [a] b) (ρ : Env Γ) (v : a.denote)
    (harg : argE.eval ρ = liftVal (Pt := Pt) v) :
    (lift1Expr argE body).eval ρ = liftVal (Pt := Pt) (body.eval (.cons v .nil)) := by
  dsimp only [lift1Expr, Expr.eval]; rw [harg, wk1Expr_eval]
  exact liftE2EExpr_eval body (.cons v .nil)

@[expose] def lift1Comp {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Comp EOps ETgt [a] b) :
    Comp AOps ATgt Γ (liftTy (Pt := Pt) b) :=
  .bind (.ret argE) (wk1Comp (liftSessionComp (Pt := Pt) body))

theorem lift1Comp_cost {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Comp EOps ETgt [a] b) :
    (lift1Comp argE body).cost = argE.cost + body.cost + 2 := by
  simp only [lift1Comp, Comp.cost, wk1Comp_cost, liftSessionComp_cost]; omega

theorem lift1Comp_size {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Comp EOps ETgt [a] b) :
    (lift1Comp argE body).size = argE.size + body.size + 2 := by
  simp only [lift1Comp, Comp.size, wk1Comp_size, liftSessionComp_size]; omega

theorem lift1Comp_queries {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Comp EOps ETgt [a] b)
    (w : (Iface.Tag ATgt) → ℕ) (ws : (Iface.smp ATgt).Samp → ℕ) :
    (lift1Comp argE body).queries w ws =
      body.queries (fun g => w (liftSessionTag g)) (fun s => ws (liftSamp s)) := by
  simp only [lift1Comp, Comp.queries, wk1Comp_queries_any, liftSessionComp_queries, Nat.zero_add]

theorem lift1Comp_eval {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (liftTy (Pt := Pt) a)) (body : Comp EOps ETgt [a] b)
    (ρ : Env Γ) (v : a.denote) (harg : argE.eval ρ = liftVal (Pt := Pt) v) :
    (lift1Comp argE body).eval ρ = liftVal (Pt := Pt) <$> body.eval (.cons v .nil) := by
  dsimp only [lift1Comp, Comp.eval]; rw [pure_bind, harg, wk1Comp_eval]
  exact liftSessionComp_eval body (.cons v .nil)

end Lift1Helpers

end Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
