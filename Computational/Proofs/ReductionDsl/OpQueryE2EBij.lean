/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryModelSim  -- proof-setup: allow-public-import (modelE, modelPE, modelPP, modelAdapterTbl, sim_primDet, sim_primDetP)

/-!
# Raw-answer E2E op table and concrete `MPrimG` wire bijections (`OpQueryE2EBij`)

Untrusted, proofs only. Provides bijective wire lifts onto `MPrimG ℓ Pt = primSpec + sessPrimSpec ℓ Pt`
for both the multi-session Composition reductions (SC5, `atomicE2EOps`) and the libsignal CLI
adapter (SC6, `atomicAdapterOps`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQueryE2EBij

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Env Expr Iface AtomicPqxdhOp AtomicSymOp AtomicGroupOp
  AtomicSpqrKemOp AtomicPureOp atomicSig atomicE2EOps atomicAdapterOps PB PtT PK drKeyT drKeyV
  drKeyOfV)
open _root_.SessionPrim (sessPrimSpec SessPrimQuery symDom symCod grpDom grpCod spqrDom spqrCod)
open _root_.SignalPqxdh (PrimQuery primSpec MessageKeys DRKey)
open _root_.CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl TEmbed AnsOK RestQ RestQ.sum
  Iface.addRest WireBij PrimBij PrimTag liftIface ptag WireBij.lift)
open Computational.Proofs.ReductionDsl.OpQuerySess (TblOK PrimDet symIn symOut grpIn grpOut
  spqrIn spqrOut symInv symOutInv grpInv grpOutInv spqrInv spqrOutInv symIn_symInv symInv_symIn
  symOut_symOutInv symOutInv_symOut grpIn_grpInv grpInv_grpIn grpOut_grpOutInv grpOutInv_grpOut
  spqrIn_spqrInv spqrInv_spqrIn spqrOut_spqrOutInv spqrOutInv_spqrOut noStbl
  adapterTbl_ok ptEncTbl_ok ptDecTbl_ok symTbl_ok spqrTbl_ok)
open Computational.Proofs.ReductionDsl.OpQueryE2E (pqxdhQ pqxdhDec pqxdh_bridge PrimDetP)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE modelPE modelPP modelAdapterTbl
  sim_primDet sim_primDetP sim_ansOK_of_tblOK)

/-! ## 1. Value bijections for `DRKey` and `MessageKeys` -/

section ValIso

variable {ℓ : ℕ} {Pt : Type}

theorem drKeyOfV_v (k : DRKey) : drKeyOfV (drKeyV (ℓ := ℓ) (Pt := Pt) k) = k := by
  cases k; rfl

/-- `ReductionDsl` product type `(cipherKey, (macKey, iv))` isomorphic to `SignalPqxdh.MessageKeys`. -/
@[expose, reducible] def msgKeysT : Ty (atomicSig ℓ Pt) :=
  .prod (PB 32) (.prod (PB 32) (PB 16))

@[expose] def msgKeysV (k : MessageKeys) : (msgKeysT (ℓ := ℓ) (Pt := Pt)).denote :=
  (k.cipherKey, (k.macKey, k.iv))

@[expose] def msgKeysOfV (v : (msgKeysT (ℓ := ℓ) (Pt := Pt)).denote) : MessageKeys :=
  ⟨v.1, v.2.1, v.2.2⟩

theorem msgKeysOfV_v (k : MessageKeys) : msgKeysOfV (msgKeysV (ℓ := ℓ) (Pt := Pt) k) = k := by
  cases k; rfl

end ValIso

/-! ## 2. Raw-answer `e2eRawTbl` / `modelRawTbl` with pure `pbytesTakeK` post-ops -/

section RawTbl

variable (ℓ : ℕ) (Pt : Type) {ι' : Type} {T' : OracleSpec ι'}
  (pe : TEmbed (sessPrimSpec ℓ Pt) T') (pp : TEmbed primSpec T')

/-- Pure `pbytesTakeK w k` inside `atomicE2EOps`. -/
@[expose] def e2ePbTake (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (w k : ℕ+)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) Γ (PB w)) :
    Expr (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) Γ (PB k) :=
  .op (O := atomicE2EOps ℓ (Pt := Pt) P C K decT encT) (Sum.inl (Sum.inl (.pbytesTakeK w k))) e

/-- Bijective decoding of a `primSpec` answer into `(AtomicPqxdhOp.cod ℓ Pt o).denote` (no `take`). -/
@[expose] def pqxdhRawDec : (o : AtomicPqxdhOp) → (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) →
    primSpec (pqxdhQ ℓ Pt o x) → (AtomicPqxdhOp.cod ℓ Pt o).denote
  | .hkdfDerive96, _, a => drKeyV (ℓ := ℓ) (Pt := Pt) a
  | .x25519, _, a | .x25519Base, _, a | .pow8, _, a | .isCanonical, _, a
  | .sigPkGen, _, a | .sigSign, _, a | .sigVerify, _, a
  | .kemKeyGen, _, a | .kemEncaps, _, a | .kemDecaps, _, a => a

/-- Inverse of `pqxdhRawDec`. -/
@[expose] def pqxdhRawEnc : (o : AtomicPqxdhOp) → (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) →
    (AtomicPqxdhOp.cod ℓ Pt o).denote → primSpec (pqxdhQ ℓ Pt o x)
  | .hkdfDerive96, _, a => drKeyOfV (ℓ := ℓ) (Pt := Pt) a
  | .x25519, _, a | .x25519Base, _, a | .pow8, _, a | .isCanonical, _, a
  | .sigPkGen, _, a | .sigSign, _, a | .sigVerify, _, a
  | .kemKeyGen, _, a | .kemEncaps, _, a | .kemDecaps, _, a => a

theorem pqxdhRawDec_enc (o : AtomicPqxdhOp) (x : (AtomicPqxdhOp.dom ℓ Pt o).denote)
    (b : (AtomicPqxdhOp.cod ℓ Pt o).denote) :
    pqxdhRawDec ℓ Pt o x (pqxdhRawEnc ℓ Pt o x b) = b := by
  cases o <;> rfl

theorem pqxdhRawEnc_dec (o : AtomicPqxdhOp) (x : (AtomicPqxdhOp.dom ℓ Pt o).denote)
    (a : primSpec (pqxdhQ ℓ Pt o x)) :
    pqxdhRawEnc ℓ Pt o x (pqxdhRawDec ℓ Pt o x a) = a := by
  cases o with | hkdfDerive96 => exact drKeyOfV_v a | _ => rfl

/-- Pure truncation post-op turning `pqxdhRawDec` into `pqxdhDec` (`AtomicPqxdhOp.eval`). -/
@[expose] def pqxdhRawPost (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    (o : AtomicPqxdhOp) →
      Expr (atomicE2EOps ℓ (Pt := Pt) P C K decT encT)
        [AtomicPqxdhOp.cod ℓ Pt o, AtomicPqxdhOp.dom ℓ Pt o] (AtomicPqxdhOp.cod ℓ Pt o) :=
  let tk {Γ} (w : ℕ+) (e : Expr _ Γ (PB w)) := e2ePbTake ℓ Pt P C K decT encT w w e
  fun
  | .x25519 | .x25519Base | .pow8 | .sigPkGen => tk 32 (.var .zero)
  | .isCanonical | .sigVerify => .var .zero
  | .sigSign => tk 64 (.var .zero)
  | .kemKeyGen => .pair (tk 1568 (.fst (.var .zero))) (tk 3168 (.snd (.var .zero)))
  | .kemEncaps =>
    .caseOpt (.var .zero) .none
      (.some (.pair (tk 32 (.fst (.var .zero))) (tk 1568 (.snd (.var .zero)))))
  | .kemDecaps => .caseOpt (.var .zero) .none (.some (tk 32 (.var .zero)))
  | .hkdfDerive96 =>
    .pair (tk 32 (.fst (.var .zero)))
      (.pair (tk 32 (.fst (.snd (.var .zero)))) (tk 32 (.snd (.snd (.var .zero)))))

/-- `OpQ` entry for `.inr (.inr (.inr (.inr o)))` in `atomicE2EOps` with bijective `dec`. -/
@[expose] def pqxdhRawEntry (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (o : AtomicPqxdhOp) :
    OpQ (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) T' (.inr (.inr (.inr (.inr o)))) where
  q := fun x => pp.emb (pqxdhQ ℓ Pt o x)
  raw := AtomicPqxdhOp.cod ℓ Pt o
  dec := fun x a => pqxdhRawDec ℓ Pt o x (pp.cast (pqxdhQ ℓ Pt o x) a)
  post := pqxdhRawPost ℓ Pt P C K decT encT o

private theorem pqxdhRawEntry_out (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (o : AtomicPqxdhOp)
    (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) (a : T' (pp.emb (pqxdhQ ℓ Pt o x))) :
    (pqxdhRawEntry ℓ Pt pp P C K decT encT o).out x a =
      pqxdhDec ℓ Pt o x (pp.cast (pqxdhQ ℓ Pt o x) a) := by
  cases o with
  | kemEncaps =>
    change (pqxdhRawPost ℓ Pt P C K decT encT .kemEncaps).eval
        (.cons (pp.cast (pqxdhQ ℓ Pt .kemEncaps x) a) (.cons x .nil)) = _
    rcases pp.cast (pqxdhQ ℓ Pt .kemEncaps x) a with _ | ⟨ss, ct⟩ <;> rfl
  | kemDecaps =>
    change (pqxdhRawPost ℓ Pt P C K decT encT .kemDecaps).eval
        (.cons (pp.cast (pqxdhQ ℓ Pt .kemDecaps x) a) (.cons x .nil)) = _
    rcases pp.cast (pqxdhQ ℓ Pt .kemDecaps x) a with _ | ss <;> rfl
  | _ => rfl

/-- Raw-answer op-as-query table on `atomicE2EOps`: pure ops stay ops, session primitives map to
`sessPrimSpec`, and handshake primitives map to `primSpec` with bijective `pqxdhRawDec` and pure
`pbytesTakeK` post-ops. -/
@[expose] def e2eRawTbl (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpQTbl (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) T'
  | .inl (.inl _) => none
  | .inl (.inr .decEncCheck) =>
    some { q := fun x => pe.emb ⟨.curve .decEncCheck, x⟩
           dec := fun x a => pe.cast ⟨.curve .decEncCheck, x⟩ a }
  | .inl (.inr .checkRatchetKeyOnCurve) =>
    some { q := fun x => pe.emb ⟨.curve .checkRatchetKeyOnCurve, x⟩
           dec := fun x a => pe.cast ⟨.curve .checkRatchetKeyOnCurve, x⟩ a }
  | .inr (.inl (.inl .ptEncPk)) =>
    some { q := fun x => pe.emb ⟨.ptEnc, x⟩, dec := fun x a => pe.cast ⟨.ptEnc, x⟩ a }
  | .inr (.inl (.inr .ptDecPk)) =>
    some { q := fun x => pe.emb ⟨.ptDec, x⟩, dec := fun x a => pe.cast ⟨.ptDec, x⟩ a }
  | .inr (.inr (.inl o)) =>
    some { q := fun x => pe.emb ⟨.sym o, symIn ℓ Pt o x⟩
           dec := fun x a => symOut ℓ Pt o (pe.cast ⟨.sym o, symIn ℓ Pt o x⟩ a) }
  | .inr (.inr (.inr (.inl o))) =>
    some { q := fun x => pe.emb ⟨.spqr o, spqrIn ℓ Pt o x⟩
           dec := fun x a => spqrOut ℓ Pt o (pe.cast ⟨.spqr o, spqrIn ℓ Pt o x⟩ a) }
  | .inr (.inr (.inr (.inr o))) =>
    some (pqxdhRawEntry ℓ Pt pp P C K decT encT o)

variable {ℓ Pt pe pp}

theorem e2eRawTbl_ok [DecidableEq Pt] [Zero Pt] {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → _root_.CryptoVerification.E2E.Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {ans : QueryImpl T' (OracleComp T)}
    (hS : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) (hP : PrimDetP pp P ans) :
    TblOK (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) (e2eRawTbl ℓ Pt pe pp P C K decT encT)
      ans := by
  intro o e he x
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | o | (o | o)) <;>
    simp only [e2eRawTbl, Option.some.injEq, reduceCtorEq] at he
  all_goals subst he
  · exact adapterTbl_ok hS (.inr .decEncCheck) _ rfl x
  · exact adapterTbl_ok hS (.inr .checkRatchetKeyOnCurve) _ rfl x
  · exact ptEncTbl_ok hS .ptEncPk _ rfl x
  · exact ptDecTbl_ok hS .ptDecPk _ rfl x
  · exact symTbl_ok hS o _ rfl x
  · exact spqrTbl_ok hS o _ rfl x
  · have hout : (pqxdhRawEntry ℓ Pt pp P C K decT encT o).out x =
        fun a => pqxdhDec ℓ Pt o x (pp.cast (pqxdhQ ℓ Pt o x) a) :=
      funext (pqxdhRawEntry_out ℓ Pt pp P C K decT encT o x)
    exact (congrArg (· <$> ans _) hout).trans
      ((hP.map _ _).trans (congrArg pure (pqxdh_bridge ℓ Pt P o x)))

/-- Pure Boolean classifier of tabled ops in `e2eRawTbl` / `modelRawTbl`: every op except
`.inl (.inl _)` (`AtomicPureOp`) is tabled. -/
@[expose] def isE2ETabledOp {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inl (.inl _) => false
  | _ => true

@[simp] theorem e2eRawTbl_isSome (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    (e2eRawTbl ℓ Pt pe pp P C K decT encT o).isSome = isE2ETabledOp o := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _)) <;> rfl

end RawTbl

/-! ## 3. Composition simulator instantiation (`modelRawTbl`, `sim_ansOK_raw`) -/

section ModelSim

variable (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)

/-- Raw-answer E2E op table at the composition target `unifSpec + (MPrimG ℓ Pt + W)`. -/
@[expose] def modelRawTbl (MP : ModelPrimArgs ℓ Pt) :
    OpQTbl (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (unifSpec + (MPrimG ℓ Pt + W)) :=
  e2eRawTbl ℓ Pt (modelPE ℓ Pt W) (modelPP ℓ Pt W) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {ℓ Pt}

theorem modelRawTbl_ok (MP : ModelPrimArgs ℓ Pt) :
    TblOK (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (modelRawTbl ℓ Pt W MP) (MP.sim W) :=
  e2eRawTbl_ok (sim_primDet W MP) (sim_primDetP W MP)

/-- **`AnsOK` for `MP.sim W` on `modelRawTbl`** (holds unconditionally for every `MP`). -/
theorem sim_ansOK_raw (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK (O := atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (MP.sim W) :=
  sim_ansOK_of_tblOK W MP (modelRawTbl_ok W MP) I

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem modelRawTbl_isSome (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) :
    (modelRawTbl ℓ Pt W MP o).isSome = isE2ETabledOp o :=
  e2eRawTbl_isSome _ _ _ _ _ o

end ModelSim

/-! ## 4. Shared rest-tag families for `MPrimG ℓ Pt = primSpec + sessPrimSpec ℓ Pt` -/

section RestTags

/-- The 8 constructors of `PrimQuery` outside `AtomicPqxdhOp`. -/
inductive PrimRest8Tag where
  | rootCreateChain | chainKdfSeed | chainKdfNext
  | spqrInitSend | spqrInitRecv | deriveMsgKeys
  | aeadEnc | aeadDec
  deriving DecidableEq, Repr

variable (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)

@[expose, reducible] def primRest8Dom : PrimRest8Tag → Ty (atomicSig ℓ Pt)
  | .rootCreateChain | .spqrInitSend | .spqrInitRecv => .prod (PB 32) (PB 32)
  | .chainKdfSeed | .chainKdfNext => PB 32
  | .deriveMsgKeys => .prod (PB 32) (.opt (PB 32))
  | .aeadEnc | .aeadDec => .prod msgKeysT (.prod (PB 32) (PB 32))

@[expose, reducible] def primRest8Cod : PrimRest8Tag → Ty (atomicSig ℓ Pt)
  | .rootCreateChain => .prod (PB 32) (PB 32)
  | .chainKdfSeed | .chainKdfNext | .aeadEnc => PB 32
  | .spqrInitSend => .opt (.prod (PB 32) (.prod (.opt (PB 32)) (PB 32)))
  | .spqrInitRecv => .opt (.prod (PB 32) (.opt (PB 32)))
  | .deriveMsgKeys => msgKeysT
  | .aeadDec => .opt (PB 32)

@[expose] def primRest8Q : (r : PrimRest8Tag) → (primRest8Dom ℓ Pt r).denote → PrimQuery
  | .rootCreateChain, (rk, dh) => .rootCreateChain rk dh
  | .chainKdfSeed, ck => .chainKdfSeed ck
  | .chainKdfNext, ck => .chainKdfNext ck
  | .spqrInitSend, (p, r) => .spqrInitSend p r
  | .spqrInitRecv, (p, m) => .spqrInitRecv p m
  | .deriveMsgKeys, (m, s) => .deriveMsgKeys m s
  | .aeadEnc, (mk, (ad, pt)) => .aeadEnc (msgKeysOfV mk) ad pt
  | .aeadDec, (mk, (ad, ct)) => .aeadDec (msgKeysOfV mk) ad ct

@[expose] def primRest8Dec : (r : PrimRest8Tag) → (x : (primRest8Dom ℓ Pt r).denote) →
    primSpec (primRest8Q ℓ Pt r x) → (primRest8Cod ℓ Pt r).denote
  | .deriveMsgKeys, _, a => msgKeysV (ℓ := ℓ) (Pt := Pt) a
  | .rootCreateChain, _, a | .chainKdfSeed, _, a | .chainKdfNext, _, a
  | .spqrInitSend, _, a | .spqrInitRecv, _, a | .aeadEnc, _, a | .aeadDec, _, a => a

@[expose] def primRest8Enc : (r : PrimRest8Tag) → (x : (primRest8Dom ℓ Pt r).denote) →
    (primRest8Cod ℓ Pt r).denote → primSpec (primRest8Q ℓ Pt r x)
  | .deriveMsgKeys, _, a => msgKeysOfV (ℓ := ℓ) (Pt := Pt) a
  | .rootCreateChain, _, a | .chainKdfSeed, _, a | .chainKdfNext, _, a
  | .spqrInitSend, _, a | .spqrInitRecv, _, a | .aeadEnc, _, a | .aeadDec, _, a => a

theorem primRest8Dec_enc (r : PrimRest8Tag) (x : (primRest8Dom ℓ Pt r).denote)
    (b : (primRest8Cod ℓ Pt r).denote) :
    primRest8Dec ℓ Pt r x (primRest8Enc ℓ Pt r x b) = b := by
  cases r <;> rfl

theorem primRest8Enc_dec (r : PrimRest8Tag) (x : (primRest8Dom ℓ Pt r).denote)
    (a : primSpec (primRest8Q ℓ Pt r x)) :
    primRest8Enc ℓ Pt r x (primRest8Dec ℓ Pt r x a) = a := by
  cases r with | deriveMsgKeys => exact msgKeysOfV_v a | _ => rfl

/-- Rest family for the 8 non-PQXDH `PrimQuery`s inside `MPrimG ℓ Pt + W`. -/
@[expose] def primRest8 : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  R := PrimRest8Tag
  dom := primRest8Dom ℓ Pt
  cod := primRest8Cod ℓ Pt
  q r x := .inr (.inl (.inl (primRest8Q ℓ Pt r x)))
  dec r x a := primRest8Dec ℓ Pt r x a
  cost _ := 1

/-- Rest family for the 11 PQXDH `PrimQuery`s (used by the CLI adapter). -/
@[expose] def pqxdhRest11 : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  R := AtomicPqxdhOp
  dom := AtomicPqxdhOp.dom ℓ Pt
  cod := AtomicPqxdhOp.cod ℓ Pt
  q o x := .inr (.inl (.inl (pqxdhQ ℓ Pt o x)))
  dec o x a := pqxdhRawDec ℓ Pt o x a
  cost := AtomicPqxdhOp.cost

/-- Rest family for `AtomicGroupOp` inside `MPrimG ℓ Pt + W`. -/
@[expose] def grpRestM : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  R := AtomicGroupOp
  dom := AtomicGroupOp.dom ℓ Pt
  cod := AtomicGroupOp.cod ℓ Pt
  q o x := .inr (.inl (.inr ⟨.grp o, grpIn ℓ Pt o x⟩))
  dec o _ a := grpOut ℓ Pt o a
  cost _ := 1

/-- Rest family for `samplePt` inside `MPrimG ℓ Pt + W`. -/
@[expose] def sampRestM : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  R := Unit
  dom _ := .unit
  cod _ := PtT
  q _ _ := .inr (.inl (.inr ⟨.samplePt, ()⟩))
  dec _ _ a := a
  cost _ := 1

/-- Rest family for `AtomicSymOp` inside `MPrimG ℓ Pt + W` (for the CLI adapter). -/
@[expose] def symRestM : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  R := AtomicSymOp
  dom := AtomicSymOp.dom ℓ Pt
  cod := AtomicSymOp.cod ℓ Pt
  q o x := .inr (.inl (.inr ⟨.sym o, symIn ℓ Pt o x⟩))
  dec o _ a := symOut ℓ Pt o a
  cost _ := 1

/-- Rest family for `AtomicSpqrKemOp` inside `MPrimG ℓ Pt + W` (for the CLI adapter). -/
@[expose] def spqrRestM : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  R := AtomicSpqrKemOp
  dom := AtomicSpqrKemOp.dom ℓ Pt
  cod := AtomicSpqrKemOp.cod ℓ Pt
  q o x := .inr (.inl (.inr ⟨.spqr o, spqrIn ℓ Pt o x⟩))
  dec o _ a := spqrOut ℓ Pt o a
  cost _ := 1

/-- Rest family for `ptEnc` + `ptDec` inside `MPrimG ℓ Pt + W` (for the CLI adapter). -/
@[expose] def ptCodecRestM : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  R := Bool
  dom b := if b then PtT else PK
  cod b := if b then PK else .opt PtT
  q b x := match b, x with
    | true, p => .inr (.inl (.inr ⟨.ptEnc, p⟩))
    | false, pk => .inr (.inl (.inr ⟨.ptDec, pk⟩))
  dec b x a := match b, x with
    | true, _ => a
    | false, _ => a
  cost _ := 1

/-- Partition of `PrimQuery` into the 11 PQXDH ops and the 8 remaining rest tags. -/
@[expose] def splitPrimQuery : PrimQuery →
    (Σ o : AtomicPqxdhOp, (AtomicPqxdhOp.dom ℓ Pt o).denote) ⊕
      (Σ r : PrimRest8Tag, (primRest8Dom ℓ Pt r).denote)
  | .x25519 sk pk => .inl ⟨.x25519, (sk, pk)⟩
  | .x25519Base sk => .inl ⟨.x25519Base, sk⟩
  | .isCanonical pk => .inl ⟨.isCanonical, pk⟩
  | .pow8 pk => .inl ⟨.pow8, pk⟩
  | .sigPkGen sk => .inl ⟨.sigPkGen, sk⟩
  | .sigSign sk m r => .inl ⟨.sigSign, (sk, (m, r))⟩
  | .sigVerify pk m s => .inl ⟨.sigVerify, (pk, (m, s))⟩
  | .kemKeyGen seed => .inl ⟨.kemKeyGen, seed⟩
  | .kemEncaps pk c => .inl ⟨.kemEncaps, (pk, c)⟩
  | .kemDecaps sk ct => .inl ⟨.kemDecaps, (sk, ct)⟩
  | .hkdfDerive96 ikm => .inl ⟨.hkdfDerive96, ikm⟩
  | .rootCreateChain rk dh => .inr ⟨.rootCreateChain, (rk, dh)⟩
  | .chainKdfSeed ck => .inr ⟨.chainKdfSeed, ck⟩
  | .chainKdfNext ck => .inr ⟨.chainKdfNext, ck⟩
  | .spqrInitSend p r => .inr ⟨.spqrInitSend, (p, r)⟩
  | .spqrInitRecv p m => .inr ⟨.spqrInitRecv, (p, m)⟩
  | .deriveMsgKeys m s => .inr ⟨.deriveMsgKeys, (m, s)⟩
  | .aeadEnc mk ad pt => .inr ⟨.aeadEnc, (msgKeysV (ℓ := ℓ) (Pt := Pt) mk, (ad, pt))⟩
  | .aeadDec mk ad ct => .inr ⟨.aeadDec, (msgKeysV (ℓ := ℓ) (Pt := Pt) mk, (ad, ct))⟩

end RestTags

set_option hygiene false in
local macro "mprimg_ofP_toP" : tactic =>
  `(tactic| all_goals first
    | rfl
    | (cases o <;> rfl)
    | (cases r <;> rfl)
    | exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x)
    | exact congrArg (Sigma.mk _) (grpInv_grpIn ℓ Pt o x)
    | exact congrArg (Sigma.mk _) (spqrInv_spqrIn ℓ Pt o x)
    | nomatch h)

set_option hygiene false in
local macro "mprimg_toP_ofP" : tactic =>
  `(tactic| (
    rintro (p | ⟨o, x⟩)
    · cases p with
      | aeadEnc mk ad pt => cases mk; rfl
      | aeadDec mk ad ct => cases mk; rfl
      | _ => rfl
    · cases o with
      | sym o =>
        exact congrArg (fun z : symDom ℓ o =>
          (Sum.inr ⟨.sym o, z⟩ : PrimQuery ⊕ SessPrimQuery ℓ Pt)) (symIn_symInv ℓ Pt o x)
      | grp o =>
        exact congrArg (fun z : grpDom Pt o =>
          (Sum.inr ⟨.grp o, z⟩ : PrimQuery ⊕ SessPrimQuery ℓ Pt)) (grpIn_grpInv ℓ Pt o x)
      | spqr o =>
        exact congrArg (fun z : spqrDom o =>
          (Sum.inr ⟨.spqr o, z⟩ : PrimQuery ⊕ SessPrimQuery ℓ Pt)) (spqrIn_spqrInv ℓ Pt o x)
      | curve c => cases c <;> rfl
      | _ => rfl))

set_option hygiene false in
local macro "mprimg_back_fwd" : tactic =>
  `(tactic| all_goals first
    | rfl
    | exact pqxdhRawDec_enc ℓ Pt o x b
    | exact primRest8Dec_enc ℓ Pt r x b
    | exact symOut_symOutInv ℓ Pt o b
    | exact grpOut_grpOutInv ℓ Pt o b
    | exact spqrOut_spqrOutInv ℓ Pt o b
    | nomatch h)

set_option hygiene false in
local macro "mprimg_fwd_back" : tactic =>
  `(tactic| all_goals first
    | rfl
    | exact pqxdhRawEnc_dec ℓ Pt o x a
    | exact primRest8Enc_dec ℓ Pt r x a
    | exact symOutInv_symOut ℓ Pt o a
    | exact grpOutInv_grpOut ℓ Pt o a
    | exact spqrOutInv_spqrOut ℓ Pt o a
    | nomatch h)

/-! ## 5. Concrete `PrimBij` and `WireBij` for SC5 Composition (`modelRawTbl` + `e2eRest`) -/

section E2EBij

variable (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
  (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))

/-- Unused `MPrimG` tags for `modelRawTbl`: the 8 remaining `PrimQuery`s, `grp`, and `samplePt`. -/
abbrev e2eRest : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) :=
  RestQ.sum (primRest8 ℓ Pt W) (RestQ.sum (grpRestM ℓ Pt W) (sampRestM ℓ Pt W))

/-- Lifted E2E interface over `unifSpec + (MPrimG ℓ Pt + W)`. -/
abbrev e2eIface : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) :=
  liftIface (MPrimG ℓ Pt) I (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W)

/-- Primitive tags of `e2eIface`. -/
abbrev E2EPT : Type := PrimTag I (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W)

/-- Forward map `E2EPT → PrimQuery ⊕ SessPrimQuery ℓ Pt`. -/
@[expose] def e2eToP : (g : E2EPT ℓ Pt W MP I) →
    ((e2eIface ℓ Pt W MP I).dom (ptag g)).denote → PrimQuery ⊕ SessPrimQuery ℓ Pt
  | .inl ⟨.inl (.inl _), h⟩, _ => nomatch h
  | .inl ⟨.inl (.inr .decEncCheck), _⟩, x => .inr ⟨.curve .decEncCheck, x⟩
  | .inl ⟨.inl (.inr .checkRatchetKeyOnCurve), _⟩, x => .inr ⟨.curve .checkRatchetKeyOnCurve, x⟩
  | .inl ⟨.inr (.inl (.inl .ptEncPk)), _⟩, x => .inr ⟨.ptEnc, x⟩
  | .inl ⟨.inr (.inl (.inr .ptDecPk)), _⟩, x => .inr ⟨.ptDec, x⟩
  | .inl ⟨.inr (.inr (.inl o)), _⟩, x => .inr ⟨.sym o, symIn ℓ Pt o x⟩
  | .inl ⟨.inr (.inr (.inr (.inl o))), _⟩, x => .inr ⟨.spqr o, spqrIn ℓ Pt o x⟩
  | .inl ⟨.inr (.inr (.inr (.inr o))), _⟩, x => .inl (pqxdhQ ℓ Pt o x)
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr (.inl r)), x => .inl (primRest8Q ℓ Pt r x)
  | .inr (.inr (.inr (.inl o))), x => .inr ⟨.grp o, grpIn ℓ Pt o x⟩
  | .inr (.inr (.inr (.inr ()))), _ => .inr ⟨.samplePt, ()⟩

/-- Inverse map `PrimQuery ⊕ SessPrimQuery ℓ Pt → E2EPT`. -/
@[expose] def e2eOfP : PrimQuery ⊕ SessPrimQuery ℓ Pt → Σ g : E2EPT ℓ Pt W MP I,
    ((e2eIface ℓ Pt W MP I).dom (ptag g)).denote
  | .inl p => match splitPrimQuery ℓ Pt p with
    | .inl ⟨o, x⟩ => ⟨.inl ⟨.inr (.inr (.inr (.inr o))), rfl⟩, x⟩
    | .inr ⟨r, x⟩ => ⟨.inr (.inr (.inl r)), x⟩
  | .inr ⟨.sym o, x⟩ => ⟨.inl ⟨.inr (.inr (.inl o)), rfl⟩, symInv ℓ Pt o x⟩
  | .inr ⟨.grp o, x⟩ => ⟨.inr (.inr (.inr (.inl o))), grpInv ℓ Pt o x⟩
  | .inr ⟨.spqr o, x⟩ => ⟨.inl ⟨.inr (.inr (.inr (.inl o))), rfl⟩, spqrInv ℓ Pt o x⟩
  | .inr ⟨.ptEnc, x⟩ => ⟨.inl ⟨.inr (.inl (.inl .ptEncPk)), rfl⟩, x⟩
  | .inr ⟨.ptDec, x⟩ => ⟨.inl ⟨.inr (.inl (.inr .ptDecPk)), rfl⟩, x⟩
  | .inr ⟨.curve .decEncCheck, x⟩ => ⟨.inl ⟨.inl (.inr .decEncCheck), rfl⟩, x⟩
  | .inr ⟨.curve .checkRatchetKeyOnCurve, x⟩ =>
    ⟨.inl ⟨.inl (.inr .checkRatchetKeyOnCurve), rfl⟩, x⟩
  | .inr ⟨.samplePt, _⟩ => ⟨.inr (.inr (.inr (.inr ()))), ()⟩

/-- Answer pull-back on `E2EPT`. -/
@[expose] def e2eAnsBack : (g : E2EPT ℓ Pt W MP I) →
    (x : ((e2eIface ℓ Pt W MP I).dom (ptag g)).denote) →
    (MPrimG ℓ Pt) (e2eToP ℓ Pt W MP I g x) → ((e2eIface ℓ Pt W MP I).cod (ptag g)).denote
  | .inl ⟨.inl (.inl _), h⟩, _ => nomatch h
  | .inl ⟨.inl (.inr .decEncCheck), _⟩, _ | .inl ⟨.inl (.inr .checkRatchetKeyOnCurve), _⟩, _
  | .inl ⟨.inr (.inl (.inl .ptEncPk)), _⟩, _ | .inl ⟨.inr (.inl (.inr .ptDecPk)), _⟩, _
  | .inr (.inr (.inr (.inr ()))), _ => fun a => a
  | .inl ⟨.inr (.inr (.inl o)), _⟩, _ => fun a => symOut ℓ Pt o a
  | .inl ⟨.inr (.inr (.inr (.inl o))), _⟩, _ => fun a => spqrOut ℓ Pt o a
  | .inl ⟨.inr (.inr (.inr (.inr o))), _⟩, x => fun a => pqxdhRawDec ℓ Pt o x a
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr (.inl r)), x => fun a => primRest8Dec ℓ Pt r x a
  | .inr (.inr (.inr (.inl o))), _ => fun a => grpOut ℓ Pt o a

/-- Answer push-forward on `E2EPT`. -/
@[expose] def e2eAnsFwd : (g : E2EPT ℓ Pt W MP I) →
    (x : ((e2eIface ℓ Pt W MP I).dom (ptag g)).denote) →
    ((e2eIface ℓ Pt W MP I).cod (ptag g)).denote → (MPrimG ℓ Pt) (e2eToP ℓ Pt W MP I g x)
  | .inl ⟨.inl (.inl _), h⟩, _ => nomatch h
  | .inl ⟨.inl (.inr .decEncCheck), _⟩, _ | .inl ⟨.inl (.inr .checkRatchetKeyOnCurve), _⟩, _
  | .inl ⟨.inr (.inl (.inl .ptEncPk)), _⟩, _ | .inl ⟨.inr (.inl (.inr .ptDecPk)), _⟩, _
  | .inr (.inr (.inr (.inr ()))), _ => fun a => a
  | .inl ⟨.inr (.inr (.inl o)), _⟩, _ => fun a => symOutInv ℓ Pt o a
  | .inl ⟨.inr (.inr (.inr (.inl o))), _⟩, _ => fun a => spqrOutInv ℓ Pt o a
  | .inl ⟨.inr (.inr (.inr (.inr o))), _⟩, x => fun a => pqxdhRawEnc ℓ Pt o x a
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr (.inl r)), x => fun a => primRest8Enc ℓ Pt r x a
  | .inr (.inr (.inr (.inl o))), _ => fun a => grpOutInv ℓ Pt o a

set_option hygiene false in
local macro "e2e_split" : tactic =>
  `(tactic| rintro (⟨(_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | o | (o | o)), h⟩ | ⟨s, h⟩ | (r | o | ⟨⟩)))

/-- **E2E primitive bijection** onto `MPrimG ℓ Pt = primSpec + sessPrimSpec ℓ Pt`. -/
@[expose] def e2ePrimBij :
    PrimBij (MPrimG ℓ Pt) I (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) where
  toP := e2eToP ℓ Pt W MP I
  enc_eq := by e2e_split <;> intro x; all_goals first | rfl | nomatch h
  ofP := e2eOfP ℓ Pt W MP I
  ofP_toP := by e2e_split <;> intro x; mprimg_ofP_toP
  toP_ofP := by mprimg_toP_ofP
  ansBack := e2eAnsBack ℓ Pt W MP I
  dec_heq := by e2e_split <;> intro x; all_goals first | exact HEq.rfl | nomatch h
  ansFwd := e2eAnsFwd ℓ Pt W MP I
  back_fwd := by e2e_split <;> intro x b; mprimg_back_fwd
  fwd_back := by e2e_split <;> intro x a; mprimg_fwd_back

/-- **E2E wire bijection**: any `WireBij W I` lifts to `WireBij (MPrimG ℓ Pt + W) (e2eIface … I)`. -/
@[expose] def e2eWireBij (hI : WireBij W I) :
    WireBij (MPrimG ℓ Pt + W) (e2eIface ℓ Pt W MP I) :=
  WireBij.lift (e2ePrimBij ℓ Pt W MP I) hI

end E2EBij

/-! ## 6. Concrete `PrimBij` and `WireBij` for SC6 CLI Adapter (`modelAdapterTbl` + `adapterRest`) -/

section AdapterBij

variable (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
  (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))

/-- Unused `MPrimG` tags for `modelAdapterTbl`: all 19 `PrimQuery`s plus all non-`curve`
`SessPrimQuery`s (`ptEnc`/`ptDec`, `sym`, `grp`, `spqr`, `samplePt`). -/
abbrev adapterRest : RestQ (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) :=
  RestQ.sum (RestQ.sum (pqxdhRest11 ℓ Pt W) (primRest8 ℓ Pt W))
    (RestQ.sum (ptCodecRestM ℓ Pt W)
      (RestQ.sum (symRestM ℓ Pt W)
        (RestQ.sum (grpRestM ℓ Pt W) (RestQ.sum (spqrRestM ℓ Pt W) (sampRestM ℓ Pt W)))))

/-- Lifted CLI adapter interface over `unifSpec + (MPrimG ℓ Pt + W)`. -/
abbrev adapterIface : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) :=
  liftIface (MPrimG ℓ Pt) I (modelAdapterTbl W MP) (noStbl I) (adapterRest ℓ Pt W)

/-- Primitive tags of `adapterIface`. -/
abbrev AdapterPT : Type := PrimTag I (modelAdapterTbl W MP) (noStbl I) (adapterRest ℓ Pt W)

/-- Forward map `AdapterPT → PrimQuery ⊕ SessPrimQuery ℓ Pt`. -/
@[expose] def adapterToP : (g : AdapterPT ℓ Pt W MP I) →
    ((adapterIface ℓ Pt W MP I).dom (ptag g)).denote → PrimQuery ⊕ SessPrimQuery ℓ Pt
  | .inl ⟨.inl _, h⟩, _ => nomatch h
  | .inl ⟨.inr .decEncCheck, _⟩, x => .inr ⟨.curve .decEncCheck, x⟩
  | .inl ⟨.inr .checkRatchetKeyOnCurve, _⟩, x => .inr ⟨.curve .checkRatchetKeyOnCurve, x⟩
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr (.inl (.inl o))), x => .inl (pqxdhQ ℓ Pt o x)
  | .inr (.inr (.inl (.inr r))), x => .inl (primRest8Q ℓ Pt r x)
  | .inr (.inr (.inr (.inl true))), x => .inr ⟨.ptEnc, x⟩
  | .inr (.inr (.inr (.inl false))), x => .inr ⟨.ptDec, x⟩
  | .inr (.inr (.inr (.inr (.inl o)))), x => .inr ⟨.sym o, symIn ℓ Pt o x⟩
  | .inr (.inr (.inr (.inr (.inr (.inl o))))), x => .inr ⟨.grp o, grpIn ℓ Pt o x⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl o)))))), x => .inr ⟨.spqr o, spqrIn ℓ Pt o x⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))), _ => .inr ⟨.samplePt, ()⟩

/-- Inverse map `PrimQuery ⊕ SessPrimQuery ℓ Pt → AdapterPT`. -/
@[expose] def adapterOfP : PrimQuery ⊕ SessPrimQuery ℓ Pt → Σ g : AdapterPT ℓ Pt W MP I,
    ((adapterIface ℓ Pt W MP I).dom (ptag g)).denote
  | .inl p => match splitPrimQuery ℓ Pt p with
    | .inl ⟨o, x⟩ => ⟨.inr (.inr (.inl (.inl o))), x⟩
    | .inr ⟨r, x⟩ => ⟨.inr (.inr (.inl (.inr r))), x⟩
  | .inr ⟨.sym o, x⟩ => ⟨.inr (.inr (.inr (.inr (.inl o)))), symInv ℓ Pt o x⟩
  | .inr ⟨.grp o, x⟩ => ⟨.inr (.inr (.inr (.inr (.inr (.inl o))))), grpInv ℓ Pt o x⟩
  | .inr ⟨.spqr o, x⟩ => ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl o)))))), spqrInv ℓ Pt o x⟩
  | .inr ⟨.ptEnc, x⟩ => ⟨.inr (.inr (.inr (.inl true))), x⟩
  | .inr ⟨.ptDec, x⟩ => ⟨.inr (.inr (.inr (.inl false))), x⟩
  | .inr ⟨.curve .decEncCheck, x⟩ => ⟨.inl ⟨.inr .decEncCheck, rfl⟩, x⟩
  | .inr ⟨.curve .checkRatchetKeyOnCurve, x⟩ =>
    ⟨.inl ⟨.inr .checkRatchetKeyOnCurve, rfl⟩, x⟩
  | .inr ⟨.samplePt, _⟩ => ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))), ()⟩

/-- Answer pull-back on `AdapterPT`. -/
@[expose] def adapterAnsBack : (g : AdapterPT ℓ Pt W MP I) →
    (x : ((adapterIface ℓ Pt W MP I).dom (ptag g)).denote) →
    (MPrimG ℓ Pt) (adapterToP ℓ Pt W MP I g x) → ((adapterIface ℓ Pt W MP I).cod (ptag g)).denote
  | .inl ⟨.inl _, h⟩, _ => nomatch h
  | .inl ⟨.inr .decEncCheck, _⟩, _ | .inl ⟨.inr .checkRatchetKeyOnCurve, _⟩, _
  | .inr (.inr (.inr (.inl true))), _ | .inr (.inr (.inr (.inl false))), _
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))), _ => fun a => a
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr (.inl (.inl o))), x => fun a => pqxdhRawDec ℓ Pt o x a
  | .inr (.inr (.inl (.inr r))), x => fun a => primRest8Dec ℓ Pt r x a
  | .inr (.inr (.inr (.inr (.inl o)))), _ => fun a => symOut ℓ Pt o a
  | .inr (.inr (.inr (.inr (.inr (.inl o))))), _ => fun a => grpOut ℓ Pt o a
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl o)))))), _ => fun a => spqrOut ℓ Pt o a

/-- Answer push-forward on `AdapterPT`. -/
@[expose] def adapterAnsFwd : (g : AdapterPT ℓ Pt W MP I) →
    (x : ((adapterIface ℓ Pt W MP I).dom (ptag g)).denote) →
    ((adapterIface ℓ Pt W MP I).cod (ptag g)).denote → (MPrimG ℓ Pt) (adapterToP ℓ Pt W MP I g x)
  | .inl ⟨.inl _, h⟩, _ => nomatch h
  | .inl ⟨.inr .decEncCheck, _⟩, _ | .inl ⟨.inr .checkRatchetKeyOnCurve, _⟩, _
  | .inr (.inr (.inr (.inl true))), _ | .inr (.inr (.inr (.inl false))), _
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))), _ => fun a => a
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr (.inl (.inl o))), x => fun a => pqxdhRawEnc ℓ Pt o x a
  | .inr (.inr (.inl (.inr r))), x => fun a => primRest8Enc ℓ Pt r x a
  | .inr (.inr (.inr (.inr (.inl o)))), _ => fun a => symOutInv ℓ Pt o a
  | .inr (.inr (.inr (.inr (.inr (.inl o))))), _ => fun a => grpOutInv ℓ Pt o a
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl o)))))), _ => fun a => spqrOutInv ℓ Pt o a

set_option hygiene false in
local macro "adapter_split" : tactic =>
  `(tactic| rintro (⟨_ | (_ | _), h⟩ | ⟨s, h⟩ | ((o | r) | (_ | _) | o | o | o | ⟨⟩)))

/-- **CLI adapter primitive bijection** onto `MPrimG ℓ Pt = primSpec + sessPrimSpec ℓ Pt`. -/
@[expose] def adapterPrimBij :
    PrimBij (MPrimG ℓ Pt) I (modelAdapterTbl W MP) (noStbl I) (adapterRest ℓ Pt W) where
  toP := adapterToP ℓ Pt W MP I
  enc_eq := by adapter_split <;> intro x; all_goals first | rfl | nomatch h
  ofP := adapterOfP ℓ Pt W MP I
  ofP_toP := by adapter_split <;> intro x; mprimg_ofP_toP
  toP_ofP := by mprimg_toP_ofP
  ansBack := adapterAnsBack ℓ Pt W MP I
  dec_heq := by adapter_split <;> intro x; all_goals first | exact HEq.rfl | nomatch h
  ansFwd := adapterAnsFwd ℓ Pt W MP I
  back_fwd := by adapter_split <;> intro x b; mprimg_back_fwd
  fwd_back := by adapter_split <;> intro x a; mprimg_fwd_back

/-- **CLI adapter wire bijection**: any `WireBij W I` lifts to
`WireBij (MPrimG ℓ Pt + W) (adapterIface … I)`. -/
@[expose] def adapterWireBij (hI : WireBij W I) :
    WireBij (MPrimG ℓ Pt + W) (adapterIface ℓ Pt W MP I) :=
  WireBij.lift (adapterPrimBij ℓ Pt W MP I) hI

end AdapterBij

end Computational.Proofs.ReductionDsl.OpQueryE2EBij
