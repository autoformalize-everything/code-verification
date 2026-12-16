/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro appears in exported signature
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import aeadDecExpr/fsRecvExpr helpers, optPtBitsLe, and SessOK appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import ProofLib.Solvers

/-!
# Parametric `liftReE` `SessOK` Certificates for `aeadDecExpr` & `fsRecvExpr` (`Fig8CkaFsRecvLift`)

**Not trusted.** Completes the parametric `ckaOpMacro` `SessOK` suite started in
`Fig8CkaOpLift.lean` by certifying `aeadDecExpr`, `fsRecvExpr B0 B`, and asymmetric
`eqEExpr`/`eqMExpr` over arbitrary target interface `I`, answer predicate `A`, and weight table `Wd`.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSymOp B BV128 BV256 Comp Env Expr
  IdKey Iface Ops PK PlainT PtT Sig Ty U8 U32 U64 Var atomicFig8Ops atomicSessionOps atomicSig
  ckaStT fig8HdrT fsRecvStT fsSendStT lctT lpubT signalHdrT signalParsedT toLEBytes wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift

open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr appAux chainGenExpr fsRecvExpr
  lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr pkLitExpr toLEBytes8_length unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_findB liftReE_foldrB liftReE_fst liftReE_ite
  liftReE_letE liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree
  liftReE_ite_u liftReE_op_atomicPure liftReE_op_sym liftReE_pair liftReE_snd liftReE_some
  liftReE_sub liftReE_take liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bytesAppend8_sessOK chainGenExpr_sessOK
  deriveMsgKeys_sessOK fits_opIo_small fits_small_w fits_u32OfNat_ioW lPubOfExpr_sessOK
  liftReE_appAux optPtBitsLe optPtPred ptEncTag pureOpSite signalMsgParsePad0_sessOK
  srkExpr_sessOK srkExpr_sessOK_gen symTag unitsPowExpr_sessOK valFitsW_bv128 valFitsW_bv256
  valFitsW_bytes_of_le valFitsW_opt_plain valFitsW_pk valFitsW_u32 valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_foldrB_notQFree_len)

/-- Pointwise environment-splitting rule for `SessOK`: allows the proof of a bound `B` to fix the
concrete runtime environment `ρ₀` and combine query bounds under a single joint conservation
inequality (e.g. `ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8`). -/
theorem sessOK_by_env {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {W : OracleSpec ι}
    {I : Iface S W} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀ : Env Γ, P ρ₀ → SessOK w enc A Wd (fun ρ => P ρ ∧ ρ = ρ₀) cm Q B) :
    SessOK w enc A Wd P cm Q B :=
  ⟨fun ρ hP hρ => (h ρ hP).fits ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).post ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).dyn ρ ⟨hP, rfl⟩ hρ⟩

private theorem bytesEq_ioW_fits {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {sLen₁ sLen₂ : ℕ}
    (hIo : Fits w (opFitsK * w * (1 + ((sLen₁ + 31) / 32 + 1) + ((sLen₂ + 31) / 32 + 1) + 2)))
    {x y : List (BitVec 8)} (hx : x.length ≤ sLen₁) (hy : y.length ≤ sLen₂) :
    Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
      (Sum.inl (Sum.inl (.bytesEq 32 32))) (x, y) + 1)) := by
  refine lt_of_le_of_lt ?_ hIo
  change opFitsK * w *
    ((1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1)) + 1 + 1) ≤ _
  clear * - hx hy; bound_solve

section FsRecv

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem qFreeE
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork
        (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ B) :
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B :=
  liftReE_of_qFree e hq hfits hpost hdyn

/-- Parametric core **`aeadDecExpr`** certificate (arbitrary `PtPre` & `IdxPre`) using
`sessOK_by_env` so that inside the `signalMsgParse` `some` branch the dynamic costs of
`signalMsgVerifyMac`, `bytesEq (pq, pub.pq)`, `optBytesEq (ad?, pub.ad?)`, and `aes256CbcDec` are
summed **jointly** via `signalMsgParse_eval_sum_le`. -/
theorem aeadDecExpr_core (hw : 64 ≤ w)
    {PtPre : Pt → Prop} {IdxPre : ℕ → Prop} {wLen pqCap adCap : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoPqEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((pqCap + 31) / 32 + 1) + 1 + 1)))
    (hIoAdEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((adCap + 31) / 32 + 1) + 1 + 1)))
    {bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, PtPre p → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ i : ℕ, Fits w (i - 1) → IdxPre i →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) (i - 1) ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ pqCap → optBytesLen adPub? ≤ adCap →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT),
          .prod IdKey IdKey] =>
        let (_, (((i, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
        ser.length ≤ wLen ∧ IdxPre i ∧ optPtPred PtPre T? ∧
        pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (aeadDecExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True)
      (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
        bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
        2 * bU32Eq + bU32OfNat + bJoint) := by
  dsimp only [aeadDecExpr, opSym, opPure]
  let argT : Ty (atomicSig ℓ Pt) :=
    .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let P0 : Env [argT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (_, (((i, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
    ser.length ≤ wLen ∧ IdxPre i ∧ optPtPred PtPre T? ∧
    pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap
  let P0t : Env [argT, .prod IdKey IdKey] → Prop := fun ρ => P0 ρ ∧ True
  let P1 : Env (signalParsedT :: [argT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0t (envTl ρ') ∧
    ((envHd ρ').2.1.length + (envHd ρ').2.2.1.length +
      optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.1.1.length + 8)
  have hcond := qFreeE A Wd (P := P0) (Q := fun _ _ => True) (B := bBvEq)
    (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .bv256Eq))
      (.pair (.snd (.snd (.snd (.var .zero))))
        (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))) rfl
    (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩)
    (fun _ _ _ => trivial)
    (fun ρ _ _ => by
      rcases ρ with _ | ⟨_, _⟩
      change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) _ ≤ bBvEq
      rw [Nat.zero_add]; exact hBvEq _)
  have hser0 : SessOK w (aEnc ℓ Pt) A Wd P0t
      (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.fst (.snd (.snd (.var .zero))))))
      (fun ρ s => s = (envHd ρ).2.2.1.1 ∧ s.length ≤ wLen) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, _, ⟨⟨_, _⟩, _⟩⟩, _⟩; exact ⟨rfl, hP.1.1⟩)
      (fun _ _ _ => le_rfl)
  have hparse := signalMsgParsePad0_sessOK hw hWLenFit hIoApp hIoParse hser0 hLit8 hApp0 hParse
  have hv1 := liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P1
    (.succ .zero : Var (signalParsedT :: [argT, .prod IdKey IdKey]) argT)
  have hmMks := deriveMsgKeys_sessOK hw (liftReE_fst hv1)
    (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_snd hv1))))))
    hU32Lit hDerive
  let Binner : ℕ := bU64Le + bAppTag + bU8Eq + bU8Lit + bPkEq +
    max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint
  have hinner : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ'' : Env (mksT :: signalParsedT :: [argT, .prod IdKey IdKey]) => P1 (envTl ρ'') ∧ True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (.ite (.and
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inr (Sum.inr .signalMsgVerifyMac)))
            (.pair (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .bytesAppend8))
              (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
                (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u64LeBytes))
                  (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
              (.pair (.snd (.snd (.snd (.var (.succ .zero)))))
                (.pair (.fst (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                  (.var (.succ (.succ (.succ .zero))))
                  (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                  (.pair (.snd (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                    (.var (.succ (.succ (.succ .zero))))
                    (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                    (.fst (.snd (.var .zero))))))))
          (.and (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u8Eq))
            (.pair (.fst (.fst (.var (.succ .zero))))
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.u8Lit currentVersion))) .unit)))
          (.and (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .pkEq))
            (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
              (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey) (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))))
          (.and (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
            (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32OfNat))
                (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1)))))
          (.and (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
            (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
              (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
          (.and (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.bytesEq 32 32)))
            (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
              (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
          (optBytesEqExpr ℓ Pt C Dh encPt encT lam
            (.snd (.snd (.snd (.var (.succ .zero)))))
            (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))))))))
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inr (Sum.inr .aes256CbcDec)))
          (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero)))))))
        .none))
      (fun _ _ => True) Binner := by
    refine sessOK_by_env fun ρ₀ hρ₀ => ?_
    rcases ρ₀ with _ | ⟨⟨encKey, macKey, iv, u0⟩, _ | ⟨⟨hdr, ct, pqP, adP?⟩,
      _ | ⟨⟨seed, ⟨⟨⟨i, t, T?⟩, ⟨pn, pqPub, aSalt, adPub?⟩⟩, ⟨⟨ser, tag⟩, cSalt⟩⟩⟩,
        _ | ⟨⟨idA, idB⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
    let idsPair := if t % 2 = 1 then (idA, idB) else (idB, idA)
    let idS := idsPair.1; let idR := idsPair.2
    let P2 : Env (mksT :: signalParsedT :: [argT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
      (P1 (envTl ρ'') ∧ True) ∧
        ρ'' = .cons (encKey, macKey, iv, u0) (.cons (hdr, ct, pqP, adP?)
          (.cons (seed, (((i, (t, T?)), (pn, pqPub, aSalt, adPub?)), ((ser, tag), cSalt)))
            (.cons (idA, idB) .nil)))
    have hserLe : ser.length ≤ wLen := hρ₀.1.1.1.1
    have hsumLe : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 := hρ₀.1.2
    have hpqPubLe : pqPub.length ≤ pqCap := hρ₀.1.1.1.2.2.2.1
    have hadPubLe : optBytesLen adPub? ≤ adCap := hρ₀.1.1.1.2.2.2.2
    let wMac := Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
      (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey))))
    let wPq := Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub)
    let wAd := Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)
    let wDec := Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct))
    have hJt : wMac + wPq + wAd + wDec ≤ bJoint :=
      hJoint ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hserLe hsumLe hpqPubLe hadPubLe
    have hu64 := qFreeE A Wd (P := P2) (B := bU64Le)
      (Q := fun _ (bs : List (BitVec 8)) => bs = toLEBytes 8 tag ∧ bs.length = 8)
      (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u64LeBytes))
        (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))) rfl
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        exact ⟨trivial,
          valFitsW_bytes_of_le (M := 8) (fits_small_w hw (by norm_num))
            (by change (toLEBytes 8 tag).length ≤ 8; rw [toLEBytes8_length]),
          fits_opIo_small hw (by change 1 + ((toLEBytes 8 tag).length + 31) / 32 + 1 ≤ 10000; rw [toLEBytes8_length]; decide)⟩)
      (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; exact ⟨rfl, toLEBytes8_length tag⟩)
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le
        have := hU64Le tag; omega)
    have hser2 : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
        (fun _ bs => bs = ser ∧ bs.length ≤ wLen) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; exact ⟨rfl, hserLe⟩) (fun _ _ _ => le_rfl)
    have hfullWire := bytesAppend8_sessOK hWLenFit hIoApp hser2 hu64 (fun _ _ _ => hAppTag ser tag hserLe)
    have hids := qFreeE A Wd (P := P2) (Q := fun _ p => p = idsPair) (B := 0)
      (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
        (.var (.succ (.succ (.succ .zero))))
        (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))) rfl
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        refine ⟨⟨⟨fits_small_w hw (by norm_num), trivial⟩, fits_small_w hw (by norm_num)⟩, ?_⟩
        by_cases he : t % 2 = 1 <;>
          (change (if decide (t % 2 = 1) = true then True else True ∧ True); simp [he]))
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        change (if decide (t % 2 = 1) = true then (idA, idB) else (idB, idA)) = idsPair
        by_cases he : t % 2 = 1 <;> simp [idsPair, he]) (fun _ _ _ => le_rfl)
    have hmk : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.snd (.var .zero)))) (fun _ k => k = macKey) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hadP : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd (.var (.succ .zero)))))) (fun _ a => a = adP?) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hmacOk := liftReE_op_sym .signalMsgVerifyMac
      (liftReE_pair hfullWire (liftReE_pair hadP (liftReE_pair (liftReE_fst hids) (liftReE_pair (liftReE_snd hids) hmk))))
      (Bq := wMac) (Q := fun _ _ => True)
      (fun _ x _ hx _ => by
        obtain ⟨h1, h2, ⟨_, hp1, h3⟩, ⟨_, hp2, h4⟩, h5⟩ := hx
        have : x = (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) :=
          Prod.ext h1.1 (Prod.ext h2 (Prod.ext (h3.trans (congrArg Prod.fst hp1))
            (Prod.ext (h4.trans (congrArg Prod.snd hp2)) h5)))
        rw [this]) (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    have hsrk := srkExpr_sessOK_gen hw _
      (qFreeE A Wd (P := P2) (Q := fun _ op => optPtPred PtPre op) (B := 0)
        (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))) rfl
        (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; exact hρ₀.1.1.1.2.2.1) (fun _ _ _ => le_rfl))
      hPkLit hPkOf hPtEnc
    have hu8Eq := qFreeE A Wd (P := P2) (Q := fun _ _ => True) (B := bU8Lit + bU8Eq)
      (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u8Eq))
        (.pair (.fst (.fst (.var (.succ .zero))))
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.u8Lit currentVersion))) .unit))) rfl
      (fun _ _ _ => ⟨⟨trivial, ⟨trivial, valFitsW_u8 hw currentVersion, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000)⟩⟩,
        trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial)
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        change (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) ())) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) (hdr.1, currentVersion) ≤ _
        have := hU8Eq (hdr.1, currentVersion); omega)
    have hpkEq := liftReE_op_atomicPure .pkEq
      (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_fst
        (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2 (.succ .zero))))) hsrk)
      (Q := fun _ _ => True) (Bo := bPkEq)
      (fun _ p _ _ _ => ⟨trivial, fits_opIo_small hw (by decide : 5 + 1 ≤ 10000), hPkEq p, trivial⟩)
    have hu32Eq1 := qFreeE A Wd (P := P2) (Q := fun _ _ => True) (B := bU32OfNat + bU32Eq)
      (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
        (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32OfNat))
            (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1))))) rfl
      (fun _ hP hfit => by
        rcases hP with ⟨_, rfl⟩
        have hiFit : Fits w (i - 1) := lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1
        exact ⟨⟨trivial, ⟨⟨trivial, fits_small_w hw (by norm_num)⟩, valFitsW_u32 hw _, fits_u32OfNat_ioW hw hiFit⟩⟩,
          trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial)
      (fun _ hP hfit => by
        rcases hP with ⟨_, rfl⟩
        have hiFit : Fits w (i - 1) := lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1
        change (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) (i - 1))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) _ ≤ _
        exact Nat.add_le_add (by rw [Nat.zero_add, Nat.zero_add]; exact hU32OfNat i hiFit hρ₀.1.1.1.2.1) (hU32Eq _))
    have hu32Eq2 := qFreeE A Wd (P := P2) (Q := fun _ _ => True) (B := bU32Eq)
      (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
        (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
          (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))) rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial)
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) (hdr.2.2.2, pn) ≤ _
        have := hU32Eq (hdr.2.2.2, pn); omega)
    have hpqEq := qFreeE A Wd (P := P2) (Q := fun _ _ => True) (B := wPq)
      (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.bytesEq 32 32)))
        (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
          (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))) rfl
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        exact ⟨⟨trivial, trivial⟩, trivial, bytesEq_ioW_fits hIoPqEq (by change pqP.length ≤ wLen + 8; omega) hpqPubLe⟩)
      (fun _ _ _ => trivial)
      (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; change 0 + wPq ≤ wPq; omega)
    have hadEq := qFreeE A Wd (P := P2) (Q := fun _ _ => True) (B := wAd)
      (optBytesEqExpr ℓ Pt C Dh encPt encT lam
        (.snd (.snd (.snd (.var (.succ .zero)))))
        (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))) rfl
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        cases adP? with
        | none => cases adPub? <;> exact ⟨trivial, trivial, trivial⟩
        | some a =>
            cases adPub? with
            | none => exact ⟨trivial, trivial, trivial⟩
            | some b =>
                have ha : a.length ≤ wLen + 8 := by simp [optBytesLen] at hsumLe; omega
                have hb : b.length ≤ adCap := by simp [optBytesLen] at hadPubLe; exact hadPubLe
                exact ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, bytesEq_ioW_fits hIoAdEq ha hb⟩⟩)
      (fun _ _ _ => trivial)
      (fun _ hP _ => by
        rcases hP with ⟨_, rfl⟩
        cases adP? with
        | none => cases adPub? <;> exact Nat.zero_le _
        | some a =>
            cases adPub? with
            | none => exact Nat.zero_le _
            | some b =>
                change 0 + (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b))) ≤ _
                simp only [Nat.zero_add]; exact le_rfl)
    have hguard := liftReE_and hmacOk (liftReE_and hu8Eq (liftReE_and hpkEq (liftReE_and hu32Eq1
      (liftReE_and hu32Eq2 (liftReE_and hpqEq hadEq)))))
    have hdec := liftReE_op_sym .aes256CbcDec
      (qFreeE A Wd (P := P2) (Q := fun _ x => x = (encKey, (iv, ct))) (B := 0)
        (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero))))))
        rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl))
      (Bq := wDec) (Q := fun _ _ => True) (fun _ _ _ hx _ => by rw [hx])
      (fun _ _ om _ _ _ _ => ⟨valFitsW_opt_plain hℓ om, trivial⟩)
    exact (liftReE_ite_u (hguard.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (hdec.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_none (t := PlainT) P2).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [Binner]; omega)
  have hcase := liftReE_caseOpt
    (Qa := fun (ρ : Env [argT, .prod IdKey IdKey]) (x : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      x.2.1.length + x.2.2.1.length + optBytesLen x.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8)
    hparse (fun _ x _ hx => by rcases x with ⟨hdr, ct, pq, ad?⟩; exact hx hdr ct pq ad? rfl)
    ((liftReE_none (t := PlainT) _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))
    (liftReE_letE (Qb := fun _ _ => True) hmMks hinner)
  exact (liftReE_ite_u hcond
    (hcase.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_none (t := PlainT) P0).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Parametric core **`fsRecvExpr B0 B`** certificate (arbitrary `PtPre` & `IdxPre`), outputting
exact skipped-key index provenance (`p ∈ sk ∨ p.1 < idx`) and index monotonicity (`i' ≤ idx`). -/
theorem fsRecvExpr_core (hw : 64 ≤ w) (B0 B : ℕ) (hB : Fits w B)
    {PtPre : Pt → Prop} {IdxPre : ℕ → Prop} {wLen : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
    {bLitC bLitM bHmac bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, PtPre p → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ i : ℕ, Fits w (i - 1) → IdxPre i →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) (i - 1) ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ wLen + 8 → optBytesLen adPub? ≤ wLen + 8 →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (idx, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ IdxPre idx ∧ optPtPred PtPre hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ max (envHd ρ).1.2.1 (envHd ρ).2.2.1 ∧
        (∀ p ∈ rs'.2.2, p ∈ (envHd ρ).1.2.2 ∨ p.1 < (envHd ρ).2.2.1) ∧
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧ i' ≤ (envHd ρ).2.2.1 ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      ((bLit8 + bApp0 + bParse) +
        (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) +
        (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
          2 * bU32Eq + bU32OfNat + bJoint)) := by
  dsimp only [fsRecvExpr]
  let inT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)
  let P0 : Env [inT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (rs, hdr, (idx, wsc)) := envHd ρ
    Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
    wsc.1.1.length ≤ wLen ∧ IdxPre idx ∧ optPtPred PtPre hdr.2
  have hlpub := lPubOfExpr_sessOK (I := I) (A := A) (Wd := Wd) hw hWLenFit hIoApp hIoParse
    (.snd (.snd (.snd (.var .zero)))) (fun ρ => (envHd ρ).2.2.2)
    (liftReE_of_qFree (P := P0) _ rfl (fun _ _ _ => trivial)
      (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, _, _, _⟩, _⟩; exact ⟨rfl, hP.2.2.1⟩) (fun _ _ _ => le_rfl))
    hLit8 hApp0 hParse
  let P1 : Env (lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0 (envTl ρ') ∧
    (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.2.1.1.length + 8 ∧
    (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ wLen + 8
  have hfound := qFreeE A Wd (P := P1) (Q := fun _ _ => True) (B := 0)
    (.findB B0 (.snd (.snd (.fst (.var (.succ .zero)))))
      (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))) rfl
    (fun _ hP _ => ⟨lt_of_le_of_lt (Nat.le_add_right B0 maxForwardJumps) hP.1.2.1,
      trivial, fun _ _ => ⟨trivial, trivial⟩⟩)
    (fun _ _ _ => trivial)
    (fun _ _ _ => by
      dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork,
        Computational.Proofs.ReductionDsl.CostAlg.Work.loopX]
      simp)
  let postKey : Env (lpubT :: [inT, .prod IdKey IdKey]) →
      Option (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) → Prop :=
    fun ρ' res => ∀ mk rs', res = some (mk, rs') →
      rs'.2.1 ≤ max (envHd (envTl ρ')).1.2.1 (envHd (envTl ρ')).2.2.1 ∧
      (∀ p ∈ rs'.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 < (envHd (envTl ρ')).2.2.1) ∧
      rs'.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps
  let P2s : Env (.prod .nat BV256 :: lpubT :: [inT, .prod IdKey IdKey]) → Prop :=
    fun ρ'' => P1 (envTl ρ'') ∧ True
  have hfl : ∀ (k : ℕ) (xs : List (ℕ × BitVec 256)),
      let ys := xs.foldr (fun (e : ℕ × BitVec 256) (acc : List (ℕ × BitVec 256)) =>
        if decide (e.1 = k) = true then acc else e :: acc) []
      ys.length ≤ xs.length ∧ ∀ p ∈ ys, p ∈ xs := by
    intro k xs; induction xs with
    | nil => exact ⟨le_rfl, fun _ h => h⟩
    | cons x xs ih =>
        dsimp only [List.foldr_cons]; by_cases h : x.1 = k
        · simp only [decide_eq_true h, ↓reduceIte, List.length_cons]
          exact ⟨le_trans ih.1 (Nat.le_succ _), fun p hp => List.mem_cons_of_mem x (ih.2 p hp)⟩
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact ⟨Nat.add_le_add_right ih.1 1, fun p hp =>
            (List.mem_cons.mp hp).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem x ∘ ih.2 p)⟩
  have hfilt := qFreeE A Wd (P := P2s) (B := 0)
    (Q := fun ρ'' (ys : List (ℕ × BitVec 256)) =>
      ys.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length ∧
      ∀ p ∈ ys, p ∈ (envHd (envTl (envTl ρ''))).1.2.2)
    (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil
      (.ite (.eqN (.fst (.var .zero))
          (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
        (.var (.succ .zero)) (.cons (.var .zero) (.var (.succ .zero))))) rfl
    (fun ρ'' hP _ => by
      have hB0MFJ : Fits w (B0 + maxForwardJumps) := hP.1.1.2.1
      have hB01 : Fits w (B0 + 1) := lt_of_le_of_lt (by unfold maxForwardJumps; omega) hB0MFJ
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
      refine ⟨lt_of_le_of_lt (Nat.le_add_right B0 maxForwardJumps) hB0MFJ, trivial, trivial,
        fun j x _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
      by_cases h : x.1 = idx
      · change (if decide (x.1 = idx) = true then True else _); simp [h]
      · change (if decide (x.1 = idx) = true then True else True ∧ True ∧ Fits w (_ + 1))
        simp only [decide_eq_true_eq, h, ↓reduceIte]
        have hsub : ((sk.take B0).drop (j + 1)).length ≤ B0 := by rw [List.length_drop, List.length_take]; omega
        exact ⟨trivial, trivial, lt_of_le_of_lt
          (Nat.add_le_add_right (le_trans (hfl idx _).1 hsub) 1) hB01⟩)
    (fun ρ'' _ _ => by
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
      have h1 := hfl idx (sk.take B0)
      exact ⟨by rw [List.length_take] at h1; exact h1.1, fun p hp => List.mem_of_mem_take (h1.2 p hp)⟩)
    (fun ρ'' _ _ => by
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
      simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Expr.eval, Env.get,
        Nat.zero_add, Nat.add_zero]
      have hz0 : ∀ (l acc : List (ℕ × BitVec 256)),
          Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
            (fun (e : ℕ × BitVec 256) (a : List (ℕ × BitVec 256)) =>
              if decide (e.1 = idx) = true then a else e :: a) (fun _ _ => max (0 : ℕ) 0) l acc = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ _ ih =>
            intro _; simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, max_self, Nat.zero_add]
            exact ih _
      exact le_of_eq (hz0 (sk.take B0) []))
  have hsomeFound := (liftReE_some (liftReE_pair
    (liftReE_snd (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2s .zero))
    (liftReE_pair
      (liftReE_fst (liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2s (.succ (.succ .zero)))))
      (liftReE_pair
        (qFreeE A Wd (P := P2s) (Q := fun ρ'' l => l = (envHd (envTl (envTl ρ''))).1.2.1) (B := 0)
          (.fst (.snd (.fst (.var (.succ (.succ .zero)))))) rfl (fun _ _ _ => trivial)
          (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl) (fun _ _ _ => le_rfl))
        hfilt)))).conseq (Q' := fun ρ'' res => postKey (envTl ρ'') res) (fun _ h => h)
    (fun ρ'' _ _ ⟨_, hx, hsome⟩ mk rs' hEq => by
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _, idx, _⟩, _⟩⟩⟩
      have h1 : _ = (mk, rs') := Option.some.inj (hsome.symm.trans hEq); subst h1
      exact ⟨le_trans (le_of_eq hx.2.2.1) (Nat.le_max_left last idx), fun p hp => Or.inl (hx.2.2.2.2 p hp),
        le_trans (le_of_eq hx.2.2.1) (le_trans (Nat.le_add_right _ maxForwardJumps) (Nat.le_succ _)),
        le_trans hx.2.2.2.1 (Nat.le_add_right _ _)⟩) (by omega : 0 + (0 + (0 + 0)) ≤ (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac))
  have hMFJ : Fits w maxForwardJumps := fits_small_w hw (by norm_num [maxForwardJumps])
  let P1c : Env (lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P1 ρ' ∧ (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧
    ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)
  have hcond1 := qFreeE A Wd (P := fun ρ' => P1 ρ' ∧ True) (B := 0)
    (Q := fun ρ' b => b = true → (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧
      ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1))
    (.and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
      (.not (.lt (.nat maxForwardJumps)
        (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))))) rfl
    (fun _ _ _ => ⟨⟨trivial, trivial⟩, hMFJ, ⟨⟨trivial, trivial⟩, fits_small_w hw (by norm_num)⟩⟩)
    (fun ρ' _ _ hb => by
      rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _, idx, _⟩, _⟩⟩
      change (decide (last < idx) && !decide (maxForwardJumps < idx - last - 1)) = true at hb
      simpa [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] using hb)
    (fun _ _ _ => le_rfl)
  let Inv : Env (lpubT :: [inT, .prod IdKey IdKey]) → ℕ → (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun ρ' j st => st.2.1 = (envHd (envTl ρ')).1.2.1 + j ∧
      st.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + j ∧
      ∀ p ∈ st.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 ≤ (envHd (envTl ρ')).1.2.1 + j
  have hskipFold : SessOK w (aEnc ℓ Pt) A Wd P1c
      (liftReE C K Dh encPt encT decT lam I hw0
        (.foldrB maxForwardJumps
          (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
            (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
          (.pair (.fst (.fst (.var (.succ .zero))))
            (.pair (.fst (.snd (.fst (.var (.succ .zero))))) (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
            (.pair (.fst (.var .zero))
              (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero)))))))))))
      (fun ρ' st => st.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps ∧
        ∀ p ∈ st.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 < (envHd (envTl ρ')).2.2.1)
      (maxForwardJumps * (bLitC + bLitM + 2 * bHmac)) := by
    have hl := (liftReE_take
      (qFreeE A Wd (P := P1c) (B := 0)
        (Q := fun ρ' n => n = (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)
        (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1)) rfl
        (fun _ _ _ => ⟨⟨trivial, trivial⟩, fits_small_w hw (by norm_num)⟩)
        (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl) (fun _ _ _ => le_rfl))
      (unitsPowExpr_sessOK (I := I) (A := A) (Wd := Wd) (P := P1c) 15 (fits_small_w hw (by norm_num)))).conseq
      (Q' := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey])) (xs : List Unit) =>
        min maxForwardJumps xs.length ≤ (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1 ∧
        ∀ x ∈ xs.take maxForwardJumps, True)
      (fun _ h => h)
      (fun _ _ _ ⟨_, _, hn, _, hxs⟩ => ⟨by
        rw [hxs, hn, List.length_take]
        exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _),
        fun _ _ => trivial⟩) (B' := 0) (by omega)
    have hz := qFreeE A Wd (P := P1c) (Q := fun ρ' st => Inv ρ' 0 st) (B := 0)
      (.pair (.fst (.fst (.var (.succ .zero))))
        (.pair (.fst (.snd (.fst (.var (.succ .zero))))) (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero)))))))) rfl
      (fun _ hP _ => ⟨trivial, trivial, lt_of_le_of_lt (Nat.le_add_right B0 maxForwardJumps) hP.1.1.2.1, trivial⟩)
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩
        exact ⟨rfl, by change (sk.take B0).length ≤ min B0 sk.length + 0; rw [List.length_take, Nat.add_zero],
          fun p hp => Or.inl (List.mem_of_mem_take hp)⟩)
      (fun _ _ _ => le_rfl)
    have hstep : ∀ j < maxForwardJumps, SessOK w (aEnc ℓ Pt) A Wd
        (fun ρ4 : Env (.unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) =>
          P1c (envTl (envTl ρ4)) ∧ True ∧ Inv (envTl (envTl ρ4)) j (envHd (envTl ρ4)))
        (liftReE C K Dh encPt encT decT lam I hw0
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
            (.pair (.fst (.var .zero))
              (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero))))))))))
        (fun ρ4 y => Inv (envTl (envTl ρ4)) (j + 1) y) (bLitC + bLitM + 2 * bHmac) := fun j hj => by
      let Ps : Env (.unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop :=
        fun ρ4 => P1c (envTl (envTl ρ4)) ∧ True ∧ Inv (envTl (envTl ρ4)) j (envHd (envTl ρ4))
      have hcg := chainGenExpr_sessOK hw (.fst (.var (.succ .zero)))
        ((liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) Ps (.succ .zero))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hLitC hLitM hHmac
      have hbody := qFreeE A Wd (P := fun ρ5 => Ps (envTl ρ5) ∧ True)
        (Q := fun ρ5 y => Inv (envTl (envTl (envTl ρ5))) (j + 1) y) (B := 0)
        (.pair (.fst (.var .zero))
          (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
            (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
              (.snd (.snd (.var (.succ (.succ .zero)))))))) rfl
        (fun ρ5 hP _ => by
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩⟩⟩⟩
          have h1Fit := fits_small_w hw (by norm_num : 1 < 2 ^ 64)
          have hst1 : stLast = last + j := hP.1.2.2.1
          have hst2 : stSk.length ≤ min B0 sk.length + j := hP.1.2.2.2.1
          have hlastFit : Fits w (stLast + 1) :=
            lt_of_le_of_lt (by rw [hst1]; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_lt hj) last) 1) hP.1.1.1.1.1
          have hlenFit : Fits w (stSk.length + 1) :=
            lt_of_le_of_lt (by have := Nat.min_le_left B0 sk.length; omega : stSk.length + 1 ≤ B0 + maxForwardJumps) hP.1.1.1.1.2.1
          exact ⟨trivial, ⟨trivial, h1Fit, hlastFit⟩, ⟨⟨trivial, h1Fit, hlastFit⟩, trivial⟩, trivial, hlenFit⟩)
        (fun ρ5 hP _ => by
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩⟩⟩⟩
          have hst1 : stLast = last + j := hP.1.2.2.1
          have hst2 : stSk.length ≤ min B0 sk.length + j := hP.1.2.2.2.1
          refine ⟨by change stLast + 1 = last + (j + 1); rw [hst1, Nat.add_assoc],
            Nat.add_le_add_right hst2 1, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inr (by change stLast + 1 ≤ last + (j + 1); rw [hst1, Nat.add_assoc])
          · exact (hP.1.2.2.2.2 p hp).elim Or.inl (fun hb => Or.inr (le_trans hb (Nat.add_le_add_left (Nat.le_succ j) last))))
        (fun _ _ _ => le_rfl)
      exact (liftReE_letE (Qb := fun ρ4 y => Inv (envTl (envTl ρ4)) (j + 1) y) hcg hbody).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam
        ((.foldrB maxForwardJumps
          (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
            (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
          (.pair (.fst (.fst (.var (.succ .zero))))
            (.pair (.fst (.snd (.fst (.var (.succ .zero))))) (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
            (.pair (.fst (.var .zero))
              (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero)))))))))) :
          Expr _ (lpubT :: [inT, .prod IdKey IdKey]) fsRecvStT)) = false := by
      have hcgQ : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam
          ((chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero)))) :
            Expr _ (.unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) (.prod BV256 BV256))) = false := rfl
      change (_ && _ && (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) _ && _)) = false
      rw [hcgQ, Bool.false_and, Bool.and_false]
    exact (liftReE_foldrB_notQFree_len (hw0 := hw0) maxForwardJumps
      (lenCap := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey])) =>
        (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)
      (ElemOK := fun _ _ => True) (Inv := Inv) hnq hMFJ (fun _ hj => lt_of_le_of_lt hj hMFJ) hl hz hstep).conseq
      (fun _ h => h)
      (fun ρ' _ hP ⟨n, hnMFJ, hnCap, hInv⟩ => ⟨le_trans hInv.2.1 (Nat.add_le_add_left hnMFJ _), fun p hp =>
        (hInv.2.2 p hp).elim Or.inl fun hle => Or.inr (by
          have hlt : (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 := hP.2.1
          have hcap : n ≤ (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1 := hnCap
          have hle' : p.1 ≤ (envHd (envTl ρ')).1.2.1 + n := hle
          have hsub : (envHd (envTl ρ')).1.2.1 + ((envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1) < (envHd (envTl ρ')).2.2.1 := by
            have := Nat.add_sub_of_le (Nat.le_of_lt hlt)
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt (Nat.sub_pos_of_lt hlt) Nat.zero_lt_one) _) (le_of_eq this)
          exact lt_of_le_of_lt (le_trans hle' (Nat.add_le_add_left hcap _)) hsub)⟩) (by omega)
  let Psk : Env (fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
    P1c (envTl ρ'') ∧ (envHd ρ'').2.2.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length + maxForwardJumps ∧
    ∀ p ∈ (envHd ρ'').2.2, p ∈ (envHd (envTl (envTl ρ''))).1.2.2 ∨ p.1 < (envHd (envTl (envTl ρ''))).2.2.1
  have hinnerCG := liftReE_letE (b := .opt (.prod BV256 fsRecvStT))
    (Qb := fun (ρ'' : Env (fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]))
        (res : (Ty.opt (.prod BV256 (fsRecvStT (ℓ := ℓ) (Pt := Pt)))).denote) =>
      postKey (envTl ρ'') res)
    (chainGenExpr_sessOK hw (.fst (.var .zero))
      ((liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) Psk .zero)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hLitC hLitM hHmac)
    (qFreeE A Wd
      (P := fun (ρ3 : Env (.prod BV256 BV256 :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey])) =>
        Psk (envTl ρ3) ∧ True)
      (Q := fun ρ3 res => postKey (envTl (envTl ρ3)) res) (B := 0)
      (.some (.pair (.snd (.var .zero)) (.pair (.fst (.var .zero))
        (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.snd (.snd (.var (.succ .zero)))))))) rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ3 hP _ mk rs' hEq => by
        rcases ρ3 with _ | ⟨⟨ckN, mkN⟩, _ | ⟨⟨_, _, skN⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _, idx, _⟩, _⟩⟩⟩⟩
        have hrs : (ckN, (idx, skN)) = rs' := congrArg Prod.snd (Option.some.inj hEq); rw [← hrs]
        have hskip : ¬ (maxForwardJumps < idx - last - 1) := hP.1.1.2.2
        have h1 : idx - last ≤ maxForwardJumps + 1 := Nat.sub_le_iff_le_add.mp (Nat.le_of_not_lt hskip)
        have hle : idx ≤ last + maxForwardJumps + 1 :=
          (Nat.sub_le_iff_le_add.mp h1).trans (le_of_eq (by rw [Nat.add_comm _ last, Nat.add_assoc]))
        exact ⟨Nat.le_max_right last idx, hP.1.2.2, hle, hP.1.2.1⟩) (fun _ _ _ => le_rfl))
  have helse := (liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0)
    (t := .prod BV256 fsRecvStT) (fun ρ' : Env (lpubT :: [inT, .prod IdKey IdKey]) =>
      (P1 ρ' ∧ True) ∧ True)).conseq (Q' := postKey) (fun _ h => h)
    (fun _ _ _ hr _ _ hEq => by cases hr.symm.trans hEq)
    (Nat.zero_le (maxForwardJumps * (bLitC + bLitM + 2 * bHmac) + (0 + bLitC + bLitM + 2 * bHmac + 0)))
  have hnoneFound := (liftReE_ite hcond1
    ((liftReE_letE (Qb := postKey) hskipFold hinnerCG).conseq (fun _ ⟨h1, h2⟩ => ⟨h1.1, h2 rfl⟩) (fun _ _ _ h => h) le_rfl)
    (helse.conseq (fun _ ⟨h1, _⟩ => ⟨h1, trivial⟩) (fun _ _ _ h => h) le_rfl)
    (fun hq _ _ _ => by cases hq)
    (fun hq _ _ _ => by cases hq)).conseq
    (B' := (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac))
    (fun _ h => h) (fun _ _ _ h => h)
    (by have : maxForwardJumps * (bLitC + bLitM + 2 * bHmac) + (bLitC + bLitM + 2 * bHmac) =
          (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) := by ring
        omega)
  have hkeyOpt := liftReE_caseOpt (Qa := fun _ _ => True) hfound (fun _ _ _ _ => trivial) hnoneFound hsomeFound
  let P2 : Env (.prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
    P1 (envTl ρ'') ∧
    (envHd ρ'').2.2.1 ≤ max (envHd (envTl (envTl ρ''))).1.2.1 (envHd (envTl (envTl ρ''))).2.2.1 ∧
    (∀ p ∈ (envHd ρ'').2.2.2, p ∈ (envHd (envTl (envTl ρ''))).1.2.2 ∨ p.1 < (envHd (envTl (envTl ρ''))).2.2.1) ∧
    (envHd ρ'').2.2.1 ≤ (envHd (envTl (envTl ρ''))).1.2.1 + maxForwardJumps + 1 ∧
    (envHd ρ'').2.2.2.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length + maxForwardJumps
  have hdecApp := liftReE_appAux
    (a := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)) (b := .opt PlainT)
    (Paux := fun a _ =>
      a.2.2.1.1.length ≤ wLen ∧ IdxPre a.2.1.1.1 ∧ optPtPred PtPre a.2.1.1.2.2 ∧
      a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8)
    (Qaux := fun _ _ _ => True) (Qb := fun _ _ => True)
    (aeadDecExpr ℓ Pt C Dh encPt encT lam) _ (.succ (.succ (.succ .zero)))
    (qFreeE A Wd (P := P2) (B := 0)
      (Q := fun _ (a : (Ty.prod BV256 (.prod (.prod (.prod .nat (fig8HdrT (ℓ := ℓ) (Pt := Pt))) lpubT) wireSaltCtT)).denote) =>
        a.2.2.1.1.length ≤ wLen ∧ IdxPre a.2.1.1.1 ∧ optPtPred PtPre a.2.1.1.2.2 ∧
        a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8)
      (.pair (.fst (.var .zero)) (.pair (.pair (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero))))))
        (.fst (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero)))
        (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))) rfl
      (fun _ _ _ => ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩)
      (fun ρ'' hP _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨pub, _ | ⟨⟨_, hdr, idx, wsc⟩, _⟩⟩⟩
        have hlen : pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8 := hP.1.2.2
        exact ⟨hP.1.1.2.2.1, hP.1.1.2.2.2.1, hP.1.1.2.2.2.2,
          Nat.le_of_add_right_le hlen, Nat.le_of_add_left_le hlen⟩) (fun _ _ _ => le_rfl))
    (aeadDecExpr_core (I := I) (A := A) (Wd := Wd) (PtPre := PtPre) (IdxPre := IdxPre)
      (pqCap := wLen + 8) (adCap := wLen + 8) hw hℓ hWLenFit hIoApp hIoParse hIoBytesEq hIoBytesEq
      hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc
      hU8Lit hU8Eq hPkEq hU32Eq hU32OfNat hJoint)
    (fun _ _ _ hx => hx) (fun _ _ _ _ _ _ => trivial)
  let postOut : Env [inT, .prod IdKey IdKey] →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) → Prop :=
    fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
      rs'.2.1 ≤ max (envHd ρ).1.2.1 (envHd ρ).2.2.1 ∧
      (∀ p ∈ rs'.2.2, p ∈ (envHd ρ).1.2.2 ∨ p.1 < (envHd ρ).2.2.1) ∧
      rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
      i' ≤ B ∧ i' ≤ (envHd ρ).2.2.1 ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8
  have hretSome := qFreeE A Wd
    (P := fun ρ3 : Env (PlainT :: .prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) => P2 (envTl ρ3) ∧ True)
    (Q := fun ρ3 res => postOut (envTl (envTl (envTl ρ3))) res) (B := 0)
    (.some (.pair (.snd (.var (.succ .zero)))
      (.pair (.ite (.lt (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
        (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
        (.pair (.var (.succ (.succ .zero))) (.var .zero))))) rfl
    (fun ρ3 _ _ => by
      rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, idx, _⟩, _⟩⟩⟩⟩
      refine ⟨trivial, ⟨⟨trivial, hB⟩, ?_⟩, trivial, trivial⟩
      by_cases h : idx < B <;> (change (if decide (idx < B) = true then True else Fits w B); simp [h, hB]))
    (fun ρ3 hP _ rs' i' pub m hEq => by
      rcases ρ3 with _ | ⟨m0, _ | ⟨⟨_, rs0⟩, _ | ⟨pub0, _ | ⟨⟨_, _, idx, wsc⟩, _⟩⟩⟩⟩
      have hp := Option.some.inj hEq
      have hrs : rs0 = rs' := congrArg Prod.fst hp
      have hi : (if decide (idx < B) = true then idx else B) = i' := congrArg (fun z => z.2.1) hp
      have hpub : pub0 = pub := congrArg (fun z => z.2.2.1) hp
      subst hrs hpub
      refine ⟨hP.1.2.1, hP.1.2.2.1, hP.1.2.2.2.1, hP.1.2.2.2.2, ?_, ?_, hP.1.1.2.1⟩
      · by_cases h : idx < B
        · simp only [h, decide_eq_true_eq, ↓reduceIte] at hi; rw [← hi]; exact Nat.le_of_lt h
        · simp only [h, decide_eq_true_eq, ↓reduceIte] at hi; rw [← hi]
      · by_cases h : idx < B
        · simp only [h, decide_eq_true_eq, ↓reduceIte] at hi; rw [← hi]; exact le_rfl
        · simp only [h, decide_eq_true_eq, ↓reduceIte] at hi; rw [← hi]; exact Nat.le_of_not_lt h)
    (fun _ _ _ => le_rfl)
  let Bdec := 0 + (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
    bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint) + 0
  have hdecCase := liftReE_caseOpt (Q := fun ρ'' res => postOut (envTl (envTl ρ'')) res)
    (Qa := fun _ _ => True) hdecApp (fun _ _ _ _ => trivial)
    ((liftReE_none (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) le_rfl) hretSome
  have hkeyCase := liftReE_caseOpt (Q := fun ρ' res => postOut (envTl ρ') res)
    (Qa := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey])) (kr : BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
      kr.2.2.1 ≤ max (envHd (envTl ρ')).1.2.1 (envHd (envTl ρ')).2.2.1 ∧
      (∀ p ∈ kr.2.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 < (envHd (envTl ρ')).2.2.1) ∧
      kr.2.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧
      kr.2.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps)
    hkeyOpt (fun _ kr _ h => h kr.1 kr.2 rfl)
    ((liftReE_none (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) (Nat.zero_le Bdec)) hdecCase
  exact (liftReE_caseOpt (Q := postOut)
    (Qa := fun (ρ : Env [inT, .prod IdKey IdKey]) (pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8 ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8)
    hlpub (fun _ pub _ h => let h' := h pub rfl; ⟨h'.1, h'.2.1⟩)
    ((liftReE_none (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq)
      (Nat.zero_le ((0 + (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac)) + Bdec))) hkeyCase).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bdec]; omega)

-- Full `fsReceive B` macro (`lPubOfExpr`, `findB`/`foldrB`, `maxForwardJumps` chain steps, `aeadDecExpr`).
theorem fsRecvExpr_fits (hw : 64 ≤ w) (B0 B : ℕ)
    (_hB0 : Fits w B0) (_hB01 : Fits w (B0 + 1)) (hB : Fits w B)
    {ptCap wLen : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
    {bLitC bLitM bHmac bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ n : ℕ, Fits w n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ wLen + 8 → optBytesLen adPub? ≤ wLen + 8 →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      ((bLit8 + bApp0 + bParse) +
        (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) +
        (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
          2 * bU32Eq + bU32OfNat + bJoint)) :=
  (fsRecvExpr_core hw B0 B hB (PtPre := fun p => (BitCodec.encode p).length ≤ ptCap)
    (IdxPre := fun _ => True) hℓ hWLenFit hIoApp hIoParse hIoBytesEq
    hLitC hLitM hHmac hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc
    hU8Lit hU8Eq hPkEq hU32Eq (fun i hi _ => hU32OfNat (i - 1) hi) hJoint).conseq
    (fun ρ h => ⟨h.1, h.2.1, h.2.2.1, trivial,
      by have h1 := h.2.2.2; revert h1; cases (envHd ρ).2.1.2 <;> exact id⟩)
    (fun _ _ _ h rs' i' pub m hEq => let r := h rs' i' pub m hEq; ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2⟩)
    le_rfl

/-- Asymmetric **`eqEExpr`** (`sLen₁` for honest in-transit `r0.ct.ser`, `sLen₂` for query `c0.ct.ser`). -/
theorem eqEExpr_sessOK_asym (hw : 64 ≤ w) {sLen₁ sLen₂ : ℕ}
    (hs : Fits w (opFitsK * w * (1 + ((sLen₁ + 31) / 32 + 1) + ((sLen₂ + 31) / 32 + 1) + 2)))
    {bSer bU64 bBv : ℕ}
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ sLen₁ → y.length ≤ sLen₂ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod lctT lctT, .prod IdKey IdKey] =>
        (envHd ρ).1.2.1.1.length ≤ sLen₁ ∧ (envHd ρ).2.2.1.1.length ≤ sLen₂)
      (liftReE C K Dh encPt encT decT lam I hw0
        (Computational.Proofs.ReductionDsl.Fig8Atomic.eqEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (bSer + bU64 + bBv) := by
  refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial) ?_
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨_, ⟨ser1, _⟩, _⟩, ⟨_, ⟨ser2, _⟩, _⟩⟩, _ | ⟨_, _⟩⟩
    exact ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, trivial, bytesEq_ioW_fits hs hP.1 hP.2⟩,
      ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩,
      ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨_, ⟨ser1, t1⟩, s1⟩, ⟨_, ⟨ser2, t2⟩, s2⟩⟩, _ | ⟨_, _⟩⟩
    have := hSer ser1 ser2 hP.1 hP.2; have := hU64 (t1, t2); have := hBv (s1, s2)
    change 0 + ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (ser1, ser2)) +
      ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) (t1, t2)) +
       (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) (s1, s2)))) ≤ _
    omega

/-- Asymmetric **`eqMExpr`** (`mLen₁` for decrypted `m'`, `mLen₂` for honest in-transit `r1.msg`). -/
theorem eqMExpr_sessOK_asym (hw : 64 ≤ w) {mLen₁ mLen₂ : ℕ}
    (hℓ : Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)))
    (hm : Fits w (opFitsK * w * (1 + ((mLen₁ + 31) / 32 + 1) + ((mLen₂ + 31) / 32 + 1) + 2)))
    {bU32 bPq bBv bAd bPl : ℕ}
    (hU32 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32)
    (hPq : ∀ (x y : List (BitVec 8)), x.length ≤ mLen₁ → y.length ≤ mLen₂ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bPq)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    (hAd : ∀ (x y : List (BitVec 8)), x.length ≤ mLen₁ → y.length ≤ mLen₂ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bAd)
    (hPl : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ bPl) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] =>
        let (m1, m2) := envHd ρ
        m1.1.2.1.length ≤ mLen₁ ∧ optBytesLen m1.1.2.2.2 ≤ mLen₁ ∧
        m2.1.2.1.length ≤ mLen₂ ∧ optBytesLen m2.1.2.2.2 ≤ mLen₂)
      (liftReE C K Dh encPt encT decT lam I hw0
        (Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (bU32 + bPq + bBv + bAd + bPl) := by
  refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial) ?_
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨_, pq1, _, ad1⟩, pl1⟩, ⟨⟨_, pq2, _, ad2⟩, pl2⟩⟩, _ | ⟨_, _⟩⟩
    have hplFit : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (Sum.inl (Sum.inl .plainEq)) (pl1, pl2) + 1)) := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hℓ
      change (1 + (ℓ / 32 + 1) + (ℓ / 32 + 1)) + 1 + 1 ≤ _; omega
    refine ⟨⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩,
      ⟨⟨trivial, trivial⟩, trivial, bytesEq_ioW_fits hm hP.1 hP.2.2.1⟩,
      ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : 3 + 1 ≤ 10000)⟩,
      ?_, ⟨⟨trivial, trivial⟩, trivial, hplFit⟩⟩
    cases ad1 with
    | none => cases ad2 <;> exact ⟨trivial, trivial, trivial⟩
    | some a =>
        cases ad2 with
        | none => exact ⟨trivial, trivial, trivial⟩
        | some b => exact ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, bytesEq_ioW_fits hm hP.2.1 hP.2.2.2⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨pn1, pq1, s1, ad1⟩, pl1⟩, ⟨⟨pn2, pq2, s2, ad2⟩, pl2⟩⟩, _ | ⟨_, _⟩⟩
    have := hU32 (pn1, pn2); have := hPq pq1 pq2 hP.1 hP.2.2.1
    have := hBv (s1, s2); have := hPl (pl1, pl2)
    change (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) (pn1, pn2)) +
      ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pq1, pq2)) +
      ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) (s1, s2)) +
      ((0 + Option.elim ad1 (0 + Option.elim ad2 0 (fun _ => 0))
        (fun a => 0 + Option.elim ad2 0 (fun b =>
          0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)))) +
      (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) (pl1, pl2))))) ≤ _
    cases ad1 with
    | none => cases ad2 <;> (simp only [Option.elim]; omega)
    | some a =>
        cases ad2 with
        | none => simp only [Option.elim]; omega
        | some b => have := hAd a b hP.2.1 hP.2.2.2; simp only [Option.elim]; omega

end FsRecv

end Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift
