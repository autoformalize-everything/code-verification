/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8Atomic  -- proof-setup: allow-public-import ckaOpMacro expressions appear in exported signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE  -- proof-setup: allow-public-import liftReE and SessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ProtoLen  -- proof-setup: allow-public-import optBytesLen appears in exported signatures
import Computational.Proofs.WordRAM.Compile.CompMFTable

/-!
# Parametric `liftReE` `SessOK` Certificates for `ckaOpMacro` (`Fig8CkaOpLift`)

**Not trusted.** Fully parametric `SessOK` certificates for **every** expression in
`Bundles.ckaOpMacro` over an **arbitrary** target interface
`I : Iface (atomicSig ℓ Pt) (unifSpec + W)`, arbitrary answer predicate `A`, and arbitrary
weight/cost table `Wd : SiteD`, feeding CKA, PRNG, and FS Figure 8 reductions simultaneously.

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
open ReductionDsl (AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSymOp B BV128 BV256 Env Expr
  IdKey Iface PK PlainT PtT Ty U8 U32 U64 Var atomicFig8Ops atomicPureOps atomicSessionOps
  atomicSig ckaStT fig8HdrT fsRecvStT fsSendStT lctT lpubT signalHdrT signalParsedT wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaOpLift

open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr
  ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr defaultEExpr eqEExpr eqMExpr eqPtExpr
  fsInitRecvExpr fsInitSendExpr fsRecvExpr fsSendExpr lamIExpr lctEqBody lPubOfExpr opGrp opPtEncPk
  opPure opSym optBytesEqExpr pkLitExpr pkLitExpr_eval prngInitExpr prngUpExpr toLEBytes8_length
  unitsPowExpr unitsPowExpr_eval)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_add liftReE_and liftReE_appendL
  liftReE_bool liftReE_caseOpt liftReE_caseSum liftReE_cons liftReE_eqN liftReE_findB
  liftReE_foldrB liftReE_fst liftReE_inl liftReE_inr liftReE_ite liftReE_letE liftReE_lt
  liftReE_modK liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree
  liftReE_op_atomicPure liftReE_op_grp liftReE_op_ptEncPk liftReE_op_sym liftReE_pair liftReE_snd
  liftReE_some liftReE_sub liftReE_take liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)

/-! ## §0. Bit-length, `ValFitsW`, `ioW`, and `appAux` helpers -/

section Helpers

/-- Exact encoded bit-length of a `BitVec k` (`= k`). -/
theorem bitVec_encode_length {k : ℕ} (v : BitVec k) : (BitCodec.encode v).length = k := by
  change (List.ofFn fun (i : Fin k) => v.getLsbD i.val).length = k
  exact List.length_ofFn

/-- Exact encoded bit-length of `List (BitVec 8)` (`= 9 * x.length + 1`). -/
theorem bv8List_encode_length : ∀ x : List (BitVec 8), (BitCodec.encode x).length = 9 * x.length + 1
  | [] => rfl
  | b :: bs => by
      have ih := bv8List_encode_length bs
      have hb : (BitCodec.encode b).length = 8 := bitVec_encode_length b
      change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = 9 * (bs.length + 1) + 1
      rw [List.length_cons, List.length_append, hb, ih]
      omega

/-- Any constant `< 2 ^ 64` fits in any word width `w ≥ 64`. -/
theorem fits_small_w {w c : ℕ} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hw)

theorem valFitsW_u8 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (v : BitVec 8) :
    ValFitsW w (aEnc ℓ Pt) U8 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [bitVec_encode_length]; exact fits_small_w hw (by norm_num)

theorem valFitsW_u32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (v : BitVec 32) :
    ValFitsW w (aEnc ℓ Pt) U32 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [bitVec_encode_length]; exact fits_small_w hw (by norm_num)

theorem valFitsW_u64 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (v : BitVec 64) :
    ValFitsW w (aEnc ℓ Pt) U64 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [bitVec_encode_length]; exact fits_small_w hw (by norm_num)

theorem valFitsW_bv128 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (v : BitVec 128) :
    ValFitsW w (aEnc ℓ Pt) BV128 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [bitVec_encode_length]; exact fits_small_w hw (by norm_num)

theorem valFitsW_bv256 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (v : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) BV256 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [bitVec_encode_length]; exact fits_small_w hw (by norm_num)

theorem valFitsW_pk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (pk : PublicKey) :
    ValFitsW w (aEnc ℓ Pt) PK pk := by
  show (BitCodec.encode pk).length < 2 ^ w
  rw [encode_publicKey_length]; exact fits_small_w hw (by norm_num)

theorem valFitsW_bytes_of_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {pw : ℕ+}
    {bs : List (BitVec 8)} {M : ℕ} (hM : Fits w (9 * M + 1)) (hlen : bs.length ≤ M) :
    ValFitsW w (aEnc ℓ Pt) (B pw) bs := by
  show (BitCodec.encode bs).length < 2 ^ w
  rw [bv8List_encode_length]; exact lt_of_le_of_lt (by omega) hM

theorem valFitsW_plain {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : Fits w (8 * ℓ)) (m : Plain ℓ) :
    ValFitsW w (aEnc ℓ Pt) PlainT m := by
  show (BitCodec.encode m).length < 2 ^ w
  rw [encode_plain_length]; exact hℓ

theorem valFitsW_opt_plain {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : Fits w (8 * ℓ)) (om : Option (Plain ℓ)) :
    ValFitsW w (aEnc ℓ Pt) (.opt PlainT) om := by
  cases om with
  | none => trivial
  | some m => exact valFitsW_plain hℓ m

/-- For `64 ≤ w`, constants `c ≤ 2 ^ 48` satisfy `Fits w (opFitsK * w * c)`. -/
theorem fits_mul_const_w {w c : ℕ} (hw : 64 ≤ w) (hc : c ≤ 2 ^ 48) :
    Fits w (opFitsK * w * c) := by
  have hwlt : w < 2 ^ (w - 52) := by
    induction w, hw using Nat.le_induction with
    | base => show 64 < 2 ^ 12; norm_num
    | succ k hk ih =>
        rw [show k + 1 - 52 = (k - 52) + 1 by omega, Nat.pow_succ]
        have : 2 ^ 12 ≤ 2 ^ (k - 52) := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ 12 = 4096 := by norm_num
        omega
  show 16 * w * c < 2 ^ w
  have h1 : 16 * w * c ≤ 16 * w * 2 ^ 48 := Nat.mul_le_mul_left _ hc
  have h2 : 16 * w * 2 ^ 48 < 16 * 2 ^ (w - 52) * 2 ^ 48 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hwlt (Nat.two_pow_pos 48)
    simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 16)
  have h3 : 16 * 2 ^ (w - 52) * 2 ^ 48 = 2 ^ w := by
    calc 16 * 2 ^ (w - 52) * 2 ^ 48
        = 2 ^ (w - 52) * (2 ^ 4 * 2 ^ 48) := by rw [Nat.mul_comm 16, Nat.mul_assoc]; rfl
      _ = 2 ^ (w - 52) * 2 ^ 52 := by rw [← Nat.pow_add]
      _ = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  exact lt_of_le_of_lt h1 (lt_of_lt_of_eq h2 h3)

/-- Small fixed-width `ioW ≤ 10000` always satisfies `Fits w (opFitsK * w * (io + 1))` at `64 ≤ w`. -/
theorem fits_opIo_small {w io : ℕ} (hw : 64 ≤ w) (hio : io ≤ 10000) :
    Fits w (opFitsK * w * (io + 1)) :=
  fits_mul_const_w hw (by omega)

/-- Pure `AtomicPureOp` site inside `atomicSessionOps`. -/
abbrev pureOpSite {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (p : AtomicPureOp) :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))

/-- Query tag for `AtomicPtEncOp.ptEncPk` in `sessBaseIface`. -/
abbrev ptEncTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag :=
  Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl AtomicPtEncOp.ptEncPk)))), rfl⟩

/-- Query tag for an `AtomicSymOp` `o` in `sessBaseIface`. -/
abbrev symTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (o : AtomicSymOp) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag :=
  Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩

/-- Query tag for an `AtomicGroupOp` `o` in `sessBaseIface`. -/
abbrev grpTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (o : AtomicGroupOp) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag :=
  Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩

/-- Helper to lift a `pure`/`qFree = true` 2-arg call `appAux f arg vAux` via `liftReE_letE` +
`SessOK.liftReE_renameM`. -/
theorem liftReE_appAux
    {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Paux : a.denote → (Ty.prod IdKey IdKey).denote → Prop}
    {Qaux : a.denote → (Ty.prod IdKey IdKey).denote → b.denote → Prop}
    {Ba Bf : ℕ}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b)
    (arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (vAux : Var Γ (.prod IdKey IdKey))
    (harg : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 arg) Qa Ba)
    (hf : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Paux (envHd ρ) (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 f)
      (fun ρ y => Qaux (envHd ρ) (envHd (envTl ρ)) y) Bf)
    (hPre : ∀ ρ x, P ρ → Qa ρ x → Paux x (ρ.get vAux))
    (hPost : ∀ ρ x y, P ρ → Qa ρ x → Qaux x (ρ.get vAux) y → Qb ρ y) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (appAux ℓ Pt C Dh encPt encT lam f arg vAux))
      Qb (Ba + Bf) := by
  dsimp only [appAux]
  refine liftReE_letE harg ?_
  let r : ∀ ⦃u⦄, Var [a, .prod IdKey IdKey] u → Var (a :: Γ) u := fun ⦃_⦄ v =>
    match v with
    | .zero => .zero
    | .succ .zero => .succ vAux
  refine Fig8CkaLiftE.SessOK.liftReE_renameM r hf fun ρ' hp hρ' => ?_
  rcases ρ' with _ | ⟨x, ρ⟩
  refine ⟨.cons x (.cons (ρ.get vAux) .nil), hPre ρ x hp.1 hp.2,
    ⟨hρ'.1, envFitsW_get w (aEnc ℓ Pt) ρ vAux hρ'.2, trivial⟩, ?_,
    fun y hy => hPost ρ x y hp.1 hp.2 hy⟩
  intro _ v
  cases v with
  | zero => rfl
  | succ v' => cases v' with | zero => rfl | succ v'' => nomatch v''

end Helpers

/-! ## §1. Pure building blocks and the 7 pure `CKAOp`s -/

section PureOps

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

/-- **`ckaInitBExpr` (`qFree = true`, cost `0`):** returns `.inr kc`. -/
theorem ckaInitBExpr_sessOK :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (ckaInitBExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ y => y = Sum.inr (envHd ρ)) 0 :=
  liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
    (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl)

/-- **`prngInitExpr` (`qFree = true`, cost `0`):** returns `kr`. -/
theorem prngInitExpr_sessOK :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (prngInitExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ y => y = envHd ρ) 0 :=
  liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
    (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl)

/-- **`fsInitSendExpr` (`qFree = true`, cost `0`):** returns `(k, 0)`. -/
theorem fsInitSendExpr_sessOK :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsInitSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ y => y = (envHd ρ, 0)) 0 :=
  liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, Nat.two_pow_pos w⟩)
    (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl)

/-- **`fsInitRecvExpr` (`qFree = true`, cost `0`):** returns `(k, (0, []))`. -/
theorem fsInitRecvExpr_sessOK :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ y => y = (envHd ρ, (0, []))) 0 :=
  liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, Nat.two_pow_pos w, trivial⟩)
    (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl)

/-- **`defaultEExpr` (`qFree = true`, 3 fixed constant literal ops):**
returns `(0, (([], 0#64), 0#256))`. -/
theorem defaultEExpr_sessOK (hw : 64 ≤ w) {bBL bU64 bBV : ℕ}
    (hBL : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ bBL)
    (hU64 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ bU64)
    (hBV : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ bBV) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (defaultEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ y => y = (0, (([], 0#64), 0#256))) (bBL + bU64 + bBV) := by
  refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => rfl) ?_
  · intro _ _ _
    exact ⟨Nat.two_pow_pos w,
      ⟨⟨trivial, valFitsW_bytes_of_le (M := 0) (fits_small_w hw (by norm_num)) le_rfl,
        fits_opIo_small hw (by decide : 1 + ((0 + 31) / 32 + 1) ≤ 10000)⟩,
       ⟨trivial, valFitsW_u64 hw 0#64, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000)⟩⟩,
      ⟨trivial, valFitsW_bv256 hw 0#256, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000)⟩⟩
  · intro _ _ _
    change 0 + (((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) ()) +
        (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) ())) +
      (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) ())) ≤ _
    omega

/-- **`pkLitExpr` (`qFree = true`, 2 fixed pure ops: `pbytesLit 32` + `pkOfPbytes`).** -/
theorem pkLitExpr_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (hw : 64 ≤ w) (pk : PublicKey) {bLit bPk : ℕ}
    (hLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 pk.bytes))) () ≤ bLit)
    (hPk : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 pk.bytes) ≤ bPk) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (pkLitExpr ℓ Pt C Dh encPt encT lam pk))
      (fun _ y => y = pk) (bLit + bPk) := by
  have hlen32 : (vecU8 pk.bytes).length = 32 := by
    have htu : ∀ l : List (BitVec 8), (CryptoVerification.E2E.toU8 l).length = l.length := by
      intro l; induction l with | nil => rfl | cons _ _ _ => simp [CryptoVerification.E2E.toU8]
    rw [vecU8, htu]; exact pk.bytes.toList_length
  refine liftReE_of_qFree _ rfl ?_ (fun ρ _ _ => pkLitExpr_eval ℓ Pt C Dh encPt encT lam pk ρ) ?_
  · intro _ _ _
    have hpbFit : ValFitsW w (aEnc ℓ Pt) (.base (.pbytes 32)) (vecU8 pk.bytes) := by
      show (BitCodec.encode (vecU8 pk.bytes)).length < 2 ^ w
      rw [bytes_encode_length, hlen32]; exact fits_small_w hw (by norm_num)
    have hio1 : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (Sum.inl (Sum.inl (.pbytesLit 32 (vecU8 pk.bytes)))) () ≤ 10000 := by
      change 1 + ((vecU8 pk.bytes).length + 31) / 32 + 1 ≤ 10000; rw [hlen32]; norm_num
    have hio2 : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (Sum.inl (Sum.inl .pkOfPbytes)) (vecU8 pk.bytes) ≤ 10000 := by
      change ((vecU8 pk.bytes).length + 31) / 32 + 1 + 2 ≤ 10000; rw [hlen32]; norm_num
    exact ⟨⟨trivial, hpbFit, fits_opIo_small hw hio1⟩, valFitsW_pk hw _, fits_opIo_small hw hio2⟩
  · intro _ _ _
    change (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 pk.bytes))) ()) +
      Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 pk.bytes) ≤ bLit + bPk
    omega

omit [BitCodec Pt] [SampleableType Pt] in
private theorem unitsPowExpr_qFree : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => rfl
  | k + 1, Γ => by
      have ih := unitsPowExpr_qFree k (Γ := Γ)
      change (Computational.Proofs.ReductionDsl.OpQuery.qFree _ _ && true) = true
      rw [Bool.and_true]; exact ih

omit [SampleableType Pt] in
private theorem unitsPowExpr_fitsW : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
    Fits w (2 ^ k) →
    exprFitsW w (aEnc ℓ Pt) (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) ρ
  | 0, _, _, h0 => ⟨trivial, trivial, h0⟩
  | k + 1, _, ρ, hk =>
      ⟨unitsPowExpr_fitsW k ρ
        (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hk), hk, trivial, trivial⟩

private theorem unitsPowExpr_work : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
    Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork
      (fun o x => Wd.f (.inl (.inl o)) x)
      (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) ρ = 0
  | 0, _, _ => rfl
  | k + 1, _, ρ => by
      change Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork _
        (unitsPowExpr ℓ Pt C Dh encPt encT lam k) ρ + 0 = 0
      rw [unitsPowExpr_work k ρ]

theorem unitsPowExpr_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (k : ℕ) (hk : Fits w (2 ^ k)) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (unitsPowExpr ℓ Pt C Dh encPt encT lam k))
      (fun _ xs => xs = List.replicate (2 ^ k) ()) 0 :=
  liftReE_of_qFree _ (unitsPowExpr_qFree k)
    (fun ρ _ _ => unitsPowExpr_fitsW k ρ hk)
    (fun ρ _ _ => unitsPowExpr_eval ℓ Pt C Dh encPt encT lam k ρ)
    (fun ρ _ _ => by rw [unitsPowExpr_work k ρ])

/-- Shared `bytesAppend8 (eSer, eTag)` certificate (for 8-byte suffix `eTag`). -/
theorem bytesAppend8_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {wLen Bser Btag bApp : ℕ}
    (hLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    {eSer : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (B 32)}
    {eTag : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (B 8)}
    {serSpec : Env Γ → List (BitVec 8)} {tagSpec : Env Γ → List (BitVec 8)}
    (hSer : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eSer)
      (fun ρ s => s = serSpec ρ ∧ s.length ≤ wLen) Bser)
    (hTag : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eTag)
      (fun ρ t => t = tagSpec ρ ∧ t.length = 8) Btag)
    (hApp : ∀ ρ, P ρ → (serSpec ρ).length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8) (serSpec ρ, tagSpec ρ) ≤ bApp) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inl .bytesAppend8)) (.pair eSer eTag)))
      (fun ρ bs => bs = serSpec ρ ++ tagSpec ρ ∧ (serSpec ρ).length ≤ wLen)
      (Bser + Btag + bApp) := by
  refine liftReE_op_atomicPure .bytesAppend8 (liftReE_pair hSer hTag) (Bo := bApp)
    (fun ρ p hP hp _ => ?_)
  have hpe : p = (serSpec ρ, tagSpec ρ) := Prod.ext hp.1.1 hp.2.1; subst hpe
  have hserLe : (serSpec ρ).length ≤ wLen := hp.1.2
  have htlen : (tagSpec ρ).length = 8 := hp.2.2
  have htake : (tagSpec ρ).take 8 = tagSpec ρ := List.take_of_length_le (by omega)
  have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (serSpec ρ, tagSpec ρ) =
      serSpec ρ ++ tagSpec ρ := by
    change serSpec ρ ++ (tagSpec ρ).take 8 = _; rw [htake]
  have hblen : (serSpec ρ ++ tagSpec ρ).length = (serSpec ρ).length + 8 := by
    rw [List.length_append, htlen]
  have ha := Nat.div_le_div_right (c := 32) (by omega : (serSpec ρ).length + 31 ≤ wLen + 8 + 31)
  have hb := Nat.div_le_div_right (c := 32)
    (by omega : (serSpec ρ ++ tagSpec ρ).length + 31 ≤ wLen + 8 + 31)
  have hio : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
      (Sum.inl (Sum.inl .bytesAppend8)) (serSpec ρ, tagSpec ρ) + 1)) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoApp
    change (1 + (((serSpec ρ).length + 31) / 32 + 1) + (((tagSpec ρ).length + 31) / 32 + 1)) +
      (((AtomicPureOp.eval ℓ Pt .bytesAppend8 (serSpec ρ, tagSpec ρ)).length + 31) / 32 + 1) + 1 ≤ _
    rw [htlen, hres]; omega
  exact ⟨hres ▸ valFitsW_bytes_of_le (M := wLen + 8) hLenFit (by omega),
    hio, hApp ρ hP hserLe, hres, hserLe⟩

/-- Shared `signalMsgParse (bytesAppend8 (eSer, replicate 8 0#8))` certificate used by both
`lPubOfExpr_sessOK` and `Fig8CkaFsRecvLift.aeadDecExpr_core`. -/
theorem signalMsgParsePad0_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (hw : 64 ≤ w) {wLen Bser bLit bApp bParse : ℕ}
    (hLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    {eSer : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (B 32)}
    {serSpec : Env Γ → List (BitVec 8)}
    (hSer : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eSer)
      (fun ρ s => s = serSpec ρ ∧ s.length ≤ wLen) Bser)
    (hLit : Wd.f (pureOpSite C K Dh encPt encT decT lam
      (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit)
    (hApp : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .signalMsgParse))
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .bytesAppend8))
            (.pair eSer (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit)))))
      (fun ρ (res : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).denote) =>
        ∀ hdr ct pq ad?, res = some (hdr, (ct, (pq, ad?))) →
          ct.length + pq.length + optBytesLen ad? ≤ (serSpec ρ).length + 8)
      (Bser + bLit + bApp + bParse) := by
  have hlit8 : SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit))
      (fun _ bs => bs = List.replicate 8 0#8 ∧ bs.length = 8) bLit :=
    (liftReE_op_atomicPure (.bytesLit 8 (List.replicate 8 0#8)) (liftReE_unit P)
      (Bo := bLit) (Q := fun _ bs => bs = List.replicate 8 0#8 ∧ bs.length = 8)
      (fun _ x _ _ _ => by
        cases x
        exact ⟨valFitsW_bytes_of_le (M := 8) (fits_small_w hw (by norm_num))
            (by change (List.replicate 8 0#8).length ≤ 8; simp),
          fits_opIo_small hw (by decide : 1 + ((8 + 31) / 32 + 1) ≤ 10000),
          hLit, rfl, by change (List.replicate 8 0#8).length = 8; simp⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have happ := bytesAppend8_sessOK hLenFit hIoApp hSer hlit8 (fun ρ _ hle => hApp (serSpec ρ) hle)
  refine liftReE_op_atomicPure .signalMsgParse happ (Bo := bParse) (fun ρ body _ hbody _ => ?_)
  obtain ⟨hbEq, hserLe⟩ := hbody
  have hblen : body.length = (serSpec ρ).length + 8 := by
    rw [hbEq, List.length_append, List.length_replicate]
  have hsum_all : ∀ hdr ct pq ad?,
      AtomicPureOp.eval ℓ Pt .signalMsgParse body = some (hdr, (ct, (pq, ad?))) →
      ct.length + pq.length + optBytesLen ad? ≤ (serSpec ρ).length + 8 := fun _ _ _ _ hm => by
    have := signalMsgParse_eval_sum_le ℓ Pt body hm; omega
  have hfit : ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT)
      (AtomicPureOp.eval ℓ Pt .signalMsgParse body) := by
    generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
    cases parsed with
    | none => trivial
    | some v' =>
        rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
        have hs := hsum_all _ _ _ _ hpm
        refine ⟨⟨valFitsW_u8 hw v8, valFitsW_pk hw pk, valFitsW_u32 hw u1, valFitsW_u32 hw u2⟩,
          valFitsW_bytes_of_le (M := wLen + 8) hLenFit (by dsimp only; omega),
          valFitsW_bytes_of_le (M := wLen + 8) hLenFit (by dsimp only; omega), ?_⟩
        cases ad? with
        | none => trivial
        | some a =>
            have : a.length ≤ wLen + 8 := by simp [optBytesLen] at hs; omega
            exact valFitsW_bytes_of_le (M := wLen + 8) hLenFit this
  have hio : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
      (Sum.inl (Sum.inl .signalMsgParse)) body + 1)) := by
    have hbin : (body.length + 31) / 32 ≤ (wLen + 8 + 31) / 32 := Nat.div_le_div_right (by omega)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoParse
    change ((body.length + 31) / 32 + 1) +
      ReductionDsl.Ty.io (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) + 1 ≤ _
    generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
    cases parsed with
    | none => change _ + 1 + 1 ≤ _; omega
    | some v' =>
        rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
        have hs := hsum_all _ _ _ _ hpm
        have hct := Nat.div_le_div_right (c := 32) (by omega : ct.length + 31 ≤ wLen + 8 + 31)
        have hpq := Nat.div_le_div_right (c := 32) (by omega : pq.length + 31 ≤ wLen + 8 + 31)
        cases ad? with
        | none =>
            have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, none)) =
                1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                  (1 + ((pq.length + 31) / 32 + 1) + 1))) := rfl
            rw [this]; omega
        | some a =>
            have had := Nat.div_le_div_right (c := 32)
              (by simp [optBytesLen] at hs; omega : a.length + 31 ≤ wLen + 8 + 31)
            have : ReductionDsl.Ty.io (.opt signalParsedT)
                (some ((v8, pk, u1, u2), ct, pq, some a)) =
                1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                  (1 + ((pq.length + 31) / 32 + 1) + (1 + ((a.length + 31) / 32 + 1))))) := rfl
            rw [this]; omega
  exact ⟨hfit, hio, hbEq ▸ hParse (serSpec ρ) hserLe, hsum_all⟩

/-- **`lPubOfExpr` (`qFree = true`):** parses a `wireSaltCtT` and returns `Option lpubT`,
preserving **`pq.length + optBytesLen addr? ≤ ser.length + 8`** via
`Fig8ProtoLen.signalMsgParse_eval_sum_le`. -/
theorem lPubOfExpr_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (hw : 64 ≤ w) {wLen : ℕ}
    (hLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ wireSaltCtT)
    {Bc : ℕ}
    (cSpec : Env Γ → (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hcV : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 cV)
      (fun ρ x => x = cSpec ρ ∧ x.1.1.length ≤ wLen) Bc)
    {bLit bApp bParse : ℕ}
    (hLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit)
    (hApp : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (lPubOfExpr ℓ Pt C Dh encPt encT lam cV))
      (fun ρ r => ∀ pub, r = some pub →
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (cSpec ρ).1.1.length + 8 ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8 ∧
        pub.2.2.1 = (cSpec ρ).2)
      (Bc + bLit + bApp + bParse) := by
  dsimp only [lPubOfExpr, opPure]
  let P1 : Env (wireSaltCtT :: Γ) → Prop := fun ρ' => P (envTl ρ') ∧ (envHd ρ').1.1.length ≤ wLen
  have hser : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.fst (.var .zero))))
      (fun ρ' s => s = (envHd ρ').1.1 ∧ s.length ≤ wLen) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨rfl, hP.2⟩) (fun _ _ _ => le_rfl)
  have hparse := signalMsgParsePad0_sessOK hw hLenFit hIoApp hIoParse hser hLit hApp hParse
  let postQ : Env (wireSaltCtT :: Γ) → Option (lpubT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun ρ' r => ∀ pub, r = some pub →
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ').1.1.length + 8 ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8 ∧
      pub.2.2.1 = (envHd ρ').2
  have hsome : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ'' : Env (signalParsedT :: wireSaltCtT :: Γ) =>
        P1 (envTl ρ'') ∧
        ((envHd ρ'').2.1.length + (envHd ρ'').2.2.1.length +
          optBytesLen (envHd ρ'').2.2.2 ≤ (envHd (envTl ρ'')).1.1.length + 8))
      (liftReE C K Dh encPt encT decT lam I hw0
        (.some (.pair (.snd (.snd (.snd (.fst (.var .zero)))))
          (.pair (.fst (.snd (.snd (.var .zero))))
            (.pair (.snd (.var (.succ .zero))) (.snd (.snd (.snd (.var .zero)))))))))
      (fun ρ'' r => postQ (envTl ρ'') r) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ'' hp _ pub hpub => by
        rcases ρ'' with _ | ⟨⟨hdr, ct, pq, ad?⟩, _ | ⟨⟨⟨ser, tag⟩, salt⟩, ρ⟩⟩
        have h' : (hdr.2.2.2, (pq, (salt, ad?))) = pub := Option.some.inj hpub; subst h'
        have hlen : ser.length ≤ wLen := hp.1.2
        have hsum : ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8 := hp.2
        change pq.length + optBytesLen ad? ≤ ser.length + 8 ∧
          pq.length + optBytesLen ad? ≤ wLen + 8 ∧ salt = salt
        exact ⟨by omega, by omega, rfl⟩)
      (fun _ _ _ => le_rfl)
  have hbody := liftReE_caseOpt (Q := postQ)
    (Qa := fun (ρ' : Env (wireSaltCtT :: Γ)) (x : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      x.2.1.length + x.2.2.1.length + optBytesLen x.2.2.2 ≤ (envHd ρ').1.1.length + 8)
    hparse (fun _ x _ hx => by rcases x with ⟨hdr, ct, pq, ad?⟩; exact hx hdr ct pq ad? rfl)
    ((liftReE_none (t := lpubT) _).conseq (fun _ h => h)
      (fun _ _ _ hr _ hp => by rw [hr] at hp; cases hp) le_rfl) hsome
  exact (liftReE_letE hcV (hbody.conseq (fun _ h => ⟨h.1, h.2.2⟩) (fun ρ' _ h hr => by
    rcases ρ' with _ | ⟨x, ρ⟩; have hx : x = cSpec ρ := h.2.1; exact hx ▸ hr) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end PureOps

/-! ## §2. Small tabled `CKAOp`s (`lamI`, `eqPt`, `prngUp`, `ckaInitA`, `ckaSend`, `ckaRecv`) & `chainGenExpr` -/

section SmallTabledOps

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

/-- Predicate stating a CKA state `γ : Pt ⊕ BV256` encodes any `Pt` payload in `≤ ptCap` bits. -/
@[expose] def ckaStBitsLe {Pt : Type} [BitCodec Pt] (ptCap : ℕ) : Pt ⊕ BitVec 256 → Prop
  | .inl p => (BitCodec.encode p).length ≤ ptCap
  | .inr _ => True

private theorem ptBase_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop)
    {ptCap bBase : ℕ} (hPtFit : Fits w ptCap)
    (hBaseW : Wd.q (grpTag C K Dh encPt encT decT lam I .ptBase) () ≤ bBase)
    (hBaseA : ∀ p : Pt, A (grpTag C K Dh encPt encT decT lam I .ptBase) () p →
      (BitCodec.encode p).length ≤ ptCap) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inr .ptBase) .unit))
      (fun _ (p : Pt) => (BitCodec.encode p).length ≤ ptCap) bBase :=
  (liftReE_op_grp .ptBase (liftReE_unit P) (Bq := bBase)
    (fun _ u _ _ _ => by cases u; exact hBaseW)
    (fun _ u p _ _ _ hy => by cases u; exact ⟨lt_of_le_of_lt (hBaseA p hy) hPtFit, hBaseA p hy⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem ptDh_ok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {ptCap Bk Bp bDh : ℕ} (hPtFit : Fits w ptCap)
    {ek : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256}
    {ep : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ PtT}
    {Qk : Env Γ → BitVec 256 → Prop}
    (hk : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ek) Qk Bk)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ep)
      (fun _ (p : Pt) => (BitCodec.encode p).length ≤ ptCap) Bp)
    (hDhW : ∀ (k : BitVec 256) (p : Pt), (BitCodec.encode p).length ≤ ptCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) ≤ bDh)
    (hDhA : ∀ (k : BitVec 256) (p q : Pt), (BitCodec.encode p).length ≤ ptCap →
      A (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) q →
      (BitCodec.encode q).length ≤ ptCap) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inr .ptDh) (.pair ek ep)))
      (fun _ (q : Pt) => (BitCodec.encode q).length ≤ ptCap) (Bk + Bp + bDh) :=
  liftReE_op_grp .ptDh (liftReE_pair hk hp) (Bq := bDh)
    (fun _ kp _ hkp _ => hDhW kp.1 kp.2 hkp.2)
    (fun _ kp q _ hkp _ hy =>
      ⟨lt_of_le_of_lt (hDhA kp.1 kp.2 q hkp.2 hy) hPtFit, hDhA kp.1 kp.2 q hkp.2 hy⟩)

/-- **`lamIExpr`:** 1 tabled `.ptLam` query. -/
theorem lamIExpr_sessOK {ptCap bLam : ℕ} (hPtFit : Fits w ptCap)
    (hW : Wd.q (grpTag C K Dh encPt encT decT lam I .ptLam) () ≤ bLam)
    (hA : ∀ p : Pt, A (grpTag C K Dh encPt encT decT lam I .ptLam) () p →
      (BitCodec.encode p).length ≤ ptCap) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (lamIExpr ℓ Pt C Dh encPt encT lam))
      (fun _ p => (BitCodec.encode p).length ≤ ptCap) bLam := by
  dsimp only [lamIExpr, opGrp]
  exact (liftReE_op_grp .ptLam (liftReE_unit (fun _ => True)) (Bq := bLam)
    (fun _ x _ _ _ => by cases x; exact hW)
    (fun _ x p _ _ _ hy => by cases x; exact ⟨lt_of_le_of_lt (hA p hy) hPtFit, hA p hy⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`eqPtExpr` (`eqT` / `eqI`):** 1 tabled `.ptEq` query. -/
theorem eqPtExpr_sessOK {ptCap bEq : ℕ}
    (hW : ∀ a b : Pt, (BitCodec.encode a).length ≤ ptCap → (BitCodec.encode b).length ≤ ptCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (a, b) ≤ bEq) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).1).length ≤ ptCap ∧
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (eqPtExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) bEq := by
  dsimp only [eqPtExpr, opGrp]
  exact (liftReE_op_grp .ptEq (liftReE_var _ .zero) (Bq := bEq)
    (fun ρ x hP hx _ => by rcases ρ with _ | ⟨⟨a, b⟩, _⟩; rw [hx]; exact hW a b hP.1 hP.2)
    (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`prngUpExpr`:** 2 tabled group queries (`.extractPrfTag` → `.rootExpandPrg`). -/
theorem prngUpExpr_sessOK (hw : 64 ≤ w) {ptCap bExt bExp : ℕ}
    (hExt : ∀ (σ : BitVec 256) (p : Pt), (BitCodec.encode p).length ≤ ptCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .extractPrfTag) (σ, p) ≤ bExt)
    (hExp : ∀ (t : BitVec 256),
      Wd.q (grpTag C K Dh encPt encT decT lam I .rootExpandPrg) t ≤ bExp) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (prngUpExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (bExt + bExp) := by
  dsimp only [prngUpExpr, opGrp]
  have h1 : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap)
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inr .extractPrfTag) (.var .zero)))
      (fun _ _ => True) (0 + bExt) :=
    liftReE_op_grp .extractPrfTag
      (liftReE_var (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap) .zero) (Bq := bExt) (Q := fun _ _ => True)
      (fun ρ x hP hx _ => by rcases ρ with _ | ⟨⟨σ, p⟩, _⟩; rw [hx]; exact hExt σ p hP)
      (fun _ _ y _ _ _ _ => ⟨valFitsW_bv256 hw y, trivial⟩)
  exact (liftReE_op_grp .rootExpandPrg h1 (Bq := bExp) (Q := fun _ _ => True)
    (fun _ y _ _ _ => hExp y)
    (fun _ _ z _ _ _ _ => ⟨⟨valFitsW_bv256 hw z.1, valFitsW_bv256 hw z.2⟩, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`ckaInitAExpr`:** `.inl (ptDh (kc, ptBase))` (2 tabled group queries). -/
theorem ckaInitAExpr_sessOK {ptCap bBase bDh : ℕ} (hPtFit : Fits w ptCap)
    (hBaseW : Wd.q (grpTag C K Dh encPt encT decT lam I .ptBase) () ≤ bBase)
    (hBaseA : ∀ p : Pt, A (grpTag C K Dh encPt encT decT lam I .ptBase) () p →
      (BitCodec.encode p).length ≤ ptCap)
    (hDhW : ∀ (k : BitVec 256) (p : Pt), (BitCodec.encode p).length ≤ ptCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) ≤ bDh)
    (hDhA : ∀ (k : BitVec 256) (p q : Pt), (BitCodec.encode p).length ≤ ptCap →
      A (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) q →
      (BitCodec.encode q).length ≤ ptCap) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (ckaInitAExpr ℓ Pt C Dh encPt encT lam))
      (fun _ γ => ckaStBitsLe ptCap γ) (bBase + bDh) := by
  dsimp only [ckaInitAExpr, opGrp]
  have hdh := ptDh_ok hPtFit (liftReE_var (fun _ : Env [BV256, .prod IdKey IdKey] => True) .zero)
    (ptBase_ok _ hPtFit hBaseW hBaseA) hDhW hDhA
  exact (liftReE_inl (t₂ := BV256) hdh).conseq (fun _ h => h)
    (fun _ _ _ ⟨p, hp, hEq⟩ => by rw [hEq]; exact hp) (by omega)

/-- **`ckaSendExpr`:** `caseSum` over `γ` (at most `bBase + bDh + max bBase bDh`). -/
theorem ckaSendExpr_sessOK {ptCap bBase bDh : ℕ} (hPtFit : Fits w ptCap)
    (hBaseW : Wd.q (grpTag C K Dh encPt encT decT lam I .ptBase) () ≤ bBase)
    (hBaseA : ∀ p : Pt, A (grpTag C K Dh encPt encT decT lam I .ptBase) () p →
      (BitCodec.encode p).length ≤ ptCap)
    (hDhW : ∀ (k : BitVec 256) (p : Pt), (BitCodec.encode p).length ≤ ptCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) ≤ bDh)
    (hDhA : ∀ (k : BitVec 256) (p q : Pt), (BitCodec.encode p).length ≤ ptCap →
      A (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) q →
      (BitCodec.encode q).length ≤ ptCap) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] => ckaStBitsLe ptCap (envHd ρ).1)
      (liftReE C K Dh encPt encT decT lam I hw0 (ckaSendExpr ℓ Pt C Dh encPt encT lam))
      (fun _ res => ckaStBitsLe ptCap res.1 ∧
        (BitCodec.encode res.2.1).length ≤ ptCap ∧ (BitCodec.encode res.2.2).length ≤ ptCap)
      (bBase + bDh + max bBase bDh) := by
  dsimp only [ckaSendExpr, opGrp]
  let P0 : Env [.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) BV256, .prod IdKey IdKey] → Prop :=
    fun ρ => ckaStBitsLe ptCap (envHd ρ).1
  let PL : Env (PtT :: .prod (ckaStT (ℓ := ℓ) (Pt := Pt)) BV256 :: [.prod IdKey IdKey]) → Prop :=
    fun ρ' => P0 (envTl ρ') ∧ (BitCodec.encode (envHd ρ' : Pt)).length ≤ ptCap
  let PR : Env (BV256 :: .prod (ckaStT (ℓ := ℓ) (Pt := Pt)) BV256 :: [.prod IdKey IdKey]) → Prop :=
    fun ρ' => P0 (envTl ρ') ∧ True
  have hscr := liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P0 .zero)
  have hxL := liftReE_snd (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) PL (.succ .zero))
  have hxR := liftReE_snd (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) PR (.succ .zero))
  have hbaseL := ptBase_ok PL hPtFit hBaseW hBaseA
  have hbaseR := ptBase_ok PR hPtFit hBaseW hBaseA
  have hp0 : SessOK w (aEnc ℓ Pt) A Wd PL (liftReE C K Dh encPt encT decT lam I hw0 (.var .zero))
      (fun _ (p : Pt) => (BitCodec.encode p).length ≤ ptCap) 0 :=
    (liftReE_var PL .zero).conseq (fun _ h => h)
      (fun ρ' _ hP hEq => by rcases ρ' with _ | ⟨_, _⟩; exact hEq ▸ hP.2) le_rfl
  let Qsend : (Ty.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod PtT PtT)).denote → Prop :=
    fun res => ckaStBitsLe ptCap res.1 ∧
      (BitCodec.encode res.2.1).length ≤ ptCap ∧ (BitCodec.encode res.2.2).length ≤ ptCap
  have hL : SessOK w (aEnc ℓ Pt) A Wd PL _ (fun _ res => Qsend res)
      (bBase + bDh + max bBase bDh) :=
    (liftReE_pair (liftReE_inr (t₁ := PtT) hxL)
      (liftReE_pair (ptDh_ok hPtFit hxL hbaseL hDhW hDhA) (ptDh_ok hPtFit hxL hp0 hDhW hDhA))).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨_, _, h1'⟩, h2, h3⟩ => ⟨by rw [h1']; trivial, h2, h3⟩) (by omega)
  have hR : SessOK w (aEnc ℓ Pt) A Wd PR _ (fun _ res => Qsend res)
      (bBase + bDh + max bBase bDh) :=
    (liftReE_pair (liftReE_inr (t₁ := PtT) hxR)
      (liftReE_pair (ptDh_ok hPtFit hxR hbaseR hDhW hDhA) hbaseR)).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨_, _, h1'⟩, h2, h3⟩ => ⟨by rw [h1']; trivial, h2, h3⟩) (by omega)
  exact (liftReE_caseSum (Qa := fun _ (p : Pt) => (BitCodec.encode p).length ≤ ptCap)
    (Qb := fun _ (_ : BitVec 256) => True) hscr
    (fun ρ p hP ⟨_, h1, h2⟩ => by
      rcases ρ with _ | ⟨⟨γ, _⟩, _⟩
      change ckaStBitsLe ptCap γ at hP; rw [h1] at h2; change Sum.inl p = γ at h2
      rw [← h2] at hP; exact hP)
    (fun _ _ _ _ => trivial) hL hR).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`ckaRecvExpr`:** `caseSum` over `γ`, issuing **1** query (`ptBase` or `ptDh`). -/
theorem ckaRecvExpr_sessOK {ptCap bBase bDh : ℕ} (hPtFit : Fits w ptCap)
    (hBaseW : Wd.q (grpTag C K Dh encPt encT decT lam I .ptBase) () ≤ bBase)
    (hBaseA : ∀ p : Pt, A (grpTag C K Dh encPt encT decT lam I .ptBase) () p →
      (BitCodec.encode p).length ≤ ptCap)
    (hDhW : ∀ (k : BitVec 256) (p : Pt), (BitCodec.encode p).length ≤ ptCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) ≤ bDh)
    (hDhA : ∀ (k : BitVec 256) (p q : Pt), (BitCodec.encode p).length ≤ ptCap →
      A (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) q →
      (BitCodec.encode q).length ≤ ptCap) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] => (BitCodec.encode ((envHd ρ).2 : Pt)).length ≤ ptCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (ckaRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ res => ckaStBitsLe ptCap res.1 ∧ (BitCodec.encode res.2).length ≤ ptCap)
      (max bBase bDh) := by
  dsimp only [ckaRecvExpr, opGrp]
  let P0 : Env [.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) PtT, .prod IdKey IdKey] → Prop :=
    fun ρ => (BitCodec.encode ((envHd ρ).2 : Pt)).length ≤ ptCap
  let PLr : Env (PtT :: .prod (ckaStT (ℓ := ℓ) (Pt := Pt)) PtT :: [.prod IdKey IdKey]) → Prop :=
    fun ρ' => P0 (envTl ρ') ∧ True
  let PRr : Env (BV256 :: .prod (ckaStT (ℓ := ℓ) (Pt := Pt)) PtT :: [.prod IdKey IdKey]) → Prop :=
    fun ρ' => P0 (envTl ρ') ∧ True
  have hscr := liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P0 .zero)
  have htL : SessOK w (aEnc ℓ Pt) A Wd PLr (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.var (.succ .zero))))
      (fun _ (t : Pt) => (BitCodec.encode t).length ≤ ptCap) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1) (fun _ _ _ => le_rfl)
  have htR : SessOK w (aEnc ℓ Pt) A Wd PRr (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.var (.succ .zero))))
      (fun _ (t : Pt) => (BitCodec.encode t).length ≤ ptCap) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1) (fun _ _ _ => le_rfl)
  let Qrecv : (Ty.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) PtT).denote → Prop :=
    fun res => ckaStBitsLe ptCap res.1 ∧ (BitCodec.encode res.2).length ≤ ptCap
  have hL : SessOK w (aEnc ℓ Pt) A Wd PLr _ (fun _ res => Qrecv res) (max bBase bDh) :=
    (liftReE_pair (liftReE_inl (t₂ := BV256) htL) (ptBase_ok PLr hPtFit hBaseW hBaseA)).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨_, ht, hres⟩, h2⟩ => ⟨hres ▸ ht, h2⟩) (by omega)
  have hR : SessOK w (aEnc ℓ Pt) A Wd PRr _ (fun _ res => Qrecv res) (max bBase bDh) :=
    (liftReE_pair (liftReE_inl (t₂ := BV256) htR)
      (ptDh_ok hPtFit (liftReE_var PRr .zero) htR hDhW hDhA)).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨_, ht, hres⟩, h2⟩ => ⟨hres ▸ ht, h2⟩) (by omega)
  exact (liftReE_caseSum hscr (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hL hR).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`chainGenExpr`:** 2 tabled `.hmacSha256Op 1` queries (`[chainKeySeed]`, `[messageKeySeed]`). -/
theorem chainGenExpr_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (hw : 64 ≤ w) {Bck bLitC bLitM bHmac : ℕ}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256)
    (hck : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ck)
      (fun _ _ => True) Bck)
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (chainGenExpr ℓ Pt C Dh encPt encT lam ck))
      (fun _ _ => True) (Bck + bLitC + bLitM + 2 * bHmac) := by
  dsimp only [chainGenExpr, opSym, opPure]
  let P1 : Env (BV256 :: Γ) → Prop := fun ρ' => P (envTl ρ') ∧ True
  have mkHmac : ∀ (b : BitVec 8) (bound : ℕ),
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [b])) () ≤ bound →
      SessOK w (aEnc ℓ Pt) A Wd P1
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (Sum.inl (Sum.inr (Sum.inr (.hmacSha256Op 1))))
            (.pair (.var .zero) (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (Sum.inl (Sum.inl (.bytesLit 1 [b]))) .unit))))
        (fun _ _ => True) (0 + bound + bHmac) := fun b bound hb =>
    liftReE_op_sym (.hmacSha256Op 1)
      (liftReE_pair (liftReE_var P1 .zero)
        (liftReE_of_qFree (Q := fun _ (s : List (BitVec 8)) => s = [b]) _ rfl
          (fun _ _ _ => ⟨trivial, valFitsW_bytes_of_le (M := 1) (fits_small_w hw (by norm_num)) le_rfl,
            fits_opIo_small hw (by decide : 1 + ((1 + 31) / 32 + 1) ≤ 10000)⟩)
          (fun _ _ _ => rfl)
          (fun _ _ _ => by change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [b])) () ≤ bound; omega)))
      (Bq := bHmac) (Q := fun _ _ => True)
      (fun _ ks _ hks _ => hHmac ks.1 ks.2 (by rw [hks.2]; rfl))
      (fun _ _ y _ _ _ _ => ⟨valFitsW_bv256 hw y, trivial⟩)
  exact (liftReE_letE (Qb := fun _ _ => True) hck
    ((liftReE_pair (mkHmac chainKeySeed bLitC hLitC) (mkHmac messageKeySeed bLitM hLitM)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-! ## §3. `aeadEncExpr` and `fsSendExpr` (`fsSend` macro) -/

/-- `bits n ≤ w` whenever `Fits w n` (`n < 2 ^ w`) and `1 ≤ w`. -/
theorem bits_le_of_fits {w n : ℕ} (hw : 1 ≤ w) (hn : Fits w n) :
    ReductionDsl.bits n ≤ w := by
  change Nat.log 2 n + 1 ≤ w
  by_cases hz : n = 0
  · subst hz; simp; exact hw
  · exact Nat.log_lt_of_lt_pow hz hn

/-- For `64 ≤ w`, `16 * w * (w + 10) < 2 ^ w` unconditionally (used for `u32OfNat` `ioW`). -/
theorem fits_u32OfNat_ioW {w n : ℕ} (hw : 64 ≤ w) (hn : Fits w n) :
    Fits w (opFitsK * w * (ReductionDsl.bits n / 256 + 1 + 1 + 1)) := by
  have hb : ReductionDsl.bits n ≤ w := bits_le_of_fits (by omega) hn
  have hstep : ∀ k : ℕ, 64 ≤ k → 16 * k * (k + 3) < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [Nat.pow_succ]; nlinarith
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : ReductionDsl.bits n / 256 + 1 + 1 + 1 ≤ w + 3))
    (hstep w hw)

/-- Generic `Option Pt` predicate lift. -/
@[expose] def optPtPred {Pt : Type} (PtPre : Pt → Prop) (op : Option Pt) : Prop :=
  match op with
  | none => True
  | some p => PtPre p

/-- Point-encoding `Option Pt` bit-length bound. -/
@[expose] def optPtBitsLe {Pt : Type} [BitCodec Pt] (ptCap : ℕ) (op : Option Pt) : Prop :=
  match op with
  | none => True
  | some p => (BitCodec.encode p).length ≤ ptCap

private theorem bits_le_succ_nat (n : ℕ) : ReductionDsl.bits n ≤ n + 1 :=
  Nat.add_le_add_right (Nat.log_le_self 2 n) 1

/-- Parametric helper for `.caseOpt optPt (pkLitExpr dummyKey) (opPtEncPk (.var .zero))`
under an arbitrary point precondition `PtPre`. -/
theorem srkExpr_sessOK_gen {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (hw : 64 ≤ w) {PtPre : Pt → Prop} {Bo bPkLit bPkOf bPtEnc : ℕ}
    (eOpt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt PtT))
    (heOpt : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eOpt)
      (fun _ op => optPtPred PtPre op) Bo)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, PtPre p → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (.caseOpt eOpt (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
          (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))
      (fun _ _ => True) (Bo + max (bPkLit + bPkOf) bPtEnc) := by
  let PSome : Env (PtT :: Γ) → Prop := fun ρ' => P (envTl ρ') ∧ PtPre (envHd ρ' : Pt)
  have hNone := (pkLitExpr_sessOK (I := I) (A := A) (Wd := Wd) hw dummyKey hPkLit hPkOf
    (P := fun ρ => P ρ ∧ optPtPred PtPre none)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (le_max_left _ bPtEnc)
  have hSome : SessOK w (aEnc ℓ Pt) A Wd PSome
      (liftReE C K Dh encPt encT decT lam I hw0 (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))
      (fun _ _ => True) (max (bPkLit + bPkOf) bPtEnc) :=
    (liftReE_op_ptEncPk (liftReE_var PSome .zero) (Bq := bPtEnc) (Q := fun _ _ => True)
      (fun ρ' p hP hp _ => by rcases ρ' with _ | ⟨p0, _⟩; rw [hp]; exact hPtEnc p0 hP.2)
      (fun _ _ pk _ _ _ _ => ⟨valFitsW_pk hw pk, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : 0 + bPtEnc ≤ max (bPkLit + bPkOf) bPtEnc)
  exact (liftReE_caseOpt (Qa := fun (_ : Env Γ) (p : Pt) => PtPre p)
    heOpt (fun _ _ _ hp => hp) hNone hSome).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Shared helper for `.caseOpt optPt (pkLitExpr dummyKey) (opPtEncPk (.var .zero))`
appearing in both `aeadEncExpr` and `aeadDecExpr`. -/
theorem srkExpr_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (hw : 64 ≤ w) {ptCap Bo bPkLit bPkOf bPtEnc : ℕ}
    (eOpt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt PtT))
    (heOpt : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eOpt)
      (fun _ op => optPtBitsLe ptCap op) Bo)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (.caseOpt eOpt (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
          (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))
      (fun _ _ => True) (Bo + max (bPkLit + bPkOf) bPtEnc) :=
  srkExpr_sessOK_gen hw (PtPre := fun p => (BitCodec.encode p).length ≤ ptCap) eOpt
    (heOpt.conseq (fun _ h => h) (fun _ op _ hop => by cases op <;> exact hop) le_rfl)
    hPkLit hPkOf hPtEnc

/-- Shared `deriveMsgKeys (eSeed, (u32Lit 0, some eSalt))` certificate used by both
`aeadEncExpr_core` and `Fig8CkaFsRecvLift.aeadDecExpr_core`. -/
theorem deriveMsgKeys_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (hw : 64 ≤ w) {Bs Ba bU32Lit bDerive : ℕ}
    {eSeed : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256}
    {eSalt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256}
    {Qs Qa}
    (hSeed : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eSeed) Qs Bs)
    (hSalt : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eSalt) Qa Ba)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inr (Sum.inr .deriveMsgKeys)))
          (.pair eSeed (.pair (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (Sum.inl (Sum.inl (.u32Lit 0#32))) .unit) (.some eSalt)))))
      (fun _ _ => True) (Bs + Ba + bU32Lit + bDerive) := by
  have hmU32 : SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inl (.u32Lit 0#32))) .unit))
      (fun _ _ => True) (0 + bU32Lit) :=
    liftReE_op_atomicPure (.u32Lit 0#32) (liftReE_unit P) (Q := fun _ _ => True)
      (Bo := bU32Lit) (fun _ u _ _ _ => by
        cases u
        exact ⟨valFitsW_u32 hw 0#32, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000), hU32Lit, trivial⟩)
  exact (liftReE_op_sym .deriveMsgKeys
    (liftReE_pair hSeed (liftReE_pair hmU32 (liftReE_some hSalt))) (Bq := bDerive)
    (Q := fun _ _ => True) (fun _ x _ _ _ => hDerive x)
    (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2.1,
      valFitsW_bv128 hw y.2.2.1, valFitsW_u32 hw y.2.2.2⟩, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Parametric core **`aeadEncExpr`** certificate (arbitrary `PtPre` & `IdxPre`, tight `min` I/O bound). -/
theorem aeadEncExpr_core (hw : 64 ≤ w)
    {PtPre : Pt → Prop} {IdxPre : ℕ → Prop} {pqCap adCap ctCap rawCap : ℕ}
    (hRawFits : Fits w (9 * rawCap + 1))
    (hCtFits : Fits w (9 * ctCap + 1))
    (hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) +
      (min (w / 256) ((rawCap + 1) / 256) + 1) + ((rawCap + 31) / 32 + 1) + 4)))
    {bU32Lit bDerive bAesEnc bPkLit bPkOf bPtEnc bU8Lit bU32OfNat bSigEnc
      bBLen bBTake bBDrop bBTakeK bToU64 : ℕ}
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hAesEncW : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ≤ bAesEnc)
    (hAesEncA : ∀ x ct, A (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ct →
      ct.length ≤ ctCap)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, PtPre p → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU32OfNat : ∀ n : ℕ, Fits w n → IdxPre n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hSigEncW : ∀ hdr ct pq ad? idS idR mk,
      ct.length ≤ ctCap → pq.length ≤ pqCap → optBytesLen ad? ≤ adCap →
      Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgEncode)
        (hdr, (ct, (pq, (ad?, (idS, (idR, mk)))))) ≤ bSigEnc)
    (hSigEncA : ∀ x raw, A (symTag C K Dh encPt encT decT lam I .signalMsgEncode) x raw →
      raw.length ≤ rawCap)
    (hBLen : ∀ raw : List (BitVec 8), raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLen 32)) raw ≤ bBLen)
    (hBTake : ∀ (n : ℕ) (raw : List (BitVec 8)), n ≤ rawCap → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTake 32)) (n, raw) ≤ bBTake)
    (hBDrop : ∀ (n : ℕ) (raw : List (BitVec 8)), n = raw.length - 8 → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesDrop 32)) (n, raw) ≤ bBDrop)
    (hBTakeK : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTakeK 32 8)) bs ≤ bBTakeK)
    (hToU64 : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesToU64Le) bs ≤ bToU64) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT), .prod IdKey IdKey] =>
        let ad := (envHd ρ).2.1
        IdxPre (ad.1.1 - 1) ∧ optPtPred PtPre ad.1.2.2 ∧
        ad.2.2.1.length ≤ pqCap ∧ optBytesLen ad.2.2.2.2 ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (aeadEncExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res => res.1.1.length ≤ rawCap ∧ res.2 = (envHd ρ).2.1.2.2.2.1)
      (bU32Lit + bDerive + bAesEnc + bU8Lit + max (bPkLit + bPkOf) bPtEnc +
        bU32OfNat + bSigEnc + bBLen + bBTake + bBLen + bBDrop + bBTakeK + bToU64) := by
  dsimp only [aeadEncExpr, opSym, opPure]
  let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let P0 : Env [argT, .prod IdKey IdKey] → Prop := fun ρ =>
    let ad := (envHd ρ).2.1
    IdxPre (ad.1.1 - 1) ∧ optPtPred PtPre ad.1.2.2 ∧
    ad.2.2.1.length ≤ pqCap ∧ optBytesLen ad.2.2.2.2 ≤ adCap
  let P1 : Env (mksT :: [argT, .prod IdKey IdKey]) → Prop := fun ρ' => P0 (envTl ρ') ∧ True
  let P2 : Env (B 32 :: mksT :: [argT, .prod IdKey IdKey]) → Prop :=
    fun ρ'' => P1 (envTl ρ'') ∧ (envHd ρ'').length ≤ rawCap
  have hbitsMin : ∀ n : ℕ, Fits w n → n ≤ rawCap →
      ReductionDsl.bits n / 256 ≤ min (w / 256) ((rawCap + 1) / 256) := fun n hn hle =>
    Nat.le_min.mpr ⟨Nat.div_le_div_right (bits_le_of_fits (by omega) hn),
      Nat.div_le_div_right ((bits_le_succ_nat n).trans (Nat.add_le_add_right hle 1))⟩
  have hv0 := liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P0
    (.zero : Var [argT, .prod IdKey IdKey] argT)
  have hmMks := deriveMsgKeys_sessOK hw (liftReE_fst hv0)
    (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_snd hv0))))))
    hU32Lit hDerive
  have hv1 := liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P1 (.succ .zero)
  have hct := liftReE_op_sym .aes256CbcEnc
    (liftReE_of_qFree (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (P := P1)
      (Q := fun _ _ => True) (B := 0)
      (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.var (.succ .zero))))))
      rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
    (Bq := bAesEnc) (Q := fun _ (ct : List (BitVec 8)) => ct.length ≤ ctCap)
    (fun _ x _ _ _ => hAesEncW x)
    (fun _ x ct _ _ _ hA => ⟨valFitsW_bytes_of_le (M := ctCap) hCtFits (hAesEncA x ct hA), hAesEncA x ct hA⟩)
  have hsrk := srkExpr_sessOK_gen hw _
    (liftReE_of_qFree (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (P := P1)
      (Q := fun _ op => optPtPred PtPre op) (B := 0)
      (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))
      rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.2.1)
      (fun _ _ _ => le_rfl))
    hPkLit hPkOf hPtEnc
  have hu8 := liftReE_op_atomicPure (A := A) (.u8Lit currentVersion) (liftReE_unit P1)
    (Q := fun _ _ => True) (Bo := bU8Lit) (fun _ u _ _ _ => by
      cases u
      exact ⟨valFitsW_u8 hw currentVersion, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000), hU8Lit, trivial⟩)
  have hctr := liftReE_op_atomicPure (A := A) .u32OfNat
    (liftReE_of_qFree (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (P := P1)
      (Q := fun _ n => IdxPre n) (B := 0) (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1))
      rfl (fun _ _ _ => ⟨trivial, fits_small_w hw (by norm_num)⟩)
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.1) (fun _ _ _ => le_rfl))
    (Q := fun _ _ => True) (Bo := bU32OfNat)
    (fun _ n _ hidx hn => ⟨valFitsW_u32 hw _, fits_u32OfNat_ioW hw hn, hU32OfNat n hn hidx, trivial⟩)
  have hids : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0
        (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))) (.nat 1))
          (.var (.succ (.succ .zero)))
          (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ .zero)))))))
      (fun _ _ => True) 0 :=
    liftReE_of_qFree _ rfl (fun ρ' _ _ => by
      rcases ρ' with _ | ⟨_, _ | ⟨a, _ | ⟨_, _⟩⟩⟩
      refine ⟨⟨⟨fits_small_w hw (by norm_num), trivial⟩, fits_small_w hw (by norm_num)⟩, ?_⟩
      by_cases he : a.2.1.1.2.1 % 2 = 1 <;>
        (change (if decide (a.2.1.1.2.1 % 2 = 1) = true then True else True ∧ True); simp [he]))
      (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  have hpq : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))
      (fun _ (pq : List (BitVec 8)) => pq.length ≤ pqCap) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.2.2.1) (fun _ _ _ => le_rfl)
  have had : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))))
      (fun _ (ad? : Option (List (BitVec 8))) => optBytesLen ad? ≤ adCap) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.2.2.2) (fun _ _ _ => le_rfl)
  have hshdr := liftReE_pair hu8 (liftReE_pair hsrk (liftReE_pair hctr
    (liftReE_fst (liftReE_snd (liftReE_fst (liftReE_snd hv1))))))
  have hraw := liftReE_op_sym .signalMsgEncode
    (liftReE_pair hshdr (liftReE_pair hct (liftReE_pair hpq (liftReE_pair had
      (liftReE_pair (liftReE_fst hids) (liftReE_pair (liftReE_snd hids)
        (liftReE_fst (liftReE_snd (liftReE_var P1 .zero)))))))))
    (Bq := bSigEnc) (Q := fun _ (raw : List (BitVec 8)) => raw.length ≤ rawCap)
    (fun _ x _ hx _ => hSigEncW x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2 hx.2.1 hx.2.2.1 hx.2.2.2.1)
    (fun _ x raw _ _ _ hA => ⟨valFitsW_bytes_of_le (M := rawCap) hRawFits (hSigEncA x raw hA),
      hSigEncA x raw hA⟩)
  have hbl := liftReE_op_atomicPure (enc := aEnc ℓ Pt) (A := A) (.bytesLen 32) (liftReE_var P2 .zero) (Bo := bBLen)
    (Q := fun (ρ' : Env (B 32 :: mksT :: [argT, .prod IdKey IdKey])) n => n = (envHd ρ').length)
    (fun ρ' raw hP hraw _ => by
      rcases ρ' with _ | ⟨raw0, _⟩; subst hraw
      have hle : raw.length ≤ rawCap := hP.2
      have hrlFits : Fits w raw.length := lt_of_le_of_lt (by omega : raw.length ≤ 9 * rawCap + 1) hRawFits
      have hbm := hbitsMin raw.length hrlFits hle
      have hd := Nat.div_le_div_right (c := 32) (by omega : raw.length + 31 ≤ rawCap + 31)
      refine ⟨hrlFits, lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoBytes, hBLen raw hle, rfl⟩
      change ((raw.length + 31) / 32 + 1) + (ReductionDsl.bits raw.length / 256 + 1) + 1 ≤ _; omega)
  have hmkLen := (liftReE_sub hbl (liftReE_nat P2 8 (fits_small_w hw (by norm_num)))).conseq
    (Q' := fun (ρ' : Env (B 32 :: mksT :: [argT, .prod IdKey IdKey])) n => n = (envHd ρ').length - 8)
    (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hsub⟩ => by rw [hsub, h1, h2]) le_rfl
  have hser := liftReE_op_atomicPure (.bytesTake 32) (liftReE_pair hmkLen (liftReE_var P2 .zero))
    (Bo := bBTake) (Q := fun _ (ser : List (BitVec 8)) => ser.length ≤ rawCap)
    (fun ρ' p hP hp hfp => by
      rcases ρ' with _ | ⟨raw0, _⟩
      have hrawLe : p.2.length ≤ rawCap := hp.2 ▸ hP.2
      have hnLe : p.1 ≤ rawCap := by rw [hp.1]; exact (Nat.sub_le _ _).trans hP.2
      have htLe : (p.2.take p.1).length ≤ rawCap := le_trans (List.length_take_le' _ _) hrawLe
      have hbm := hbitsMin p.1 hfp.1 hnLe
      have hd1 := Nat.div_le_div_right (c := 32) (by omega : p.2.length + 31 ≤ rawCap + 31)
      have hd2 := Nat.div_le_div_right (c := 32) (by omega : (p.2.take p.1).length + 31 ≤ rawCap + 31)
      refine ⟨valFitsW_bytes_of_le (M := rawCap) hRawFits htLe,
        lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoBytes, hBTake p.1 p.2 hnLe hrawLe, htLe⟩
      change (1 + (ReductionDsl.bits p.1 / 256 + 1) + ((p.2.length + 31) / 32 + 1)) +
        (((p.2.take p.1).length + 31) / 32 + 1) + 1 ≤ _; omega)
  have h8Fit : Fits w (9 * 8 + 1) := fits_small_w hw (by norm_num)
  have hdrop := liftReE_op_atomicPure (.bytesDrop 32) (liftReE_pair hmkLen (liftReE_var P2 .zero))
    (Bo := bBDrop) (Q := fun _ (bs : List (BitVec 8)) => bs.length ≤ 8)
    (fun ρ' p hP hp hfp => by
      rcases ρ' with _ | ⟨raw0, _⟩
      have hrawLe : p.2.length ≤ rawCap := hp.2 ▸ hP.2
      have hnEq : p.1 = p.2.length - 8 := by rw [hp.1, hp.2]; rfl
      have hnLe : p.1 ≤ rawCap := by rw [hnEq]; exact (Nat.sub_le _ _).trans hrawLe
      have hdropLe : (p.2.drop p.1).length ≤ 8 := by rw [List.length_drop, hnEq]; omega
      have hbm := hbitsMin p.1 hfp.1 hnLe
      have hd1 := Nat.div_le_div_right (c := 32) (by omega : p.2.length + 31 ≤ rawCap + 31)
      refine ⟨valFitsW_bytes_of_le (M := 8) h8Fit hdropLe,
        lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoBytes, hBDrop p.1 p.2 hnEq hrawLe, hdropLe⟩
      change (1 + (ReductionDsl.bits p.1 / 256 + 1) + ((p.2.length + 31) / 32 + 1)) +
        (((p.2.drop p.1).length + 31) / 32 + 1) + 1 ≤ _
      have : ((p.2.drop p.1).length + 31) / 32 ≤ 1 := by omega
      omega)
  have htakeK := liftReE_op_atomicPure (.bytesTakeK 32 8) hdrop (Bo := bBTakeK)
    (Q := fun _ (bs : List (BitVec 8)) => bs.length ≤ 8)
    (fun _ bs _ hbs _ => by
      have htk : (bs.take 8).length ≤ 8 := le_trans (List.length_take_le' _ _) hbs
      refine ⟨valFitsW_bytes_of_le (M := 8) h8Fit htk, fits_opIo_small hw ?_, hBTakeK bs hbs, htk⟩
      change ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) ≤ 10000; omega)
  have htag := liftReE_op_atomicPure .bytesToU64Le htakeK (Q := fun _ _ => True) (Bo := bToU64)
    (fun _ bs _ hbs _ => by
      refine ⟨valFitsW_u64 hw _, fits_opIo_small hw ?_, hToU64 bs hbs, trivial⟩
      change ((bs.length + 31) / 32 + 1) + 1 ≤ 10000; omega)
  have hsalt2 : SessOK w (aEnc ℓ Pt) A Wd P2
      (liftReE C K Dh encPt encT decT lam I hw0
        (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
      (fun ρ'' s => s = (envHd (envTl (envTl ρ''))).2.1.2.2.2.1) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl) (fun _ _ _ => le_rfl)
  have hlet1 := liftReE_letE
    (Qb := fun (ρ' : Env (mksT :: [argT, .prod IdKey IdKey]))
        (res : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) =>
      res.1.1.length ≤ rawCap ∧ res.2 = (envHd (envTl ρ')).2.1.2.2.2.1)
    hraw ((liftReE_pair (liftReE_pair hser htag) hsalt2).conseq
      (Q' := fun (ρ'' : Env (B 32 :: mksT :: [argT, .prod IdKey IdKey]))
          (res : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) =>
        res.1.1.length ≤ rawCap ∧ res.2 = (envHd (envTl (envTl ρ''))).2.1.2.2.2.1)
      (fun _ h => h) (fun _ _ _ ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩) le_rfl)
  exact (liftReE_letE
    (Qb := fun (ρ : Env [argT, .prod IdKey IdKey])
        (res : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) =>
      res.1.1.length ≤ rawCap ∧ res.2 = (envHd ρ).2.1.2.2.2.1)
    hmMks hlet1).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`aeadEncExpr` (`fsSend` payload encryption):** wraps `deriveMsgKeys`, `aes256CbcEnc`,
optional `ptEncPk` (`dummyKey` fallback), `signalMsgEncode`, `bytesLen`/`bytesTake`/
`bytesDrop`/`bytesTakeK`/`bytesToU64Le`. -/
theorem aeadEncExpr_fits (hw : 64 ≤ w)
    {ptCap pqCap adCap ctCap rawCap : ℕ}
    (hRawFits : Fits w (9 * rawCap + 1))
    (hCtFits : Fits w (9 * ctCap + 1))
    (hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + (w + 1) +
      ((rawCap + 31) / 32 + 1) + 4)))
    {bU32Lit bDerive bAesEnc bPkLit bPkOf bPtEnc bU8Lit bU32OfNat bSigEnc
      bBLen bBTake bBDrop bBTakeK bToU64 : ℕ}
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hAesEncW : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ≤ bAesEnc)
    (hAesEncA : ∀ x ct, A (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ct →
      ct.length ≤ ctCap)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU32OfNat : ∀ n : ℕ, Fits w n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hSigEncW : ∀ hdr ct pq ad? idS idR mk,
      ct.length ≤ ctCap → pq.length ≤ pqCap → optBytesLen ad? ≤ adCap →
      Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgEncode)
        (hdr, (ct, (pq, (ad?, (idS, (idR, mk)))))) ≤ bSigEnc)
    (hSigEncA : ∀ x raw, A (symTag C K Dh encPt encT decT lam I .signalMsgEncode) x raw →
      raw.length ≤ rawCap)
    (hBLen : ∀ raw : List (BitVec 8), raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLen 32)) raw ≤ bBLen)
    (hBTake : ∀ (n : ℕ) (raw : List (BitVec 8)), n ≤ rawCap → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTake 32)) (n, raw) ≤ bBTake)
    (hBDrop : ∀ (n : ℕ) (raw : List (BitVec 8)), n = raw.length - 8 → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesDrop 32)) (n, raw) ≤ bBDrop)
    (hBTakeK : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTakeK 32 8)) bs ≤ bBTakeK)
    (hToU64 : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesToU64Le) bs ≤ bToU64) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT), .prod IdKey IdKey] =>
        let ad := (envHd ρ).2.1
        optPtBitsLe ptCap ad.1.2.2 ∧ ad.2.2.1.length ≤ pqCap ∧ optBytesLen ad.2.2.2.2 ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (aeadEncExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res => res.1.1.length ≤ rawCap ∧ res.2 = (envHd ρ).2.1.2.2.2.1)
      (bU32Lit + bDerive + bAesEnc + bU8Lit + max (bPkLit + bPkOf) bPtEnc +
        bU32OfNat + bSigEnc + bBLen + bBTake + bBLen + bBDrop + bBTakeK + bToU64) :=
  (aeadEncExpr_core hw (PtPre := fun p => (BitCodec.encode p).length ≤ ptCap) (IdxPre := fun _ => True)
    hRawFits hCtFits (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by
      have : min (w / 256) ((rawCap + 1) / 256) ≤ w / 256 := Nat.min_le_left _ _; omega)) hIoBytes)
    hU32Lit hDerive hAesEncW hAesEncA hPkLit hPkOf hPtEnc hU8Lit (fun n hn _ => hU32OfNat n hn)
    hSigEncW hSigEncA hBLen hBTake hBDrop hBTakeK hToU64).conseq
    (fun ρ h => ⟨trivial, by have h1 := h.1; revert h1; cases (envHd ρ).2.1.1.2.2 <;> exact id, h.2.1, h.2.2⟩)
    (fun _ _ _ h => h) le_rfl

/-- Parametric core **`fsSendExpr`** certificate (arbitrary `PtPre` & `IdxPre`). -/
theorem fsSendExpr_core (hw : 64 ≤ w)
    {PtPre : Pt → Prop} {IdxPre : ℕ → Prop} {pqCap adCap ctCap rawCap : ℕ}
    (hRawFits : Fits w (9 * rawCap + 1))
    (hCtFits : Fits w (9 * ctCap + 1))
    (hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) +
      (min (w / 256) ((rawCap + 1) / 256) + 1) + ((rawCap + 31) / 32 + 1) + 4)))
    {bLitC bLitM bHmac bU32Lit bDerive bAesEnc bPkLit bPkOf bPtEnc bU8Lit bU32OfNat bSigEnc
      bBLen bBTake bBDrop bBTakeK bToU64 : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hAesEncW : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ≤ bAesEnc)
    (hAesEncA : ∀ x ct, A (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ct →
      ct.length ≤ ctCap)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, PtPre p → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU32OfNat : ∀ n : ℕ, Fits w n → IdxPre n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hSigEncW : ∀ hdr ct pq ad? idS idR mk,
      ct.length ≤ ctCap → pq.length ≤ pqCap → optBytesLen ad? ≤ adCap →
      Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgEncode)
        (hdr, (ct, (pq, (ad?, (idS, (idR, mk)))))) ≤ bSigEnc)
    (hSigEncA : ∀ x raw, A (symTag C K Dh encPt encT decT lam I .signalMsgEncode) x raw →
      raw.length ≤ rawCap)
    (hBLen : ∀ raw : List (BitVec 8), raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLen 32)) raw ≤ bBLen)
    (hBTake : ∀ (n : ℕ) (raw : List (BitVec 8)), n ≤ rawCap → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTake 32)) (n, raw) ≤ bBTake)
    (hBDrop : ∀ (n : ℕ) (raw : List (BitVec 8)), n = raw.length - 8 → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesDrop 32)) (n, raw) ≤ bBDrop)
    (hBTakeK : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTakeK 32 8)) bs ≤ bBTakeK)
    (hToU64 : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesToU64Le) bs ≤ bToU64) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ IdxPre ss.2 ∧ optPtPred PtPre hdr.2 ∧
        pub.2.1.length ≤ pqCap ∧ optBytesLen pub.2.2.2 ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ rawCap ∧ res.2.2.2 = (envHd ρ).2.2.1.2.2.1)
      (bLitC + bLitM + 2 * bHmac +
        (bU32Lit + bDerive + bAesEnc + bU8Lit + max (bPkLit + bPkOf) bPtEnc +
          bU32OfNat + bSigEnc + bBLen + bBTake + bBLen + bBDrop + bBTakeK + bToU64)) := by
  dsimp only [fsSendExpr]
  let inT : Ty (atomicSig ℓ Pt) := .prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT))
  let P0 : Env [inT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (ss, hdr, pub, _) := envHd ρ
    Fits w (ss.2 + 1) ∧ IdxPre ss.2 ∧ optPtPred PtPre hdr.2 ∧
    pub.2.1.length ≤ pqCap ∧ optBytesLen pub.2.2.2 ≤ adCap
  let P1 : Env (.prod BV256 BV256 :: [inT, .prod IdKey IdKey]) → Prop := fun ρ' => P0 (envTl ρ') ∧ True
  have hck := chainGenExpr_sessOK hw (.fst (.fst (.var .zero)))
    ((liftReE_fst (liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P0
      (.zero : Var [inT, .prod IdKey IdKey] inT)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    hLitC hLitM hHmac
  have hi1 : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0 (.add (.snd (.fst (.var (.succ .zero)))) (.nat 1)))
      (fun ρ' n => n = (envHd (envTl ρ')).1.2 + 1) 0 :=
    liftReE_of_qFree _ rfl
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨trivial, fits_small_w hw (by norm_num), hP.1.1⟩)
      (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; rfl) (fun _ _ _ => le_rfl)
  have hencArg : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0
        (.pair (.snd (.var .zero))
          (.pair (.pair (.pair (.add (.snd (.fst (.var (.succ .zero)))) (.nat 1))
            (.fst (.snd (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
            (.snd (.snd (.snd (.var (.succ .zero))))))))
      (fun ρ' a =>
        IdxPre (a.2.1.1.1 - 1) ∧ optPtPred PtPre a.2.1.1.2.2 ∧ a.2.1.2.2.1.length ≤ pqCap ∧
        optBytesLen a.2.1.2.2.2.2 ≤ adCap ∧ a.2.1.2.2.2.1 = (envHd (envTl ρ')).2.2.1.2.2.1) 0 :=
    liftReE_of_qFree _ rfl
      (fun ρ' hP _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
        exact ⟨trivial, ⟨⟨⟨⟨trivial, fits_small_w hw (by norm_num), hP.1.1⟩, trivial⟩, trivial⟩, trivial⟩⟩)
      (fun ρ' hP _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨ss, hdr, pub, m⟩, _⟩⟩
        exact ⟨by dsimp only [Expr.eval, Env.get]; rw [Nat.add_sub_cancel]; exact hP.1.2.1,
          hP.1.2.2.1, hP.1.2.2.2.1, hP.1.2.2.2.2, rfl⟩)
      (fun _ _ _ => le_rfl)
  have hct := liftReE_appAux
    (a := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)) (b := wireSaltCtT)
    (Paux := fun a _ =>
      IdxPre (a.2.1.1.1 - 1) ∧ optPtPred PtPre a.2.1.1.2.2 ∧ a.2.1.2.2.1.length ≤ pqCap ∧
      optBytesLen a.2.1.2.2.2.2 ≤ adCap)
    (Qaux := fun a _ res => res.1.1.length ≤ rawCap ∧ res.2 = a.2.1.2.2.2.1)
    (Qb := fun (ρ' : Env (.prod BV256 BV256 :: [inT, .prod IdKey IdKey])) res =>
      res.1.1.length ≤ rawCap ∧ res.2 = (envHd (envTl ρ')).2.2.1.2.2.1)
    (aeadEncExpr ℓ Pt C Dh encPt encT lam) _ (.succ (.succ .zero)) hencArg
    (aeadEncExpr_core (I := I) (A := A) (Wd := Wd) hw (PtPre := PtPre) (IdxPre := IdxPre)
      hRawFits hCtFits hIoBytes hU32Lit hDerive hAesEncW hAesEncA hPkLit hPkOf hPtEnc hU8Lit hU32OfNat
      hSigEncW hSigEncA hBLen hBTake hBDrop hBTakeK hToU64)
    (fun _ _ _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)
    (fun _ _ _ _ hx hy => ⟨hy.1, hy.2.trans hx.2.2.2.2⟩)
  have hres := liftReE_pair
    (liftReE_pair (liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P1 .zero)) hi1)
    (liftReE_pair hi1 hct)
  exact (liftReE_letE
    (Qb := fun (ρ : Env [inT, .prod IdKey IdKey])
        (res : (Ty.prod fsSendStT (lctT (ℓ := ℓ) (Pt := Pt))).denote) =>
      res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
      res.2.2.1.1.length ≤ rawCap ∧ res.2.2.2 = (envHd ρ).2.2.1.2.2.1)
    hck (hres.conseq (fun _ h => h) (fun _ _ _ ⟨⟨_, h1⟩, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem fsSendExpr_fits (hw : 64 ≤ w)
    {ptCap pqCap adCap ctCap rawCap : ℕ}
    (hRawFits : Fits w (9 * rawCap + 1))
    (hCtFits : Fits w (9 * ctCap + 1))
    (hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + (w + 1) +
      ((rawCap + 31) / 32 + 1) + 4)))
    {bLitC bLitM bHmac bU32Lit bDerive bAesEnc bPkLit bPkOf bPtEnc bU8Lit bU32OfNat bSigEnc
      bBLen bBTake bBDrop bBTakeK bToU64 : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hAesEncW : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ≤ bAesEnc)
    (hAesEncA : ∀ x ct, A (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ct →
      ct.length ≤ ctCap)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU32OfNat : ∀ n : ℕ, Fits w n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hSigEncW : ∀ hdr ct pq ad? idS idR mk,
      ct.length ≤ ctCap → pq.length ≤ pqCap → optBytesLen ad? ≤ adCap →
      Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgEncode)
        (hdr, (ct, (pq, (ad?, (idS, (idR, mk)))))) ≤ bSigEnc)
    (hSigEncA : ∀ x raw, A (symTag C K Dh encPt encT decT lam I .signalMsgEncode) x raw →
      raw.length ≤ rawCap)
    (hBLen : ∀ raw : List (BitVec 8), raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLen 32)) raw ≤ bBLen)
    (hBTake : ∀ (n : ℕ) (raw : List (BitVec 8)), n ≤ rawCap → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTake 32)) (n, raw) ≤ bBTake)
    (hBDrop : ∀ (n : ℕ) (raw : List (BitVec 8)), n = raw.length - 8 → raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesDrop 32)) (n, raw) ≤ bBDrop)
    (hBTakeK : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTakeK 32 8)) bs ≤ bBTakeK)
    (hToU64 : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesToU64Le) bs ≤ bToU64) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe ptCap hdr.2 ∧
        pub.2.1.length ≤ pqCap ∧ optBytesLen pub.2.2.2 ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ rawCap ∧ res.2.2.2 = (envHd ρ).2.2.1.2.2.1)
      (bLitC + bLitM + 2 * bHmac +
        (bU32Lit + bDerive + bAesEnc + bU8Lit + max (bPkLit + bPkOf) bPtEnc +
          bU32OfNat + bSigEnc + bBLen + bBTake + bBLen + bBDrop + bBTakeK + bToU64)) :=
  (fsSendExpr_core hw (PtPre := fun p => (BitCodec.encode p).length ≤ ptCap) (IdxPre := fun _ => True)
    hRawFits hCtFits (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by
      have : min (w / 256) ((rawCap + 1) / 256) ≤ w / 256 := Nat.min_le_left _ _; omega)) hIoBytes)
    hLitC hLitM hHmac hU32Lit hDerive hAesEncW hAesEncA hPkLit hPkOf hPtEnc hU8Lit
    (fun n hn _ => hU32OfNat n hn) hSigEncW hSigEncA hBLen hBTake hBDrop hBTakeK hToU64).conseq
    (fun ρ h => ⟨h.1, trivial, by have h1 := h.2.1; revert h1; cases (envHd ρ).2.1.2 <;> exact id, h.2.2.1, h.2.2.2⟩)
    (fun _ _ _ h => h) le_rfl

theorem fsSendExpr_sessOK (hw : 64 ≤ w)
    {ptCap pqCap adCap ctCap rawCap : ℕ}
    (hRawFits : Fits w (9 * rawCap + 1))
    (hCtFits : Fits w (9 * ctCap + 1))
    (hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + (w + 1) +
      ((rawCap + 31) / 32 + 1) + 4)))
    {bLitC bLitM bHmac bU32Lit bDerive bAesEnc bPkLit bPkOf bPtEnc bU8Lit bU32OfNat bSigEnc
      bBLen bBTake bBDrop bBTakeK bToU64 : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hAesEncW : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ≤ bAesEnc)
    (hAesEncA : ∀ x ct, A (symTag C K Dh encPt encT decT lam I .aes256CbcEnc) x ct →
      ct.length ≤ ctCap)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU32OfNat : ∀ n : ℕ, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hSigEncW : ∀ hdr ct pq ad? idS idR mk,
      ct.length ≤ ctCap → pq.length ≤ pqCap → optBytesLen ad? ≤ adCap →
      Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgEncode)
        (hdr, (ct, (pq, (ad?, (idS, (idR, mk)))))) ≤ bSigEnc)
    (hSigEncA : ∀ x raw, A (symTag C K Dh encPt encT decT lam I .signalMsgEncode) x raw →
      raw.length ≤ rawCap)
    (hBLen : ∀ raw : List (BitVec 8), raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLen 32)) raw ≤ bBLen)
    (hBTake : ∀ (n : ℕ) (raw : List (BitVec 8)), raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTake 32)) (n, raw) ≤ bBTake)
    (hBDrop : ∀ (n : ℕ) (raw : List (BitVec 8)), raw.length ≤ rawCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesDrop 32)) (n, raw) ≤ bBDrop)
    (hBTakeK : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesTakeK 32 8)) bs ≤ bBTakeK)
    (hToU64 : ∀ bs : List (BitVec 8), bs.length ≤ 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesToU64Le) bs ≤ bToU64) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe ptCap hdr.2 ∧
        pub.2.1.length ≤ pqCap ∧ optBytesLen pub.2.2.2 ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ rawCap ∧ res.2.2.2 = (envHd ρ).2.2.1.2.2.1)
      (bLitC + bLitM + 2 * bHmac +
        (bU32Lit + bDerive + bAesEnc + bU8Lit + max (bPkLit + bPkOf) bPtEnc +
          bU32OfNat + bSigEnc + bBLen + bBTake + bBLen + bBDrop + bBTakeK + bToU64)) :=
  fsSendExpr_fits hw hRawFits hCtFits hIoBytes hLitC hLitM hHmac hU32Lit hDerive hAesEncW hAesEncA
    hPkLit hPkOf hPtEnc hU8Lit (fun n _ => hU32OfNat n) hSigEncW hSigEncA hBLen
    (fun n raw _ hr => hBTake n raw hr) (fun n raw _ hr => hBDrop n raw hr) hBTakeK hToU64

end SmallTabledOps

end Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
