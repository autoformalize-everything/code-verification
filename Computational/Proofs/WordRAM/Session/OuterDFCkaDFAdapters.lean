/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaDFToFig8Adapters, fig8SplitIn, fig8AdaptQDF, fig8AdaptRDF, and fSortCKA appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import Fig8DFROutBound appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import kitLiftC, kitLiftE, SessOK, and PureAuxBundle wrappers appear in exported signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# `ckaDFToFig8Adapters` `SessOK` & `Fig8DFRMatch` / `Fig8DFROutBound` Bridges (`OuterDFCkaDFAdapters`)

**Not trusted.** Shared 6-arm `DeliverForge` adapter layer for **`Bundles.ckaDFToFig8Adapters`**
(shared by `#54–#59`: `B_cka`, `B_prng`, `B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`), generic in
target interface `I`, answer predicate `A`, and dynamic cost table `Wd`:

* **§0. Helpers & pure operator bounds** (`pureSessOp`, `sessReI`, `pbytes32_valFitsW`,
  `idKey_valFitsW`, `sessDynKit_{pbytesLit32,idKeyOfPbytes}_le`).
* **§1. Exact `ckaDFToFig8Adapters` `SessOK` certificates** (`idKeyLitExpr_sessOK`,
  `fig8SplitIn_sessOK`, `fig8Adapt{QDF,RDF_pair,AIn_pair}_sessOK`,
  `ckaDFCompilePureAuxRed_{init,handle,finish}_sessOK`).
* **§2. `Fig8DFRMatch` through `adaptRDFVal` (`Bundles.fig8AdaptRDF`)**.
* **§3. Parametric `Fig8DFROutBound` bridges (arms 0, 1, 2) & 6-arm dispatcher**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoVerification.E2E (Bytes toU8 u8Vec vecU8)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr IdKey Iface Ops PlainT
  Sig Ty Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig boolToParty ckaStOfV
  ckaStT fig8SmCodecDF fig8StOfV fsRecvStOfV fsRecvStT fsRrDec fsSendStOfV fsSendStT
  lctOfV lctT lpubOfV lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters

open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr u8Vec32_vecU8)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters fSortCKA fig8AdaptQDF
  fig8AdaptRDF fig8SplitIn fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_bytes_len encode_nat_len_le encode_option_none_len encode_option_some_len
  encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch fig8DFRMatch_inl_none
  fig8SmRTSer fig8SmRTSer_bits_arm0 fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC kitLiftE)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound
  fig8DFROutBound_inl_none fig8DFROutBound_inr_inl_none fig8DFROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.SessKitSOK (kitSOK_compilePureAuxRed_finish
  kitSOK_compilePureAuxRed_handle kitSOK_compilePureAuxRed_init)

/-! ## §0. Abbreviations, word-fit helpers, and `idKeyLitExpr` pure cost -/

section Helpers

/-- Target `atomicSessionOps` pure operator embedding for `o : AtomicPureOp`. -/
@[expose, reducible] def pureSessOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (o : AtomicPureOp) :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op :=
  .inl (.inl (.inl (.inl o)))

/-- Shorthand for `reSampI (sessBaseIface … I) (sessReSampFn … I w hw0)`. -/
abbrev sessReI (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

local notation "sEnc" => aEnc ℓ Pt

/-- Any `32`-byte `SignalPqxdh.Bytes` (`List UInt8`) fits in a word window with `64 ≤ w`. -/
theorem pbytes32_valFitsW (hw64 : 64 ≤ w) (v : SignalPqxdh.Bytes) (hv : v.length = 32) :
    ValFitsW w sEnc (.base (.pbytes 32)) v := by
  change (BitCodec.encode v).length < 2 ^ w; rw [encode_bytes_len, hv]
  exact Nat.lt_of_lt_of_le (by norm_num : 289 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)

/-- Every `IdentityKey` (`256` encoded bits) fits in a word window with `64 ≤ w`. -/
theorem idKey_valFitsW (hw64 : 64 ≤ w) (ik : IdentityKey) : ValFitsW w sEnc IdKey ik := by
  change (sEnc .idKey ik).length < 2 ^ w
  rcases ik with ⟨pk⟩; rw [show (sEnc .idKey ⟨pk⟩).length = 256 from encode_publicKey_length pk]
  exact Nat.lt_of_lt_of_le (by norm_num : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)

/-- `vecU8` on any 32-byte `PublicKey` has length `32`. -/
theorem vecU8_idKey_len (ik : IdentityKey) : (vecU8 ik.publicKey.bytes).length = 32 := by
  have hto : ∀ bs : List (BitVec 8), (toU8 bs).length = bs.length := fun bs => by simp [toU8]
  simp [vecU8, hto, ik.publicKey.bytes.toList_length]

section DynKitOps

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}

/-- Lifted `idKeyLitExpr` reduces definitionally to a pure `.ret` computation. -/
theorem kitLiftE_idKeyLitExpr_eq (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    kitLiftE C K Dh encPt encT decT lam I hw0 (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) =
      .ret (.op (pureSessOp C K Dh encPt encT decT lam .idKeyOfPbytes)
        (.op (pureSessOp C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 ik.publicKey.bytes))) .unit)) :=
  rfl

/-- Exact `SiteD` weight of `.pbytesLit 32 (vecU8 ik.publicKey.bytes)` inside `sessDynKit` (`≤ 140000`). -/
theorem sessDynKit_pbytesLit32_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (M : RAMMacros)
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I (by omega))}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt W C K Dh encPt encT decT lam I (by omega)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (ik : IdentityKey) :
    (sessDynKit hw64 hw192 M hfin qc).W.f
      (pureSessOp C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 ik.publicKey.bytes))) () ≤ 140000 := by
  change 1377 * (atomicPureOps ℓ Pt).cost (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) +
    1377 * compSz (ℓ := ℓ) (Pt := Pt) w (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) () ≤ 140000
  dsimp only [atomicPureOps, compSz, Ops.ioW, ReductionDsl.AtomicPureOp.cost,
    ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.eval,
    Ty.io, atomicSig, ReductionDsl.AtomicSort.io]
  simp only [vecU8_idKey_len ik]; norm_num

/-- Exact `SiteD` weight of `.idKeyOfPbytes` inside `sessDynKit` on a `32`-byte input (`≤ 140000`). -/
theorem sessDynKit_idKeyOfPbytes_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (M : RAMMacros)
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I (by omega))}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt W C K Dh encPt encT decT lam I (by omega)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (v : SignalPqxdh.Bytes) (hv : v.length = 32) :
    (sessDynKit hw64 hw192 M hfin qc).W.f
      (pureSessOp C K Dh encPt encT decT lam .idKeyOfPbytes) v ≤ 140000 := by
  change 1377 * (atomicPureOps ℓ Pt).cost .idKeyOfPbytes +
    1377 * compSz (ℓ := ℓ) (Pt := Pt) w .idKeyOfPbytes v ≤ 140000
  dsimp only [atomicPureOps, compSz, Ops.ioW, ReductionDsl.AtomicPureOp.cost,
    ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.eval,
    Ty.io, atomicSig, ReductionDsl.AtomicSort.io]
  simp only [hv]; norm_num

end DynKitOps

end AutoVars

end Helpers

/-! ## §1. Parametric `SessOK` certificates for `Bundles.ckaDFToFig8Adapters` -/

section AdapterSessOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {hw0 : 0 < w}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sReI" => sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0
local notation "pOp" => pureSessOp (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
local notation "kLiftE" => kitLiftE C K Dh encPt encT decT lam I hw0
local notation "kLiftC" => kitLiftC C K Dh encPt encT decT lam I hw0

private theorem fits_op_headroom_small {w k : ℕ} (hw64 : 64 ≤ w) (hk : k ≤ 16) :
    Fits w (16 * w * k) := by
  change 16 * w * k < 2 ^ w
  have hwlt : w < 2 ^ (w - 8) := by
    have : ∀ m : ℕ, 56 ≤ m → m + 8 < 2 ^ m := fun m hm => by
      induction m with
      | zero => omega
      | succ n ih =>
          by_cases h56 : 56 ≤ n
          · have := ih h56; rw [Nat.pow_succ]; omega
          · have hn : n = 55 := by omega
            subst hn; norm_num
    simpa [show (w - 8) + 8 = w by omega] using this (w - 8) (by omega)
  have h1 := Nat.mul_le_mul_right w (show 16 * k ≤ 2 ^ 8 by omega)
  have h2 := Nat.mul_lt_mul_of_pos_left hwlt (by positivity : 0 < 2 ^ 8)
  calc 16 * w * k = 16 * k * w := by ring
    _ < 2 ^ 8 * 2 ^ (w - 8) := lt_of_le_of_lt h1 h2
    _ = 2 ^ w := by rw [← Nat.pow_add, show 8 + (w - 8) = w by omega]

omit [SampleableType Pt] in
private theorem idKeyLit_expr_ok (hw64 : 64 ≤ w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (ik : IdentityKey) (ρ : Env Γ) :
    let e : Expr aSessOps Γ IdKey :=
      .op (pOp .idKeyOfPbytes) (.op (pOp (.pbytesLit 32 (vecU8 ik.publicKey.bytes))) .unit)
    Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w (aEnc ℓ Pt) e ρ ∧ e.eval ρ = ik := by
  have hio1 : (aSessOps).ioW (pOp (.pbytesLit 32 (vecU8 ik.publicKey.bytes))) () = 3 := by
    change (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) () = 3
    dsimp only [Ops.ioW, atomicPureOps, ReductionDsl.AtomicPureOp.dom,
      ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.eval, Ty.io, atomicSig,
      ReductionDsl.AtomicSort.io]
    rw [vecU8_idKey_len ik]
  have hio2 : (aSessOps).ioW (pOp .idKeyOfPbytes) (vecU8 ik.publicKey.bytes) = 4 := by
    change (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes (vecU8 ik.publicKey.bytes) = 4
    dsimp only [Ops.ioW, atomicPureOps, ReductionDsl.AtomicPureOp.dom,
      ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.eval, Ty.io, atomicSig,
      ReductionDsl.AtomicSort.io]
    rw [vecU8_idKey_len ik]
  refine ⟨⟨⟨trivial, pbytes32_valFitsW (ℓ := ℓ) (Pt := Pt) hw64 _ (vecU8_idKey_len ik), ?_⟩,
      idKey_valFitsW (ℓ := ℓ) (Pt := Pt) hw64 _, ?_⟩, ?_⟩
  · change Fits w (16 * w * ((aSessOps).ioW (pOp (.pbytesLit 32 (vecU8 ik.publicKey.bytes))) () + 1))
    rw [hio1]; exact fits_op_headroom_small hw64 (by norm_num)
  · change Fits w (16 * w * ((aSessOps).ioW (pOp .idKeyOfPbytes) (vecU8 ik.publicKey.bytes) + 1))
    rw [hio2]; exact fits_op_headroom_small hw64 (by norm_num)
  · rcases ik with ⟨⟨bs⟩⟩
    change ({ publicKey := { bytes := u8Vec 32 (vecU8 bs) } } : IdentityKey) = ⟨⟨bs⟩⟩
    rw [u8Vec32_vecU8]

/-- **Parametric `SessOK` for lifted `idKeyLitExpr ik`** (arbitrary `A` and `Wd : SiteD`). -/
theorem idKeyLitExpr_sessOK (hw64 : 64 ≤ w) {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey)
    {A : AnsPred sReI} {Wd : SiteD aSessOps sReI} {P : Env Γ → Prop} {B : ℕ}
    (hB : Wd.f (pOp (.pbytesLit 32 (vecU8 ik.publicKey.bytes))) () +
      Wd.f (pOp .idKeyOfPbytes) (vecU8 ik.publicKey.bytes) ≤ B) :
    SessOK w (aEnc ℓ Pt) A Wd P (kLiftE (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik))
      (fun _ y => y = ik) B := by
  rw [kitLiftE_idKeyLitExpr_eq]
  exact SessOK.ret A Wd (fun ρ _ _ => (idKeyLit_expr_ok C K Dh encPt encT decT lam hw64 ik ρ).1)
    (fun ρ _ _ => (idKeyLit_expr_ok C K Dh encPt encT decT lam hw64 ik ρ).2)
    (fun _ _ _ => by
      change (0 + Wd.f (pOp (.pbytesLit 32 (vecU8 ik.publicKey.bytes))) ()) +
        Wd.f (pOp .idKeyOfPbytes) (vecU8 ik.publicKey.bytes) ≤ B
      omega)

/-- **Parametric `SessOK` for lifted `Bundles.fig8SplitIn`** (arbitrary `A` and `Wd : SiteD`).
Produces `((), (idOf .A, idOf .B))` in a single pure `.ret` with zero oracle queries or samples. -/
theorem fig8SplitIn_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey)
    {A : AnsPred sReI} {Wd : SiteD aSessOps sReI} {P : Env [.unit] → Prop} {B : ℕ}
    (hB : Wd.f (pOp (.pbytesLit 32 (vecU8 (idOf .A).publicKey.bytes))) () +
      Wd.f (pOp .idKeyOfPbytes) (vecU8 (idOf .A).publicKey.bytes) +
      (Wd.f (pOp (.pbytesLit 32 (vecU8 (idOf .B).publicKey.bytes))) () +
       Wd.f (pOp .idKeyOfPbytes) (vecU8 (idOf .B).publicKey.bytes)) ≤ B) :
    SessOK w (aEnc ℓ Pt) A Wd P (kLiftE (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) B := by
  let eSplit : Expr aSessOps [.unit] (.prod .unit (.prod IdKey IdKey)) :=
    .pair .unit (.pair (.op (pOp .idKeyOfPbytes) (.op (pOp (.pbytesLit 32 (vecU8 (idOf .A).publicKey.bytes))) .unit))
      (.op (pOp .idKeyOfPbytes) (.op (pOp (.pbytesLit 32 (vecU8 (idOf .B).publicKey.bytes))) .unit)))
  change SessOK w (aEnc ℓ Pt) A Wd P (.ret eSplit) _ B
  refine SessOK.ret A Wd (e := eSplit)
    (fun ρ _ _ => ⟨trivial, (idKeyLit_expr_ok C K Dh encPt encT decT lam hw64 (idOf .A) ρ).1,
      (idKeyLit_expr_ok C K Dh encPt encT decT lam hw64 (idOf .B) ρ).1⟩)
    (fun ρ _ _ => congrArg (Prod.mk ()) (congrArg₂ Prod.mk
      (idKeyLit_expr_ok C K Dh encPt encT decT lam hw64 (idOf .A) ρ).2
      (idKeyLit_expr_ok C K Dh encPt encT decT lam hw64 (idOf .B) ρ).2))
    (fun _ _ _ => by
      change 0 + (((0 + Wd.f (pOp (.pbytesLit 32 (vecU8 (idOf .A).publicKey.bytes))) ()) +
        Wd.f (pOp .idKeyOfPbytes) (vecU8 (idOf .A).publicKey.bytes)) +
        ((0 + Wd.f (pOp (.pbytesLit 32 (vecU8 (idOf .B).publicKey.bytes))) ()) +
        Wd.f (pOp .idKeyOfPbytes) (vecU8 (idOf .B).publicKey.bytes))) ≤ B
      omega)

/-- Concrete **`sessDynKit` `SessOK` for `fig8SplitIn`** (`B = 560000 < 2 ^ 20`). -/
theorem fig8SplitIn_sessOK_sessDynKit (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (idOf : Party → IdentityKey)
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I (by omega))}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt W C K Dh encPt encT decT lam I (by omega)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) {P : Env [.unit] → Prop} :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W P
      (kitLiftE C K Dh encPt encT decT lam I (by omega) (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) 560000 := by
  refine fig8SplitIn_sessOK C K Dh encPt encT decT lam I hw64 idOf ?_
  have h1 := sessDynKit_pbytesLit32_le hw64 hw192 C K Dh encPt encT decT lam I M hfin qc (idOf .A)
  have h2 := sessDynKit_idKeyOfPbytes_le hw64 hw192 C K Dh encPt encT decT lam I M hfin qc
    (vecU8 (idOf .A).publicKey.bytes) (vecU8_idKey_len (idOf .A))
  have h3 := sessDynKit_pbytesLit32_le hw64 hw192 C K Dh encPt encT decT lam I M hfin qc (idOf .B)
  have h4 := sessDynKit_idKeyOfPbytes_le hw64 hw192 C K Dh encPt encT decT lam I M hfin qc
    (vecU8 (idOf .B).publicKey.bytes) (vecU8_idKey_len (idOf .B))
  omega

/-- Pure 6-arm mapping performed by `Bundles.fig8AdaptQDF` (re-associating right-nested 6-way sum
`(fig8SmCodecDF ℓ Pt).Q` to left-nested `fig8SrcQDFT ℓ Pt`). -/
@[expose] def adaptQDFVal (q : ((fig8SmCodecDF ℓ Pt).Q).denote) : (fig8SrcQDFT ℓ Pt).denote :=
  match q with
  | .inl x => .inl (.inl (.inl (.inl (.inl x))))
  | .inr (.inl x) => .inl (.inl (.inl (.inl (.inr x))))
  | .inr (.inr (.inl x)) => .inl (.inl (.inl (.inr x)))
  | .inr (.inr (.inr (.inl x))) => .inl (.inl (.inr x))
  | .inr (.inr (.inr (.inr (.inl x)))) => .inl (.inr x)
  | .inr (.inr (.inr (.inr (.inr x)))) => .inr x

omit [BitCodec Pt] [SampleableType Pt] in
@[simp] theorem fig8AdaptQDF_eval_eq (q : ((fig8SmCodecDF ℓ Pt).Q).denote) :
    (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).eval (.cons q .nil) = adaptQDFVal q := by
  rcases q with x | x | x | x | x | x <;> rfl

/-- Pure 6-arm mapping performed by `Bundles.fig8AdaptRDF`
(`(fig8SrcRDFT, fig8SmCodecDF.Q) → fig8SmCodecDF.R`). -/
@[expose] def adaptRDFVal (r : (fig8SrcRDFT ℓ Pt).denote) (q : ((fig8SmCodecDF ℓ Pt).Q).denote) :
    ((fig8SmCodecDF ℓ Pt).R).denote :=
  match q with
  | .inl _ => match r with | .inl (.inl (.inl (.inl (.inl ct?)))) => .inl ct? | _ => .inl none
  | .inr (.inl _) => match r with | .inl (.inl (.inl (.inl (.inr ct?)))) => .inl ct? | _ => .inl none
  | .inr (.inr (.inl _)) => match r with | .inl (.inl (.inl (.inr rr?))) => .inr (.inl rr?) | _ => .inr (.inl none)
  | .inr (.inr (.inr (.inl _))) => match r with | .inl (.inl (.inr rr?)) => .inr (.inl rr?) | _ => .inr (.inl none)
  | .inr (.inr (.inr (.inr (.inl _)))) => match r with | .inl (.inr st?) => .inr (.inr st?) | _ => .inr (.inr none)
  | .inr (.inr (.inr (.inr (.inr _)))) => match r with | .inr rr? => .inr (.inl rr?) | _ => .inr (.inl none)

omit [BitCodec Pt] [SampleableType Pt] in
@[simp] theorem fig8AdaptRDF_eval_eq (r : (fig8SrcRDFT ℓ Pt).denote)
    (q : ((fig8SmCodecDF ℓ Pt).Q).denote) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons r (.cons q .nil)) = adaptRDFVal r q := by
  rcases q with _ | _ | _ | _ | _ | _ <;> rcases r with (((((x | x) | x) | x) | x) | x) <;> rfl

section WiringExpr

private def isWiringExpr {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .none => True
  | _, _, .inl e | _, _, .inr e | _, _, .some e | _, _, .fst e | _, _, .snd e => isWiringExpr e
  | _, _, .pair a b | _, _, .letE a b => isWiringExpr a ∧ isWiringExpr b
  | _, _, .caseSum s l r => isWiringExpr s ∧ isWiringExpr l ∧ isWiringExpr r
  | _, _, _ => False

private theorem isWiringExpr_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      isWiringExpr e → isWiringExpr (e.renameM ξ)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .none, _ => trivial
  | _, _, _, ξ, .inl e, h | _, _, _, ξ, .inr e, h | _, _, _, ξ, .some e, h
  | _, _, _, ξ, .fst e, h | _, _, _, ξ, .snd e, h => isWiringExpr_renameM ξ e h
  | _, _, _, ξ, .pair a b, h | _, _, _, ξ, .letE a b, h =>
      ⟨isWiringExpr_renameM ξ a h.1, isWiringExpr_renameM _ b h.2⟩
  | _, _, _, ξ, .caseSum s l r, h =>
      ⟨isWiringExpr_renameM ξ s h.1, isWiringExpr_renameM _ l h.2.1, isWiringExpr_renameM _ r h.2.2⟩

private def wiringLift {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), isWiringExpr e → Expr O₂ Γ t
  | _, _, .var v, _ => .var v
  | _, _, .unit, _ => .unit
  | _, _, .none, _ => .none
  | _, _, .inl e, h => .inl (wiringLift e h)
  | _, _, .inr e, h => .inr (wiringLift e h)
  | _, _, .some e, h => .some (wiringLift e h)
  | _, _, .fst e, h => .fst (wiringLift e h)
  | _, _, .snd e, h => .snd (wiringLift e h)
  | _, _, .pair a b, h => .pair (wiringLift a h.1) (wiringLift b h.2)
  | _, _, .letE a b, h => .letE (wiringLift a h.1) (wiringLift b h.2)
  | _, _, .caseSum s l r, h => .caseSum (wiringLift s h.1) (wiringLift l h.2.1) (wiringLift r h.2.2)

private theorem wiringLift_props {S : Sig} {O₁ O₂ O₃ : Ops S} {ι : Type} {T : OracleSpec ι}
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl (Ops.sum (Ops.sum O₁ O₂) O₃) T)
    (f : (o : (Ops.sum (Ops.sum O₁ O₂) O₃).Op) → ((Ops.sum (Ops.sum O₁ O₂) O₃).dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (h : isWiringExpr e),
      let e' := wiringLift (O₂ := Ops.sum (Ops.sum O₁ O₂) O₃) e h
      Fig8Compile.inlOpsE (O₁ := Ops.sum O₁ O₂) (O₂ := O₃)
        (Fig8Compile.inlOpsE (O₁ := O₁) (O₂ := O₂) e) = e' ∧
      Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e' = true ∧
      (∀ ρ, e'.eval ρ = e.eval ρ) ∧
      (∀ ρ, Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w enc e' ρ) ∧
      (∀ ρ, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork f e' ρ = 0) := by
  intro Γ t e h
  induction e with
  | var _ | unit | none => exact ⟨rfl, rfl, fun _ => rfl, fun _ => trivial, fun _ => rfl⟩
  | inl e ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨congrArg Expr.inl h1, h2, fun ρ => congrArg Sum.inl (h3 ρ), h4, h5⟩
  | inr e ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨congrArg Expr.inr h1, h2, fun ρ => congrArg Sum.inr (h3 ρ), h4, h5⟩
  | some e ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨congrArg Expr.some h1, h2, fun ρ => congrArg Option.some (h3 ρ), h4, h5⟩
  | fst e ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨congrArg Expr.fst h1, h2, fun ρ => congrArg Prod.fst (h3 ρ), h4, h5⟩
  | snd e ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨congrArg Expr.snd h1, h2, fun ρ => congrArg Prod.snd (h3 ρ), h4, h5⟩
  | pair a b iha ihb =>
      obtain ⟨h1a, h2a, h3a, h4a, h5a⟩ := iha h.1; obtain ⟨h1b, h2b, h3b, h4b, h5b⟩ := ihb h.2
      exact ⟨congrArg₂ Expr.pair h1a h1b, by dsimp only [wiringLift, Computational.Proofs.ReductionDsl.OpQuery.qFree]; rw [h2a, h2b]; rfl,
        fun ρ => congrArg₂ Prod.mk (h3a ρ) (h3b ρ), fun ρ => ⟨h4a ρ, h4b ρ⟩,
        fun ρ => by change _ + _ = 0; rw [h5a ρ, h5b ρ]⟩
  | letE a b iha ihb =>
      obtain ⟨h1a, h2a, h3a, h4a, h5a⟩ := iha h.1; obtain ⟨h1b, h2b, h3b, h4b, h5b⟩ := ihb h.2
      exact ⟨congrArg₂ Expr.letE h1a h1b, by dsimp only [wiringLift, Computational.Proofs.ReductionDsl.OpQuery.qFree]; rw [h2a, h2b]; rfl,
        fun ρ => by dsimp only [wiringLift, Expr.eval]; rw [h3a ρ, h3b _], fun ρ => ⟨h4a ρ, h4b _⟩,
        fun ρ => by change _ + _ = 0; rw [h5a ρ, h5b _]⟩
  | caseSum s l r ihs ihl ihr =>
      obtain ⟨h1s, h2s, h3s, h4s, h5s⟩ := ihs h.1
      obtain ⟨h1l, h2l, h3l, h4l, h5l⟩ := ihl h.2.1; obtain ⟨h1r, h2r, h3r, h4r, h5r⟩ := ihr h.2.2
      refine ⟨by dsimp only [Fig8Compile.inlOpsE, wiringLift]; rw [h1s, h1l, h1r],
        by dsimp only [wiringLift, Computational.Proofs.ReductionDsl.OpQuery.qFree]; rw [h2s, h2l, h2r]; rfl,
        fun ρ => by dsimp only [wiringLift, Expr.eval]; rw [h3s ρ]; cases s.eval ρ with
          | inl _ => exact h3l _ | inr _ => exact h3r _,
        fun ρ => ⟨h4s ρ, by cases (wiringLift s h.1).eval ρ with | inl _ => exact h4l _ | inr _ => exact h4r _⟩,
        fun ρ => by
          dsimp only [wiringLift, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork]; rw [h5s ρ]
          cases (wiringLift s h.1).eval ρ with
          | inl _ => dsimp only [Sum.elim]; rw [h5l _]
          | inr _ => dsimp only [Sum.elim]; rw [h5r _]⟩
  | _ => exact h.elim

end WiringExpr

private theorem kitLiftE_wiring_sessOK {A : AnsPred sReI} {Wd : SiteD aSessOps sReI}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr aFig8Ops Γ t) (he : isWiringExpr e) :
    SessOK w (aEnc ℓ Pt) A Wd P (kLiftE e) (fun ρ y => y = e.eval ρ) 0 := by
  obtain ⟨hinlE, hq, hev, hfit, hwk⟩ := wiringLift_props w (aEnc ℓ Pt)
    (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    Wd.f e he
  have hlift : Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
      (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W)
      (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (Fig8Compile.ptStbl ℓ Pt W I) (Fig8Compile.inlOpsC (Fig8Compile.inlOpsC (.ret e))) =
      .ret (wiringLift (O₂ := aSessOps) e he) := by
    dsimp only [Fig8Compile.inlOpsC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
    rw [hinlE]
    cases e <;> first | exact False.elim he | rfl |
      (dsimp only [wiringLift] at hq ⊢
       dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE,
         Computational.Proofs.ReductionDsl.OpQuery.guardQ]
       simp only [hq, ↓reduceIte])
  have hdrop : ∀ {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {TT : OracleSpec ιT}
      {J : Iface (atomicSig ℓ Pt) TT} {c : Comp O (withAtomicSmp J) Γ t}
      (hns : Fig8Compile.noSamp Fig8Compile.isSamplePt c = true) (e' : Expr O Γ t),
      c = .ret e' → Fig8Compile.dropSamplePtC c hns = .ret e' := by rintro _ _ _ _ _ _ _ rfl; rfl
  rw [show kLiftE e = .ret (wiringLift (O₂ := aSessOps) e he) from
    congrArg (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) (hdrop _ _ hlift)]
  exact SessOK.ret A Wd (fun ρ _ _ => hfit ρ) (fun ρ _ _ => hev ρ) (fun ρ _ _ => (hwk ρ).le)

/-- Exact **`exprFitsW`** and **`exprWork = 0`** for lifted `Expr.wkTop1 fig8AdaptQDF`. -/
theorem fig8AdaptQDF_sessOK {A : AnsPred sReI} {Wd : SiteD aSessOps sReI}
    {σT : Ty (atomicSig ℓ Pt)} {P : Env [.prod IdKey IdKey, σT, (fig8SmCodecDF ℓ Pt).Q] → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kLiftE (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (fig8AdaptQDF ℓ Pt C Dh encPt encT lam))))
      (fun ρ y => y = adaptQDFVal (envHd (envTl (envTl ρ)))) 0 := by
  have hQ : isWiringExpr (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) := by
    dsimp only [fig8AdaptQDF, isWiringExpr]; repeat' constructor
  have hE : isWiringExpr (.letE (.var (.succ (.succ .zero)))
      (Expr.wkTop1 (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) :
      Expr aFig8Ops [.prod IdKey IdKey, σT, (fig8SmCodecDF ℓ Pt).Q] (fig8SrcQDFT ℓ Pt)) :=
    ⟨trivial, isWiringExpr_renameM _ _ hQ⟩
  refine (kitLiftE_wiring_sessOK C K Dh encPt encT decT lam I _ hE).conseq
    (fun _ h => h) (fun ρ y _ hy => ?_) le_rfl
  rw [hy]; rcases ρ with _ | ⟨a, _ | ⟨s, _ | ⟨q, _ | _⟩⟩⟩
  change ((fig8AdaptQDF ℓ Pt C Dh encPt encT lam).renameM _).eval
      (.cons q (.cons a (.cons s (.cons q .nil)))) = adaptQDFVal q
  rw [Expr.renameM_eval (ρ₁ := .cons q .nil) _ (fun _ v => by cases v with | zero => rfl | succ w => nomatch w)]
  exact fig8AdaptQDF_eval_eq C Dh encPt encT lam q

/-- Exact **`SessOK` at cost `0`** for the `handle` tail `adaptRDF`-pair expression in
`kitSOK_compilePureAuxRed_handle`. -/
theorem fig8AdaptRDF_pair_sessOK {A : AnsPred sReI} {Wd : SiteD aSessOps sReI}
    {σ₁ : Ty (atomicSig ℓ Pt)} {P : Env [Ty.prod (fig8SrcRDFT ℓ Pt) σ₁, σ₁, fig8SrcQDFT ℓ Pt,
      .prod IdKey IdKey, .prod σ₁ (.prod IdKey IdKey), (fig8SmCodecDF ℓ Pt).Q] → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kLiftE (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))))
      (fun ρ y => y = (adaptRDFVal (envHd ρ).1 (envHd (envTl (envTl (envTl (envTl (envTl ρ)))))),
        ((envHd ρ).2, envHd (envTl (envTl (envTl ρ)))))) 0 := by
  have hR : isWiringExpr (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
    dsimp only [fig8AdaptRDF, isWiringExpr]; repeat' constructor
  have hE : isWiringExpr (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)))
      (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))) :
      Expr aFig8Ops [Ty.prod (fig8SrcRDFT ℓ Pt) σ₁, σ₁, fig8SrcQDFT ℓ Pt, .prod IdKey IdKey,
        .prod σ₁ (.prod IdKey IdKey), (fig8SmCodecDF ℓ Pt).Q]
        (.prod (fig8SmCodecDF ℓ Pt).R (.prod σ₁ (.prod IdKey IdKey)))) :=
    ⟨⟨trivial, isWiringExpr_renameM _ _ hR⟩, trivial, trivial⟩
  refine (kitLiftE_wiring_sessOK C K Dh encPt encT decT lam I _ hE).conseq
    (fun _ h => h) (fun ρ y _ hy => ?_) le_rfl
  rw [hy]; rcases ρ with _ | ⟨⟨r, s'⟩, _ | ⟨s, _ | ⟨qv, _ | ⟨aux, _ | ⟨st, _ | ⟨q, _ | _⟩⟩⟩⟩⟩⟩
  dsimp only [Expr.eval, Env.get, envHd, envTl, callAdaptR]; refine Prod.ext ?_ rfl
  rw [Expr.renameM_eval (ρ₁ := .cons r (.cons q .nil)) _ (fun _ v => by
    cases v with | zero => rfl | succ v' => cases v' with | zero => rfl | succ w => nomatch w)]
  exact fig8AdaptRDF_eval_eq C Dh encPt encT lam r q

/-- Exact **`SessOK` at cost `0`** for the `init` tail `adaptAIn`-pair expression in
`kitSOK_compilePureAuxRed_init` (since `ckaDFToFig8Adapters.adaptAIn = .unit`). -/
theorem fig8AdaptAIn_pair_sessOK {A : AnsPred sReI} {Wd : SiteD aSessOps sReI}
    {σ₁ : Ty (atomicSig ℓ Pt)} {P : Env [Ty.prod .unit σ₁, .unit, .prod IdKey IdKey,
      Ty.prod .unit (.prod IdKey IdKey), .unit] → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kLiftE (.pair (.letE (.fst (.var .zero)) (Expr.wkTop1 (.unit : Expr _ [.unit] .unit)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))
      (fun ρ y => y = ((), ((envHd ρ).2, envHd (envTl (envTl ρ))))) 0 := by
  have hE : isWiringExpr (.pair (.letE (.fst (.var .zero)) (Expr.wkTop1 (.unit : Expr _ [.unit] .unit)))
      (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero)))) :
      Expr aFig8Ops [Ty.prod .unit σ₁, .unit, .prod IdKey IdKey, Ty.prod .unit (.prod IdKey IdKey), .unit]
        (.prod .unit (.prod σ₁ (.prod IdKey IdKey)))) :=
    ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  refine (kitLiftE_wiring_sessOK C K Dh encPt encT decT lam I _ hE).conseq
    (fun _ h => h) (fun ρ y _ hy => by
      rcases ρ with _ | ⟨⟨⟨⟩, s'⟩, _ | ⟨⟨⟩, _ | ⟨aux, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hy) le_rfl

section Wrappers

variable {O₁ : Ops (CryptoGames.CKA.ckaSig (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))}
  {I₁ : Iface _ (unifSpec + W)} (idOf : Party → IdentityKey)
  (opMacro : (o : O₁.Op) → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
  (sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
  (queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
  (R : CostedReduction O₁ I₁ (Fig8DFG Pt ℓ) (CryptoGames.CKA.ckaSMCodecDF (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) .unit .unit .bool .bool)
  {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}

local notation "SOKw" => SessOK w (aEnc ℓ Pt) A Wd
local notation "CkaM" => (PureAuxBundle.mk (fSortCKA ℓ Pt) opMacro sampMacro queryMacro :
  PureAuxBundle _ (atomicSig ℓ Pt) O₁ aFig8Ops I₁ (withAtomicSmp I) (Ty.prod IdKey IdKey))
local notation "CkaAd" => ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam

/-- **One-shot `init` `SessOK` wrapper** for `compilePureAuxRed M (ckaDFToFig8Adapters …) R`
(shared across `ckaPureAuxBundle`, `prngPureAuxBundle`, and `fsPureAuxBundle` via `fSortCKA`).
Total cost = **`Bsplit + Bc`**. -/
theorem ckaDFCompilePureAuxRed_init_sessOK {Bsplit Bc : ℕ} {Pin : Env [.unit] → Prop}
    {Qc : (Ty.prod .unit (mapTy (fSortCKA ℓ Pt) R.σ)).denote → Prop}
    {Qout : (Ty.prod .unit (Ty.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))).denote → Prop}
    (hsplit : SOKw Pin (kLiftE (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) Bsplit)
    (hcore : SOKw (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (kLiftC (compilePureAuxComp CkaM R.init)) (fun _ y => Qc y) Bc)
    (hpost : ∀ s : (mapTy (fSortCKA ℓ Pt) R.σ).denote, Qc ((), s) → Qout ((), (s, (idOf .A, idOf .B)))) :
    SOKw Pin (kLiftC (compilePureAuxRed CkaM CkaAd R).init) (fun _ y => Qout y) (Bsplit + Bc) :=
  (kitSOK_compilePureAuxRed_init CkaM CkaAd R (Pin := Pin) (Qout := fun _ y => Qout y)
    (P₁ := fun ρ => envHd ρ = ((), (idOf .A, idOf .B)))
    (P₂ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = ((), (idOf .A, idOf .B)))
    (P₃ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (Pc := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (Qc := fun _ y => Qc y)
    (B₁ := Bsplit) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0) hsplit
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨x, _⟩; exact ⟨congrArg Prod.snd h, h⟩) (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ h _ => h.1) (fun _ _ _ => le_rfl)) hcore (fun _ h => h)
    ((fig8AdaptAIn_pair_sessOK C K Dh encPt encT decT lam I).conseq (fun _ _ => trivial)
      (fun ρ y ⟨haux, hqc⟩ hy => by
        rcases ρ with _ | ⟨⟨⟨⟩, s⟩, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _⟩⟩⟩⟩
        change aux = (idOf .A, idOf .B) at haux; change y = ((), (s, aux)) at hy
        rw [hy, haux]; exact hpost s hqc) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **One-shot `handle` `SessOK` wrapper** for `compilePureAuxRed M (ckaDFToFig8Adapters …) R`
with **ZERO adapter cost overhead (`Bc` = core cost!)**. -/
theorem ckaDFCompilePureAuxRed_handle_sessOK {Bc : ℕ}
    {Pst : (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop} {q : ((fig8SmCodecDF ℓ Pt).Q).denote}
    {Qc : (mapTy (fSortCKA ℓ Pt) R.σ).denote →
      (fig8SrcRDFT ℓ Pt).denote × (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {Qout : ((fig8SmCodecDF ℓ Pt).R).denote ×
      ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) → Prop}
    (hcore : SOKw (fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQDFVal q ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kLiftC (compilePureAuxComp CkaM R.handle)) (fun ρ y => Qc (envHd ρ) y) Bc)
    (hpost : ∀ s r s', Pst s → Qc s (r, s') → Qout (adaptRDFVal r q, (s', (idOf .A, idOf .B)))) :
    let R' := compilePureAuxRed CkaM CkaAd R
    SessOK (I := sReI) (Γ := [R'.σ, (fig8SmCodecDF ℓ Pt).Q]) (t := Ty.prod (fig8SmCodecDF ℓ Pt).R R'.σ)
      w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 = (idOf .A, idOf .B) ∧
        envHd (envTl ρ) = q)
      (kLiftC R'.handle)
      (fun _ y => Qout (show ((fig8SmCodecDF ℓ Pt).R).denote ×
        ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) from y)) Bc :=
  (kitSOK_compilePureAuxRed_handle CkaM CkaAd R
    (Pin := fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
      (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 = (idOf .A, idOf .B) ∧
      envHd (envTl ρ) = q)
    (Qout := fun _ y => Qout (show ((fig8SmCodecDF ℓ Pt).R).denote ×
      ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) from y))
    (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Pst (envHd (envTl ρ)).1 ∧ envHd (envTl (envTl ρ)) = q)
    (P₂ := fun ρ => envHd ρ = adaptQDFVal q ∧ envHd (envTl ρ) = (idOf .A, idOf .B) ∧
      Pst (envHd (envTl (envTl ρ))).1 ∧ envHd (envTl (envTl (envTl ρ))) = q)
    (P₃ := fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQDFVal q ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧ envHd (envTl (envTl (envTl (envTl ρ)))) = q)
    (Pc := fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQDFVal q ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Qc := fun ρ y => Qc (envHd ρ) y) (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨h.2.1, h.1, h.2.2⟩) (fun _ _ _ => le_rfl))
    ((fig8AdaptQDF_sessOK C K Dh encPt encT decT lam I).conseq (fun _ _ => trivial)
      (fun _ _ hp hy => ⟨by rw [hy, hp.2.2]; rfl, hp.1, hp.2.1, hp.2.2⟩) le_rfl)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2⟩)
      (fun _ _ _ => le_rfl))
    hcore (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    ((fig8AdaptRDF_pair_sessOK C K Dh encPt encT decT lam I).conseq (fun _ _ => trivial)
      (fun ρ y ⟨⟨hpst, _, haux, hq⟩, hqc⟩ hy => by
        rcases ρ with _ | ⟨⟨r, s'⟩, _ | ⟨s, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _ | ⟨q', _⟩⟩⟩⟩⟩⟩
        change aux = (idOf .A, idOf .B) at haux; change q' = q at hq
        change y = (adaptRDFVal r q', (s', aux)) at hy; rw [hy, haux, hq]; exact hpost s r s' hpst hqc)
      le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by change 0 + (0 + (0 + (Bc + 0))) ≤ Bc; omega)

/-- **One-shot `finish` `SessOK` wrapper** for `compilePureAuxRed M (ckaDFToFig8Adapters …) R`
with **ZERO adapter cost overhead (`Bc` = core cost!)**. -/
theorem ckaDFCompilePureAuxRed_finish_sessOK {Bc : ℕ}
    {Pst : (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop} {Qout : Bool → Prop}
    (hcore : SOKw (fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kLiftC (compilePureAuxComp CkaM R.finish)) (fun _ y => Qout y) Bc) :
    let R' := compilePureAuxRed CkaM CkaAd R
    SessOK (I := sReI) (Γ := [R'.σ, .bool]) (t := .bool) w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 = (idOf .A, idOf .B))
      (kLiftC R'.finish) (fun _ y => Qout y) Bc :=
  (kitSOK_compilePureAuxRed_finish CkaM CkaAd R
    (Pin := fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
      (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 = (idOf .A, idOf .B))
    (Qout := fun _ y => Qout y)
    (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Pst (envHd (envTl ρ)).1)
    (P₂ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B) ∧ Pst (envHd (envTl (envTl ρ))).1)
    (P₃ := fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Pc := fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Qc := fun _ y => Qout y) (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1⟩) (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ h _ => h) (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨h.2, h.1⟩)
      (fun _ _ _ => le_rfl))
    hcore (fun _ h => h)
    (SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ h _ => by rcases ρ with _ | ⟨_, _⟩; exact h.2) (fun _ _ _ => le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by change 0 + (0 + (0 + (Bc + 0))) ≤ Bc; omega)

end Wrappers

end AdapterSessOK

/-! ## §2. `Fig8DFRMatch` through `adaptRDFVal` (`Bundles.fig8AdaptRDF`) -/

section RMatch

/-- **Exact `Fig8DFRMatch` invariant through `fig8AdaptRDF`**. -/
theorem fig8DFRMatch_adaptRDFVal {ℓ : ℕ} {Pt : Type} (t : (Fig8DFG Pt ℓ).Domain)
    (r : (fig8SrcRDFT ℓ Pt).denote)
    (hcr : match t, r with
      | .inl (.inr _), .inl (.inr (some (_, (_, (_, (vrTbl, (_, (_, tc)))))))) =>
          ∀ k > tc, vrTbl k = none
      | _, _ => True) :
    Fig8DFRMatch t (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc t)) := by
  rcases t with ((((_ | _) | _) | _) | _) | _ <;>
    rcases r with (((((x | x) | x) | x) | x) | x) <;>
    first
    | exact Or.inr (Or.inr (Or.inr trivial))
    | exact fig8DFRMatch_inl_none _
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | (cases x with | none => exact Or.inr (Or.inr (Or.inl rfl)) | some _ => exact Or.inr (Or.inr (Or.inr hcr)))

end RMatch

/-! ## §3. Exact `BitCodec.encode` lengths & parametric `Fig8DFROutBound` bridges (arms 0/1/2) -/

section OutputLengthBounds

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
/-- From `m < 2 ^ k`, **`(BitCodec.encode m).length ≤ 2 * k + 4`**. -/
theorem encode_nat_len_le_of_lt_pow {m k : ℕ} (hm : m < 2 ^ k) :
    (BitCodec.encode m).length ≤ 2 * k + 4 := by
  have h1 := encode_nat_len_le m
  have hlog : Nat.log 2 (m + 1) ≤ k := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega)
    (lt_of_le_of_lt hm (by have := Nat.one_le_pow k 2 (by omega); rw [Nat.pow_succ]; omega)))
  omega

omit [BitCodec Pt] in
/-- For `m < 2 ^ 60`, **`(BitCodec.encode m).length ≤ 124`** (`2 * 60 + 4`). -/
theorem encode_nat_len_le_124 {m : ℕ} (hm : m < 2 ^ 60) : (BitCodec.encode m).length ≤ 124 :=
  encode_nat_len_le_of_lt_pow hm

/-- Exact bit-length of `Option Pt` given a point encoding cap `B_pt`. -/
theorem encode_opt_pt_len_le {B_pt : ℕ} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ B_pt)
    (o : Option Pt) : (BitCodec.encode o).length ≤ B_pt + 1 := by
  cases o with
  | none => rw [encode_option_none_len]; omega
  | some p => rw [encode_option_some_len]; have := hPt p; omega

omit [BitCodec Pt] in
/-- Exact bit-length of `lctOfV (i, ((ct, tag), salt))` (`|encode i| + (9 * ct.length + 1) + 320`). -/
theorem encode_lctOfV_len_eq (i : ℕ) (ct : Bytes) (tag : BitVec 64) (salt : BitVec 256) :
    (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((ct, tag), salt)))).length =
      (BitCodec.encode i).length + (9 * ct.length + 1) + 320 := by
  change (BitCodec.encode i ++ ((BitCodec.encode ct ++ BitCodec.encode tag) ++
      BitCodec.encode (ReductionDsl.salt32OfV salt))).length = _
  rw [List.length_append, List.length_append, List.length_append,
    encode_salt32OfV, encode_bv8_list_len, encode_bitvec_len 64 tag, encode_bitvec_len 256 salt]
  omega

omit [BitCodec Pt] in
/-- Exact bit-length of `lpubOfV (pn, (pqmsg, (salt, addrs?)))`. -/
theorem encode_lpubOfV_len_eq (pn : BitVec 32) (pqmsg : Bytes) (salt : BitVec 256)
    (addrs? : Option Bytes) :
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pqmsg, (salt, addrs?))))).length =
      288 + (9 * pqmsg.length + 1) +
        (match addrs? with | none => 1 | some ad => 9 * ad.length + 2) := by
  change (BitCodec.encode pn ++ (BitCodec.encode pqmsg ++
      (BitCodec.encode (ReductionDsl.salt32OfV salt) ++ BitCodec.encode addrs?))).length = _
  rw [List.length_append, List.length_append, List.length_append,
    encode_bitvec_len 32 pn, encode_bv8_list_len, encode_salt32OfV, encode_bitvec_len 256 salt]
  cases addrs? with
  | none => rw [encode_option_none_len]; dsimp only; omega
  | some ad => rw [encode_option_some_len, encode_bv8_list_len]; dsimp only; omega

/-- Exact bit-length of `ckaStOfV γv`: **`≤ max B_pt 256 + 1`** (`513` at `B_pt = 512`). -/
theorem encode_ckaStOfV_len_le {B_pt : ℕ} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ B_pt)
    (γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (BitCodec.encode (ckaStOfV γv)).length ≤ max B_pt 256 + 1 := by
  rcases γv with p | x
  · change (false :: BitCodec.encode p).length ≤ _
    rw [List.length_cons]; have := hPt p; have := le_max_left B_pt 256; omega
  · change (true :: BitCodec.encode x).length ≤ _
    rw [List.length_cons, encode_bitvec_len 256 x]; have := le_max_right B_pt 256; omega

omit [BitCodec Pt] in
/-- Exact bit-length of `fsSendStOfV (ck, idx)`: **`256 + |encode idx|`**. -/
theorem encode_fsSendStOfV_len_eq (ck : BitVec 256) (idx : ℕ) :
    (BitCodec.encode (fsSendStOfV (ℓ := ℓ) (Pt := Pt) (ck, idx))).length =
      256 + (BitCodec.encode idx).length := by
  change (BitCodec.encode ck ++ BitCodec.encode idx).length = _
  rw [List.length_append, encode_bitvec_len 256 ck]

omit [BitCodec Pt] in
/-- Bit-length of `BitCodec.encode (sk : List (ℕ × BitVec 256))` with bounded indices `j < 2 ^ k`. -/
theorem encode_skipped_len_le {k : ℕ} : ∀ (sk : List (ℕ × BitVec 256)), (∀ e ∈ sk, e.1 < 2 ^ k) →
    (BitCodec.encode sk).length ≤ sk.length * (2 * k + 261) + 1
  | [], _ => by change ([false] : List Bool).length ≤ _; simp
  | (j, mk) :: tl, h => by
      change (true :: ((BitCodec.encode j ++ BitCodec.encode mk) ++ BitCodec.encode tl)).length ≤ _
      have hj : (BitCodec.encode j).length ≤ 2 * k + 4 :=
        encode_nat_len_le_of_lt_pow (h (j, mk) List.mem_cons_self)
      have htl := encode_skipped_len_le tl (fun e he => h e (List.mem_cons_of_mem _ he))
      rw [List.length_cons, List.length_append, List.length_append, encode_bitvec_len 256 mk]
      calc (BitCodec.encode j).length + 256 + (BitCodec.encode tl).length + 1
          ≤ (2 * k + 4) + 256 + (tl.length * (2 * k + 261) + 1) + 1 := by omega
        _ = (tl.length + 1) * (2 * k + 261) + 1 := by ring

omit [BitCodec Pt] in
/-- Exact bit-length of `fsRecvStOfV (rck, (ri, sk))` under index bound `< 2 ^ k`. -/
theorem encode_fsRecvStOfV_len_le {k : ℕ} (rck : BitVec 256) (ri : ℕ)
    (sk : List (ℕ × BitVec 256)) (hri : ri < 2 ^ k) (hsk : ∀ e ∈ sk, e.1 < 2 ^ k) :
    (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) (rck, (ri, sk)))).length ≤
      256 + (2 * k + 4) + (sk.length * (2 * k + 261) + 1) := by
  change (BitCodec.encode rck ++ (BitCodec.encode ri ++ BitCodec.encode sk)).length ≤ _
  rw [List.length_append, List.length_append, encode_bitvec_len 256 rck]
  have := encode_nat_len_le_of_lt_pow hri; have := encode_skipped_len_le sk hsk; omega

omit [BitCodec Pt] in
/-- Exact recursive bit-length identity on `List (Option (RatchetReceiverState …))`. -/
theorem encode_optRecv_list_len_eq :
    ∀ xs : List (Option (RatchetReceiverState (BitVec 256) (BitVec 256))),
      (BitCodec.encode xs).length = 1 + (xs.map fun o => 1 + (BitCodec.encode o).length).sum
  | [] => rfl
  | o :: tl => by
      change (true :: (BitCodec.encode o ++ BitCodec.encode tl)).length = _
      rw [List.length_cons, List.length_append, encode_optRecv_list_len_eq tl]
      simp only [List.map_cons, List.sum_cons]; omega

/-! ### Arm 0 (`Option fig8CtT`) — `48 * ℓ + 2 ^ 26` ceiling -/

/-- Exact bit-length decomposition of arm 0 (`some ((ep, t?), lc)`). -/
theorem fig8SmRTSer_bits_arm0_some_eq (w ep : ℕ) (t? : Option Pt)
    (lc : (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ((ep, t?), lc)))).length =
      1 + (BitCodec.encode ep).length + (BitCodec.encode t?).length +
        (BitCodec.encode (lctOfV lc)).length := by
  rw [fig8SmRTSer_bits_arm0]
  change (true :: ((BitCodec.encode ep ++ BitCodec.encode t?) ++ BitCodec.encode (lctOfV lc))).length = _
  rw [List.length_cons, List.length_append, List.length_append]; omega

/-- Parametric arm 0 bound from `|encode (lctOfV lc)| ≤ C_lct`. -/
theorem fig8SmRTSer_bits_arm0_some_le_of_lct (w : ℕ) {ep kEp B_pt C_lct : ℕ} (t? : Option Pt)
    {lc : (lctT (ℓ := ℓ) (Pt := Pt)).denote} (hep : ep < 2 ^ kEp)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ B_pt)
    (hlc : (BitCodec.encode (lctOfV lc)).length ≤ C_lct) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ((ep, t?), lc)))).length ≤
      C_lct + (2 * kEp + B_pt + 6) := by
  rw [fig8SmRTSer_bits_arm0_some_eq]
  have := encode_nat_len_le_of_lt_pow hep; have := encode_opt_pt_len_le hPt t?; omega

/-- `Fig8DFROutBound` arm 0 from `FsG` `.tr`/`.ch` cap (`48 * ℓ + 2 ^ 25 + 638 ≤ 48 * ℓ + 2 ^ 26`). -/
theorem fig8DFROutBound_arm0_of_fsAnsCap {w n q ep : ℕ} (t? : Option Pt)
    {lc : (lctT (ℓ := ℓ) (Pt := Pt)).denote} (hep : ep < 2 ^ 60)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hlc : (BitCodec.encode (some (lctOfV lc))).length ≤ 48 * ℓ + 2 ^ 25) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ((ep, t?), lc))) := by
  have hlc' : (BitCodec.encode (lctOfV lc)).length ≤ 48 * ℓ + 2 ^ 25 := by
    rw [encode_option_some_len] at hlc; omega
  have h := fig8SmRTSer_bits_arm0_some_le_of_lct w t? hep hPt hlc'
  have hslack : 2 * 60 + 512 + 6 + 2 ^ 25 ≤ 2 ^ 26 := by norm_num
  exact h.trans (by omega)

/-- Direct `Fig8DFROutBound` arm 0 from raw `ct.length`. -/
theorem fig8DFROutBound_arm0_of_ctLen {w n q ep i : ℕ} (t? : Option Pt)
    {ct : Bytes} {tag : BitVec 64} {salt : BitVec 256} (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hct : 9 * ct.length + 1083 ≤ 48 * ℓ + 2 ^ 26) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ((ep, t?), (i, ((ct, tag), salt))))) := by
  have hlc : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((ct, tag), salt)))).length ≤
      (9 * ct.length + 1) + 444 := by
    rw [encode_lctOfV_len_eq]; have := encode_nat_len_le_124 hi; omega
  exact (fig8SmRTSer_bits_arm0_some_le_of_lct w t? hep hPt hlc).trans (by omega)

/-! ### Arm 1 (`Option (smRrT (lpubT × PlainT))`) — `2 * n + 48 * ℓ + 2 ^ 26` ceiling -/

/-- `Fig8DFROutBound` arm 1 on `some (.inl ())` (`.rejected`, 2 bits). -/
theorem fig8DFROutBound_arm1_rejected (w n q : ℕ) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inl ())))) := by
  dsimp only [Fig8DFROutBound]; rw [fig8SmRTSer_bits_arm1]
  change ([true, false] : List Bool).length ≤ _; simp only [List.length_cons, List.length_nil]; omega

/-- Exact bit-length of arm 1 on `some (.inr (ep, (i, msg?)))` compared to `fsRrDec`. -/
theorem fig8SmRTSer_bits_arm1_accepted_eq_fsRr (w ep i : ℕ)
    (msg? : Option (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr (ep, (i, msg?))))))).length =
      (BitCodec.encode ep).length +
        (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          (fun p => (lpubOfV p.1, p.2)) (.inr (i, msg?))))).length := by
  rw [fig8SmRTSer_bits_arm1]
  change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++
      BitCodec.encode (msg?.map fun p => (lpubOfV p.1, p.2))))).length =
    (BitCodec.encode ep).length + (true :: true :: (BitCodec.encode i ++
      BitCodec.encode (msg?.map fun p => (lpubOfV p.1, p.2)))).length
  simp only [List.length_cons, List.length_append]; omega

/-- `Fig8DFROutBound` arm 1 on `some (.inr (ep, (i, none)))`. -/
theorem fig8DFROutBound_arm1_accepted_none {w n q ep i : ℕ} (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ep, (i, none)))))) := by
  dsimp only [Fig8DFROutBound]; rw [fig8SmRTSer_bits_arm1]
  change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++ [false]))).length ≤ _
  rw [List.length_cons, List.length_cons, List.length_append, List.length_append, List.length_singleton]
  have := encode_nat_len_le_124 hep; have := encode_nat_len_le_124 hi
  have : 2 + (124 + (124 + 1)) ≤ 2 ^ 26 := by norm_num
  omega

/-- `Fig8DFROutBound` arm 1 on `some (.inr (ep, (i, some ((pn, (pqmsg, (salt, addrs?))), m))))`. -/
theorem fig8DFROutBound_arm1_accepted_some {w n q ep i : ℕ}
    {pn : BitVec 32} {pqmsg : Bytes} {salt : BitVec 256} {addrs? : Option Bytes} {m : Plain ℓ}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60)
    (hbytes : 9 * pqmsg.length + (match addrs? with | none => 0 | some ad => 9 * ad.length + 1) ≤
      2 * n + 40 * ℓ + 2 ^ 25) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inr (.inl (some (.inr (ep, (i, some ((pn, (pqmsg, (salt, addrs?))), m))))))) := by
  dsimp only [Fig8DFROutBound]; rw [fig8SmRTSer_bits_arm1]
  change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++
      (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pqmsg, (salt, addrs?)))) ++
        BitCodec.encode m))))).length ≤ _
  rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
    List.length_cons, List.length_append, encode_lpubOfV_len_eq, encode_plain_len]
  have := encode_nat_len_le_124 hep; have := encode_nat_len_le_124 hi
  have : 2 ^ 25 + 600 ≤ 2 ^ 26 := by norm_num
  cases addrs? <;> dsimp only at hbytes ⊢ <;> omega

/-! ### Arm 2 (`Option fig8StT`) — `48 * ℓ + 2 ^ 28 * (q + 2)` ceiling -/

/-- Exact bit-length identity for arm 2 `some (p, rk, vs?, vrTbl, γv, cur?, tc)`. -/
theorem fig8SmRTSer_bits_arm2_some_eq (w : ℕ) (p : Bool) (rk : BitVec 256)
    (vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) (cur? : Option Pt) (tc : ℕ) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))))).length =
      1 + 1 + 256 + (BitCodec.encode (vs?.map fsSendStOfV)).length +
        (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length +
        (BitCodec.encode (ckaStOfV γv)).length + (BitCodec.encode cur?).length +
        (BitCodec.encode tc).length := by
  rw [fig8SmRTSer_bits_arm2]
  have henc : BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt))
      (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
      true :: (BitCodec.encode (boolToParty p) ++ (BitCodec.encode rk ++ (BitCodec.encode (vs?.map fsSendStOfV) ++
        (BitCodec.encode ((List.range (tc + 1)).map fun t => (vrTbl t).map fsRecvStOfV) ++
        (BitCodec.encode (ckaStOfV γv) ++ (BitCodec.encode cur? ++ BitCodec.encode tc)))))) := rfl
  have hmap : ((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV) =
      (List.range (tc + 1)).map fun t => (vrTbl t).map fsRecvStOfV := by rw [List.map_map]; rfl
  rw [henc, hmap]; simp only [List.length_cons, List.length_append]
  have hp : (BitCodec.encode (boolToParty p)).length = 1 := by rw [encode_boolToParty]; rfl
  rw [hp, encode_bitvec_len 256 rk]; omega

/-- General arm 2 bound from a table-sum upper bound `vrSum ≤ B_vr` (`+ 1800` fixed overhead). -/
theorem fig8SmRTSer_bits_arm2_some_le (w : ℕ) (p : Bool) (rk : BitVec 256)
    (vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) (cur? : Option Pt) (tc : ℕ)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (hvs : ∀ ss, vs? = some ss → ss.2 < 2 ^ 60)
    (htc : tc < 2 ^ 60) {B_vr : ℕ}
    (hvr : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length ≤ B_vr) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))))).length ≤ B_vr + 1800 := by
  rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 381 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rcases ss with ⟨ck, idx⟩; rw [Option.map_some, encode_option_some_len,
          encode_fsSendStOfV_len_eq (ℓ := ℓ) (Pt := Pt) ck idx]
        have : (BitCodec.encode idx).length ≤ 124 := encode_nat_len_le_124 (hvs (ck, idx) rfl); omega
  have hcka : (BitCodec.encode (ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have := encode_opt_pt_len_le hPt cur?; have := encode_nat_len_le_124 htc; omega

omit [BitCodec Pt] in
/-- Clean upper bound on `vrTbl` list encoding from `(tc + 1)` and total skipped-key count. -/
theorem encode_vrTbl_len_le_of_skippedSum (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (tc : ℕ) (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) →
      ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60) :
    (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length ≤
      1 + 383 * (tc + 1) + 381 * ((List.range (tc + 1)).map fun k =>
        match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum := by
  rw [encode_optRecv_list_len_eq]
  have haux : ∀ ks : List ℕ, (∀ k ∈ ks, k ≤ tc) → (((ks.map vrTbl).map (Option.map fsRecvStOfV)).map
        fun o => 1 + (BitCodec.encode o).length).sum ≤
      383 * ks.length + 381 * (ks.map fun k =>
        match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum := fun ks hks => by
    induction ks with
    | nil => simp
    | cons k tl ih =>
        have htl := ih (fun x hx => hks x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        cases hk : vrTbl k with
        | none => simp only [Option.map_none]; rw [encode_option_none_len]; omega
        | some rs =>
            rcases rs with ⟨rck, ri, sk⟩; simp only [Option.map_some]; rw [encode_option_some_len]
            obtain ⟨hri, hsk⟩ := hNat k (hks k List.mem_cons_self) rck ri sk hk
            have := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) rck ri sk hri hsk; omega
  have h := haux (List.range (tc + 1)) (fun k hk => by rw [List.mem_range] at hk; omega)
  rw [List.length_range] at h; omega

/-- **`Fig8DFROutBound` arm 2 (all-local receiver states — covers `B_cka`, `B_cka_u`, `B_prng`, `B_prng_u`!)**. -/
theorem fig8DFROutBound_arm2_of_skippedSum {w n q : ℕ} {p : Bool} {rk : BitVec 256}
    {vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {cur? : Option Pt} {tc : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (hvs : ∀ ss, vs? = some ss → ss.2 < 2 ^ 60)
    (htcBound : tc ≤ 2 * q + 4) (htc60 : tc < 2 ^ 60)
    (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60)
    (hSkSum : ((List.range (tc + 1)).map fun k =>
      match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ (q + 2) * 50000) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))))) := by
  dsimp only [Fig8DFROutBound]
  have hbase := fig8SmRTSer_bits_arm2_some_le w p rk vs? vrTbl γv cur? tc hPt hvs htc60
    (encode_vrTbl_len_le_of_skippedSum (ℓ := ℓ) (Pt := Pt) vrTbl tc hNat)
  have h1 := Nat.mul_le_mul_left 383 (show tc + 1 ≤ 2 * q + 5 by omega)
  have h2 := Nat.mul_le_mul_left 381 hSkSum
  have hc : 383 * 2 + 381 * 50000 ≤ 2 ^ 28 := by norm_num
  have hc0 : 1 + 383 * 5 + 1800 + 381 * 50000 * 2 ≤ 2 ^ 28 * 2 := by norm_num
  calc ((fig8SmRTSer w).bits (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))))).length
      ≤ 1 + 383 * (tc + 1) + 381 * ((List.range (tc + 1)).map fun k =>
          match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum + 1800 := hbase
    _ ≤ 1 + 383 * (2 * q + 5) + 381 * ((q + 2) * 50000) + 1800 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 1) h2) 1800
    _ = (383 * 2 + 381 * 50000) * q + (1 + 383 * 5 + 1800 + 381 * 50000 * 2) := by ring
    _ ≤ 2 ^ 28 * q + 2 ^ 28 * 2 := Nat.add_le_add (Nat.mul_le_mul_right q hc) hc0
    _ ≤ 48 * ℓ + 2 ^ 28 * (q + 2) := by omega

/-- **Unified 6-arm `adaptRDFVal` output-bridge dispatcher**. -/
theorem fig8AdaptRDF_match_and_outBound {w n q : ℕ} (t : (Fig8DFG Pt ℓ).Domain)
    (r : (fig8SrcRDFT ℓ Pt).denote)
    (htr : ∀ ct?, r = .inl (.inl (.inl (.inl (.inl (some ct?))))) →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ct?)))
    (hch : ∀ ct?, r = .inl (.inl (.inl (.inl (.inr (some ct?))))) →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ct?)))
    (hdl : ∀ rr?, r = .inl (.inl (.inl (.inr (some rr?)))) →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr?))))
    (hij : ∀ rr?, r = .inl (.inl (.inr (some rr?))) →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr?))))
    (hcr : ∀ st, r = .inl (.inr (some st)) → (∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st))))
    (hdf : ∀ rr?, r = .inr (some rr?) → Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr?)))) :
    Fig8DFRMatch t (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc t)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc t)) := by
  refine ⟨fig8DFRMatch_adaptRDFVal t r ?_, ?_⟩
  · rcases t with ((((_ | _) | _) | _) | _) | _ <;> try trivial
    rcases r with (((((_ | _) | _) | _) | st?) | _) <;> try trivial
    cases st? with | none => trivial | some st => exact (hcr st rfl).1
  · rcases t with ((((_ | _) | _) | _) | _) | _
    · rcases r with (((((ct? | _) | _) | _) | _) | _)
      · cases ct? with | none => exact fig8DFROutBound_inl_none w n q | some ct => exact htr ct rfl
      all_goals exact fig8DFROutBound_inl_none w n q
    · rcases r with (((((_ | ct?) | _) | _) | _) | _)
      · exact fig8DFROutBound_inl_none w n q
      · cases ct? with | none => exact fig8DFROutBound_inl_none w n q | some ct => exact hch ct rfl
      all_goals exact fig8DFROutBound_inl_none w n q
    · rcases r with (((((_ | _) | rr?) | _) | _) | _)
      · exact fig8DFROutBound_inr_inl_none w n q
      · exact fig8DFROutBound_inr_inl_none w n q
      · cases rr? with | none => exact fig8DFROutBound_inr_inl_none w n q | some rr => exact hdl rr rfl
      all_goals exact fig8DFROutBound_inr_inl_none w n q
    · rcases r with (((((_ | _) | _) | rr?) | _) | _)
      · exact fig8DFROutBound_inr_inl_none w n q
      · exact fig8DFROutBound_inr_inl_none w n q
      · exact fig8DFROutBound_inr_inl_none w n q
      · cases rr? with | none => exact fig8DFROutBound_inr_inl_none w n q | some rr => exact hij rr rfl
      all_goals exact fig8DFROutBound_inr_inl_none w n q
    · rcases r with (((((_ | _) | _) | _) | st?) | _)
      · exact fig8DFROutBound_inr_inr_none w n q
      · exact fig8DFROutBound_inr_inr_none w n q
      · exact fig8DFROutBound_inr_inr_none w n q
      · exact fig8DFROutBound_inr_inr_none w n q
      · cases st? with | none => exact fig8DFROutBound_inr_inr_none w n q | some st => exact (hcr st rfl).2
      · exact fig8DFROutBound_inr_inr_none w n q
    · rcases r with (((((_ | _) | _) | _) | _) | rr?)
      · exact fig8DFROutBound_inr_inl_none w n q
      · exact fig8DFROutBound_inr_inl_none w n q
      · exact fig8DFROutBound_inr_inl_none w n q
      · exact fig8DFROutBound_inr_inl_none w n q
      · exact fig8DFROutBound_inr_inl_none w n q
      · cases rr? with | none => exact fig8DFROutBound_inr_inl_none w n q | some rr => exact hdf rr rfl

end OutputLengthBounds

end Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
