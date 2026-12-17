/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, fsWF_pub, fsWF_slot, sessionClassesAbs appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimPubXQ
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-!
# Per-Step Extra-Time Bound for the `pubRed` 1-Stage FS Simulation (`Session/FsSimPubXStep`)

**Not trusted.** Building blocks for the `pubRed` instance of `FsInstAdv1SimRW`:
`pub_xStep` bounds `exactX` of one lifted `pubRed` handle step by `fsPubXMax ℓ n q` (with `0`
`maxHeartbeats`), `pubHandle_cost` bounds the handle's DSL cost, and `advDflt_congr_heq`
transports an `advDflt` answer along an index equality.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lPubOf)
open CryptoVerification.E2E.RAM (FsG FsPubG advDflt sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr FSAEADTag Iface Ops Sig Ty Var atomicFsOps atomicPureOps atomicSig
  fsaeadPubCodec lctT lctV lpubOfV lpubV wireSaltCtT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsPubRedAtomic pubMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (lPubOfExpr lPubOfExpr_eval opPure)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed guardQ liftC liftE
  liftRed qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len encode_sum_inl_len
  encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fsaeadPubChalSer fsaeadPubChalSer_bits_inr
  regQ_ge13)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsPubAnsCap fsPubXMax
  fsaeadPubQC)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (lPubOfExpr_fits_and_x liftE_of_qFree
  qFree_of_exprOps valFitsW_fsPubQenc)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsPubPadA)
open Computational.Proofs.WordRAM.Session.FsSimPubXQ (pubQC_XQ_le)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit sessQueryMaxFs sessSendMaxFs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs (encode_lPubOf_le_encode_lct)

namespace Computational.Proofs.WordRAM.Session.FsSimPubXStep

public section

theorem cost_liftC_of_ops {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
        (fun o => (tbl o).isSome = false) c →
      (liftC I Emb tbl stbl c).cost = c.cost := by
  intro Γ t c h
  induction c with
  | ret e =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, liftE_of_qFree I Emb tbl stbl e (qFree_of_exprOps tbl e h)]; rfl
  | bind c k ihc ihk =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, Comp.cost, ihc h.1, ihk h.2]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl b h.1, ↓reduceIte, Comp.cost, ihc h.2.1, ihd h.2.2]
  | sample s e =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    have hq := qFree_of_exprOps tbl e h
    dsimp only [liftC]; split <;> (simp only [hq, ↓reduceIte]; rfl)
  | query g e =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl e h, ↓reduceIte]; rfl
  | iter n e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl e h.1, ↓reduceIte, Comp.cost, ih h.2]
  | consumeFirstM K l p mk ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl l h.1, qFree_of_exprOps tbl mk h.2.2, Bool.and_self,
      ↓reduceIte, Comp.cost, ih h.2.1]
  | foldM K l z f ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl l h.1, qFree_of_exprOps tbl z h.2.1, Bool.and_self,
      ↓reduceIte, Comp.cost, ih h.2.2]

theorem pubHandle_cost {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))).handle.cost ≤
      40 * ℓ + 2 ^ 17 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost, cost_liftC_of_ops _ _ _ _ _ ?hops,
    Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC]
  case hops =>
    refine Computational.Proofs.WordRAM.Session.FsExtCode.compOps_reSampC _ _ ?_
    dsimp only [fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
      CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps,
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps, lPubOfExpr, opPure, compilePureExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
      Option.isSome_none, and_self]
  dsimp only [fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  simp only [Comp.cost, Expr.cost, lPubOfExpr, opPure, compilePureExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM]
  have hd : (atomicFsOps ℓ Pt C encT).cost (Sum.inl (.bytesLit 8 (List.replicate 8 0#8))) = 16 := rfl
  have he : (atomicFsOps ℓ Pt C encT).cost (Sum.inl .bytesAppend8) = 2 := rfl
  have hf : (atomicFsOps ℓ Pt C encT).cost (Sum.inl .signalMsgParse) = ℓ / 32 + 18 := rfl
  rw [hd, he, hf]; omega

theorem gsupp_pure_eq' {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α : Type} (a : α) :
    gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) = {a} := by
  ext x; simp [gsupp]

theorem sSup_image_const_zero {α : Type} (s : Set α) :
    sSup ((fun _ => (0 : ℕ)) '' s) = 0 := by
  rcases s.eq_empty_or_nonempty with h | h <;> simp [h]

section LPubLemmas
variable {Pt : Type} {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}

theorem lPubOfExpr_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    Expr.renameM ξ (lPubOfExpr ℓ Pt C encT cV) = lPubOfExpr ℓ Pt C encT (Expr.renameM ξ cV) := rfl

theorem qFree_lPubOfExpr {ι' : Type} {T' : OracleSpec ι'}
    (R : OpQTbl (Ops.sum (ReductionDsl.atomicPtEncOps ℓ encT) (ReductionDsl.atomicSymOps ℓ Pt C)) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    qFree (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum
        (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none' (atomicPureOps ℓ Pt)) R)
        (lPubOfExpr ℓ Pt C encT cV) =
      qFree (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum
        (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none' (atomicPureOps ℓ Pt)) R) cV := by
  simp [lPubOfExpr, opPure, qFree, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none']

theorem exprExtra_lPubOfExpr_congr (E : ExtCode (atomicFsOps ℓ Pt C encT))
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (cV' : Expr (atomicFsOps ℓ Pt C encT) Δ wireSaltCtT) (ρ : Env Γ) (ρ' : Env Δ)
    (hv : cV.eval ρ = cV'.eval ρ') (hx : exprExtra E cV ρ = exprExtra E cV' ρ') :
    exprExtra E (lPubOfExpr ℓ Pt C encT cV) ρ = exprExtra E (lPubOfExpr ℓ Pt C encT cV') ρ' := by
  simp only [lPubOfExpr, opPure, exprExtra, Expr.eval, Env.get, hv, hx]

end LPubLemmas

theorem pub_EC_queryX {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n q : ℕ) (hw0 : 0 < w) (C : Crypto)
    (idA idB : IdentityKey) (encT : Pt → PublicKey) (g) (x) :
    (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC.queryX g x =
      (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ g x + 6 := rfl

end

private theorem pub_xStep_query_le {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) (C : Crypto)
    (idA idB : IdentityKey) (encT : Pt → PublicKey) (g : FSAEADTag)
    (x : ((ReductionDsl.fsaeadPubTargetIface ℓ Pt).dom g).denote)
    (hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g).bits x).length ≤
      2 * sessQueryMaxFs ℓ n + 16) :
    (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC.queryX
        (Sum.inl (Sum.inr (Sum.inr g))) x ≤
      97 * (2 * sessQueryMaxFs ℓ n + 16) + 4002 * fsPubAnsCap ℓ q g + 192 + 2 ^ 13 + 6 := by
  have hx := pubQC_XQ_le (ℓ := ℓ) (n := n) (q := q) hw0 C encT g x
  exact (le_of_eq (pub_EC_queryX ℓ w n q hw0 C idA idB encT (.inl (.inr (.inr g))) x)).trans
    ((Nat.add_le_add_right hx 6).trans (by omega))

private theorem pub_xStep_simple_arms {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) (C : Crypto)
    (idA idB : IdentityKey) (encT : Pt → PublicKey) (s : Bool) (t : (FsG Pt ℓ).Domain)
    (hqf : fsQueryFit ℓ n t)
    (ht : (∃ x, t = .inl (.inl (.inl (.inl x)))) ∨
      (∃ u, t = .inl (.inl (.inl (.inr u)))) ∨ (∃ u, t = .inl (.inl (.inr u)))) :
    exactX (fsPubPadA ℓ Pt C encT w hw0 n q)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))).handle
      (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubXMax ℓ n q := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  rcases ht with ⟨⟨a, p, msg⟩ | ⟨a, ⟨p0, m0⟩, ⟨p1, m1⟩⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  all_goals
    simp only [liftC, liftE, guardQ, qFree, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
      Option.isSome_none, Bool.not_false, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR, lPubOfExpr, opPure,
      compilePureExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self]
    dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
  · refine csSup_le' ?_; rintro _ ⟨r, hr, rfl⟩; cases mem_gsupp_pure hr
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr).bits
        ((a, lpubV p), msg)).length ≤ 2 * sessQueryMaxFs ℓ n + 16 := by
      rw [fsaeadPubChalSer_bits_inr, encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .tr ((a, lpubV p), msg) =
          .inl (.inl (.inl (.inl (.inl ((a, p), msg))))) := by
        show Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)), msg))))) = _
        rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV]
      rw [hq]; simp only [encode_sum_inl_len, encode_prod_len] at hqf ⊢
      dsimp only [sessSendMaxFs, sessQueryMaxFs] at hqf ⊢; omega
    beta_reduce
    have hq := pub_xStep_query_le (q := q) hw0 hw192 C idA idB encT .tr ((a, lpubV p), msg) hbits
    exact hq.trans (by dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax]; omega)
  · refine csSup_le' ?_; rintro _ ⟨r, hr, rfl⟩; cases mem_gsupp_pure hr
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch).bits
        ((a, lpubV p0), (m0, m1))).length ≤ 2 * sessQueryMaxFs ℓ n + 16 := by
      rw [fsaeadPubChalSer_bits_inr, encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .ch ((a, lpubV p0), (m0, m1)) =
          .inl (.inl (.inl (.inl (.inr ((a, p0), (m0, m1)))))) := by
        show Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p0)), (m0, m1)))))) = _
        rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV]
      rw [hq]; simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at hqf ⊢
      dsimp only [sessSendMaxFs, sessQueryMaxFs] at hqf ⊢; omega
    beta_reduce
    have hq := pub_xStep_query_le (q := q) hw0 hw192 C idA idB encT .ch ((a, lpubV p0), (m0, m1)) hbits
    exact hq.trans (by dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax]; omega)
  · refine csSup_le' ?_; rintro _ ⟨r, hr, rfl⟩; cases mem_gsupp_pure hr
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cs).bits ()).length ≤
        2 * sessQueryMaxFs ℓ n + 16 := by
      rw [fsaeadPubChalSer_bits_inr, encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .cs () = .inl (.inl (.inl (.inr ()))) := rfl
      rw [hq]; simp only [encode_sum_inl_len, encode_sum_inr_len, encode_unit_length]
      dsimp only [sessQueryMaxFs]; omega
    beta_reduce
    have hq := pub_xStep_query_le (q := q) hw0 hw192 C idA idB encT .cs () hbits
    exact hq.trans (by dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax]; omega)
  · refine le_trans (Nat.add_le_add_left (csSup_le' (a := 0) ?_) _) ?_
    · rintro _ ⟨r, _, rfl⟩; cases r <;> exact le_rfl
    rw [Nat.add_zero]; refine csSup_le' ?_; rintro _ ⟨r, hr, rfl⟩; cases mem_gsupp_pure hr
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr).bits ()).length ≤
        2 * sessQueryMaxFs ℓ n + 16 := by
      rw [fsaeadPubChalSer_bits_inr, encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .cr () = .inl (.inl (.inr ())) := rfl
      rw [hq]; simp only [encode_sum_inl_len, encode_sum_inr_len, encode_unit_length]
      dsimp only [sessQueryMaxFs]; omega
    beta_reduce
    have hq := pub_xStep_query_le (q := q) hw0 hw192 C idA idB encT .cr () hbits
    exact hq.trans (by dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax]; omega)

private theorem pub_xStep_dl_ij_arm {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hw0 : 0 < w) (C : Crypto)
    (idA idB : IdentityKey) (encT : Pt → PublicKey) (s : Bool) (t : (FsG Pt ℓ).Domain)
    (hqf : fsQueryFit ℓ n t) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) {qep : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hNat : natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t)
    (ht : (∃ ac, t = .inl (.inr ac)) ∨ (∃ ac, t = .inr ac)) :
    exactX (fsPubPadA ℓ Pt C encT w hw0 n q)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))).handle
      (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubXMax ℓ n q := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hqf hNat
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := fun c _ _ => by
    rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  have hcE : ∀ c : ℕ × LCt, 9 * c.2.1.1.length + 1 ≤ (BitCodec.encode c).length := fun c => by
    rw [encode_prod_len c, encode_prod_len c.2, encode_prod_len c.2.1, encode_bytes_length]; omega
  rcases ht with ⟨⟨a, c⟩, rfl⟩ | ⟨⟨a, c⟩, rfl⟩
  all_goals
    simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR, compilePureExpr, Expr.wkTop1,
      lPubOfExpr_renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self]
    split; swap; · exact absurd rfl ‹_›
    simp only [Comp.inlR]; dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
    simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len (a, c)] at hqf
    have hcLen : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxFs ℓ n := by have := hcE c; omega
    obtain ⟨_, hPubX⟩ := lPubOfExpr_fits_and_x C encT hWin hℓ hW a (lctV c) s hqVF.1 hqVF.2 hcLen
    try rw [max_self]
    erw [hEv c]
    refine le_trans (Nat.add_le_add_right (le_trans (le_of_eq
      (exprExtra_lPubOfExpr_congr _ _ _ _ _ rfl rfl)) hPubX) _) ?_
    rcases hp : lPubOf protoSignalCodec c.2 with _ | p
    · dsimp only [Option.map, Option.elim, fsPubXMax]; omega
    dsimp only [Option.map, Option.elim]
    have hpLen := encode_lPubOf_le_encode_lct hp
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (csSup_le' (a := 0) ?_) _) _) ?_
    · rintro _ ⟨r, _, rfl⟩; rcases r with _ | (_ | ⟨_, _ | _⟩) <;> exact le_rfl
    rw [Nat.add_zero]
    have hc2 := encode_prod_len c
    have h1 : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV p
    have h2 : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c) = c :=
      Computational.Proofs.WordRAM.Session.FsWireSurj.lctOfV_lctV c
  · refine le_trans (Nat.add_le_add_left (csSup_le' (a :=
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC.queryX
        (Sum.inl (Sum.inr (Sum.inr FSAEADTag.dl))) ((a, lpubV p), lctV c)) ?_) _) ?_
    · rintro _ ⟨r, hr, rfl⟩; cases mem_gsupp_pure hr; exact le_rfl
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl).bits
        ((a, lpubV p), lctV c)).length ≤ 2 * sessQueryMaxFs ℓ n + 16 := by
      rw [fsaeadPubChalSer_bits_inr, encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .dl ((a, lpubV p), lctV c) = .inl (.inr ((a, p), c)) := by
        show Sum.inl (Sum.inr ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)),
          ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c))) = _; rw [h1, h2]
      rw [hq]; simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len ((a, p), c),
        encode_prod_len (a, p)]; omega
    have hq := pub_xStep_query_le (q := q) hw0 hWin.2 C idA idB encT .dl ((a, lpubV p), lctV c) hbits
    refine le_trans (Nat.add_le_add_left hq _) ?_
    dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax] at hcLen ⊢; omega
  · refine le_trans (Nat.add_le_add_left (csSup_le' (a :=
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC.queryX
        (Sum.inl (Sum.inr (Sum.inr FSAEADTag.ij))) ((a, lpubV p), lctV c)) ?_) _) ?_
    · rintro _ ⟨r, hr, rfl⟩; cases mem_gsupp_pure hr; exact le_rfl
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij).bits
        ((a, lpubV p), lctV c)).length ≤ 2 * sessQueryMaxFs ℓ n + 16 := by
      rw [fsaeadPubChalSer_bits_inr, encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .ij ((a, lpubV p), lctV c) = .inr ((a, p), c) := by
        show Sum.inr ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)),
          ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c)) = _; rw [h1, h2]
      rw [hq]; simp only [encode_sum_inr_len, encode_prod_len ((a, p), c),
        encode_prod_len (a, p)]; omega
    have hq := pub_xStep_query_le (q := q) hw0 hWin.2 C idA idB encT .ij ((a, lpubV p), lctV c) hbits
    refine le_trans (Nat.add_le_add_left hq _) ?_
    dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax] at hcLen ⊢; omega

public section

theorem pub_xStep {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n q : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) (C : Crypto)
    (idA idB : IdentityKey) (encT : Pt → PublicKey) (s : Bool) (t : (FsG Pt ℓ).Domain)
    (hqf : fsQueryFit ℓ n t) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) {qep : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hNat : natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) :
    exactX (fsPubPadA ℓ Pt C encT w hw0 n q)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))).handle
      (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubXMax ℓ n q := by
  rcases t with ((((x | u) | u) | ac) | ac)
  · exact pub_xStep_simple_arms hw0 hw192 C idA idB encT s _ hqf (.inl ⟨x, rfl⟩)
  · exact pub_xStep_simple_arms hw0 hw192 C idA idB encT s _ hqf (.inr (.inl ⟨u, rfl⟩))
  · exact pub_xStep_simple_arms hw0 hw192 C idA idB encT s _ hqf (.inr (.inr ⟨u, rfl⟩))
  · exact pub_xStep_dl_ij_arm hw0 C idA idB encT s _ hqf hWin hℓ hW hNat (.inl ⟨ac, rfl⟩)
  · exact pub_xStep_dl_ij_arm hw0 C idA idB encT s _ hqf hWin hℓ hW hNat (.inr ⟨ac, rfl⟩)

/-- Transport of a function applied to `advDflt` along an index equality (heterogeneous). -/
theorem advDflt_congr_heq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] {ιW : Type}
    (W : OracleSpec ιW) [∀ t, Inhabited (W t)] {β : Type}
    {i j : ℕ ⊕ (SessionPrim.SessPrimQuery ℓ Pt ⊕ ιW)} (h : i = j)
    (f : (unifSpec + (sessPrimSpec ℓ Pt + W)) i → β)
    (f' : (unifSpec + (sessPrimSpec ℓ Pt + W)) j → β) (hf : HEq f f') :
    f (advDflt ℓ Pt W i) = f' (advDflt ℓ Pt W j) := by
  subst h; cases hf; rfl

end

end Computational.Proofs.WordRAM.Session.FsSimPubXStep
