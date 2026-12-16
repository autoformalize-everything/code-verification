/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import shared sibling definitions and theorems
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI

/-!
# SessionTouchedSlices34QueryCodes — Slices s3 and s4 per-op QueryCodeOKOnHT and ExtOKCHaltOn

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWordWindow
  packBits)
open _root_.ReductionDsl (BV256 Comp Env Expr FSAEADTag Iface PlainT PtT SMTag SMTagDF Sig Ty
  atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface emptyOps fig8CtOfV fig8CtT fig8SmIface
  fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT
  fsaeadHeaderIface lctOfV lctT lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Compile.ExprCompile (ExtCode compileExpr exprExtra exprLen exprReq foldrX)
open Compile.ExtAssembleC (QueryCode)
open Compile.Interface (AnsPred ValFitsW exprFitsW regFp wireSpec)
open Compile.LoopBaseExt (loopBase)
open Compile.MacroWord.Nav (fits_mono)
open Compile.Phase (regX)
open Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Compile.QueryG (regQ)
open Compile.ReSamp (reSampI)
open Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Compile.Touched.ExprComp (asmExtOKCHaltOn)
open Compile.Touched.Native (NSerIT nwSer_serFOKT)
open Compile.Touched.Queries (ckaChalSer_t fig8SmChalSer_t
  fig8SmDFChalSer_t fsaeadHeaderChalSer_t lenGuardTagOK_HT prngChalSer_t)
open Compile.Touched.RunOrHalt (ExtOKCHaltOn PrimOKCHT QueryCodeOKOnHT)
open Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain)
open Native.DesComb (layEnc_prod)
open Native.DesCost (ndesTD ndesTD_mono)
open Native.Layout (Lay layEnc layEncList)
open Native.PqLay (aEnc)
open Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length serKeepN_regFp_regQ)
open Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc
  sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc)
open Native.SessLay (sLay sLay_layEnc)
open Native.SessLayPt (ptBitsOf sLayPt sLayPt_layEnc_eq_sLay)
open Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr
  encode_boolToParty fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr
  fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr lawful_wireBij_domCodec length_lt_layEncList
  prngChalSer prngChalSer_bits_inr regQ_ge13)
open Fig8ChallCodecs (clampCr clampCrRaw clampNat
  clampNat_eq_self codeQueryNPost crPostExpr fig8CapNat fig8Cod_adm_ne_cr fig8CrRawStT fig8CrRawT
  fig8CrRawT_adm fig8DFCod_adm_ne_cr layEnc_clampNat_length_le natLeavesLt_clampNat ofCrRaw
  ofCrRawSt sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap toCrRaw toCrRawSt
  valFitsW_clampNat)
open Fig8Compile (cka_primAdd_domain prng_primAdd_domain
  reSampEC sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij)
open Fig8ExtCode (ckaG_sigma_split fig8DFG_sigma_split
  fig8G_sigma_split fsG_sigma_split pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits prngG_sigma_split
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessFlatTag sessWireAnsA
  sessWire_pair_split)
open Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd
  fig8DFToQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij
  prngWireBij)
open LinkSlices (NatLeavesLt)
open OuterDFChalAt (bPost)
open SessOpAnsCap (ckaChalAnsA_opCap ckaSessQueryCode_opCap
  dfChalAnsA_opCap dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fig8ChalAnsA_opCap fsChalAnsA_opCap fsSessQueryCode_opCap
  prngChalAnsA_opCap prngSessQueryCode_opCap sessAnsPred_opCap sessOpOfBaseTag)
open SessionTouchedClose (sessAtomicSampCodeR_ok35HT)
open SessionTouchedSlices34Clamp (
  mkSessQueryCodeAll_opCap_okOnHT mkSessQueryCodeOfChal_opCap_okOnHT queryPrimOKN_post_bPost_HT
  sLayPt_desFOKNT_clamp sessTag_primOKC_at_cap_HT sessTag_primOKC_capNat65_HT)

/-! ## §2a. Slice `s3` (`Fig8`) & §3a Slice `s4` (`OuterDF`) Closed `*_opCap` `ExtOKCHaltOn` -/

section Fig8AndOuterDFQueryCodes

private theorem hlpub_layEnc_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
      BitCodec.encode (lpubOfV p.1, p.2) := by
  rcases p with ⟨pv, m⟩
  rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl

private theorem fsHdrAns_layEnc_s3 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
        (sLay_lct_layEnc _) y).symm
  | cs =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV
        (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod fsSendStT fsRecvStT)
        (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
        (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by
          rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT)) _
        (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub_layEnc_local) y).symm

private theorem fig8SmAns_layEnc_ne_cr_s3 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt g₀ x)) (Fig8WireBij.fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
        (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub_layEnc_local) y).symm
  | cr => exact absurd rfl hne

private theorem fig8SmDFAns_layEnc_ne_cr_s4 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
        (.inr (fig8DFToQ ℓ Pt g₀ x)) (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
        (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij | df =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub_layEnc_local) y).symm
  | cr => exact absurd rfl hne

/-! ### `cr` raw-state clamp & post-expression lemmas -/

private theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by simp [foldrX, foldrX_zero f xs z]

private theorem sLay_list_map_layEnc {ℓ : ℕ} {Pt α : Type} [BitCodec Pt] [BitCodec α]
    {msgT : Ty (atomicSig ℓ Pt)} (hm : msgT.NoTbl) (f : msgT.denote → α)
    (hf : ∀ m, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT hm) m = BitCodec.encode (f m)) :
    ∀ xs : List msgT.denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list msgT) hm) xs = BitCodec.encode (xs.map f)
  | [] => by simp only [sLay, layEnc, layEncList, List.map]; rfl
  | x :: xs => by
      have ih := sLay_list_map_layEnc hm f hf xs
      simp only [sLay, layEnc] at ih
      simp only [sLay, layEnc, layEncList, List.map, hf x, ih]; rfl

private theorem layEnc_sLay_fig8CrRaw_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (fig8CrRawStT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (some v) =
      true :: (layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) v.1 ++
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt BV256 trivial) v.2.1 ++
          (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt fsSendStT) (adm_noTbl _ rfl)) v.2.2.1 ++
            (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (.opt fsRecvStT)) (adm_noTbl _ rfl)) v.2.2.2.1 ++
              (layEnc (aEnc ℓ Pt) (sLay ℓ Pt ckaStT (adm_noTbl _ rfl)) v.2.2.2.2.1 ++
                (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt PtT) (adm_noTbl _ rfl)) v.2.2.2.2.2.1 ++
                  layEnc (aEnc ℓ Pt) (sLay ℓ Pt .nat trivial) v.2.2.2.2.2.2)))))) := by
  have hS : ∀ {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote),
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) (some x) =
        true :: layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h)) x :=
    fun _ _ => by simp [sLay, layEnc]
  have hP : ∀ {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote),
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) h) x =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
          layEnc (aEnc ℓ Pt) (sLay ℓ Pt u (show u.NoTbl from h.2)) x.2 :=
    fun _ _ => by simp [sLay, layEnc]
  rw [hS, hP, hP, hP, hP, hP, hP]

private theorem layEnc_sLayPt_fig8CrRaw_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (v : (fig8CrRawStT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (some v) =
      true :: (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt .bool trivial) v.1 ++
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt BV256 trivial) v.2.1 ++
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsSendStT) (adm_noTbl _ rfl)) v.2.2.1 ++
            (layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT)
                (adm_noTbl _ fig8CrRawT_adm).2.2.2.1) v.2.2.2.1 ++
              (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ckaStT (adm_noTbl _ rfl)) v.2.2.2.2.1 ++
                (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt PtT) (adm_noTbl _ rfl)) v.2.2.2.2.2.1 ++
                  layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt .nat trivial) v.2.2.2.2.2.2)))))) := by
  have hS : ∀ {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote),
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt t) h) (some x) =
        true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (show t.NoTbl from h)) x :=
    fun _ _ => by simp [sLayPt, layEnc]
  have hP : ∀ {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote),
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.prod t u) h) x =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u (show u.NoTbl from h.2)) x.2 :=
    fun _ _ => by simp [sLayPt, layEnc]
  have hL : ∀ {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (xs : List t.denote),
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.list t) h) xs =
        layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt t (show t.NoTbl from h)) xs :=
    fun _ _ => by simp [sLayPt, layEnc]
  rw [hS, hP, hP, hP, hP, hP, hP, hL]

private theorem fig8St_layEnc_toCrRaw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    BitCodec.encode (a.map fig8StOfV) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a) := by
  rw [sLayPt_layEnc_eq_sLay]
  cases a with
  | none =>
      have hN : ∀ {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl),
          layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) none = [false] := fun _ => by simp [sLay, layEnc]
      have hnone : toCrRaw (ℓ := ℓ) (Pt := Pt) none = none := rfl
      rw [hnone, hN]; rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hvs := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT)
        (adm_noTbl fsSendStT rfl) fsSendStOfV (sLay_fsSendSt_layEnc _) vs?
      have hvr := sLay_list_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .opt fsRecvStT)
        (adm_noTbl (.opt fsRecvStT) rfl) (Option.map fsRecvStOfV)
        (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRecvStT)
          (adm_noTbl fsRecvStT rfl) fsRecvStOfV (sLay_fsRecvSt_layEnc _))
        ((List.range (tc + 1)).map vrTbl)
      rw [List.map_map] at hvr
      have hcka := sLay_ckaSt_layEnc (ℓ := ℓ) (Pt := Pt) (adm_noTbl ckaStT rfl) γv
      have hcur := sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.opt PtT) (adm_noTbl (.opt PtT) rfl) cur?
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLay_fig8CrRaw_some (Pt := Pt)]
      have hp : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) p = BitCodec.encode p := by
        simp [sLay, layEnc]; rfl
      have hrk : layEnc (aEnc ℓ Pt) (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk := by
        simp [sLay, layEnc]; rfl
      have htc : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .nat trivial) tc = BitCodec.encode tc := by
        simp [sLay, layEnc]
      dsimp only; rw [hp, hrk, hvs, hvr, hcka, hcur, htc]
      change true :: (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ (BitCodec.encode rk ++
        (BitCodec.encode (vs?.map fsSendStOfV) ++
          (BitCodec.encode (List.map (Option.map fsRecvStOfV ∘ vrTbl) (List.range (tc + 1))) ++
            (BitCodec.encode (ckaStOfV γv) ++ (BitCodec.encode cur? ++ BitCodec.encode tc)))))) = _
      rw [encode_boolToParty]

private theorem layEncList_take_le {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) :
    ∀ (xs : List t.denote) (n : ℕ),
      (layEncList enc L (xs.take n)).length ≤ (layEncList enc L xs).length
  | [], _ | _ :: _, 0 => by simp [layEncList]
  | _ :: xs, n + 1 => by
      have ih := layEncList_take_le enc L xs n
      simp only [List.take_succ_cons, layEncList, List.length_cons, List.length_append]; omega

private theorem range_map_getD_self {α : Type} (xs : List (Option α)) :
    (List.range xs.length).map (fun k => xs.getD k none) = xs :=
  List.ext_getElem (by simp) fun i _ h2 => by
    simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

private theorem getD_mem_or_none {α : Type} :
    ∀ (xs : List (Option α)) (k : ℕ), xs.getD k none = none ∨ xs.getD k none ∈ xs
  | [], _ => Or.inl rfl
  | _ :: _, 0 => Or.inr (List.Mem.head _)
  | _ :: xs, k + 1 => (getD_mem_or_none xs k).imp id (List.Mem.tail _)

private theorem toCrRaw_clampCr_length_le {ℓ capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw (clampCr capNat a))).length ≤
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length := by
  refine le_trans (b := (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
    (clampCrRaw capNat a)).length) ?_
    (layEnc_clampNat_length_le (capNat := capNat) fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      (toCrRaw a))
  cases a with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl := hntRaw.2.2.2.1
      let vrList' := ((List.range (tc + 1)).map vrTbl).map (clampNat capNat (.opt fsRecvStT) hntRecv)
      let tc' := min tc capNat
      have hmap : (List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none) =
          vrList'.take (tc' + 1) := by
        have h0 := range_map_getD_self (vrList'.take (tc' + 1))
        rwa [show (vrList'.take (tc' + 1)).length = tc' + 1 by simp [vrList', tc']] at h0
      have hLHS : toCrRaw (clampCr capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?,
            (vrList'.take (tc' + 1), (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv,
              (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) := by
        change some (p, (rk, (_, ((List.range (tc' + 1)).map
          (fun k => (vrList'.take (tc' + 1)).getD k none), _)))) = _
        rw [hmap]; rfl
      have hRHS : clampCrRaw capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?,
            (vrList', (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv,
              (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) := rfl
      have htake := layEncList_take_le (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
        vrList' (tc' + 1)
      rw [hLHS, hRHS, layEnc_sLayPt_fig8CrRaw_some (Pt := Pt), layEnc_sLayPt_fig8CrRaw_some (Pt := Pt)]
      simp only [List.length_cons, List.length_append]; omega

private theorem clampCr_eq_self {ℓ capNat : ℕ} {Pt : Type}
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (hnl : NatLeavesLt (capNat + 1) (.opt fig8StT) a)
    (hcr : ∀ yps, a.map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none) :
    clampCr capNat a = a := by
  have hnlRaw : NatLeavesLt (capNat + 1) fig8CrRawT (toCrRaw a) := by
    cases a with
    | none => exact trivial
    | some v =>
        rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
        obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := hnl
        exact ⟨hp, hrk, hvs, fun y hy => by
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy; exact hvr k, hγ, hcur, htc⟩
  unfold clampCr clampCrRaw
  rw [clampNat_eq_self fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a) hnlRaw]
  cases a with
  | none => dsimp only [Option.map, toCrRaw, fig8CrRawT, sLay, layEnc]; rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hcr' := hcr _ rfl
      dsimp only [toCrRaw, ofCrRaw, toCrRawSt, ofCrRawSt, Option.map]
      congr 1; congr 1; congr 1; congr 1; congr 1; funext k
      rw [List.take_of_length_le (by simp)]
      by_cases hk : k < tc + 1
      · have hlen : k < ((List.range (tc + 1)).map vrTbl).length := by simp [hk]
        simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · have hge : ((List.range (tc + 1)).map vrTbl).length ≤ k := by simp; omega
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
        have hnone : (vrTbl k).map fsRecvStOfV = none := hcr' k (show k > tc by omega)
        cases hvk : vrTbl k with | none => rfl | some _ => rw [hvk] at hnone; cases hnone

private theorem valFitsW_ofCrRaw {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : ValFitsW w (aEnc ℓ Pt) fig8CrRawT r) :
    ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, ⟨_, hvr⟩, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k _ => ?_, hγ, hcur, htc⟩
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · change ValFitsW w (aEnc ℓ Pt) (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
        rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

private theorem natLeavesLt_ofCrRaw {ℓ B : ℕ} {Pt : Type}
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : NatLeavesLt B fig8CrRawT r) :
    NatLeavesLt B (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k => ?_, hγ, hcur, htc⟩
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · change NatLeavesLt B (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
        rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

private theorem ofCrRaw_vR_gt_tcur {ℓ : ℕ} {Pt : Type}
    (r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (yps : _) (hy : (ofCrRaw r).map fig8StOfV = some yps) :
    ∀ k > yps.tcur, yps.vR k = none := by
  cases r with
  | none => cases hy
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      cases hy; intro k hk
      change k > tc at hk
      have hge : (vrList.take (tc + 1)).length ≤ k := le_trans (List.length_take_le _ _) (by omega)
      change (((vrList.take (tc + 1)).getD k none).map fsRecvStOfV) = none
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none, Option.map]

private theorem foldr_step_tbl {α : Type} :
    ∀ (xs : List (Option α)) (m : ℕ), xs.length ≤ m →
      xs.foldr (fun x (acc : ℕ × (ℕ → Option α)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j)) (m, fun _ => none) =
      (m - xs.length,
       fun j => if m - xs.length ≤ j ∧ j < m then xs.getD (j - (m - xs.length)) none else none)
  | [], m, _ => Prod.ext (by simp) (funext fun j => by
      dsimp only [List.foldr, List.length_nil]; split <;> first | omega | rfl)
  | x :: xs, m, hle => by
      simp only [List.length_cons] at hle
      have ih := foldr_step_tbl xs m (by omega)
      simp only [List.foldr_cons, ih, List.length_cons]
      refine Prod.ext (by omega) (funext fun j => ?_)
      dsimp only
      split
      · split
        · rw [show j - (m - (xs.length + 1)) = 0 by omega]; rfl
        · omega
      · split
        · split
          · rw [show j - (m - (xs.length + 1)) = (j - (m - xs.length)) + 1 by omega]; rfl
          · omega
        · split <;> first | omega | rfl

private theorem crRaw_tc_and_len_le_cap {ℓ cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (match clampCrRaw capNat a with
      | none => True
      | some (_, (_, (_, (vrList', (_, (_, tc')))))) =>
          (vrList'.take (tc' + 1)).length ≤ cap ∧ tc' + 1 ≤ cap) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl :=
        (adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm).2.2.2.1
      have hgt := length_lt_layEncList (enc := aEnc ℓ Pt)
        (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv) ((List.range (tc + 1)).map vrTbl)
      simp only [List.length_map, List.length_range] at hgt
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLayPt_fig8CrRaw_some (Pt := Pt)] at hlen
      dsimp only at hlen; simp only [List.length_cons, List.length_append] at hlen
      have htcLe : min (tc : ℕ) capNat + 1 ≤ cap :=
        le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1) (by dsimp only [Ty.denote] at *; omega)
      exact ⟨le_trans (List.length_take_le _ _) htcLe, htcLe⟩

private theorem crPost_fitsW_of_len {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hcap : Fits w cap)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons (clampCrRaw capNat a) .nil) := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  have h1 : Fits w 1 := by
    unfold Fits; have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw0; omega
  cases hraw : clampCrRaw capNat a with
  | none => exact ⟨trivial, trivial⟩
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      rw [hraw] at hbnd
      exact ⟨trivial, trivial, trivial, trivial,
        ⟨⟨⟨trivial, h1, Compile.Phase.fits_mono hbnd.2 hcap⟩, trivial⟩,
          hcap, trivial, ⟨trivial, trivial⟩,
          fun _ _ _ => ⟨⟨trivial, h1⟩, trivial, ⟨trivial, h1⟩, trivial⟩⟩,
        trivial, trivial, trivial⟩

private theorem crPost_eval_of_len {ℓ cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (crPostExpr cap).eval (.cons (clampCrRaw capNat a) .nil) = clampCr capNat a := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  cases hraw : clampCrRaw capNat a with
  | none => exact congrArg ofCrRaw hraw |>.symm
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      rw [hraw] at hbnd
      let L := vrList.take (tc + 1)
      have hf := congrArg Prod.snd (foldr_step_tbl L L.length le_rfl)
      simp only [Nat.sub_self, Nat.zero_le, true_and, Nat.sub_zero] at hf
      have hf' : (L.foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j)) (L.length, fun _ => none)).2 =
          fun k => L.getD k none := by
        rw [hf]; funext k
        by_cases hk : k < L.length
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte, List.getD, List.getElem?_eq_none (by omega : L.length ≤ k),
            Option.getD_none]
      have heval : (crPostExpr cap).eval (.cons (some (p, (rk, (vs?, (vrList, (γv, (cur?, tc))))))) .nil) =
          some (p, (rk, (vs?, (((L.take cap).foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
            (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j)) (L.length, fun _ => none)).2,
            (γv, (cur?, tc)))))) := rfl
      unfold clampCr; rw [hraw, heval, List.take_of_length_le hbnd.1, hf']; rfl

/-! ### Shared `QueryCodeOKOnHT` & `ExtOKCHaltOn` for `cka`, `prng`, `fs`, `f8`, `df` -/

private theorem crPost_extra_zero {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote) :
    exprExtra (loopBase (emptyOps (atomicSig ℓ Pt)))
      (crPostExpr (ℓ := ℓ) (Pt := Pt) cap) (.cons v .nil) = 0 := by
  cases v with
  | none => dsimp only [Option.map, toCrRaw, fig8CrRawT, sLay, layEnc]; rfl
  | some s => simp [crPostExpr, exprExtra, Expr.eval, Option.elim, foldrX_zero]

section SharedRegimeBinders

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SBase(" W "," Ifc ")" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam Ifc
local notation "SRe(" W "," Ifc "," hw0 ")" =>
  reSampI (SBase(W, Ifc)) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam Ifc w hw0)
local notation "SBR(" W "," Ifc "," hw0 "," hI ")" =>
  sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam Ifc w hw0 hI
local notation "SFlat(" Ifc ")" => fun g =>
  sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (I := Ifc) g = true
local notation "SOpTag(" Ifc ")" => sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (I := Ifc)
local notation "SWA(" hI ")" => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) hI

private theorem sessAnsPred_opCap_prim_iff_local {ιW : Type} {W : OracleSpec ιW}
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ) (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g : (SBase(W, I)).Tag) (x y) (o : SessOp) (ho : SOpTag(I) g = some o) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g x y ↔ SWA(hI) (capOp o) g x y := by
  rcases g with _ | (⟨_ | _ | (_ | _ | _ | _), h⟩ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · dsimp only [sessOpOfBaseTag] at ho; injection ho with hEq; subst hEq; rfl
  · cases ho

private theorem crTag_primOKCHT {cap capNat B : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (hcapCr : Fits w cap) (hcapNat : Fits w capNat)
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros)
    {A : AnsPred (SBase(W, I))}
    (P : ∀ q : (wireSpec (SRe(W, I, hw0))).Domain, (wireSpec _).Range q → Prop)
    (gCr : I.Tag)
    (toSt : (I.cod gCr).denote → (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (ofSt : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote → (I.cod gCr).denote)
    (hLeft : ∀ a, toSt (ofSt a) = a) (hRight : ∀ a, ofSt (toSt a) = a)
    (ePost : Expr (emptyOps (atomicSig ℓ Pt)) [fig8CrRawT] (I.cod gCr))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps (atomicSig ℓ Pt))) ePost (.cons v .nil) = 0)
    (hPostFit : ∀ (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
        (toCrRaw a)).length ≤ cap →
      exprFitsW w (aEnc ℓ Pt) ePost (.cons (clampCrRaw capNat a) .nil))
    (hPostEval : ∀ (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
        (toCrRaw a)).length ≤ cap →
      ePost.eval (.cons (clampCrRaw capNat a) .nil) = ofSt (clampCr capNat a))
    (hA_cr : ∀ (x : (I.dom gCr).denote) (a : (I.cod gCr).denote),
      A (.inr (.inr gCr)) x a ↔
        SWA(hI) cap (.inr (.inr gCr)) x a ∧
        ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) (toSt a) ∧
        NatLeavesLt (capNat + 1) (.opt fig8StT) (toSt a) ∧
        ∀ yps, (toSt a).map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none)
    (hPACr : ∀ x y, P ⟨.inr (.inr gCr), x⟩ y → SWA(hI) cap (.inr (.inr gCr)) x y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom gCr) []) (hS0 : NSerIT S0)
    (hbits : ∀ x, S0.bits x = BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I
      hI).toQ (.inr (.inr gCr)) x))
    (hlay : ∀ (x : (I.dom gCr).denote) (a : (I.cod gCr).denote),
      primAddAnsBits
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inr gCr)) x)
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd (.inr (.inr gCr)) x a) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
        (toCrRaw (toSt a))) :
    let J_re := SRe(W, I, hw0)
    let B0 := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let BR := SBR(W, I, hw0, hI); letI := BR.domCodec; letI := BR.pairCodec
    let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
    let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
    PrimOKCHT (O := SOps) (I := J_re) P w M (aEnc ℓ Pt) A
      (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw) (compileExpr w E0 ePost)
        (5 + S0.len + 5) 5 (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw))
      (((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
        exprLen E0 ePost + 6)
      (max 3 (exprReq E0 ePost + 2))
      (d := J_re.dom (.inr (.inr gCr))) (u := J_re.cod (.inr (.inr gCr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr gCr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr gCr)) +
        (2 * (5 + S0.time x + 5) + ((BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length + cap) +
          4 + ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w
            ((BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length + cap) + 12 +
          bPost w * ePost.cost + 6)) := by
  intro J_re B0 BR hntRaw E0; let _ := BR.domCodec; let _ := BR.pairCodec
  have hdec : ∀ x : (J_re.dom (.inr (.inr gCr))).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(.inr (.inr gCr) : J_re.Tag), x⟩ :
          Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(.inr (.inr gCr) : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr gCr) : J_re.Tag), x⟩ []
  have hlenEq : ∀ (x : (I.dom gCr).denote) (a : (I.cod gCr).denote),
      SWA(hI) cap (.inr (.inr gCr)) x a ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw (toSt a))).length ≤ cap := by
    intro x a; change (primAddAnsBits (B0.toQ (.inr (.inr gCr)) x)
      (B0.ansFwd (.inr (.inr gCr)) x a)).length ≤ cap ↔ _
    rw [hlay x a]
  refine PrimOKCHT.mono_time ?_ (fun _ => Nat.le_add_left _ _)
  exact queryPrimOKN_post_bPost_HT (O := SOps) (I := J_re) P (A := A) (A₀ := SWA(hI) cap)
    (rawT := fig8CrRawT) (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
      Fits w bs.length ∧ v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr gCr)) (fun _ a => clampCrRaw capNat (toSt a))
    (fun _ a => ofSt (clampCr capNat (toSt a))) ePost heZero
    (fun x a ha0 => valFitsW_clampNat hcapNat fig8CrRawT hntRaw (toCrRaw (toSt a))
      (Compile.Phase.fits_mono ((hlenEq x a).mp ha0) hcapCr))
    (fun x a ha0 => hPostFit (toSt a) ((hlenEq x a).mp ha0))
    (fun x a ha0 => hPostEval (toSt a) ((hlenEq x a).mp ha0))
    (fun x a hA => by
      obtain ⟨ha0, _, hnl, hcr⟩ := (hA_cr x a).mp hA
      exact ⟨ha0, by rw [clampCr_eq_self (toSt a) hnl hcr, hRight a]⟩)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      refine (hA_cr x (ofSt (clampCr capNat (toSt a)))).mpr ⟨?_, ?_, ?_, ?_⟩
      · exact (hlenEq x _).mpr (by rw [hLeft]; exact le_trans (toCrRaw_clampCr_length_le (toSt a)) ha0')
      · rw [hLeft]; exact valFitsW_ofCrRaw (valFitsW_clampNat hcapNat fig8CrRawT hntRaw
          (toCrRaw (toSt a)) (Compile.Phase.fits_mono ha0' hcapCr))
      · rw [hLeft]; exact natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw
          (toCrRaw (toSt a)))
      · rw [hLeft]; exact ofCrRaw_vR_gt_tcur (clampCrRaw capNat (toSt a)))
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOKT hw0 regQ_ge13 S0 hS0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)) ∧
        n = (BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk =>
      ⟨pqLenGuardBlk_sessWireAnsA_ok (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) hw0 hcapCr hSplitW hI M p o hblk,
       lenGuardTagOK_HT (I := J_re) P
         (fun g' x' y' => (primAddAnsBits (B0.toQ g' x') (B0.ansFwd g' x' y')).length)
         (fun _ _ _ => Iff.rfl)
         (fun g' x' y' => by
           have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
             (encT := encT) (decT := decT) (lam := lam) hSplitW hI g' x' y'
           change (BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩).length =
             (BR.domCodec.encode ⟨g', x'⟩).length + _
           rw [show BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ = B0.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ from rfl,
             show BR.domCodec.encode ⟨g', x'⟩ = B0.domCodec.encode ⟨g', x'⟩ from rfl,
             hsp, List.length_append])
         hcapCr hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
         ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPACr⟩)
    (fun p o hb hblk =>
      sLayPt_desFOKNT_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm M p o hb hblk)
    (fun x a ha0 => by
      have hfit : Fits w (primAddAnsBits (B0.toQ (.inr (.inr gCr)) x)
          (B0.ansFwd (.inr (.inr gCr)) x a)).length := by
        rw [hlay x a]; exact Compile.Phase.fits_mono ((hlenEq x a).mp ha0) hcapCr
      exact ⟨primAddAnsBits (B0.toQ (.inr (.inr gCr)) x) (B0.ansFwd (.inr (.inr gCr)) x a),
        ⟨toCrRaw (toSt a), hlay x a, hfit, rfl⟩,
        sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hSplitW hI (.inr (.inr gCr)) x a⟩)
    (fun x a ha0 => by
      have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hSplitW hI (.inr (.inr gCr)) x a
      change (B0.pairCodec.encode ⟨⟨.inr (.inr gCr), x⟩, a⟩).length ≤
        (BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length + cap
      rw [hsp, List.length_append]; exact Nat.add_le_add_left ha0 _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)

private theorem sessBaseExtCodeC_extOKCHaltOn_of_qc (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (M : RAMMacros) (E : ExtCode SOps) (qc : QueryCode (SBase(W, I)))
    (U : (SRe(W, I, hw0)).Tag → Prop) (A : AnsPred (SRe(W, I, hw0)))
    (P : ∀ q : (wireSpec (SRe(W, I, hw0))).Domain, (wireSpec _).Range q → Prop)
    (hQC : let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let BR := SBR(W, I, hw0, hI); letI := BR.domCodec; letI := BR.pairCodec
      QueryCodeOKOnHT (O := SOps) P w M (aEnc ℓ Pt) A 35 U (reSampQC f qc)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let BR := SBR(W, I, hw0, hI); letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P U w M (aEnc ℓ Pt) A 35 E (reSampEC f (sessBaseExtCodeC w hw0 qc)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact asmExtOKCHaltOn P U _ _ _ (by decide)
    (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hw64 M P A rfl) hQC
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

private theorem f8ChalQC35_opCap_primOKCHT {capNat B : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros)
    (P : ∀ q : (wireSpec (SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)
    (g₀ : SMTag) :
    let J_re := SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0)
    let BR := SBR(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0, fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let qc := SessOpAnsCap.f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimOKCHT (O := SOps) (I := J_re) P w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat)
      (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro J_re BR qc; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  by_cases hcr : g₀ = .cr
  · subst hcr
    exact crTag_primOKCHT (fig8SmWireBij ℓ Pt) hw0 (hcapTag .cr) hcapNat hL fig8G_sigma_split hPt
      M P .cr id id (fun _ => rfl) (fun _ => rfl) (crPostExpr (capTag .cr))
      crPost_extra_zero (fun _ h => crPost_fitsW_of_len hw0 (hcapTag .cr) h)
      (fun _ h => crPost_eval_of_len h) (fun _ _ => Iff.rfl) (hPAchal .cr)
      (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
      (fig8SmChalSer_t w regQ_ge13 [true] .cr)
      (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr) (fun _ a => fig8St_layEnc_toCrRaw a)
  · have hne (g : SMTag) (hg : g ≠ .cr)
        (hAg : ∀ x y, fig8ChalAnsA_opCap w capOp capTag capNat (.inr (.inr g)) x y ↔
          SWA(fig8SmWireBij ℓ Pt) (capTag g) (.inr (.inr g)) x y ∧
          ValFitsW w (aEnc ℓ Pt) ((SBase(Fig8G Pt ℓ, fig8SmIface ℓ Pt)).cod (.inr (.inr g))) y ∧
          NatLeavesLt (capNat + 1) ((SBase(Fig8G Pt ℓ, fig8SmIface ℓ Pt)).cod (.inr (.inr g))) y) :=
      sessTag_primOKC_capNat65_HT hw0 (hcapTag g) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr g)) P
        (fig8Cod_adm_ne_cr g hg) hAg (hPAchal g)
        (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g)
        (fig8SmChalSer_t w regQ_ge13 [true] g)
        (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g)
        (fig8SmAns_layEnc_ne_cr_s3 g hg)
    cases g₀ with
    | cr => exact absurd rfl hcr
    | tr | ch | dl | ij =>
        exact PrimOKCHT.mono_time (hne _ hcr (fun _ _ => Iff.rfl)) fun _ => by
          split_ifs with ht
          · exact Nat.le_add_left _ _
          · exact absurd rfl ht

private theorem dfChalQC35_opCap_primOKCHT {capNat B : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros)
    (P : ∀ q : (wireSpec (SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)
    (g₀ : SMTagDF) :
    let J_re := SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0)
    let BR := SBR(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0, fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let qc := SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimOKCHT (O := SOps) (I := J_re) P w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat)
      (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro J_re BR qc; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  by_cases hcr : g₀ = .cr
  · subst hcr
    exact crTag_primOKCHT (fig8SmDFWireBij ℓ Pt) hw0 (hcapTag .cr) hcapNat hL fig8DFG_sigma_split
      hPt M P .cr id id (fun _ => rfl) (fun _ => rfl) (crPostExpr (capTag .cr))
      crPost_extra_zero (fun _ h => crPost_fitsW_of_len hw0 (hcapTag .cr) h)
      (fun _ h => crPost_eval_of_len h) (fun _ _ => Iff.rfl) (hPAchal .cr)
      (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
      (fig8SmDFChalSer_t w regQ_ge13 [true] .cr)
      (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr)
      (fun _ a => fig8St_layEnc_toCrRaw a)
  · have hne (g : SMTagDF) (hg : g ≠ .cr)
        (hAg : ∀ x y, dfChalAnsA_opCap w capOp capTag capNat (.inr (.inr g)) x y ↔
          SWA(fig8SmDFWireBij ℓ Pt) (capTag g) (.inr (.inr g)) x y ∧
          ValFitsW w (aEnc ℓ Pt) ((SBase(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt)).cod (.inr (.inr g))) y ∧
          NatLeavesLt (capNat + 1) ((SBase(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt)).cod (.inr (.inr g))) y) :=
      sessTag_primOKC_capNat65_HT hw0 (hcapTag g) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr g)) P
        (fig8DFCod_adm_ne_cr g hg) hAg (hPAchal g)
        (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g)
        (fig8SmDFChalSer_t w regQ_ge13 [true] g)
        (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g)
        (fig8SmDFAns_layEnc_ne_cr_s4 g hg)
    cases g₀ with
    | cr => exact absurd rfl hcr
    | tr | ch | dl | ij | df =>
        exact PrimOKCHT.mono_time (hne _ hcr (fun _ _ => Iff.rfl)) fun _ => by
          split_ifs with ht
          · exact Nat.le_add_left _ _
          · exact absurd rfl ht

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `ckaSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem ckaSessExtCodeC_extOKCHaltOn_closed {capChal : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(CkaG Pt, ckaTargetIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(ckaTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(ckaWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(ckaWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let BR := SBR(CkaG Pt, ckaTargetIface ℓ Pt, hw0, ckaWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(ckaTargetIface ℓ Pt)) w M (aEnc ℓ Pt)
      (ckaChalAnsA_opCap capOp capChal) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode_opCap w hw0 capOp capChal))) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  refine sessBaseExtCodeC_extOKCHaltOn_of_qc hw0 hWin.1 (ckaWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
      ckaG_sigma_split (ckaWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (ckaWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_)
  exact PrimOKCHT.mono_time (sessTag_primOKC_at_cap_HT hw0 hcapChal hPt
    (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split (ckaWireBij ℓ Pt)
    (A := ckaChalAnsA_opCap capOp capChal) M (.inr (.inr g₀)) P (fun _ _ => Iff.rfl) (hPAchal g₀)
    (ckaCod_adm g₀) (by cases g₀ <;> rfl) (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (ckaChalSer_t w regQ_ge13 [true] g₀) (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
    (fun _ y => by cases g₀ with
      | send | sendBad | chall | receive => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm
      | corr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV
          (sLay_ckaSt_layEnc _) y).symm)) (fun _ => Nat.le_add_left _ _)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `prngSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem prngSessExtCodeC_extOKCHaltOn_closed {capChal : ℕ} {capOp : SessOp → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(PrngG Pt, prngTargetIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(prngTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(prngWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(prngWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let BR := SBR(PrngG Pt, prngTargetIface ℓ Pt, hw0, prngWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(prngTargetIface ℓ Pt)) w M (aEnc ℓ Pt)
      (prngChalAnsA_opCap capOp capChal) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (prngSessQueryCode_opCap w hw0 capOp capChal))) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  refine sessBaseExtCodeC_extOKCHaltOn_of_qc hw0 hWin.1 (prngWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
      prngG_sigma_split (prngWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (prngWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_)
  exact PrimOKCHT.mono_time (sessTag_primOKC_at_cap_HT hw0 hcapChal hPt
    (prng_primAdd_domain ℓ Pt hLawfulPt) prngG_sigma_split (prngWireBij ℓ Pt)
    (A := prngChalAnsA_opCap capOp capChal) M (.inr (.inr g₀)) P (fun _ _ => Iff.rfl) (hPAchal g₀)
    (prngCod_adm g₀) (by cases g₀ <;> rfl) (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (prngChalSer_t w regQ_ge13 [true] g₀) (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
    (fun _ y => by cases g₀ <;> exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm))
    (fun _ => Nat.le_add_left _ _)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `fsSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem fsSessExtCodeC_extOKCHaltOn_closed {capNat : ℕ} {capOp : SessOp → ℕ}
    {capTag : FSAEADTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fsaeadHeaderIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fsaeadHeaderWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let BR := SBR(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt, hw0, fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(fsaeadHeaderIface ℓ Pt)) w M (aEnc ℓ Pt)
      (fsChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_opCap w hw0 capOp capTag capNat))) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  refine sessBaseExtCodeC_extOKCHaltOn_of_qc hw0 hWin.1 (fsaeadHeaderWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt hL fsG_sigma_split
      (fsaeadHeaderWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (fsaeadHeaderWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_)
  exact PrimOKCHT.mono_time (sessTag_primOKC_capNat65_HT hw0 (hcapTag g₀) hcapNat hPt hL
    fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_opCap w capOp capTag capNat)
    M (.inr (.inr g₀)) P (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl) (hPAchal g₀)
    (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (fsaeadHeaderChalSer_t w regQ_ge13 [true] g₀)
    (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) (fsHdrAns_layEnc_s3 g₀))
    (fun _ => Nat.le_add_left _ _)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `f8SessQueryCode_opCap` (`s3`).** -/
theorem f8SessExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let BR := SBR(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0, fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(fig8SmIface ℓ Pt)) w M (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (f8SessQueryCode_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
      fig8G_sigma_split (fig8SmWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _) hPAprim _ M
      (f8ChalQC35_opCap_primOKCHT (capOp := capOp) _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `dfSessQueryCode_opCap` (`s4`).** -/
theorem dfSessExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := SBR(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0, fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(fig8SmIfaceDF ℓ Pt)) w M (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCode_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmDFWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
      fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _) hPAprim _ M
      (dfChalQC35_opCap_primOKCHT _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

/-- **Closed all-tag `ExtOKCHaltOn` (`fun _ => True`, `B = 35`) for `f8SessQueryCodeAll_opCap`
(`s4` `simFig8`).** -/
theorem f8SessAllExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let BR := SBR(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0, fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0
        (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeAll_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
      fig8G_sigma_split (fig8SmWireBij ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _) hPAprim _ M
      (f8ChalQC35_opCap_primOKCHT (capOp := capOp) _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

/-- **Closed all-tag `ExtOKCHaltOn` (`fun _ => True`, `B = 35`) for `dfSessQueryCodeAll_opCap`
(`s4` `simDeliverForge`).** -/
theorem dfSessAllExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := SBR(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0, fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0
        (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmDFWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeAll_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
      fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _) hPAprim _ M
      (dfChalQC35_opCap_primOKCHT _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

end SharedRegimeBinders

end Fig8AndOuterDFQueryCodes

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
