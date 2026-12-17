/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs  -- proof-setup: allow-public-import shared sibling definitions and theorems
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsSimBase

/-!
# SessionTouchedSliceFsExt — Fs QueryCodeOKOnHT, ExtOKCHaltOn, and GenOKCHT

**Not trusted.** Split sub-module of `SessionTouchedSliceFs` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt

open SessionTouchedSliceFsCodecs (desFOKNT_mono_tD sLayPt_desFOKNT_flat
  wireOtccaChalSerCode_serFOKT)
open SessionTouchedSlices34Clamp (sLayPt_desFOKNT_clamp)
open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SlotG WireG fsQ)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMData RAMInstr
  RAMMacros RAMProgram packBits wordBits)
open _root_.ReductionDsl (B BV256 Comp CostedReduction Env Expr GameCodec Iface Ops PlainT Sig
  TwoStageCostedReduction Ty U64 atomicFsOps atomicSig derivedMsgKeysT fsaeadPubTargetIface
  saltPrfTargetIface slotOtccaTargetIface wireOtccaTargetIface wireSaltCtT wireSignalHdrT)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padPrimBij padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open RamLib.Spec (BlockAt)
open Compile.CodeSizeDepth (CompOps ExprOps)
open Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Compile.CompCompileOn (QueriesIn)
open Compile.CompGen (PrimOKC codePrim eq_of_mem_gsupp_ret)
open Compile.Compose (FramePre.mono_head Mid pre_of_mid)
open Compile.ExprCompile (ExtCode Gen blockAt_cast codeLet
  compileExpr exprExtra exprLen exprReq)
open Compile.SpecG (CompOKGAt)
open Compile.Templates.Comp (bind_keyK fits_bind)
open Compile.Templates.Scalar (copyFin copyFin_length)
open Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode)
open Compile.Interface (AnsPred Slots gsupp numRegs regFp regHp
  wireEval wireSpec)
open Compile.MacroWord.Nav (fits_mono rC rONE rR rWR rZ)
open Compile.Phase (regC regSt regT regX)
open Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Compile.Prims (exec execs loadSlot storeSlot)
open Compile.QueryG (envHead envHead_cons qEnc qSeg1 regQ)
open Compile.QueryGN (codeQueryN qSeg3N)
open Compile.ReSamp (reSampR)
open Compile.Spec (FramePre compFitsW)
open DslWordCodecProofs (packBits_spec)
open Form1.SessionCodecsLawful (lawful_fsPubG_domain
  lawful_primAdd_domain lawful_saltPrfG_domain lawful_sessPrimDomain lawful_slotG_domain
  lawful_wireG_domain)
open Native.DesCost (ndesTD ndesTD_mono)
open Native.DesI (NScratch)
open Native.Layout (layEnc)
open Native.PqLay (aEnc)
open Native.SerI (NSerI SerKeepN nserPrefixed nwSerCode
  nwSerCode_length serKeepN_regFp_regQ)
open Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm
  sessCodIn sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr
  slotOtccaCod_adm wireOtccaCod_adm)
open Native.SessLay (adm vector_bv8_length)
open Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Native.SessQuerySer (flatSer fsaeadPubChalSer
  fsaeadPubChalSer_bits_inr layNoNatTag lawful_wireBij_domCodec ptEncDomSer regQ_ge13
  saltPrfChalSer saltPrfChalSer_bits_inr sessDomSer_bits_add sessDomSer_bits_coin
  slotOtccaChalSer slotOtccaChalSer_bits_inr symOpDomSer tyFlat valFitsW_of_layNoNatTag)
open Compile.Touched.Basic (GenOKT GenOKT.toGenOK
  instrsTouchedBelow_append)
open Compile.Touched.CompLoops (CompMapCfmOKHT SampCodeOKHT
  concreteCompMapCfmCode_okHT copyFin_instrsTouchedBelow copyFin_isSimpleAll genCHT_bind
  genCHT_caseOpt genCHT_caseSum genCHT_foldM genCHT_ite genCHT_iter genCHT_sample)
open Compile.Touched.ExprComp (asmExtOKCHaltOn genCHT_anyM
  genCHT_findM)
open Compile.Touched.MacroWord (SerFOKT)
open Compile.Touched.Native (DesFOKNT NSerIT nwSer_serFOKT)
open Compile.Touched.Queries (AGuardTagHT PrimOKCHT.toOn PrimOKCOnHT
  QueryCodeOKArgOnHT codeQueryN_haltTouched_at fsaeadPubChalSer_t lenGuardTagOK_HT ptEncDomSer_t
  saltPrfChalSer_t slotOtccaChalSer_t symOpDomSer_t)
open Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompHaltTouchedWhere CompOKGHT CompOKGHT_ret ExtOKCHaltOn GenOKCHT
  GenOKCHT.of_genOKC GenOKCHT.toGenOKC PrimOKCHT QueryCodeOKOnHT blockExitsHaltTouchedWhere_seq
  blockHaltTouchedWhere_seq simple_blockExitsHaltTouchedWhere)
open DynIdsCompile (dynFsPubRed)
open DynIdsFsSim (dynFsLWireRed dynFsLWireRedR_ops0 dynFsLWireRedR_safeAt)
open DynIdsTransducers (dynFsCompileCodeInst dynFsPubRedR_ops)
open Fig8ChallCodecs (clampNat sLayPtDesCodeCap_length sLayPtDesLenCap)
open Fig8ExtCode (primAddAnsBits)
open FsAssembly (fsCovAdv fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open FsCodeDefs (fsCoinQC fsCovPrimCode fsPrimAnsCap
  fsPubAnsCap fsSlotAnsCap fsWireAnsCap fsaeadPubQC saltPrfQC slotOtccaQC
  wireOtccaChalSerCode_length wireOtccaQC)
open FsExtCode (BindQueryVar0 CompSafeAt PrimOKC.toOn
  PrimOKCOn fsAdvSampCode fsCoinSampCode fsOpB0 genC_bind_queryOn genC_queryOn lWireAd66
  lWireAd66_decode_encode)
open FsReSamp (fsCoinBijR fsCoinPadIfaceR fsSampFn
  fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR
  slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open FsSimBase (coinDomCodecR coinPairCodecR coinWireAnsA
  flatDesConst fsCoinPadA fsCoinQC_ok fsCovPrimAns fsPubG_sigma_split fsPubPadA fsSaltPadA
  fsSlotPadA fsWirePadA fsaeadPubQC_ok fsaeadPub_ans_layEnc nserProd66 padDomCodec padPairCodec
  padWireAnsA redQueriesIn_liftRestRed_isLeft saltPrfG_sigma_split saltPrfQC_ok
  saltPrf_ans_layEnc slotG_sigma_split slotOtccaQC_ok slotOtcca_ans_layEnc wireG_sigma_split
  wireOtccaChalNSer wireOtccaChalNSer_bits wireOtccaChalTSer wireOtccaQC_okAt
  wireOtcca_ans_layEnc)
open FsWireSurj (fsaeadPubWireBij saltPrfWireBij slotOtccaWireBij wireOtccaSurj)
open SessionTouchedClose (compileComp_fsEMF97_okHT
  compileExpr_fsEMF0_okT fsAdvSampCode_ok35HT fsCoinSampCode_ok35HT)
open WireSurjIso (WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)

/-! ## §2. Closed Concrete `QueryCodeOKOnHT`, `ExtOKCHaltOn`, & `GenOKCHT` Across All `Fs` Tables -/

section FsQueryCodesAndExtOK

theorem keep_fp_st_ok (i : Fin numRegs) (hi : i = regFp ∨ i = regSt) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rcases hi with rfl | rfl <;> decide

private theorem sessCod_flatDesConst_le {ℓ : ℕ} {Pt : Type} (sOp : SessOp) :
    flatDesConst (sessCodTy ℓ Pt sOp) ≤ 1024 := by
  rcases sOp with o | o | o | _ | _ | o | _
  · cases o <;> (dsimp only [sessCodTy, _root_.ReductionDsl.AtomicSymOp.cod, flatDesConst, B, BV256,
      U64, PlainT, _root_.ReductionDsl.U32, _root_.ReductionDsl.PK, _root_.ReductionDsl.IdKey,
      _root_.ReductionDsl.PtT]; omega)
  · cases o <;> (dsimp only [sessCodTy, _root_.ReductionDsl.AtomicGroupOp.cod, flatDesConst, B,
      BV256, U64, PlainT, _root_.ReductionDsl.U32, _root_.ReductionDsl.PK,
      _root_.ReductionDsl.IdKey, _root_.ReductionDsl.PtT]; omega)
  · cases o <;> (dsimp only [sessCodTy, _root_.ReductionDsl.AtomicSpqrKemOp.cod, flatDesConst, B,
      BV256, U64, PlainT, _root_.ReductionDsl.U32, _root_.ReductionDsl.PK,
      _root_.ReductionDsl.IdKey, _root_.ReductionDsl.PtT, _root_.ReductionDsl.BV512,
      _root_.ReductionDsl.U8]; omega)
  all_goals dsimp only [sessCodTy, flatDesConst, _root_.ReductionDsl.PK, _root_.ReductionDsl.PtT]; omega

private theorem primAdd_pair_split {ℓ : ℕ} {Pt ιW : Type} [BitCodec Pt] {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (q : (sessPrimSpec ℓ Pt + W).Domain) (a : (sessPrimSpec ℓ Pt + W).Range q) :
    BitCodec.encode
      (⟨q, a⟩ : Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q') =
      BitCodec.encode q ++ primAddAnsBits q a := by
  cases q with
  | inl p => exact sessPrimAdd_encode_inl p a
  | inr wq => exact sessPrimAdd_encode_inr wq a _ (hSplitW wq a)

private theorem codeQueryN_subblocks {p : RAMProgram numRegs} {offs : Slots} {dst o lS lG : ℕ}
    {serC guardC desC : ℕ → List (RAMInstr numRegs)}
    (hlS : ∀ o', (serC o').length = lS) (hlG : ∀ o', (guardC o').length = lG)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o)) :
    BlockAt p (o + 4) (serC (o + 4)) ∧
    BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) ∧
    BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
  exact ⟨blockAt_cast _ hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot]),
    blockAt_cast _ hb'.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega),
    blockAt_cast _ hb'.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)⟩

private def compXBQueryInvHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → (Env Γ → Nat) → Prop
  | _, _, .query g e, X => ∀ ρ, exprExtra E e ρ + EC.queryX g (e.eval ρ) ≤ X ρ
  | _, _, _, _ => True

private theorem compXB_query_invHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (h : CompXB A E EC cm X) : compXBQueryInvHT E EC cm X := by
  cases h with | query _ _ _ hq => exact hq | _ => trivial

private theorem bindQueryVar0_and_fs {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {U₀ : I.Tag → Prop}
    {U : (g : I.Tag) → (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} :
    BindQueryVar0 A U c k → QueriesIn U₀ k → BindQueryVar0 A (fun g x => U₀ g ∧ U g x) c k
  | .mk g c hc_Q, hQk => .mk g c fun ρ x hx => ⟨hQk, hc_Q ρ x hx⟩

private theorem compSafeAt_and_queriesIn_fs {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {U₀ : I.Tag → Prop}
    {U : (g : I.Tag) → (I.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompSafeAt A U c → QueriesIn U₀ c → CompSafeAt A (fun g x => U₀ g ∧ U g x) c
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, hS, hQ => fun ρ => ⟨hQ, hS ρ⟩
  | _, _, .bind c k, hS, hQ => by
      rcases hS with ⟨hSc, hSk | hBQ⟩
      · exact ⟨compSafeAt_and_queriesIn_fs c hSc hQ.1, Or.inl (compSafeAt_and_queriesIn_fs k hSk hQ.2)⟩
      · exact ⟨compSafeAt_and_queriesIn_fs c hSc hQ.1, Or.inr (bindQueryVar0_and_fs hBQ hQ.2)⟩
  | _, _, .ite _ c d, hS, hQ | _, _, .caseOpt _ c d, hS, hQ | _, _, .caseSum _ c d, hS, hQ =>
      ⟨compSafeAt_and_queriesIn_fs c hS.1 hQ.1, compSafeAt_and_queriesIn_fs d hS.2 hQ.2⟩
  | _, _, .iter _ _ b, hS, hQ | _, _, .findM _ _ b, hS, hQ | _, _, .anyM _ _ b, hS, hQ
  | _, _, .mapM _ _ b, hS, hQ | _, _, .consumeFirstM _ _ b _, hS, hQ
  | _, _, .foldM _ _ _ b, hS, hQ => compSafeAt_and_queriesIn_fs b hS hQ

section GenericQueryHelpers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem blockHaltTouched_codeQueryN
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hS : ∀ o', BlockAt p o' (serC o') →
      SerFOKT (spec := wireSpec I) w M enc p o' lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ o', BlockAt p o' (guardC o') → AGuardTagHT P w M A g p o' lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ o', BlockAt p o' (desC o') →
      DesFOKNT (spec := wireSpec I) w M enc p o' lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧ Compile.QueryG.aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (Compile.QueryG.aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD) (hY : 2 * tS x + L x + tG (L x) + tD (L x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  obtain ⟨hBS, hBG, hBD⟩ := codeQueryN_subblocks hlS hlG hblk
  exact codeQueryN_haltTouched_at P hw g hlS hlG hlD hKS2 hKD hroom hblk x ρ' Y
    (hS _ hBS) hOutX (hG _ hBG) (hD _ hBD) hsplitN hL hmD hY

open Classical in
private theorem blockHaltTouched_codeQueryN_clamp
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (cl : (I.cod g).denote → (I.cod g).denote)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hS : ∀ o', BlockAt p o' (serC o') →
      SerFOKT (spec := wireSpec I) w M enc p o' lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ o', BlockAt p o' (guardC o') → AGuardTagHT P w M A₀ g p o' lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ o', BlockAt p o' (desC o') →
      DesFOKNT (spec := wireSpec I) w M enc p o' lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A₀ g x y → ∃ bs, In bs (cl y) ∧ Compile.QueryG.aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A₀ g x y → (Compile.QueryG.aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD) (hY : 2 * tS x + L x + tG (L x) + tD (L x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  obtain ⟨hBS, hBG, hBD⟩ := codeQueryN_subblocks hlS hlG hblk
  exact SessionTouchedSlices34Clamp.codeQueryN_clamp_haltTouched_cap
    (O := O) (A := A) (A₀ := A₀) (cap := L x) P hw g (fun _ => cl) hlS hlG hlD hKS2 hKD hroom
    hblk x ρ' Y (hS _ hBS) hOutX (hG _ hBG) (hD _ hBD)
    (fun y hy => by
      obtain ⟨bs, hIn, hsp⟩ := hsplitN y hy
      have hlen : bs.length ≤ L x := by
        have h1 := congrArg List.length hsp; have h2 := hL y hy
        simp only [List.length_append] at h1; omega
      exact ⟨bs, hIn, hlen, hsp⟩) hL hmD hY

private theorem compOKGAt_mono_time {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {p : RAMProgram numRegs} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time time' : Env Γ → Nat} {ρ : Env Γ} {hb : Nat}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (h : CompOKGAt w M enc A p o len cm offs dst room time ρ hb F) (ht : time ρ ≤ time' ρ) :
    CompOKGAt w M enc A p o len cm offs dst room time' ρ hb F :=
  ⟨h.1, h.2.mono (fun _ hc => ⟨FramePre.mono_head hc.1 ht, hc.2⟩)
    (fun _ _ _ _ ⟨hd, hv⟩ => ⟨(Mid.ofDisc hd).discipline ht hd.2.2.2.1, hv⟩) ht⟩

private theorem primOKCOnHT_of_primOKCOn
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (hOK : PrimOKCOn w M enc A g len req Qx cmP Y)
    (hT : ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
      ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
        BlockAt p o (g offs dst o) → ∀ (x : d.denote), Qx x → ∀ (ρ : Env Δ) (hb : Nat),
          BlockHaltTouchedWhere (spec := wireSpec I) P w M p o len
            (fun c => FramePre w enc (.cons x ρ) offs hb dst room (time (.cons x ρ)) c ∧
              compFitsW w enc A (cmP Δ) (.cons x ρ))
            (fun c => c.data.regs regHp + time (.cons x ρ))) :
    PrimOKCOnHT P Qx w M enc A g len req cmP Y := by
  refine ⟨hOK.1, fun Δ => ?_⟩
  obtain ⟨t₁, hb₁, ok₁⟩ := hOK.2 Δ; obtain ⟨t₂, hb₂, ok₂⟩ := hT Δ
  refine ⟨fun ρ => max (t₁ ρ) (t₂ ρ), fun x ρ => max_le (hb₁ x ρ) (hb₂ x ρ),
    fun p offs dst room o hr hblk x hx ρ hb => ?_⟩
  obtain ⟨F, hF⟩ := ok₁ p offs dst room o hr hblk x ρ hx hb
  exact ⟨⟨F, compOKGAt_mono_time hF (le_max_left _ _)⟩,
    (ok₂ p offs dst room o hr hblk x hx ρ hb).mono
      (fun _ _ hc => ⟨FramePre.mono_head hc.1 (le_max_right _ _), hc.2⟩)
      (fun _ _ _ => Nat.add_le_add_left (le_max_right _ _) _)⟩

private theorem primOKCOnHT_toPrimOKCOn
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (h : PrimOKCOnHT P Qx w M enc A g len req cmP Y) :
    PrimOKCOn w M enc A g len req Qx cmP Y :=
  ⟨h.1, fun Δ => let ⟨time, ht, hok⟩ := h.2 Δ
    ⟨time, ht, fun p offs dst room o hr hblk x ρ hx hb => (hok p offs dst room o hr hblk x hx ρ hb).1⟩⟩

private theorem bind_tail_step
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t u : Ty S}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk_tot : Nat)
    (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : CompOKGHT P w M enc A p o lc c offs (dst + 1) (room - 1) tc)
    (hTail : ∀ (ρ : Env Γ) (hb : Nat) (x : t.denote), x ∈ gsupp I A (wireEval c ρ) →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) lk_tot
        (fun c' => FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
            (tk (.cons x ρ)) c' ∧ compFitsW w enc A k (.cons x ρ))
        (fun c' => c'.data.regs regHp + (tK ρ + 6))) :
    CompHaltTouchedWhere P w M enc A p o (lc + lk_tot) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) := by
  intro ρ hb
  obtain ⟨_, -, hJc⟩ := hc.1 ρ hb
  let PreK := fun c₁ : RAMCfg numRegs =>
    ∃ x ∈ gsupp I A (wireEval c ρ),
      FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ ∧
      compFitsW w enc A k (.cons x ρ)
  have hKF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) lk_tot PreK
      (fun c₁ => c₁.data.regs regHp + (tK ρ + 6)) :=
    fun Td c₁ res hpc₁ ⟨x, hx, hP₁, hfit₁⟩ hres => hTail ρ hb x hx Td c₁ res hpc₁ ⟨hP₁, hfit₁⟩ hres
  exact blockHaltTouchedWhere_seq
    (PreA := fun c₀ => FramePre w enc ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧
      compFitsW w enc A (Comp.bind c k) ρ)
    (B := fun c₀ => c₀.data.regs regHp + (tc ρ + tK ρ + 6))
    hJc.toBlockSpec
    ((hc.2 ρ hb).mono
      (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
        (fits_bind.1 h.2).1⟩) (fun _ _ _ => le_rfl))
    hKF
    (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_bind.1 h.2).1⟩)
    (fun _ _ _ => by omega)
    (fun c₀ c₁ _ ⟨hP₀, hfit₀⟩ _ _ ⟨a, _, hdc, hga⟩ => by
      have hv := (fits_bind.1 hfit₀).2 a hga; have htka := htk ρ a hga
      have hP₁ := bind_keyK (tB := tk (.cons a ρ)) hroom (by omega) hP₀ hdc hv.1
      have hhp_ub := hdc.2.2.1
      exact ⟨⟨a, hga, hP₁, hv.2⟩, by omega⟩)

private theorem genCHT_queryOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Qx : (I.dom g).denote → Prop} (he_Q : ∀ ρ : Env Γ, Qx (e.eval ρ))
    {ge : Gen} {le re : Nat} {Xe : Env Γ → Nat} {gQ : Gen} {lQ rQ : Nat}
    {XQ : (I.dom g).denote → Nat}
    (hP : PrimOKCOnHT (O := O) P Qx w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B (codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) := by
  refine GenOKCHT.of_genOKC (genC_queryOn g e he_Q (primOKCOnHT_toPrimOKCOn hP) hE.toGenOK) ?_
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlP, hPΓ⟩ := hP; obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6, fun ρ => by
    have h1 := hbE ρ; have h2 := hbP (e.eval ρ) ρ; dsimp only at h2
    simp only [Comp.cost, Nat.mul_add]; omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + le) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + le + lQ) hblk.right
    (by simp only [List.length_append, hlE, hlP]; omega)
  have hFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + le) + lQ) 6
      (fun c₂ => c₂.data.regs regFp + (dst + 2) < c₂.data.regs regHp + 6)
      (fun c₂ => c₂.data.regs regHp + 6) := by
    simpa [copyFin_length] using
      simple_blockExitsHaltTouchedWhere (P := P) (copyFin (dst + 2) dst)
        (by simpa [Nat.add_assoc] using hfin) (copyFin_isSimpleAll _ _)
        (fun c₂ _ hlt => copyFin_instrsTouchedBelow (dst + 2) dst hlt (by omega))
  have hBind := bind_tail_step P (Comp.ret e) (Comp.query g (.var .zero)) offs dst room o le
    (lQ + 6) tE tP (fun ρ' => tP (.cons (e.eval ρ') ρ')) (by omega)
    (fun ρ' x hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKGHT_ret P e (okE p offs (dst + 1) (room - 1) o (by omega) hE'))
    (fun ρ' hb x hx => by
      obtain rfl := eq_of_mem_gsupp_ret hx
      obtain ⟨⟨_, -, hJk⟩, hTk⟩ :=
        okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + le) (by omega) hP' _ (he_Q ρ') ρ' hb
      exact blockExitsHaltTouchedWhere_seq hJk.toBlockSpec hTk hFinEx (fun _ _ h => h)
        (fun _ _ _ => by omega)
        (fun c' c₂ _ ⟨hPk, _⟩ _ _ ⟨_, _, hdk, _⟩ => by
          have := hdk.1; have := hdk.2.1; have := hdk.2.2.1
          have := hPk.2.2.2.1; have := hPk.2.2.2.2.1; exact ⟨by omega, by omega⟩))
  intro ρ hb
  have hB : BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (le + lQ + 6)
      (fun c₀ => FramePre w enc ρ offs hb dst room (tE ρ + tP (.cons (e.eval ρ) ρ) + 6) c₀ ∧
        compFitsW w enc A (Comp.bind (Comp.ret e) (Comp.query g (.var .zero))) ρ)
      (fun c₀ => c₀.data.regs regHp + (tE ρ + tP (.cons (e.eval ρ) ρ) + 6)) := by
    simpa [Nat.add_assoc] using hBind ρ hb
  exact hB.mono
    (fun c₀ _ ⟨hFP, hx, hs⟩ => ⟨hFP, fits_bind.2 ⟨hx, fun x hxs => by
      obtain rfl := eq_of_mem_gsupp_ret hxs
      exact ⟨Compile.Fits.exprFitsW_val w enc e ρ hFP.2.2.2.2.2.2 hx, trivial, hs⟩⟩⟩)
    (fun _ _ _ => le_rfl)

private theorem genCHT_bind_queryOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) {Γ : List (Ty S)} (g : I.Tag)
    (c : Comp O I Γ (I.dom g)) {Qx : (I.dom g).denote → Prop}
    (hc_Q : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → Qx x)
    {gc gQ : Gen} {lc rc lQ rQ : Nat} {Xc X : Env Γ → Nat}
    {Xk : Env (I.dom g :: Γ) → Nat} {XQ : (I.dom g).denote → Nat}
    (hC : GenOKCHT P w M enc A B gc lc rc Xc c)
    (hP : PrimOKCOnHT (O := O) P Qx w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hB6 : 6 ≤ B) (hXk : ∀ ρ : Env (I.dom g :: Γ), XQ (ρ.get .zero) + 6 ≤ Xk ρ)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ) :
    GenOKCHT P w M enc A B
      (codeLet gc
        (codePrim (compileExpr w E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
          (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g))) gQ)
        lc (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6))
      (lc + (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6) + 6)
      (max 3 (max (rc + 1)
        (max 3 (max (exprReq E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + 1) (rQ + 2)) + 2)))
      X (Comp.bind c (Comp.query g (.var .zero))) := by
  refine GenOKCHT.of_genOKC
    (genC_bind_queryOn E g c hc_Q hC.toGenOKC (primOKCOnHT_toPrimOKCOn hP) hB6 hXk hX) ?_
  let e0 : Expr O (I.dom g :: Γ) (I.dom g) := .var .zero
  have hE0 : GenOKT w M enc B (compileExpr w E e0) (exprLen E e0) (exprReq E e0) (fun _ => 0) e0 :=
    Compile.Touched.Templates.ScalarListsTables.genT_var .zero (by omega)
  obtain ⟨hlE, tE, hbE, okE⟩ := hE0; obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlP, hPΓ⟩ := hP; obtain ⟨tP, hbP, okP⟩ := hPΓ (I.dom g :: Γ)
  let le0 := exprLen E e0; let lk := le0 + lQ + 6
  let tk : Env (I.dom g :: Γ) → Nat := fun ρ' => tE ρ' + tP (.cons (ρ'.get .zero) ρ') + 6
  let tK : Env Γ → Nat := fun ρ => B * (Comp.query g e0).cost + (X ρ - Xc ρ)
  have htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ := fun ρ x hx => by
    have h1 := hbE (.cons x ρ); have h2 := hbP x (.cons x ρ)
    have h3 := hXk (.cons x ρ); have h4 := (hX ρ).2 x hx
    have hgx : (Env.cons x ρ).get .zero = x := rfl
    dsimp only [tk, tK, e0] at h1 h2 h3 ⊢; rw [hgx] at h3 ⊢
    simp only [Comp.cost, Expr.cost, Nat.mul_add, Nat.mul_one] at h1 ⊢; omega
  refine ⟨fun ρ => tC ρ + tK ρ + 6, fun ρ => by
    have hc0 := hbC ρ; have hx0 := (hX ρ).1; dsimp only [tK, e0] at hc0 ⊢
    simp only [Comp.cost, Expr.cost, Nat.mul_add, Nat.mul_one] at hc0 ⊢; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeLet] at hblk
  have hC' := hblk.left.left; have hK' := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have hfin := blockAt_cast (o + lc + lk) hblk.right
    (by simp only [List.length_append, hlC, codePrim, hlE, hlP, copyFin_length, lk, le0, e0]; omega)
  have hKE := hK'.left.left
  have hKP := blockAt_cast (o + lc + le0) hK'.left.right (by dsimp only [e0, le0]; rw [hlE])
  have hKfin := blockAt_cast (o + lc + le0 + lQ) hK'.right
    (by simp only [List.length_append, hlE, hlP, le0, e0]; omega)
  have hFin12_blk : BlockAt p ((o + lc + le0) + lQ)
      (copyFin (dst + 2 + 2) (dst + 2) ++ copyFin (dst + 2) dst) := fun i hi => by
    by_cases hlt : i < 6
    · rw [List.getElem?_append_left (by simp [copyFin_length]; exact hlt)]
      simpa [Nat.add_assoc] using hKfin i (by simp [copyFin_length]; exact hlt)
    · rw [List.getElem?_append_right (by simp [copyFin_length]; omega)]
      simp only [List.length_append, copyFin_length] at hi ⊢
      rw [show (o + lc + le0) + lQ + i = (o + lc + lk) + (i - 6) by dsimp only [lk, le0, e0]; omega]
      exact hfin (i - 6) (by simp only [copyFin_length]; omega)
  have hFin12Ex : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + lc + le0) + lQ) 12
      (fun c₂ => c₂.data.regs regFp + (dst + 2 + 2) < c₂.data.regs regHp + 12)
      (fun c₂ => c₂.data.regs regHp + 12) := by
    simpa [show (copyFin (dst + 2 + 2) (dst + 2) ++ copyFin (dst + 2) dst).length = 12 from rfl] using
      simple_blockExitsHaltTouchedWhere (P := P)
        (copyFin (dst + 2 + 2) (dst + 2) ++ copyFin (dst + 2) dst) hFin12_blk rfl
        (fun c₂ _ hlt => by
          rw [instrsTouchedBelow_append]
          refine ⟨copyFin_instrsTouchedBelow (dst + 2 + 2) (dst + 2) hlt (by omega), ?_⟩
          have hfp_c : (execs (copyFin (dst + 2 + 2) (dst + 2)) c₂).data.regs regFp =
              c₂.data.regs regFp := by
            simp [copyFin, loadSlot, storeSlot, execs, exec, RAMData.set,
              Compile.Templates.Scalar.r2, Compile.Templates.Scalar.r4, regFp]
          exact copyFin_instrsTouchedBelow (dst + 2) dst (by rw [hfp_c]; omega) (by rw [hfp_c]; omega))
  have hAll := bind_tail_step P c (Comp.query g (.var .zero)) offs dst room o lc (lk + 6)
    tC tk tK (by omega) htk (okC p offs (dst + 1) (room - 1) o (by omega) hC')
    (fun ρ hb x hx => by
      let ρ' : Env (I.dom g :: Γ) := .cons x ρ
      have hE_ret := CompOKGHT_ret (A := A) P e0
        (okE p ((dst + 1) :: offs) (dst + 2 + 1) (room - 2 - 1) (o + lc) (by dsimp only [e0]; omega) hKE)
      obtain ⟨_, -, hJe⟩ := hE_ret.1 ρ' hb
      obtain ⟨⟨_, -, hJQ⟩, hQT⟩ :=
        okP p ((dst + 2 + 1) :: (dst + 1) :: offs) (dst + 2 + 2) (room - 2 - 2) (o + lc + le0)
          (by omega) hKP x (hc_Q ρ x hx) ρ' hb
      have hQF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc + le0) (lQ + 12)
          (fun c_q => FramePre w enc (.cons x ρ') ((dst + 2 + 1) :: (dst + 1) :: offs) hb
            (dst + 2 + 2) (room - 2 - 2) (tP (.cons x ρ')) c_q ∧
            compFitsW (O := O) w enc A (Comp.query g (.var .zero)) (.cons x ρ'))
          (fun c_q => c_q.data.regs regHp + (tP (.cons x ρ') + 12)) :=
        blockExitsHaltTouchedWhere_seq hJQ.toBlockSpec hQT hFin12Ex (fun _ _ h => h)
          (fun _ _ _ => by omega)
          (fun c_q c₂ _ ⟨hPq, _⟩ _ _ ⟨_, _, hdq, _⟩ => by
            have := hdq.1; have := hdq.2.1; have := hdq.2.2.1
            have := hPq.2.2.2.1; have := hPq.2.2.2.2.1; exact ⟨by omega, by omega⟩)
      have hSeq := blockExitsHaltTouchedWhere_seq
        (PreA := fun c' => FramePre w enc ρ' ((dst + 1) :: offs) hb (dst + 2) (room - 2)
          (tk ρ') c' ∧ compFitsW (O := O) w enc A (Comp.query g (.var .zero)) ρ')
        (B := fun c' => c'.data.regs regHp + (tK ρ + 6))
        hJe.toBlockSpec
        ((hE_ret.2 ρ' hb).mono
          (fun c' _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 2 + 1) (room' := room - 2 - 1)
            h.1 (Mid.refl (dst + 2) (room - 2) c') (Nat.zero_le _) (by omega) (by omega))
            (by dsimp only [tk]; omega), trivial⟩) (fun _ _ _ => le_rfl))
        hQF
        (fun c' _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 2 + 1) (room' := room - 2 - 1)
          h.1 (Mid.refl (dst + 2) (room - 2) c') (Nat.zero_le _) (by omega) (by omega))
          (by dsimp only [tk]; omega), trivial⟩)
        (fun _ _ _ => by have := htk ρ x hx; dsimp only [tk, ρ'] at this ⊢; omega)
        (fun c' c_q _ ⟨hPe, hfit_q⟩ _ _ ⟨y, _, hde, hgy⟩ => by
          have hyx : y = x := by simpa [e0, ρ', Expr.eval] using eq_of_mem_gsupp_ret hgy
          subst y; have htk_le := htk ρ x hx
          have hgx : (Env.cons x ρ).get .zero = x := rfl
          have hPq := bind_keyK (dst := dst + 2) (room := room - 2) (tB := tP (.cons x ρ'))
            (by omega) (by dsimp only [tk, ρ']; rw [hgx]; omega) hPe hde hPe.2.2.2.2.2.2.1
          have hhp_ub := hde.2.2.1
          exact ⟨⟨hPq, ⟨trivial, hfit_q.2⟩⟩, by
            dsimp only [tk, ρ'] at htk_le hhp_ub ⊢; rw [hgx] at htk_le; omega⟩)
      exact (show le0 + (lQ + 12) = lk + 6 by dsimp only [lk, le0, e0]; omega) ▸ hSeq)
  simpa [lk, le0, e0, Nat.add_assoc] using hAll

/-- **Halt-aware `compileComp` correctness (`GenOKCHT P`) under `CompSafeAt A U` and
`QueryCodeOKArgOnHT P … U`** (touched counterpart of `FsExtCode.asmCompileComp_okOn_at`). -/
private theorem asmCompileComp_okOn_at_HT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Pop : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Pop e →
      GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc) (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} (hSafe : CompSafeAt A U cm)
    {X : Env Γ → Nat} (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Pop cm) :
    GenOKCHT P w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hSafe hO
  induction hX with
  | ret e X h =>
    intro _ hO'; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO'
    exact ⟨hl, time, fun ρ => by
        have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega,
      fun p offs dst room o hr hblk => CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
  | bind c k Xc Xk X hcX hkX h ihc ihk =>
    intro hS hO'; rcases hS with ⟨hSc, hSk | hBQ⟩
    · exact genCHT_bind P c k (ihc hSc hO'.1) (ihk hSk hO'.2) h (by omega)
    · cases hBQ with | mk g c hc_Q =>
        have hqk := compXB_query_invHT hkX
        have hqk' : ∀ ρ : Env (I.dom g :: _), qc.XQ g (ρ.get .zero) + 6 ≤ Xk ρ := fun ρ => by
          simpa [compXBQueryInvHT, Expr.eval, exprExtra, asmExtCodeC,
            Compile.CodeSizeCompHoles.mkExtCodeC] using hqk ρ
        exact genCHT_bind_queryOn P E g c hc_Q (ihc hSc hO'.1) (hqc g) (by omega) hqk' h
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hS hO'
    exact (genCHT_ite P b c d (hExpr b hO'.1) (ihc hS.1 hO'.2.1) (ihd hS.2 hO'.2.2) (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hS hO'
    exact (genCHT_caseOpt P e n s (hExpr e hO'.1) (ihn hS.1 hO'.2.1) (ihs hS.2 hO'.2.2) (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hS hO'
    exact (genCHT_caseSum P e l r (hExpr e hO'.1) (ihl hS.1 hO'.2.1) (ihr hS.2 hO'.2.2) (by omega)).mono_X h
  | sample s e _ h => intro _ hO'; exact (genCHT_sample P s e hsc (hExpr e hO')).mono_X h
  | query g e _ h => intro hS hO'; exact (genCHT_queryOn P g e hS (hqc g) (hExpr e hO')).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hS hO'; exact (genCHT_iter P n e body Y (hExpr e hO'.1) (ihb hS hO'.2) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hS hO'; exact (genCHT_findM P K l p (hExpr l hO'.1) (ihp hS hO'.2) (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hS hO'; exact (genCHT_anyM P K l p (hExpr l hO'.1) (ihp hS hO'.2) (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hS hO'; exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hS hO'.2)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hS hO'
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1)
      (ihp hS hO'.2.1) (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hS hO'
    exact (genCHT_foldM P K l z f Y (hExpr l hO'.1) (hExpr z hO'.2.1) (ihf hS hO'.2.2) hY (by omega)).mono_X h

end GenericQueryHelpers

private theorem blockHaltTouched_flatCap_codeQueryN {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {G : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) G}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (gTag : I.Tag) (cap : ℕ) (hcap : Fits w cap)
    (hadm : adm ℓ Pt (I.cod gTag) = true) (hfl : tyFlat (I.cod gTag) = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) = true)
    (hfc : flatDesConst (I.cod gTag) ≤ 1024)
    {serC : ℕ → List (RAMInstr numRegs)} {lS : ℕ} (hlS : ∀ o, (serC o).length = lS)
    {tS : (I.dom gTag).denote → ℕ} {OutS : ℕ → List ℕ → (I.dom gTag).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : ℕ} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC (pqLenGuardBlk cap)
      (sLayPtDesCode w hw0 (I.cod gTag) (adm_noTbl _ hadm)) lS 5 offs dst o))
    {Δ : List (Ty (atomicSig ℓ Pt))} (x : (I.dom gTag).denote) (ρ' : Env Δ) (Y : ℕ)
    (hS : ∀ o', BlockAt p o' (serC o') →
      SerFOKT (spec := wireSpec I) w RAMMacros.none (aEnc ℓ Pt) p o' lS hb regX regC regQ
        (SerKeepN regQ) (I.dom gTag) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I gTag x)).length ∧ n = (qEnc I gTag x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨gTag, x⟩, rest))
    (hG : ∀ o', BlockAt p o' (pqLenGuardBlk cap o') →
      AGuardTagHT P w RAMMacros.none A gTag p o' 5 regQ regC regT (fun _ => 4))
    (hsplit : ∀ y, A gTag x y →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) y).length ≤ cap ∧
      Compile.QueryG.aEnc I gTag x y =
        qEnc I gTag x ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) y)
    (hY : 2 * tS x + ((qEnc I gTag x).length + cap) + 4 + (66 * cap + 2 ^ 16) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w RAMMacros.none p o
      (lS + 5 + sLayPtDesLen w hw0 (I.cod gTag) (adm_noTbl _ hadm) + 12)
      (fun c => FramePre w (aEnc ℓ Pt) (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w (aEnc ℓ Pt) A (Comp.query gTag (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) :=
  blockHaltTouched_codeQueryN (KeepD := (· = regFp)) P hw0 gTag hlS (pqLenGuardBlk_length cap)
    (sLayPtDesCode_length w hw0 (I.cod gTag) (adm_noTbl _ hadm)) serKeepN_regFp_regQ rfl
    hroom hblk x ρ' Y hS hOutX hG
    (fun o'' hBD =>
      sLayPt_desFOKNT_flat hw0 hPt (I.cod gTag) hadm hfl RAMMacros.none p o'' hb (· = regFp)
        (fun i hi => keep_fp_st_ok i (Or.inl hi)) (fun _ => 66 * cap + 2 ^ 16)
        (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) v ∧
          bs.length ≤ cap)
        (fun bs v ⟨hbs, hle⟩ =>
          ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono hcap (hbs ▸ hle)), by omega⟩) hBD)
    (fun y hy => let ⟨hle, hsp⟩ := hsplit y hy; ⟨_, ⟨rfl, hle⟩, hsp⟩)
    (L := fun z => (qEnc I gTag z).length + cap) (tG := fun _ => 4)
    (fun y hy => by obtain ⟨hle, hsp⟩ := hsplit y hy; rw [hsp, List.length_append]; exact Nat.add_le_add_left hle _)
    (fun _ _ _ => le_rfl) hY

private theorem blockHaltTouched_flatCap_nser {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {G : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) G}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (gTag : I.Tag) (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom gTag) []) (hS0 : NSerIT S0)
    (cap : ℕ) (hcap : Fits w cap)
    (hadm : adm ℓ Pt (I.cod gTag) = true) (hfl : tyFlat (I.cod gTag) = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) = true)
    (hfc : flatDesConst (I.cod gTag) ≤ 1024)
    (hbits : ∀ x, S0.bits x = qEnc I gTag x)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote) (qEnc I gTag x) =
      some (⟨gTag, x⟩, []))
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : ℕ} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCode w hw0 (I.cod gTag) (adm_noTbl _ hadm)) (5 + S0.len + 5) 5 offs dst o))
    {Δ : List (Ty (atomicSig ℓ Pt))} (x : (I.dom gTag).denote) (ρ' : Env Δ) (Y : ℕ)
    (hG : ∀ o', BlockAt p o' (pqLenGuardBlk cap o') →
      AGuardTagHT P w RAMMacros.none A gTag p o' 5 regQ regC regT (fun _ => 4))
    (hsplit : ∀ y, A gTag x y →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) y).length ≤ cap ∧
      Compile.QueryG.aEnc I gTag x y =
        qEnc I gTag x ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) y)
    (hY : 2 * (5 + S0.time x + 5) + ((S0.bits x).length + cap) + 4 + (66 * cap + 2 ^ 16) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w RAMMacros.none p o
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (I.cod gTag) (adm_noTbl _ hadm) + 12)
      (fun c => FramePre w (aEnc ℓ Pt) (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w (aEnc ℓ Pt) A (Comp.query gTag (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) :=
  blockHaltTouched_flatCap_codeQueryN P hw0 hw192 hPt gTag cap hcap hadm hfl hno hfc
    (nwSerCode_length S0 regX) hroom hblk x ρ' Y
    (fun o'' hBS => nwSer_serFOKT hw0 regQ_ge13 S0 hS0 RAMMacros.none p o'' hb regX hBS)
    (fun n0 ws ⟨hws, hn0⟩ => by
      rw [hbits x] at hws hn0
      obtain ⟨_, -, he⟩ := packBits_spec hw0 (qEnc I gTag x)
      refine ⟨congrArg List.length hws, hn0, [], ?_⟩
      rw [hws, hn0, he, List.take_left]; exact hdec x)
    hG hsplit (by simpa only [← hbits x] using hY)

section FsPadShared

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}

local notation "FsOps" => atomicFsOps ℓ Pt C encT
local notation "FsPad(" W "," J ")" => fsPadIface ℓ Pt C encT W J

private theorem pqLenGuardBlk_pad_aGuardTagHT {w cap : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} {M : RAMMacros}
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireSurj W J) {A : AnsPred (FsPad(W, J))}
    (P : ∀ q : (wireSpec (FsPad(W, J))).Domain, (wireSpec (FsPad(W, J))).Range q → Prop)
    (g : (FsPad(W, J)).Tag) (hAg : ∀ x y, A g x y ↔ padWireAnsA hI cap g x y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (pqLenGuardBlk cap o)) (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    let _ := padDomCodec ℓ Pt C encT W J hI; let _ := padPairCodec ℓ Pt C encT W J hI
    AGuardTagHT P w M A g p o 5 regQ regC regT (fun _ => 4) := by
  intro _ _; let B := fsPadSurj ℓ Pt C encT W J hI
  exact (lenGuardTagOK_HT (I := FsPad(W, J)) P
    (fun g' x' y' => (primAddAnsBits (B.toQ g' x') (B.ansFwd g' x' y')).length)
    (fun _ _ _ => Iff.rfl)
    (fun g' x' y' => by
      have hsp := primAdd_pair_split hSplitW (B.toQ g' x') (B.ansFwd g' x' y')
      change (BitCodec.encode (⟨B.toQ g' x', B.ansFwd g' x' y'⟩ :
          Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q')).length =
        (BitCodec.encode (B.toQ g' x')).length + _
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun x y hPxy => (hAg x y).mp (hPA x y hPxy))).iff_tag (fun x y => (hAg x y).symm)

private theorem pqLenGuardBlk_coin_aGuardTagHT {w cap : ℕ} {M : RAMMacros} (hw0 : 0 < w)
    {A : AnsPred (fsCoinPadIfaceR ℓ Pt C encT w hw0)}
    (P : ∀ q : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q → Prop)
    (g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag)
    (hAg : ∀ x y, A g x y ↔ coinWireAnsA hw0 cap g x y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (pqLenGuardBlk cap o)) (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    AGuardTagHT P w M A g p o 5 regQ regC regT (fun _ => 4) := by
  intro _ _
  exact (lenGuardTagOK_HT (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) P
    (fun g' x' y' =>
      let B := fsCoinBijR ℓ Pt C encT w hw0
      ((instBitCodecSessCod ℓ Pt (B.toQ g' x').1).encode (B.ansFwd g' x' y')).length)
    (fun _ _ _ => Iff.rfl)
    (fun g' x' y' => by
      let B := fsCoinBijR ℓ Pt C encT w hw0
      have hsp : BitCodec.encode (⟨B.toQ g' x', B.ansFwd g' x' y'⟩ :
          Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) =
        BitCodec.encode (B.toQ g' x') ++
          (instBitCodecSessCod ℓ Pt (B.toQ g' x').1).encode (B.ansFwd g' x' y') := rfl
      change (BitCodec.encode (⟨B.toQ g' x', B.ansFwd g' x' y'⟩ :
          Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q)).length =
        (BitCodec.encode (B.toQ g' x')).length + _
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun x y hPxy => (hAg x y).mp (hPA x y hPxy))).iff_tag (fun x y => (hAg x y).symm)

private theorem padWire_dec_inr {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W J)
    (hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (g₀ : J.Tag) (hof : ∀ x, hI.ofQ (hI.toQ g₀ x) = ⟨g₀, x⟩) (x : (J.dom g₀).denote) :
    let _ := padDomCodec ℓ Pt C encT W J hI
    BitCodec.decode (α := Σ g : (FsPad(W, J)).Tag, ((FsPad(W, J)).dom g).denote)
      (BitCodec.encode (⟨.inl (.inr (.inr g₀)), x⟩ :
        Σ g : (FsPad(W, J)).Tag, ((FsPad(W, J)).dom g).denote)) =
      some (⟨.inl (.inr (.inr g₀)), x⟩, []) := by
  intro _; let B := fsPadSurj ℓ Pt C encT W J hI
  show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + W).Domain)
      (BitCodec.encode (B.toQ (.inl (.inr (.inr g₀))) x))).map (fun p => (B.ofQ p.1, p.2)) = _
  have hd := hDomL (B.toQ (.inl (.inr (.inr g₀))) x) []; simp only [List.append_nil] at hd; rw [hd]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  exact sLiftOfQ_toQ_inr (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) J) hI g₀ x (hof x)

private theorem padWire_aEnc_split {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W J)
    (gTag : (FsPad(W, J)).Tag) (x : ((FsPad(W, J)).dom gTag).denote)
    (y : ((FsPad(W, J)).cod gTag).denote) (bs : List Bool)
    (hlay : bs = primAddAnsBits ((fsPadSurj ℓ Pt C encT W J hI).toQ gTag x)
      ((fsPadSurj ℓ Pt C encT W J hI).ansFwd gTag x y)) :
    let _ := padDomCodec ℓ Pt C encT W J hI; let _ := padPairCodec ℓ Pt C encT W J hI
    Compile.QueryG.aEnc (FsPad(W, J)) gTag x y = qEnc (FsPad(W, J)) gTag x ++ bs := by
  intro _ _; let B := fsPadSurj ℓ Pt C encT W J hI
  have hsp := primAdd_pair_split hSplitW (B.toQ gTag x) (B.ansFwd gTag x y)
  change BitCodec.encode (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
      Σ q' : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q') =
    BitCodec.encode (B.toQ gTag x) ++ bs
  rw [hsp, hlay]

variable [Zero Pt]

private theorem fsCovPrimCode_branch_okHT {w n : ℕ} {ι : Type} {G : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) G}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A : AnsPred I} (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (gTag : I.Tag) (sOp : SessOp) (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom gTag) []) (hS0 : NSerIT S0)
    (hcap : Fits w (fsPrimAnsCap ℓ n sOp))
    (hadm : adm ℓ Pt (I.cod gTag) = true) (hfl : tyFlat (I.cod gTag) = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) = true)
    (hfc : flatDesConst (I.cod gTag) ≤ 1024)
    (hbits : ∀ x, S0.bits x = qEnc I gTag x)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote) (qEnc I gTag x) =
      some (⟨gTag, x⟩, []))
    (hG : ∀ {p : RAMProgram numRegs} {o'' : ℕ}, BlockAt p o'' (pqLenGuardBlk (fsPrimAnsCap ℓ n sOp) o'') →
      AGuardTagHT P w RAMMacros.none A gTag p o'' 5 regQ regC regT (fun _ => 4))
    (hsplit : ∀ x y, A gTag x y →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) y).length ≤
        fsPrimAnsCap ℓ n sOp ∧
      Compile.QueryG.aEnc I gTag x y =
        qEnc I gTag x ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod gTag) (adm_noTbl _ hadm)) y)
    (hok : PrimOKC (O := FsOps) w RAMMacros.none (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (fsPrimAnsCap ℓ n sOp))
        (sLayPtDesCode w hw0 (I.cod gTag) (adm_noTbl _ hadm)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (I.cod gTag) (adm_noTbl _ hadm) + 12) 1
      (fun _ => Comp.query (I := I) gTag (.var .zero))
      (fun x => 35 * I.qCost gTag +
        (2 * (5 + S0.time x + 5) + ((S0.bits x).length + fsPrimAnsCap ℓ n sOp) + 4 +
          (66 * fsPrimAnsCap ℓ n sOp + 2 ^ 16) + 12))) :
    PrimOKCHT (O := FsOps) P w RAMMacros.none (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (fsPrimAnsCap ℓ n sOp))
        (sLayPtDesCode w hw0 (I.cod gTag) (adm_noTbl _ hadm)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (I.cod gTag) (adm_noTbl _ hadm) + 12) 1
      (fun _ => Comp.query (I := I) gTag (.var .zero))
      (fun x => 35 * I.qCost gTag +
        (2 * (5 + S0.time x + 5) + ((S0.bits x).length + fsPrimAnsCap ℓ n sOp) + 4 +
          (66 * fsPrimAnsCap ℓ n sOp + 2 ^ 16) + 12)) :=
  PrimOKCHT.of_primOKC hok fun _ =>
    ⟨fun ρ => 35 * I.qCost gTag + (2 * (5 + S0.time (envHead ρ) + 5) +
        ((S0.bits (envHead ρ)).length + fsPrimAnsCap ℓ n sOp) + 4 +
        (66 * fsPrimAnsCap ℓ n sOp + 2 ^ 16) + 12),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => by
        cases ρ with | cons x ρ' =>
          simp only [envHead_cons]
          exact blockHaltTouched_flatCap_nser P hw0 hw192 hPt gTag S0 hS0 (fsPrimAnsCap ℓ n sOp)
            hcap hadm hfl hno hfc hbits hdec hroom hblk x ρ' _ (fun _ hBG => hG hBG) (hsplit x)
            (Nat.le_add_left _ _)⟩

private theorem fsCovPrimCode_okHT_adv {w n : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireSurj W J) (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hWL : LawfulBitCodec W.Domain)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    {A : AnsPred (FsPad(W, J))} (hA : ∀ o x y, A (.inl (.inl o)) x y ↔ fsCovPrimAns ℓ Pt n o y)
    (o : { o : (FsOps).Op // (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true }) :
    let _ := padDomCodec ℓ Pt C encT W J hI; let _ := padPairCodec ℓ Pt C encT W J hI
    PrimOKC (O := FsOps) w RAMMacros.none (aEnc ℓ Pt) A
      (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
      (fun _ => Comp.query (I := FsPad(W, J)) (.inl (.inl o)) (.var .zero))
      (fun x => 35 * (FsPad(W, J)).qCost (.inl (.inl o)) +
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) →
    ∀ (P : ∀ q : (wireSpec (FsPad(W, J))).Domain, (wireSpec (FsPad(W, J))).Range q → Prop),
      (∀ x y, P ⟨.inl (.inl o), x⟩ y → A (.inl (.inl o)) x y) →
      PrimOKCHT (O := FsOps) P w RAMMacros.none (aEnc ℓ Pt) A
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
        (fun _ => Comp.query (I := FsPad(W, J)) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * (FsPad(W, J)).qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) := by
  intro _ _ hok P hPA
  let B := fsPadSurj ℓ Pt C encT W J hI
  have hDomL := lawful_primAdd_domain ℓ Pt W hPtL hWL
  have hdecAll : ∀ (o' : { o : (FsOps).Op //
        (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true }) x,
      BitCodec.decode (α := Σ g : (FsPad(W, J)).Tag, ((FsPad(W, J)).dom g).denote)
        (qEnc (FsPad(W, J)) (.inl (.inl o')) x) = some (⟨.inl (.inl o'), x⟩, []) := fun o' x => by
    show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + W).Domain)
        (BitCodec.encode (B.toQ (.inl (.inl o')) x))).map (fun p => (B.ofQ p.1, p.2)) = _
    have hd := hDomL (B.toQ (.inl (.inl o')) x) []; simp only [List.append_nil] at hd; rw [hd]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    exact sLiftOfQ_toQ_ptag (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) J) hI (.inl o') x
  rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩
  · exact nomatch ho
  · exact fsCovPrimCode_branch_okHT P hw0 hw192 hPt (.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)) .ptEnc
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (ptEncDomSer_t w regQ_ge13 [false])
      (hcap .ptEnc) rfl rfl rfl (sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) .ptEnc)
      (fun x' => sessDomSer_bits_add W w regQ_ge13 .ptEnc rfl x') (hdecAll _)
      (fun hBG => pqLenGuardBlk_pad_aGuardTagHT hSplitW hI P _ (fun x' y' => (hA _ x' y').trans Iff.rfl)
        (hcap .ptEnc) hBG hPA)
      (fun x y hy => by
        have hlay := (sLayPt_layEnc_eq_sLay (sessCodTy ℓ Pt .ptEnc) (adm_noTbl _ rfl) y).trans
          (sessCodLay_layEnc .ptEnc y)
        exact ⟨by erw [hlay]; exact (hA _ x y).mp hy,
          by erw [hlay]; exact sessPrimAdd_encode_inl (W := W) ⟨.ptEnc, x⟩ y⟩) hok
  · exact fsCovPrimCode_branch_okHT P hw0 hw192 hPt (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) (.sym symOp)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp) (symOpDomSer_t w regQ_ge13 [false] symOp)
      (hcap (.sym symOp)) (by cases symOp <;> rfl) (by cases symOp <;> rfl) (by cases symOp <;> rfl)
      (sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) (.sym symOp))
      (fun x' => sessDomSer_bits_add W w regQ_ge13 (.sym symOp) rfl x') (hdecAll _)
      (fun hBG => pqLenGuardBlk_pad_aGuardTagHT hSplitW hI P _
        (fun x' y' => (hA _ x' y').trans (by cases symOp <;> exact Iff.rfl)) (hcap (.sym symOp)) hBG hPA)
      (fun x y hy => by
        have hlay := (sLayPt_layEnc_eq_sLay (sessCodTy ℓ Pt (.sym symOp))
          (adm_noTbl _ (by cases symOp <;> rfl)) y).trans (sessCodLay_layEnc (.sym symOp) y)
        exact ⟨by erw [hlay]; have := (hA _ x y).mp hy; cases symOp <;> exact this,
          by erw [hlay]; cases symOp <;> exact sessPrimAdd_encode_inl (W := W) _ _⟩) hok

private theorem fsCovPrimCode_okHT_coin {w n : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (o : { o : (FsOps).Op // (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true }) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    PrimOKC (O := FsOps) w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
      (fsCovPrimCode ℓ Pt w hw0 n [] o).1 (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
      (fun _ => Comp.query (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) (.inl (.inl o)) (.var .zero))
      (fun x => 35 * (fsCoinPadIfaceR ℓ Pt C encT w hw0).qCost (.inl (.inl o)) +
        (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) →
    ∀ (P : ∀ q : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
        (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q → Prop),
      (∀ x y, P ⟨.inl (.inl o), x⟩ y → fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y) →
      PrimOKCHT (O := FsOps) P w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
        (fsCovPrimCode ℓ Pt w hw0 n [] o).1 (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
        (fun _ => Comp.query (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * (fsCoinPadIfaceR ℓ Pt C encT w hw0).qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) := by
  intro _ _ hok P hPA
  let B := fsCoinBijR ℓ Pt C encT w hw0
  have hdecAll : ∀ (o' : { o : (FsOps).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true }) x,
      BitCodec.decode (α := Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)
        (qEnc (fsCoinPadIfaceR ℓ Pt C encT w hw0) (.inl (.inl o')) x) =
      some (⟨.inl (.inl o'), x⟩, []) :=
    fun o' x => by simpa using lawful_wireBij_domCodec B (lawful_sessPrimDomain ℓ Pt hPtL) ⟨.inl (.inl o'), x⟩ []
  rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩
  · exact nomatch ho
  · exact fsCovPrimCode_branch_okHT P hw0 hw192 hPt (.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)) .ptEnc
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) (ptEncDomSer_t w regQ_ge13 [])
      (hcap .ptEnc) rfl rfl rfl (sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) .ptEnc)
      (fun x' => sessDomSer_bits_coin w regQ_ge13 .ptEnc rfl x') (hdecAll _)
      (fun hBG => pqLenGuardBlk_coin_aGuardTagHT hw0 P _ (fun _ _ => Iff.rfl) (hcap .ptEnc) hBG hPA)
      (fun _ y hy => by
        have hlay := (sLayPt_layEnc_eq_sLay (sessCodTy ℓ Pt .ptEnc) (adm_noTbl _ rfl) y).trans
          (sessCodLay_layEnc .ptEnc y)
        exact ⟨by erw [hlay]; exact hy, by erw [hlay]; rfl⟩) hok
  · exact fsCovPrimCode_branch_okHT P hw0 hw192 hPt (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) (.sym symOp)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp) (symOpDomSer_t w regQ_ge13 [] symOp)
      (hcap (.sym symOp)) (by cases symOp <;> rfl) (by cases symOp <;> rfl) (by cases symOp <;> rfl)
      (sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) (.sym symOp))
      (fun x' => sessDomSer_bits_coin w regQ_ge13 (.sym symOp) rfl x') (hdecAll _)
      (fun hBG => pqLenGuardBlk_coin_aGuardTagHT hw0 P _ (fun _ _ => by cases symOp <;> exact Iff.rfl)
        (hcap (.sym symOp)) hBG hPA)
      (fun _ y hy => by
        have hlay := (sLayPt_layEnc_eq_sLay (sessCodTy ℓ Pt (.sym symOp))
          (adm_noTbl _ (by cases symOp <;> rfl)) y).trans (sessCodLay_layEnc (.sym symOp) y)
        exact ⟨by erw [hlay]; cases symOp <;> exact hy, by erw [hlay]; cases symOp <;> rfl⟩) hok

/-- Shared flat-answer challenger-tag `PrimOKCHT` for `slotOtccaQC` and `saltPrfQC`. -/
private theorem fsPadFlatChal_primOKCHT {w : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireSurj W J) (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {A : AnsPred (FsPad(W, J))}
    (P : ∀ q' : (wireSpec (FsPad(W, J))).Domain, (wireSpec (FsPad(W, J))).Range q' → Prop)
    (g₀ : J.Tag)
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((FsPad(W, J)).dom (.inl (.inr (.inr g₀)))) [])
    (hS0 : NSerIT S0) (cap : ℕ) (hcap : Fits w cap)
    (hadm : adm ℓ Pt ((FsPad(W, J)).cod (.inl (.inr (.inr g₀)))) = true)
    (hfl : tyFlat ((FsPad(W, J)).cod (.inl (.inr (.inr g₀)))) = true)
    (hno : layNoNatTag (sLayPt ℓ Pt ((FsPad(W, J)).cod (.inl (.inr (.inr g₀)))) (adm_noTbl _ hadm)) = true)
    (hfc : flatDesConst ((FsPad(W, J)).cod (.inl (.inr (.inr g₀)))) ≤ 1024)
    (hbits : ∀ x, S0.bits x =
      let _ := padDomCodec ℓ Pt C encT W J hI; qEnc (FsPad(W, J)) (.inl (.inr (.inr g₀))) x)
    (hof : ∀ x, hI.ofQ (hI.toQ g₀ x) = ⟨g₀, x⟩)
    (hAg : ∀ x y, A (.inl (.inr (.inr g₀))) x y ↔ padWireAnsA hI cap (.inl (.inr (.inr g₀))) x y)
    (hlay : ∀ x y, layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt ((FsPad(W, J)).cod (.inl (.inr (.inr g₀)))) (adm_noTbl _ hadm)) y =
      primAddAnsBits ((fsPadSurj ℓ Pt C encT W J hI).toQ (.inl (.inr (.inr g₀))) x)
        ((fsPadSurj ℓ Pt C encT W J hI).ansFwd (.inl (.inr (.inr g₀))) x y))
    (hChal : ∀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y → A (.inl (.inr (.inr g₀))) x y)
    (XQ : ((FsPad(W, J)).dom (.inl (.inr (.inr g₀)))).denote → ℕ)
    (hXQ : ∀ x, 2 * (5 + S0.time x + 5) + ((S0.bits x).length + cap) + 4 +
      (66 * cap + 2 ^ 16) + 12 ≤ 35 * (FsPad(W, J)).qCost (.inl (.inr (.inr g₀))) + XQ x) :
    let _ := padDomCodec ℓ Pt C encT W J hI; let _ := padPairCodec ℓ Pt C encT W J hI
    let gTag : (FsPad(W, J)).Tag := .inl (.inr (.inr g₀))
    let gQ := codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCode w hw0 ((FsPad(W, J)).cod gTag) (adm_noTbl _ hadm)) (5 + S0.len + 5) 5
    let lQ := (5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 ((FsPad(W, J)).cod gTag) (adm_noTbl _ hadm) + 12
    PrimOKC (O := FsOps) w RAMMacros.none (aEnc ℓ Pt) A gQ lQ 1
      (fun _ => Comp.query (I := FsPad(W, J)) gTag (.var .zero))
      (fun x => 35 * (FsPad(W, J)).qCost gTag + XQ x) →
    PrimOKCHT (O := FsOps) P w RAMMacros.none (aEnc ℓ Pt) A gQ lQ 1
      (fun _ => Comp.query (I := FsPad(W, J)) gTag (.var .zero))
      (fun x => 35 * (FsPad(W, J)).qCost gTag + XQ x) := by
  intro _ _ gTag gQ lQ hok
  refine PrimOKCHT.of_primOKC hok (fun Δ =>
    ⟨fun ρ => 35 * (FsPad(W, J)).qCost gTag + XQ (envHead ρ), fun _ _ => le_rfl,
      fun p offs dst room o1 hroom hblk ρ hb => by
        cases ρ with | cons x ρ' =>
          simp only [envHead_cons]
          exact blockHaltTouched_flatCap_nser P hw0 hw192 hPt gTag S0 hS0 cap hcap hadm hfl hno hfc
            hbits (padWire_dec_inr hI hDomL g₀ hof) hroom hblk x ρ' _
            (fun o'' hBG => pqLenGuardBlk_pad_aGuardTagHT hSplitW hI P gTag hAg hcap hBG hChal)
            (fun y hy => ⟨by rw [hlay x y]; exact (hAg x y).mp hy,
              padWire_aEnc_split hSplitW hI gTag x y _ (hlay x y)⟩)
            (hXQ x)⟩)

omit [Zero Pt] in
private theorem fsPad_extOKCHaltOn_of_qc {w : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W J)
    (hw0 : 0 < w) (hw : 64 ≤ w) (A : AnsPred (FsPad(W, J)))
    (E : ExtCode FsOps) (qc : QueryCode (FsPad(W, J)))
    (hJ : J.smp = Compile.UnifSampRand.unifSamplersR ReductionDsl.AtomicBaseUnif.cost
      (Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw0) := by rfl) :
    let _ := padDomCodec ℓ Pt C encT W J hI; let _ := padPairCodec ℓ Pt C encT W J hI
    ∀ (P : ∀ q' : (wireSpec (FsPad(W, J))).Domain, (wireSpec (FsPad(W, J))).Range q' → Prop),
      QueryCodeOKOnHT (O := FsOps) P w RAMMacros.none (aEnc ℓ Pt) A 35 (fun g => g.isLeft = true) qc →
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt) A 35 E
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT W w hw0 hJ) qc concreteCompMapCfmCode) := by
  intro _ _ P hQC
  exact asmExtOKCHaltOn P (fun g => g.isLeft = true) _ _ _ (by decide)
    (fsAdvSampCode_ok35HT W hw RAMMacros.none P _ hJ) hQC
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

private theorem fsaeadPubEC_extOKCHaltOn {w n q : ℕ} [Inhabited Pt]
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) (E : ExtCode FsOps) :
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (FsPad(FsPubG Pt ℓ, fsaeadPubTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec _).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y → fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inl o)) x y)
      (_hPub : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
          (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) y).length ≤ fsPubAnsCap ℓ q g₀),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsPubPadA ℓ Pt C encT w hw0 n q) 35 E
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0)
          (fsaeadPubQC ℓ Pt C encT w hw0 n q) concreteCompMapCfmCode) := by
  intro _ _ P hPA hPub
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0
  let B := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
  have hDomL := lawful_primAdd_domain ℓ Pt (FsPubG Pt ℓ) hPtL (lawful_fsPubG_domain Pt ℓ hPtL)
  have hok0 := fsaeadPubQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapPub
  refine fsPad_extOKCHaltOn_of_qc hI hw0 hw _ E _ rfl P ?_
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_okHT_adv fsPubG_sigma_split hI hw0 hw192 hPtL
      (lawful_fsPubG_domain Pt ℓ hPtL) hPt hcapP (fun _ _ _ => Iff.rfl) o (hok0 (.inl (.inl o)) hU)
      P (hPA o)
  · exact nomatch hs
  · let gTag : (FsPad(FsPubG Pt ℓ, fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    refine PrimOKCHT.of_primOKC (hok0 gTag hU) (fun Δ => ?_)
    let S0 := fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let cap := fsPubAnsCap ℓ q g₀; let tCod := (fsaeadPubTargetIface ℓ Pt).cod g₀
    let hadm := fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀; let hnt := adm_noTbl tCod hadm
    have hcap58 : Fits w (2 ^ 58 - 1) :=
      lt_of_lt_of_le (by decide : 2 ^ 58 - 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
    have hA₀_iff : ∀ x y, padWireAnsA hI cap gTag x y ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap := fun x y => by
      change ((OracleRangeCodec.codec (G := FsPubG Pt ℓ)
          ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode
          ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ cap ↔ _
      rw [← fsaeadPub_ans_layEnc g₀ x y]
    refine ⟨fun ρ => 35 * (FsPad(FsPubG Pt ℓ, fsaeadPubTargetIfaceR ℓ Pt w hw0)).qCost gTag +
        (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ gTag (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk ρ hb => ?_⟩
    cases ρ with | cons x ρ' =>
      simp only [envHead_cons]; dsimp only [fsaeadPubQC, gTag] at hblk ⊢
      let InCap : List Bool → tCod.denote → Prop := fun bs v =>
        bs.length ≤ cap ∧ ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y ∧
          Fits w bs.length ∧ v = clampNat (2 ^ 58 - 1) tCod hnt y
      exact blockHaltTouched_codeQueryN_clamp (O := FsOps)
        (I := FsPad(FsPubG Pt ℓ, fsaeadPubTargetIfaceR ℓ Pt w hw0))
        (A := fsPubPadA ℓ Pt C encT w hw0 n q) (A₀ := padWireAnsA hI cap) (KeepD := (· = regFp))
        (In := InCap) (tD := fun _ => ndesTD (sLayPt ℓ Pt tCod hnt) w cap)
        P hw0 gTag (clampNat (2 ^ 58 - 1) tCod hnt) (nwSerCode_length S0 regX)
        (pqLenGuardBlk_length cap) (sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) tCod hnt)
        serKeepN_regFp_regQ rfl hroom hblk x ρ' _
        (fun o'' hBS => nwSer_serFOKT hw0 regQ_ge13 S0 (fsaeadPubChalSer_t w regQ_ge13 [true] g₀)
          RAMMacros.none p o'' hb regX hBS)
        (fun n0 ws ⟨hws, hn0⟩ => by
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x
          rw [hb_eq] at hws hn0
          obtain ⟨_, -, he⟩ := packBits_spec hw0 (BitCodec.encode (B.toQ gTag x))
          refine ⟨congrArg List.length hws, hn0, [], ?_⟩
          rw [hws, hn0, he, List.take_left]
          exact padWire_dec_inr hI hDomL g₀ ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀) x)
        (fun o'' hBG => pqLenGuardBlk_pad_aGuardTagHT fsPubG_sigma_split hI P gTag
          (fun _ _ => Iff.rfl) (hcapPub g₀) hBG (fun x' y' hp => (hA₀_iff x' y').mpr (hPub g₀ x' y' hp)))
        (fun o'' hBD => by
          have h0 := sLayPt_desFOKNT_clamp (spec := wireSpec
              (FsPad(FsPubG Pt ℓ, fsaeadPubTargetIfaceR ℓ Pt w hw0)))
              hw0 hcap58 hPt tCod hadm RAMMacros.none p o'' hb hBD
          have hCap : DesFOKNT (spec := wireSpec
              (FsPad(FsPubG Pt ℓ, fsaeadPubTargetIfaceR ℓ Pt w hw0)))
              w RAMMacros.none (aEnc ℓ Pt) p o'' (sLayPtDesLenCap w hw0 (2 ^ 58 - 1) tCod hnt)
              hb regC regQ regT regX (· = regFp) tCod (ndesTD (sLayPt ℓ Pt tCod hnt) w) InCap :=
            ⟨fun pre bs v ⟨_, hy⟩ => h0.1 pre bs v hy, fun pre bs v ⟨_, hy⟩ => h0.2 pre bs v hy⟩
          exact desFOKNT_mono_tD hCap (fun bs _ ⟨hle, _⟩ => ndesTD_mono (sLayPt ℓ Pt tCod hnt) w hle))
        (fun y hy₀ =>
          ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y,
            ⟨(hA₀_iff x y).mp hy₀, y, rfl, fits_mono (hcapPub g₀) ((hA₀_iff x y).mp hy₀), rfl⟩,
            padWire_aEnc_split fsPubG_sigma_split hI gTag x y _ (fsaeadPub_ans_layEnc g₀ x y)⟩)
        (L := fun z => (S0.bits z).length + cap) (tG := fun _ => 4)
        (fun y hy₀ => by
          have hsp := primAdd_pair_split fsPubG_sigma_split (B.toQ gTag x) (B.ansFwd gTag x y)
          have hb_eq : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
            fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x
          change (BitCodec.encode (⟨B.toQ gTag x, B.ansFwd gTag x y⟩ :
              Σ q' : (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain,
                (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Range q')).length ≤ (S0.bits x).length + cap
          rw [hsp, List.length_append, ← hb_eq]; exact Nat.add_le_add_left hy₀ _)
        (fun _ _ _ => le_rfl) (Nat.le_add_left _ _)
  · exact Bool.noConfusion hU

end FsPadShared

theorem slotOtccaEC_extOKCHaltOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (E : ExtCode (atomicFsOps ℓ Pt C encT)) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec _).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hSlot : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsSlotPadA ℓ Pt C encT w hw0 n) 35 E
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
          (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) := by
  intro _ _ P hPA hSlot
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  have hDomL := lawful_primAdd_domain ℓ Pt (SlotG Pt ℓ) hPtL (lawful_slotG_domain Pt ℓ hPtL)
  have hok0 := slotOtccaQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapS
  refine fsPad_extOKCHaltOn_of_qc hI hw0 hw _ E _ rfl P ?_
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_okHT_adv slotG_sigma_split hI hw0 hw192 hPtL
      (lawful_slotG_domain Pt ℓ hPtL) hPt hcapP (fun _ _ _ => Iff.rfl) o (hok0 (.inl (.inl o)) hU)
      P (hPA o)
  · exact nomatch hs
  · exact fsPadFlatChal_primOKCHT slotG_sigma_split hI hw0 hw192 hDomL hPt P g₀
      (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (slotOtccaChalSer_t w regQ_ge13 [true] g₀) (fsSlotAnsCap ℓ g₀) (hcapS g₀)
      (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀) (by cases g₀ <;> rfl) (by cases g₀ <;> rfl)
      (by change flatDesConst ((slotOtccaTargetIface ℓ Pt).cod g₀) ≤ 1024
          cases g₀ <;> (dsimp only [slotOtccaTargetIface, flatDesConst, PlainT, B, U64, wireSaltCtT]; omega))
      (fun x' => slotOtccaChalSer_bits_inr w regQ_ge13 g₀ x') ((slotOtccaWireBij ℓ Pt).ofQ_toQ g₀)
      (fun x y => by
        change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀)
            (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) y).length ≤ _ ↔
          ((OracleRangeCodec.codec (G := SlotG Pt ℓ)
            ((slotOtccaWireBij ℓ Pt).toQ g₀ x)).encode ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ _
        rw [slotOtcca_ans_layEnc g₀ x y])
      (fun x y => slotOtcca_ans_layEnc g₀ x y) (hSlot g₀)
      ((slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr g₀))))
      (fun _ => Nat.le_add_left _ _) (hok0 (.inl (.inr (.inr g₀))) hU)
  · exact Bool.noConfusion hU

theorem saltPrfEC_extOKCHaltOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (E : ExtCode (atomicFsOps ℓ Pt C encT)) :
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0))).Domain,
        (wireSpec _).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y → fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hSalt : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsSaltPadA ℓ Pt C encT w hw0 n) 35 E
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0)
          (saltPrfQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) := by
  intro _ _ P hPA hSalt
  let hI := saltPrfWireSurjR ℓ Pt w hw0
  have hDomL := lawful_primAdd_domain ℓ Pt SaltPrfG hPtL lawful_saltPrfG_domain
  have h2048 : Fits w 2048 :=
    lt_of_lt_of_le (by decide : 2048 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
  have hok0 := saltPrfQC_ok C encT hw0 hw hw192 hPtL hPt hcapP
  refine fsPad_extOKCHaltOn_of_qc hI hw0 hw _ E _ rfl P ?_
  rintro ((o | ⟨_, hs⟩ | ⟨⟩) | r) hU
  · exact fsCovPrimCode_okHT_adv saltPrfG_sigma_split hI hw0 hw192 hPtL lawful_saltPrfG_domain
      hPt hcapP (fun _ _ _ => Iff.rfl) o (hok0 (.inl (.inl o)) hU) P (hPA o)
  · exact nomatch hs
  · exact fsPadFlatChal_primOKCHT saltPrfG_sigma_split hI hw0 hw192 hDomL hPt P ()
      (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (saltPrfChalSer_t w regQ_ge13 [true]) 2048 h2048
      (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt)) rfl rfl
      (by change flatDesConst ((saltPrfTargetIface ℓ Pt).cod ()) ≤ 1024
          dsimp only [saltPrfTargetIface, derivedMsgKeysT, flatDesConst, B, BV256]; omega)
      (fun x' => saltPrfChalSer_bits_inr w regQ_ge13 x') ((saltPrfWireBij ℓ Pt).ofQ_toQ ())
      (fun x y => by
        change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((saltPrfTargetIface ℓ Pt).cod ())
            (adm_noTbl _ (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt)))) y).length ≤ _ ↔
          ((OracleRangeCodec.codec (G := SaltPrfG)
            ((saltPrfWireBij ℓ Pt).toQ () x)).encode ((saltPrfWireBij ℓ Pt).ansFwd () x y)).length ≤ _
        rw [saltPrf_ans_layEnc () x y])
      (fun x y => saltPrf_ans_layEnc () x y) (hSalt ())
      ((saltPrfQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr ()))))
      (fun _ => Nat.le_add_left _ _) (hok0 (.inl (.inr (.inr ()))) hU)
  · exact Bool.noConfusion hU

theorem fsCoinEC_extOKCHaltOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (E : ExtCode (atomicFsOps ℓ Pt C encT)) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    ∀ (P : ∀ q' : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
        (wireSpec _).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y → fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y),
      ExtOKCHaltOn P (fun g => g.isLeft = true) w RAMMacros.none (aEnc ℓ Pt)
        (fsCoinPadA ℓ Pt C encT w hw0 n) 35 E
        (asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw0)
          (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) := by
  intro _ _ P hPA
  have hok0 := fsCoinQC_ok C encT hw0 hw hw192 hPtL hPt hcapP
  refine asmExtOKCHaltOn P (fun g => g.isLeft = true) _ _ _ (by decide)
    (fsCoinSampCode_ok35HT hw RAMMacros.none P _) ?_
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_okHT_coin hw0 hw192 hPtL hPt hcapP o (hok0 (.inl (.inl o)) hU) P (hPA o)
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

private theorem wireOtccaQC_okArgOnHT {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀)) :
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec (fsPadIface ℓ Pt C encT (WireG ℓ)
          (wireOtccaTargetIfaceR ℓ Pt w hw0))).Domain, (wireSpec _).Range q' → Prop)
      (_hPA : ∀ o x y, P ⟨.inl (.inl o), x⟩ y → fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y)
      (_hWire : ∀ g₀ x y, P ⟨.inl (.inr (.inr g₀)), x⟩ y →
        fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y),
      QueryCodeOKArgOnHT (O := atomicFsOps ℓ Pt C encT) P w RAMMacros.none (aEnc ℓ Pt)
        (fsWirePadA ℓ Pt C encT w hw0 n) 35
        (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x)
        (wireOtccaQC ℓ Pt C encT w hw0 n) := by
  intro _ _ P hPA hWire
  let hI := wireOtccaSurjR ℓ Pt w hw0
  let Spad := fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) hI
  have hDomL := lawful_primAdd_domain ℓ Pt (WireG ℓ) hPtL (lawful_wireG_domain ℓ)
  have hok0 := wireOtccaQC_okAt C encT hw0 hw hw192 hPtL hPt hcapP hcapW
  rintro ((o | ⟨_, hs⟩ | g₀) | r)
  · have hcov : PrimOKC (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
        (fsWirePadA ℓ Pt C encT w hw0 n)
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
        (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT (WireG ℓ)
          (wireOtccaTargetIfaceR ℓ Pt w hw0)) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * (fsPadIface ℓ Pt C encT (WireG ℓ)
          (wireOtccaTargetIfaceR ℓ Pt w hw0)).qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) :=
      ⟨(hok0 (.inl (.inl o))).1, fun Δ =>
        let ⟨t0, ht0, h0⟩ := (hok0 (.inl (.inl o))).2 Δ
        ⟨t0, ht0, fun p offs dst room o1 hr hblk ρ hb => by
          cases ρ with | cons x ρ' => exact h0 p offs dst room o1 hr hblk x ρ' ⟨rfl, trivial⟩ hb⟩⟩
    exact PrimOKCHT.toOn (fsCovPrimCode_okHT_adv wireG_sigma_split hI hw0 hw192 hPtL
      (lawful_wireG_domain ℓ) hPt hcapP (fun _ _ _ => Iff.rfl) o hcov P (hPA o))
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    refine primOKCOnHT_of_primOKCOn (hok0 gTag) (fun Δ => ?_)
    let cap := fsWireAnsCap ℓ n g₀; let tCod := (wireOtccaTargetIface ℓ Pt).cod g₀
    let hadm := wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀; let hnt := adm_noTbl tCod hadm
    have hfl : tyFlat tCod = true := by cases g₀ <;> rfl
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases g₀ <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := by
      cases g₀ <;> (dsimp only [tCod, wireOtccaTargetIface, wireSignalHdrT, flatDesConst, PlainT, B,
        U64, _root_.ReductionDsl.PK, _root_.ReductionDsl.U32]; omega)
    have hAg : ∀ x y, fsWirePadA ℓ Pt C encT w hw0 n gTag x y ↔ padWireAnsA hI cap gTag x y :=
      fun x y => by
        change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap ↔
          ((OracleRangeCodec.codec (G := WireG ℓ)
            ((wireOtccaSurj ℓ Pt).toQ g₀ x)).encode
            ((wireOtccaSurj ℓ Pt).ansFwd g₀ x y)).length ≤ cap
        rw [wireOtcca_ans_layEnc g₀ x y]
    have hEncLen : ∀ x : ((wireOtccaTargetIface ℓ Pt).dom g₀).denote,
        (BitCodec.encode (Spad.toQ gTag x)).length = 2 + 528 +
          match g₀, x with
          | .enc, (_, hm) =>
              ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                (.prod wireSignalHdrT PlainT) rfl [true]).bits hm).length
          | .dec, (_, wc) =>
              ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                (.prod (B 32) U64) rfl [true]).bits wc).length := fun x => by
      change (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length = _
      rw [← wireOtccaChalNSer_bits ℓ Pt hw0 g₀ x]
      cases g₀ <;> rcases x with ⟨_, _⟩ <;>
        (dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66]
         simp only [List.length_append, List.length_cons, List.length_nil, vector_bv8_length]; omega)
    refine ⟨fun ρ => 35 * (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w hw0)).qCost gTag +
        (wireOtccaQC ℓ Pt C encT w hw0 n).XQ gTag (envHead ρ),
      fun _ _ => le_rfl, fun p offs dst room o1 hroom hblk x ⟨_, hgx⟩ ρ' hb => ?_⟩
    dsimp only [envHead_cons, wireOtccaQC, gTag] at hblk ⊢
    exact blockHaltTouched_flatCap_codeQueryN P hw0 hw192 hPt gTag cap (hcapW g₀) hadm hfl hno hfc
      (wireOtccaChalSerCode_length ℓ Pt w g₀) hroom hblk x ρ' _
      (fun o'' hBS => wireOtccaChalSerCode_serFOKT hw0 RAMMacros.none p g₀ o'' hb hBS)
      (fun n0 ws ⟨hws, hn0⟩ => by
        obtain ⟨_, -, he⟩ := packBits_spec hw0
          (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + WireG ℓ).Domain))
        refine ⟨congrArg List.length hws, hn0, [], ?_⟩
        rw [hws, hn0, he, List.take_left]
        exact lWireAd66_decode_encode (C := C) (encT := encT) hDomL gTag x hgx)
      (fun o'' hBG => pqLenGuardBlk_pad_aGuardTagHT wireG_sigma_split hI P gTag hAg (hcapW g₀) hBG (hWire g₀))
      (fun y hy => ⟨hy, padWire_aEnc_split wireG_sigma_split hI gTag x y _ (wireOtcca_ans_layEnc g₀ x y)⟩)
      (by
        have hqEq : (qEnc (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) gTag x).length =
            (BitCodec.encode (Spad.toQ gTag x)).length := rfl
        rw [hqEq]; have hEL := hEncLen x
        cases g₀ <;> rcases x with ⟨_, _⟩ <;> (dsimp only [wireOtccaChalTSer, cap] at hEL ⊢; omega))
  · exact ⟨fun _ _ _ => rfl, fun _ =>
      ⟨fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ _ _ _ hx => Bool.noConfusion hx.1⟩⟩

/-- 1-stage halt-aware code generation bundle (`GenOKCHT P` on `init`, `handle`, `finish`). -/
structure RedGenOK1HT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X R.init
  handle : ∀ {X}, CompXB A E EC R.handle X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) X R.handle
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

/-- 2-stage halt-aware code generation bundle (`GenOKCHT P` across all 6 phases). -/
structure RedGenOK2HT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X R.init
  handlePre : ∀ {X}, CompXB A E EC R.handlePre X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePre) (compLen E EC R.handlePre) (compReq E EC R.handlePre) X R.handlePre
  chDone : ∀ {X}, CompXB A E EC R.chDone X →
    GenOKCHT P w M enc A B (compileComp w E EC R.chDone) (compLen E EC R.chDone) (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXB A E EC R.resume X →
    GenOKCHT P w M enc A B (compileComp w E EC R.resume) (compLen E EC R.resume) (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXB A E EC R.handlePost X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePost) (compLen E EC R.handlePost) (compReq E EC R.handlePost) X R.handlePost
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

theorem dynPubRed_genHT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_pub).Domain, (wireSpec I_pub).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inl o)) x r)
      (_hPub : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        padWireAnsA (fsaeadPubWireSurjR ℓ Pt w hw0) (fsPubAnsCap ℓ q g₀)
          (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HT P 35 w RAMMacros.none (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q)
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.E
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.EC
        (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))) := by
  intro _ _ I_pub P hPrim hPub
  have hEC := fsaeadPubEC_extOKCHaltOn (C := C) (encT := encT) hw0 hw hw192 hPtL hPt hcapP hcapPub
    (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.E P hPrim
    (fun g₀ x r hr => by
      have := hPub g₀ x r hr
      change ((OracleRangeCodec.codec (G := FsPubG Pt ℓ)
          ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode
          ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x r)).length ≤ _ at this
      rwa [fsaeadPub_ans_layEnc g₀ x r])
  have hO := dynFsPubRedR_ops (ℓ := ℓ) C encT hw0
  exact
    { init := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init
      handle := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.2.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle
      finish := fun hX => compileComp_fsEMF97_okHT P hw (by omega) (by omega) _ hEC hX hO.2.2
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish }

theorem dynLWireRed_genHT {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀)) :
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let I_wire := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_wire).Domain, (wireSpec I_wire).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hWire : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HT P 35 w RAMMacros.none (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n)
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed.E
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed.EC
        (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))) := by
  intro _ _ I_wire P hPrim hWire
  have hO := dynFsLWireRedR_ops0 (Pt := Pt) ℓ C encT hw0 (fsQ q)
  obtain ⟨hS_i, hS_h, hS_f⟩ :=
    dynFsLWireRedR_safeAt (Pt := Pt) ℓ C encT hw0 (fsQ q) (fsWirePadA ℓ Pt C encT w hw0 n)
  have hQ := redQueriesIn_liftRestRed_isLeft
    (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0)) (padRestL ℓ Pt (WireG ℓ) fsCov)
    (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
  have hExpr := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t') (he : ExprOps fsOpB0 e) =>
    compileExpr_fsEMF0_okT (M := RAMMacros.none) hw (by omega : 28 ≤ 35) (by omega) e he
  have hsc := fsAdvSampCode_ok35HT (WireG ℓ) hw RAMMacros.none P (fsWirePadA ℓ Pt C encT w hw0 n)
  have hqc := wireOtccaQC_okArgOnHT C encT hw0 hw hw192 hPtL hPt hcapP hcapW P hPrim hWire
  have hmc := concreteCompMapCfmCode_okHT (O := atomicFsOps ℓ Pt C encT) P (w := w)
    (M := RAMMacros.none) (enc := aEnc ℓ Pt) (A := fsWirePadA ℓ Pt C encT w hw0 n) (B := 35) (by omega)
  exact
    { init := fun hX => asmCompileComp_okOn_at_HT P _ _ _ _ _ hExpr hsc hqc hmc (by omega)
        (compSafeAt_and_queriesIn_fs _ hS_i hQ.init) hX hO.1
      handle := fun hX => asmCompileComp_okOn_at_HT P _ _ _ _ _ hExpr hsc hqc hmc (by omega)
        (compSafeAt_and_queriesIn_fs _ hS_h hQ.handle) hX hO.2.1
      finish := fun hX => asmCompileComp_okOn_at_HT P _ _ _ _ _ hExpr hsc hqc hmc (by omega)
        (compSafeAt_and_queriesIn_fs _ hS_f hQ.finish) hX hO.2.2 }

end FsQueryCodesAndExtOK

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt
