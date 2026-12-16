/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, fsWF_pub, fsWF_slot, sessionClassesAbs appear in public theorem signatures
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import ProofLib.Solvers

/-!
# Concrete 1-Stage Simulation for `pubRed` (`pubRed_instSimRW`, SESS-FS-1)

**Not trusted.** Completes `FsInstAdv1SimRW` for `cd.pubRed` (`SESS-FS-1`) by unifying
`pub_step_runtime`, `pub_serStep`, and `pub_fitsStep` over a single shared 6-arm core.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lPubOf)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (FsG FsPubG SessPrimArgs advDflt advWire fsQ gameOf
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (BV256 Comp Env Expr PlainT Ty Var atomicFsOps atomicSig fig8HdrT fsRecvStT
  fsRrDec fsRrT fsSendStT fsaeadPubCodec fsaeadPubTargetIface lctT lctV lpubOfV lpubT lpubV
  wireSaltCtT)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsPubRedAtomic
  pubMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (lPubOfExpr lPubOfExpr_eval opPure)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftC liftE liftRed qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len encode_prod_len
  encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl_bnd compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtRC concreteCompMapCfmCode
  concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (Repr ValFitsW exprFitsW gsupp regHp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer_bits flatSer_time_le flatTimeConst
  regQ_ge13)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB fsPubAnsCap
  fsPubCC fsPubTD fsPubTS fsPubXMax fsWF_pub fsaeadPubQC serNatOKP_of_nwTSerCode)
open Computational.Proofs.WordRAM.Session.FsCongrInst (fsWF_pub_default)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R sumInl_extR)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (encodeListBits flatNSer fsCrOptTSer
  fsPubRTSer fsPubRTSer_bits_arm0 fsPubRTSer_bits_arm1 fsPubRTSer_bits_arm2 fsPubRTSer_bits_arm3
  fsRecvStTSer listTimeSum ofNSerI oneStageGameCodecCode tserList tserOpt tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR
  fsaeadPubWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn desFin_oneStage
  desInit_oneStage desStep_pub fsClass_unpack fsCovPrimAns_dflt fsCovPrimAns_simAdv fsDelta
  fsG_range_lawful gsuppFiniteAll_of_padA hmax_fs_fits lPubOfExpr_fits_and_x nativeWire_decodeOut
  pubHandle_nodes serFin_oneStage serInit_oneStage valFitsW_fsPubQenc)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsEMF_extOKOn_false fsPubPadA
  fsaeadPub_ans_layEnc padDomCodec padPairCodec valFitsW_of_fsPubPadA)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq lPubOfExpr_renameM
  pubHandle_cost pub_xStep)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW RedHolesRBG)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap pubRed_gen_session)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit sessQueryMaxFs sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs (encode_lPubOf_le_encode_lct)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_stepN_ser nativeRC)

namespace Computational.Proofs.WordRAM.Session.FsSimPubInst

public section

section PubRTTime
variable {Pt : Type} [BitCodec Pt] {ℓ : ℕ}

theorem pubRT_time_arm0 (w : ℕ) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inl o) ≤
      48 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl o)).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt lctT) rfl ([] ++ [true]) o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt lctT) ([] ++ [true]) ≤ 1024 :=
    Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn ⊢; omega

theorem pubRT_time_arm1 (w : ℕ) (o : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inl o)) ≤
      48 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inl o))).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fsSendStT) rfl
    (([] ++ [true]) ++ [true]) o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt fsSendStT) (([] ++ [true]) ++ [true]) ≤ 1024 :=
    Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  have hn1 : (navCode ([] ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn hn1 ⊢; omega

theorem pubRT_time_arm3 (w : ℕ)
    (o : Option (fsRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inr o))) ≤
      48 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr o)))).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.opt (fsRrT (.prod lpubT PlainT))) rfl ((([] ++ [true]) ++ [true]) ++ [true]) o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (fsRrT (.prod lpubT PlainT)))
      ((([] ++ [true]) ++ [true]) ++ [true]) ≤ 1024 := Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  have hn1 : (navCode ([] ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  have hn2 : (navCode (([] ++ [true]) ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn hn1 hn2 ⊢; omega

theorem pubRT_listTime_le (w : ℕ) (sk : List (ℕ × BitVec 256)) :
    listTimeSum (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) rfl [false]).time sk ≤
      200 * (encodeListBits (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) rfl [false]).bits
        sk).length := by
  induction sk with
  | nil => simp [listTimeSum, encodeListBits]
  | cons e rest ih =>
    have he := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.prod .nat BV256) rfl [false] e
    have hc : flatTimeConst (S := atomicSig ℓ Pt) (.prod .nat BV256) [false] ≤ 128 :=
      Nat.le_of_ble_eq_true rfl
    dsimp only [listTimeSum, encodeListBits, flatNSer] at he hc ih ⊢
    simp only [List.length_cons, List.length_append]; omega

theorem pubRT_time_arm2 (w : ℕ)
    (o : Option ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inl o))) ≤
      200 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inl o)))).length + 2 ^ 14 := by
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  have hn1 : (navCode ([] ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  have hn2 : (navCode (([] ++ [true]) ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  have hn3 : (navCode ((([] ++ [true]) ++ [true]) ++ [true] : List Bool)).length ≤ 32 :=
    Nat.le_of_ble_eq_true rfl
  rcases o with _ | ⟨ss, ck, idx, sk⟩
  · dsimp only [fsPubRTSer, tserUntaggedSum, fsCrOptTSer, tserOpt] at hn hn1 hn2 hn3 ⊢; omega
  · have hn4 : (navCode (((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++
        [true]) ++ [true])).length ≤ 32 := Nat.le_of_ble_eq_true rfl
    have hn5 : (navCode ((((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++
        [true]) ++ [true]) ++ [true])).length ≤ 32 := Nat.le_of_ble_eq_true rfl
    have hss := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 fsSendStT rfl
      ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false]) ss
    have hck := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 BV256 rfl
      ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [false]) ck
    have hidx := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .nat rfl
      (((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [true]) ++
        [false]) idx
    have hc1 : flatTimeConst (S := atomicSig ℓ Pt) fsSendStT
        ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false]) ≤ 1024 :=
      Nat.le_of_ble_eq_true rfl
    have hc2 : flatTimeConst (S := atomicSig ℓ Pt) BV256
        ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [false]) ≤
          1024 := Nat.le_of_ble_eq_true rfl
    have hc3 : flatTimeConst (S := atomicSig ℓ Pt) .nat
        (((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [true]) ++
          [false]) ≤ 1024 := Nat.le_of_ble_eq_true rfl
    have hl := pubRT_listTime_le (ℓ := ℓ) (Pt := Pt) w sk
    dsimp only [fsPubRTSer, tserUntaggedSum, fsCrOptTSer, tserOpt, tserProd, fsRecvStTSer,
      tserList, flatNSer] at hn hn1 hn2 hn3 hn4 hn5 hss hck hidx hc1 hc2 hc3 hl ⊢
    simp only [List.length_cons, List.length_append] at hl ⊢; omega

end PubRTTime

section PubRTBits
variable {Pt : Type} [BitCodec Pt] [Zero Pt] [Inhabited Pt] {ℓ : ℕ}

omit [Inhabited Pt] in
theorem pubRT_bits_tr (w : ℕ) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl o)).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .tr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .tr))) o).length := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer]
  erw [flatSer_bits]

omit [Inhabited Pt] in
theorem pubRT_bits_ch (w : ℕ) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl o)).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ch)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ch))) o).length := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer]
  erw [flatSer_bits]

omit [Inhabited Pt] in
theorem pubRT_bits_cs (w : ℕ) (o : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inl o))).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cs)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cs))) o).length := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer]
  erw [flatSer_bits]

theorem pubRT_bits_cr (w : ℕ)
    (o : Option ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inl o)))).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cr))) o).length := by
  rw [fsPubRTSer_bits_arm2, fsaeadPub_ans_layEnc .cr ()]; rfl

end PubRTBits

theorem h1_get_z {S : ReductionDsl.Sig} {Γ : List (ReductionDsl.Ty S)} {t : ReductionDsl.Ty S}
    (x : t.denote) (ρ : ReductionDsl.Env Γ) :
    (ReductionDsl.Env.cons x ρ).get ReductionDsl.Var.zero = x := rfl

theorem h1_get_s {S : ReductionDsl.Sig} {Γ : List (ReductionDsl.Ty S)} {t u : ReductionDsl.Ty S}
    (x : u.denote) (ρ : ReductionDsl.Env Γ) (v : ReductionDsl.Var Γ t) :
    (ReductionDsl.Env.cons x ρ).get (ReductionDsl.Var.succ v) = ρ.get v := rfl

theorem pub_Pout_arm3 {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ n q : ℕ} (w : ℕ)
    (o : Option (fsRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote)
    (h : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr o)))).length ≤
      sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13) :
    2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inr o))) + 5) ≤
      fsPubTS ℓ n q := by
  have := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w o
  dsimp only [sessQueryMaxFs, fsPubTS] at h ⊢; omega

section LPubFits
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem exprFitsW_lPubOfExpr_congr (w : ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (cV' : Expr (atomicFsOps ℓ Pt C encT) Δ wireSaltCtT) (ρ : Env Γ) (ρ' : Env Δ)
    (hv : cV.eval ρ = cV'.eval ρ')
    (hf : exprFitsW w (aEnc ℓ Pt) cV ρ ↔ exprFitsW w (aEnc ℓ Pt) cV' ρ') :
    exprFitsW w (aEnc ℓ Pt) (lPubOfExpr ℓ Pt C encT cV) ρ ↔
      exprFitsW w (aEnc ℓ Pt) (lPubOfExpr ℓ Pt C encT cV') ρ' := by
  simp only [lPubOfExpr, opPure, exprFitsW, Expr.eval, Env.get, hv, hf]

end LPubFits

end

/-! ### Shared 6-arm runtime, serialization, and `compFitsW` core -/

private abbrev PubRuntimeProp {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (t : (FsG Pt ℓ).Domain) : Prop :=
  let hw0 := pos_of_ramWordWindow hWin
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0
  let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let A := fsPubPadA ℓ Pt C encT w hw0 n q
  let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
    (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  ∀ (s : RL0.σ.denote),
    ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
        (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
      2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTS ℓ n q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
        sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧
      (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 =
        (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode
          ((fsaeadPubCodec ℓ Pt).rdec t v.1)

private theorem pub_runtime_simple_arms {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (t : (FsG Pt ℓ).Domain)
    (ht : (∃ x, t = .inl (.inl (.inl (.inl x)))) ∨
      (∃ u, t = .inl (.inl (.inl (.inr u)))) ∨ (∃ u, t = .inl (.inl (.inr u)))) :
    PubRuntimeProp (n := n) (q := q) hWin C encT t := by
  intro s v hv
  let A := fsPubPadA ℓ Pt C encT w (pos_of_ramWordWindow hWin) n q
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR, compilePureExpr, Expr.wkTop1,
    lPubOfExpr_renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM, Bool.and_self] at hv
  rcases ht with ⟨⟨a, p, msg⟩ | ⟨a, ⟨p0, m0⟩, ⟨p1, m1⟩⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  all_goals
    simp only [Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv; simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    erw [h1_get_z]
  · have hA1 := (gsupp_query_inr_subset A (.inl (.inr (.inr .tr))) _ hx').1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_tr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm0]
  · have hA1 := (gsupp_query_inr_subset A (.inl (.inr (.inr .ch))) _ hx').1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_ch (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm0]
  · have hA1 := (gsupp_query_inr_subset A (.inl (.inr (.inr .cs))) _ hx').1
    have ht0 := pubRT_time_arm1 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_cs (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm1]
  · have hA1 := (gsupp_query_inr_subset A (.inl (.inr (.inr .cr))) _ hx').1
    have ht0 := pubRT_time_arm2 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_cr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm2]

private theorem pub_runtime_dl_ij_arm {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (t : (FsG Pt ℓ).Domain) (hqf : fsQueryFit ℓ n t)
    (ht : (∃ ac, t = .inl (.inr ac)) ∨ (∃ ac, t = .inr ac)) :
    PubRuntimeProp (n := n) (q := q) hWin C encT t := by
  intro s v hv
  let A := fsPubPadA ℓ Pt C encT w (pos_of_ramWordWindow hWin) n q
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := fun c _ _ => by
    rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR, compilePureExpr, Expr.wkTop1,
    lPubOfExpr_renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM, Bool.and_self] at hv
  repeat (rw [ite_eq_left] at hv; swap; · rfl)
  simp only [Comp.inlR] at hv
  rcases ht with ⟨⟨a, c⟩, rfl⟩ | ⟨⟨a, c⟩, rfl⟩
  all_goals
    simp only [Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv; simp only at hv
    erw [hEv c] at hv
    dsimp only [fsQueryFit] at hqf
    have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n := by
      simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len (a, c)] at hqf
      have := encode_prod_len c; omega
    rcases hp : lPubOf protoSignalCodec c.2 with _ | p
    · simp only [hp, Option.map] at hv
      cases mem_gsupp_pure hv
      suffices hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits _).length ≤
          sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13 from
        ⟨pub_Pout_arm3 (n := n) (q := q) w _ hlen, hlen.trans (by omega), by erw [fsPubRTSer_bits_arm3]⟩
      rw [fsPubRTSer_bits_arm3]
      refine le_trans (b := 3) ?_ (by dsimp only [sessQueryMaxFs]; omega)
      cases (s : Bool) <;> exact Nat.le_of_ble_eq_true rfl
    · simp only [hp, Option.map] at hv
      obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
      have hA1 := (gsupp_query_inr_subset A _ _ hx').1
      have hpLen := encode_lPubOf_le_encode_lct hp
      have hlpub : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p :=
        Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV p
      rcases mem_gsupp_pure hv' with rfl
      suffices hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits _).length ≤
          sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13 from
        ⟨pub_Pout_arm3 (n := n) (q := q) w _ hlen, hlen.trans (by omega), by erw [fsPubRTSer_bits_arm3]⟩
      rw [fsPubRTSer_bits_arm3]; erw [h1_get_z]
      rcases x1 with _ | (_ | ⟨st, _ | m⟩)
      · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
      · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
      · erw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
          (some (Sum.inr (st, none)))] at hA1
        dsimp only [fsaeadPubWireBij, fsRrDec, OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
        exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
      · change (true :: true :: (BitCodec.encode st ++
          (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++
            BitCodec.encode m)))).length ≤ _
        rw [hlpub]
        erw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
          (some (Sum.inr (st, some m)))] at hA1
        change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤
          9 * ℓ + 2 ^ 12 at hA1
        simp only [List.length_cons, List.length_append] at hA1 ⊢
        dsimp only [sessQueryMaxFs] at hc2 ⊢; omega

private theorem pub_runtime_core {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (t : (FsG Pt ℓ).Domain) (hqf : fsQueryFit ℓ n t) :
    PubRuntimeProp (n := n) (q := q) hWin C encT t := by
  rcases t with ((((x | u) | u) | ac) | ac)
  · exact pub_runtime_simple_arms hWin C encT _ (.inl ⟨x, rfl⟩)
  · exact pub_runtime_simple_arms hWin C encT _ (.inr (.inl ⟨u, rfl⟩))
  · exact pub_runtime_simple_arms hWin C encT _ (.inr (.inr ⟨u, rfl⟩))
  · exact pub_runtime_dl_ij_arm hWin C encT _ hqf (.inl ⟨ac, rfl⟩)
  · exact pub_runtime_dl_ij_arm hWin C encT _ hqf (.inr ⟨ac, rfl⟩)

private theorem pub_fitsStep_simple_arms {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (t : (FsG Pt ℓ).Domain)
    (hQt : fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t)
    (ht : (∃ x, t = .inl (.inl (.inl (.inl x)))) ∨
      (∃ u, t = .inl (.inl (.inl (.inr u)))) ∨ (∃ u, t = .inl (.inl (.inr u)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 s
  have hAnsFits := valFitsW_of_fsPubPadA (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw := hw0)
    (n := n) (q := q) (fits_fsPrimAnsCap hWin hℓ hW)
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hQt.1 hQt.2
  dsimp only [RL0, I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR, compilePureExpr, Expr.wkTop1,
    lPubOfExpr_renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM, Bool.and_self]
  rcases ht with ⟨⟨a, p, msg⟩ | ⟨a, ⟨p0, m0⟩, ⟨p1, m1⟩⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  all_goals
    simp only [compFitsW, exprFitsW, Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar,
      Env.get]
    erw [h1_get_s, h1_get_z]; simp only
  · refine ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, fun x hx => by
        cases mem_gsupp_pure hx
        exact ⟨⟨⟨hqVF.1, hqVF.2.1⟩, hqVF.2.2⟩, by simp, fun y hy => hAnsFits _ _ y hy⟩⟩,
      fun x hx => by
        obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
        exact ⟨(gsupp_query_inr_subset A (.inl (.inr (.inr .tr))) _ hx').2.2, ⟨trivial, trivial⟩⟩⟩
  · refine ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, fun x hx => by
        cases mem_gsupp_pure hx
        exact ⟨⟨⟨hqVF.1, hqVF.2.1.1⟩, hqVF.2.1.2, hqVF.2.2.2⟩, by simp,
          fun y hy => hAnsFits _ _ y hy⟩⟩,
      fun x hx => by
        obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
        exact ⟨(gsupp_query_inr_subset A (.inl (.inr (.inr .ch))) _ hx').2.2, ⟨trivial, trivial⟩⟩⟩
  · refine ⟨trivial, trivial, trivial, ⟨trivial, fun x hx => by
        cases mem_gsupp_pure hx; exact ⟨trivial, trivial, fun y hy => hAnsFits _ _ y hy⟩⟩,
      fun x hx => by
        obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
        exact ⟨(gsupp_query_inr_subset A (.inl (.inr (.inr .cs))) _ hx').2.2, ⟨trivial, trivial⟩⟩⟩
  · refine ⟨trivial, trivial, trivial, trivial, ⟨trivial, fun x hx => by
        cases mem_gsupp_pure hx; exact ⟨trivial, trivial, fun y hy => hAnsFits _ _ y hy⟩⟩,
      fun x hx => by
        obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
        exact ⟨(gsupp_query_inr_subset A (.inl (.inr (.inr .cr))) _ hx').2.2,
          by simp only [true_and]; split <;> trivial⟩⟩

private theorem pub_hcE (c : ℕ × LCt) : 9 * c.2.1.1.length + 1 ≤ (BitCodec.encode c).length := by
  rw [encode_prod_len c, encode_prod_len c.2, encode_prod_len c.2.1, encode_bytes_length]; omega

private theorem pub_hEv {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
    (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
      (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
      (lPubOf protoSignalCodec c.2).map lpubV := by
  rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]

private theorem pub_hEv2 {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
    (h : (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote) (c : ℕ × LCt)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    (lPubOfExpr ℓ Pt C encT
      (Γ := Ty.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt)) :: Γ)
      (Expr.snd (Expr.snd (Expr.var Var.zero)))).eval (Env.cons (h, lctV c) ρ) =
      (lPubOf protoSignalCodec c.2).map lpubV := by
  rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]

private theorem pub_fitsStep_lpub_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (a : CryptoGames.SM.Construction.Header Pt) (c : ℕ × LCt) (s : Bool)
    (hcBound : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n)
    (hvfA : ValFitsW w (aEnc ℓ Pt) fig8HdrT a) (hvfC : ValFitsW w (aEnc ℓ Pt) lctT (lctV c)) :
    let e := lPubOfExpr ℓ Pt C encT (Γ := Ty.prod fig8HdrT lctT :: [.bool, (fsaeadPubCodec ℓ Pt).Q])
      (Expr.snd (Expr.snd (Expr.var Var.zero)))
    exprFitsW w (aEnc ℓ Pt) e
      (.cons (a, lctV c) (.cons s (.cons (.inr (.inr (.inr (.inr (.inl (a, lctV c)))))) .nil))) ∧
      ∀ p, lPubOf protoSignalCodec c.2 = some p →
        ValFitsW w (aEnc ℓ Pt) (lpubT (ℓ := ℓ) (Pt := Pt)) (lpubV p) := by
  have hcLen : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxFs ℓ n := by have := pub_hcE c; bound_solve
  obtain ⟨hPubF, _⟩ := lPubOfExpr_fits_and_x C encT hWin hℓ hW a (lctV c) s hvfA hvfC hcLen
  refine ⟨hPubF, fun p hp => ?_⟩
  have hVal := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w (aEnc ℓ Pt) _ _
    (by exact ⟨⟨hvfA, hvfC⟩, trivial, ⟨hvfA, hvfC⟩, trivial⟩) hPubF
  rw [pub_hEv2, hp] at hVal; exact hVal

private theorem pub_fitsStep_dl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (t : (FsG Pt ℓ).Domain)
    (hQt : fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t)
    (ht : ∃ ac, t = .inl (.inr ac)) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 s; obtain ⟨hqf, hNat⟩ := hQt
  have hAnsFits := valFitsW_of_fsPubPadA (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw := hw0)
    (n := n) (q := q) (fits_fsPrimAnsCap hWin hℓ hW)
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hqf hNat
  dsimp only [RL0, I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR, compilePureExpr, Expr.wkTop1,
    lPubOfExpr_renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM, Bool.and_self]
  rw [ite_eq_left]; swap; · rfl
  simp only [Comp.inlR, compFitsW, Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar,
    Env.get]
  erw [h1_get_s, h1_get_z]; simp only; dsimp only [fsQueryFit] at hqf
  simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len (a, c)] at hqf
  obtain ⟨hPubF, hPubV⟩ := pub_fitsStep_lpub_ok hWin C encT hℓ hW a c s (by bound_solve) hqVF.1 hqVF.2
  repeat refine ⟨trivial, ?_⟩
  refine ⟨⟨trivial, (exprFitsW_lPubOfExpr_congr w _ _ _ _ rfl Iff.rfl).2 hPubF⟩, ?_⟩
  erw [pub_hEv C encT c]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [Option.map]; trivial
  · simp only [Option.map]
    refine ⟨⟨by trivial, fun x1 hx1 => by
        cases mem_gsupp_pure hx1
        exact ⟨⟨⟨hqVF.1, hPubV p hp⟩, hqVF.2⟩, trivial, fun y hy => hAnsFits _ _ y hy⟩⟩,
      fun x1 hx1 => by
        obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
        refine ⟨(gsupp_query_inr_subset A _ _ hx').2.2, ?_⟩
        rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> simp [exprFitsW, Expr.eval] <;> exact True.intro⟩

private theorem pub_fitsStep_ij {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (t : (FsG Pt ℓ).Domain)
    (hQt : fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t)
    (ht : ∃ ac, t = .inr ac) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 s; obtain ⟨hqf, hNat⟩ := hQt
  have hAnsFits := valFitsW_of_fsPubPadA (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw := hw0)
    (n := n) (q := q) (fits_fsPrimAnsCap hWin hℓ hW)
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hqf hNat
  dsimp only [RL0, I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR, compilePureExpr, Expr.wkTop1,
    lPubOfExpr_renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM, Bool.and_self]
  split; swap; · exact absurd rfl ‹_›
  simp only [Comp.inlR]
  simp only [compFitsW, Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar, Env.get]
  erw [h1_get_s, h1_get_z]; simp only; dsimp only [fsQueryFit] at hqf
  simp only [encode_sum_inr_len, encode_prod_len (a, c)] at hqf
  obtain ⟨hPubF, hPubV⟩ := pub_fitsStep_lpub_ok hWin C encT hℓ hW a c s (by bound_solve) hqVF.1 hqVF.2
  repeat refine ⟨trivial, ?_⟩
  refine ⟨⟨trivial, (exprFitsW_lPubOfExpr_congr w _ _ _ _ rfl Iff.rfl).2 hPubF⟩, ?_⟩
  erw [pub_hEv C encT c]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [Option.map, exprFitsW, and_self, ite_self]
  · simp only [Option.map]
    refine ⟨⟨by trivial, fun x1 hx1 => by
        cases mem_gsupp_pure hx1
        exact ⟨⟨⟨hqVF.1, hPubV p hp⟩, hqVF.2⟩, trivial, fun y hy => hAnsFits _ _ y hy⟩⟩,
      fun x1 hx1 => by
        obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
        refine ⟨(gsupp_query_inr_subset A _ _ hx').2.2, ?_⟩
        rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> simp [exprFitsW, Expr.eval] <;> exact True.intro⟩

private theorem pub_xInit_fin {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    exactX A cd.pubRed.E cd.pubRed.EC RL0.init (.cons () .nil) ≤ fsPubXMax ℓ n q ∧
    (∀ st b, exactX A cd.pubRed.E cd.pubRed.EC RL0.finish (.cons st (.cons b .nil)) ≤
      fsPubXMax ℓ n q) ∧
    (compReq cd.pubRed.E cd.pubRed.EC RL0.init ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.handle ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.finish ≤ 4000) := by
  intro hw0 cd hI I_R _ _ A RL0
  have hw64 : 64 ≤ w := hWin.1
  have hbndParse := atomicSignalMsgParseTbl_bnd (ℓ := ℓ) (Pt := Pt) w hw64 (le_rfl : w ≤ w)
    (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)
  have hExtR : Computational.Proofs.WordRAM.Compile.CodeSizeReq.ExtR 7 cd.pubRed.E :=
    sumInl_extR (withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
      (Computational.Proofs.WordRAM.Compile.InlineTblBnd.TblBnd.orElse
        (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl)
        (hbndParse.mono (fun _ _ => le_rfl) le_rfl (by norm_num) (fun _ => Nat.zero_le _))) le_rfl)
  have hExtRC : Computational.Proofs.WordRAM.Compile.CodeSizeReq.ExtRC 7 cd.pubRed.EC :=
    asmExtRC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0)
      (fsaeadPubQC ℓ Pt C encT w hw0 n q) concreteCompMapCfmCode (by omega)
      (fsAdvSampCode_R ℓ Pt C encT (FsPubG Pt ℓ) hw0 (by omega))
      ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _)
          · exact (by decide : 1 + 2 ≤ 7)
          · exact nomatch hs
          · exact (by decide : 1 + 2 ≤ 7)
          · exact (by decide : 1 + 2 ≤ 7)⟩
      (concreteCompMapCfmCode_R le_rfl)
  refine ⟨?_, fun _ _ => ?_, ?_, ?_, ?_⟩
  · simp only [RL0, fsLiftRest1, liftRestRed, liftRed, reSampR, reSampC, fsPubRedAtomic,
      ReductionDsl.OpQuery.inlRed, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg, Comp.inlR,
      liftC, liftE, guardQ, qFree, compilePureComp, compilePureExpr, Bool.and_self, ↓reduceIte,
      Expr.v1, exactX, exprExtra]
    all_goals (unfold fsPubXMax; omega)
  · simp only [RL0, fsLiftRest1, liftRestRed, liftRed, reSampR, reSampC, fsPubRedAtomic,
      ReductionDsl.OpQuery.inlRed, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg, Comp.inlR,
      liftC, liftE, guardQ, qFree, compilePureComp, compilePureExpr, Expr.v1, exactX, exprExtra]
    all_goals (unfold fsPubXMax; omega)
  · exact (Computational.Proofs.WordRAM.Compile.CodeSizeReq.compReq_le_nodes
      cd.pubRed.E cd.pubRed.EC (by decide : 4 ≤ 7) hExtR hExtRC RL0.init).trans
      ((Nat.mul_le_mul_left 7 (Nat.le_of_ble_eq_true rfl : _ ≤ 20)).trans (by decide))
  · exact (Computational.Proofs.WordRAM.Compile.CodeSizeReq.compReq_le_nodes
      cd.pubRed.E cd.pubRed.EC (by decide : 4 ≤ 7) hExtR hExtRC RL0.handle).trans
      ((Nat.mul_le_mul_left 7 (pubHandle_nodes (Pt := Pt) (ℓ := ℓ) hw0 C encT)).trans (by decide))
  · exact (Computational.Proofs.WordRAM.Compile.CodeSizeReq.compReq_le_nodes
      cd.pubRed.E cd.pubRed.EC (by decide : 4 ≤ 7) hExtR hExtRC RL0.finish).trans
      ((Nat.mul_le_mul_left 7 (Nat.le_of_ble_eq_true rfl : _ ≤ 20)).trans (by decide))

public section

theorem pub_serStep {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q Δ : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    let cc := fsPubCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) () ()).withBridge (wireBridgeT I_pad)
    ∀ (m : ℕ) (t : (FsG Pt ℓ).Domain) (s : RL0.σ.denote), m < fsQ q →
      (fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) →
      True →
      ∃ (P_out : (fsaeadPubCodec ℓ Pt).R.denote → Prop)
        (Out : List Bool → (fsaeadPubCodec ℓ Pt).R.denote → Prop),
        (∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
          P_out v.1) ∧
        Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP (spec := wireSpec I_pad) w
          RAMMacros.none (aEnc ℓ Pt)
          (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w cd.pubRed.E cd.pubRed.EC
            (nativeRC cd.pubRed.E cd.pubRed.EC RL0 cc (fsFB ℓ n) (fsHB ℓ n) fsDst
              (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)).step RL0.handle)
          (cc.desLen (fsaeadPubCodec ℓ Pt).Q + 5 + compLen cd.pubRed.E cd.pubRed.EC RL0.handle + 7 + 2)
          (cc.serLen (fsaeadPubCodec ℓ Pt).R) (fsHB ℓ n)
          (Hmax (fsHB ℓ n) Δ (fsQ q)) cc.tS (fsaeadPubCodec ℓ Pt).R P_out
          (fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp) c.data.mem
            (fsaeadPubCodec ℓ Pt).Q ((fsaeadPubCodec ℓ Pt).qenc t) (c.data.mem (fsFB ℓ n + 1))) Out ∧
        ∀ bs v, v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) →
          Out bs v.1 → ws.game.decR t bs = (fsaeadPubCodec ℓ Pt).rdec t v.1 := by
  intro hw0 I_R I_pad _ _ cd A RL0 cc ws m t s _ ⟨hqf, _⟩ _
  have hFin : GsuppFiniteAll I_pad A :=
    gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
      (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ q g₀, fun _ _ h => h.1⟩) (fun _ _ _ h => h)
  have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A cd.pubRed.E cd.pubRed.EC RL0 := by
    have h1 : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A cd.pubRed.E cd.pubRed.EC
        (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).pubRed)) :=
      pubRed_gen_session (n := n) (qep := qep) hWin hPtL hPtF C idA idB encT hℓ hq32 hW
    have hR0 : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
        (fsQ q)).pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := ite_eq_left hℓ
    rw [hR0] at h1; exact h1
  have hXS := compXB_exactX A cd.pubRed.E cd.pubRed.EC hFin RL0.handle
  let S0 := fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []
  have hblk := blockAt_stepN_ser w cd.pubRed.E cd.pubRed.EC RL0 cc (fsFB ℓ n) (fsHB ℓ n) fsDst
    (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)
    ((hGen.handle hXS).1 [0, 1] fsDst (cc.desLen (fsaeadPubCodec ℓ Pt).Q + 5))
  dsimp only [cc, fsPubCC, oneStageGameCodecCode] at hblk
  have hRt := pub_runtime_core (n := n) (q := q) hWin C encT t hqf s
  refine ⟨fun r => 2 * (5 + S0.time r + 5) ≤ fsPubTS ℓ n q, fun bs r => bs = S0.bits r,
    fun v hv => by with_reducible exact (hRt v hv).1,
    serNatOKP_of_nwTSerCode hw0 S0 (fun _ hv => hv) hblk, ?_⟩
  intro bs v hv hbs; subst hbs
  have hLaw := fsG_range_lawful hPtL t
  change (@nativeWire ((FsG Pt ℓ).Range t) (OracleRangeCodec.codec t)
    (OracleRangeCodec.dflt t)).decodeOut (S0.bits v.1) = _
  have hEq : (S0.bits v.1) =
      (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode ((fsaeadPubCodec ℓ Pt).rdec t v.1) := by
    with_reducible exact (hRt v hv).2.2
  rw [hEq]
  exact @nativeWire_decodeOut _ (OracleRangeCodec.codec t) hLaw _ _

theorem pub_fitsStep_core {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (t : (FsG Pt ℓ).Domain) (s : RL0.σ.denote),
      (fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) →
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 t s hQt
  rcases t with ((((x | u) | u) | ac) | ac)
  · exact pub_fitsStep_simple_arms hWin C encT hℓ hW _ hQt (.inl ⟨x, rfl⟩) s
  · exact pub_fitsStep_simple_arms hWin C encT hℓ hW _ hQt (.inr (.inl ⟨u, rfl⟩)) s
  · exact pub_fitsStep_simple_arms hWin C encT hℓ hW _ hQt (.inr (.inr ⟨u, rfl⟩)) s
  · exact pub_fitsStep_dl hWin C encT hℓ hW _ hQt ⟨ac, rfl⟩ s
  · exact pub_fitsStep_ij hWin C encT hℓ hW _ hQt ⟨ac, rfl⟩ s

theorem pub_fitsStep {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q Δ : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (m : ℕ) (t : (FsG Pt ℓ).Domain) snap (s : RL0.σ.denote), m < fsQ q →
      (fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ (fsQ q) RL0.σ (m + 1) snap s → True →
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) :=
  fun _ t _ s _ hQt _ _ => pub_fitsStep_core hWin C encT hℓ hW t s hQt

end

public section

/-- **Pure runtime projection for `pubRed` (`#30`)** for `SessionTouchedLWire`. -/
theorem pub_step_runtime {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
      fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    exactX A cd.pubRed.E cd.pubRed.EC RL0.init (.cons () .nil) ≤ fsPubXMax ℓ n q ∧
    (∀ t st, Q_in t →
      exactX A cd.pubRed.E cd.pubRed.EC RL0.handle
        (.cons st (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubXMax ℓ n q) ∧
    (∀ st b, exactX A cd.pubRed.E cd.pubRed.EC RL0.finish (.cons st (.cons b .nil)) ≤
      fsPubXMax ℓ n q) ∧
    compFitsW w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ∧
    (∀ t st, Q_in t →
      compFitsW w (aEnc ℓ Pt) A RL0.handle
        (.cons st (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ st b, compFitsW w (aEnc ℓ Pt) A RL0.finish (.cons st (.cons b .nil))) ∧
    (compReq cd.pubRed.E cd.pubRed.EC RL0.init ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.handle ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.finish ≤ 4000) ∧
    (RL0.init.cost ≤ 20 ∧ RL0.handle.cost ≤ 40 * ℓ + 2 ^ 17 ∧ RL0.finish.cost ≤ 20) ∧
    (∀ t st, Q_in t →
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons st (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
          sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧
        (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 =
          (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode
            ((fsaeadPubCodec ℓ Pt).rdec t v.1)) := by
  let _ := hPtL; let _ := hPtF; let _ := hq32
  intro hw0 cd hI I_R I_pad _ _ A Q_in RL0
  obtain ⟨hxI, hxF, hReq⟩ :=
    pub_xInit_fin (Pt := Pt) (ℓ := ℓ) (n := n) (q := q) hWin C idA idB encT
  exact ⟨hxI, fun t st ⟨hqf, hNat⟩ => pub_xStep hw0 hWin.2 C idA idB encT st t hqf hWin hℓ hW hNat,
    hxF, ⟨trivial, trivial⟩, fun t st hQt => pub_fitsStep_core hWin C encT hℓ hW t st hQt,
    fun _ _ => trivial, hReq,
    ⟨Nat.le_of_ble_eq_true rfl, pubHandle_cost hw0 C encT, Nat.le_of_ble_eq_true rfl⟩,
    fun t s ⟨hqf, _⟩ => by with_reducible exact pub_runtime_core (n := n) (q := q) hWin C encT t hqf s⟩

end

end Computational.Proofs.WordRAM.Session.FsSimPubInst
