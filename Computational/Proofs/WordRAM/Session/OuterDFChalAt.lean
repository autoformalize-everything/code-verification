/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import sLayPtDesCodeCap, crPostExpr, fig8CrRawT, fsCapNat, and fig8CapNat appear in per-tag QueryCode signatures
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import mkSessQueryCodeAll appears in all-tag per-tag QueryCode signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap  -- proof-setup: allow-public-import df_gsuppFiniteAll_of_wire_cr and dfDefault_chalAns support per-tag Fig8DFG simulation glue
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Per-Tag Answer Caps (`*_at`) and `bPost = 35` `.cr` Tightening for `OuterDFSlice` (`OuterDFChalAt`)

**Not trusted.** Provides per-tag challenger answer predicates (`fsChalAnsA_at`, `fig8ChalAnsA_at`,
`dfChalAnsA_at`) and per-tag native challenger `QueryCode`s (`fsChalQC_at`, `f8ChalQC_at`,
`dfChalQC_at`, plus `fsSessQueryCode_at`, `f8SessQueryCode_at`, `f8SessQueryCodeAll_at`,
`dfSessQueryCodeAll_at`) at tight `.cr` post-processing multiplier
`bPost w := if w ≤ 192 then 35 else w + 28`:

1. **`bPost` & `queryPrimOKN_post_bPost` (§1)**: tightens `codeQueryNPost` multiplier from `w + 28`
   to `35` on `w ≤ 192` via `compileExpr_ok` (`23 * w + 30 ≤ 128 * 35`).
2. **Per-tag `FsG` kit (§2)**: delegates the `FsG` per-tag `QueryCode` and `AnsPred` kit to
   `Fig8ChallCodecs` plus `fsDefault_chalAns_at`, `fs_gsuppFiniteAll_at`, `fsSessQueryCode_at_queryR`.
3. **Shared `.cr` post-processor & unified `Fig8G`/`Fig8DFG` kits (§3–§5)**: shared `crPostExpr`
   correctness lemmas, generic `smTag_at_primOKC_ne_cr` / `smCr_primOKC_gen`, and per-tag kits for
   `Fig8G` (`SMTag`) and `Fig8DFG` (`SMTagDF`) at `bPost w`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMProgram packBits wordsFor writeWords)
open ReductionDsl (BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec Iface Ops PlainT PtT
  SMTag SMTagDF Sig Ty atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT fig8CtOfV fig8CtT
  fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT
  fsaeadHeaderIface lpubOfV lpubT smRrDec smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK blockAt_cast compileExpr
  compileExpr_ok exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Repr ValFitsW
  exprFitsW guardRun numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_update SafeAll execs loadSlot storeSlot
  straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (JSpec.queryThen PrimOKC.mono_time TailPost
  TailPre envHead envHead_cons framePre_head mem_gsupp_query qSeg1 qSeg1_exec qSeg1_length
  qSeg1_safe qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_sigma lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_ckaSt_layEnc
  sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsSendSt_layEnc sLay_lpub_layEnc
  sLay_opt_map_layEnc sLay_smRr_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr lawful_wireBij_domCodec
  length_lt_layEncList regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
  mkSessQueryCodeOfChal_queryR)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampCr clampCrRaw clampNat
  clampNat_eq_self codeQueryNPost codeQueryNPost_length crPostExpr emptyLoopBase_extOK emptyOps
  fig8CapNat fig8ChalAnsA fig8Cod_adm_ne_cr fig8CrRawStT fig8CrRawT fig8CrRawT_adm fig8DFChalAnsA
  fig8DFCod_adm_ne_cr fsCapNat layEnc_clampNat_length_le natLeavesLt_clampNat ofCrRaw ofCrRawSt
  sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp
  sessTag_primOKC_capNat sharedWF_df_imp_fig8DFChalAnsA sharedWF_f8_imp_fig8ChalAnsA toCrRaw
  toCrRawSt valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK fig8DFG_sigma_split
  fig8G_sigma_split fig8UnliftedOpB fsG_sigma_split mkSessQueryCodeOfChal
  mkSessQueryCodeOfChal_okOn_at pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits reSampQC
  sessBaseExtCodeC sessFlatTag sessPureExtCode sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsBack fig8AnsFwd fig8DFAnsBack
  fig8DFToQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsBack fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8DFAnsCap fsAnsCap
  sharedWF_df sharedWF_f8 sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  queryPrimOKN_core queryTailN_base)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (dfDefault_chalAns
  df_gsuppFiniteAll_of_wire_cr)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (f8Default_chalAns
  f8_gsuppFiniteAll_of_wire_cr fsDefault_chalAns)

namespace Computational.Proofs.WordRAM.Session.OuterDFChalAt

/-! ## §1. Tight `.cr` Post-Processing Multiplier `bPost w` & `queryPrimOKN_post_bPost` -/

section TightPostPrimOKC

/-- Tight `.cr` post-processing multiplier (`35` on `w ≤ 192`, `w + 28` above `192`). -/
@[expose] def bPost (w : ℕ) : ℕ :=
  if w ≤ 192 then 35 else w + 28

theorem bPost_ge_28 (w : ℕ) : 28 ≤ bPost w := by dsimp [bPost]; split_ifs <;> bound_solve

theorem bPost_w_ok (w : ℕ) : 23 * w + 30 ≤ 128 * bPost w := by dsimp [bPost]; split_ifs <;> bound_solve

section TailHelpers

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}

private def TailPrePost (w : ℕ) (eP eQ : List Bool) (hb dst room tDb TPost : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  TailPre w eP eQ hb (dst + 1) (tDb + TPost + 6) c ∧ c.data.regs regFp + dst + room ≤ hb

private def TailPostPost (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (v : t.denote) (eP : List Bool) (hb dst room tDb TPost : ℕ)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ c.data.regs regC + eP.length + (tDb + TPost + 6) ∧
    Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst)) ∧
    ∀ i, i < c.data.regs regHp →
      (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
      c'.data.mem i = c.data.mem i

section TailBody

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A₀ : AnsPred I}
  {p : RAMProgram numRegs} {oG lG lD hb : ℕ} {tG tD : ℕ → ℕ} {rawT : Ty S}
  {Keep : Fin numRegs → Prop} {In : List Bool → rawT.denote → Prop}

private theorem queryTailN_post {lPost dst room TPost : ℕ} (hw : 0 < w) (hroom : 3 ≤ room)
    (g : I.Tag) {ePost : Expr (emptyOps S) [rawT] (I.cod g)}
    (x : (I.dom g).denote) (a vOut : (I.cod g).denote) (vRaw : rawT.denote) (hA₀ : A₀ g x a)
    (hvFit : ValFitsW w enc rawT vRaw) (heFit : exprFitsW w enc ePost (.cons vRaw .nil))
    (heVal : ePost.eval (.cons vRaw .nil) = vOut)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    (hKfp : Keep regFp)
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb
      regC regQ regT regX Keep rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)))
    (hPost : ExprOK w M enc p (oG + (lG + 4 + lD + 3)) lPost ePost
      [dst + 1] (dst + 2) (room - 2) (fun _ => TPost))
    (hFin : BlockAt p (oG + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst))
    (eP eQ bs : List Bool) (hIn : In bs vRaw)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG ((lG + 4 + lD + 3) + lPost + 6)
        (TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
        (fun c c' => c' = gK c ∧
          TailPostPost w enc (I.cod g) vOut eP hb dst room (tD bs.length) TPost c c')
        ((tG eP.length + 4 + tD bs.length + 3) + TPost + 6)
        (fun c => pure (some (gK c))) := by
  obtain ⟨gK1, hK1⟩ := queryTailN_base (dst := dst + 1) hw g (A₀ g) x a vRaw hA₀
    (hG g x a (spec := wireSpec I)) hS3 hKfp hD hS4 eP eQ bs hIn heP heQ hsplit
  have hK1' := block_mono hK1 (Pre' := TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
    (Post' := fun c c' => c' = gK1 c ∧
      (TailPrePost w eP eQ hb dst room (tD bs.length) TPost c ∧
        TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c c'))
    (fun c _ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, fits_mono (by bound_solve) h7⟩)
    (fun _ _ _ hc _ ⟨hEq, hTP⟩ => ⟨hEq, hc, hTP⟩) le_rfl
  obtain ⟨gE, hEB⟩ := hPost (.cons vRaw .nil) hb (spec := wireSpec I)
  dsimp only at hEB
  have hFP_c1 : ∀ c, TailPrePost w eP eQ hb dst room (tD bs.length) TPost c →
      TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c (gK1 c) →
      FramePre w enc (.cons vRaw .nil) [dst + 1] hb (dst + 2) (room - 2) TPost (gK1 c) := by
    intro c ⟨⟨_, _, _, hb0, hbhp, _, hFit⟩, hwin⟩ ⟨hfp1, hle1, hle1', hR1, _⟩
    exact ⟨⟨(by rw [hfp1]; exact hR1), trivial⟩, fun o' ho' => by simp at ho'; bound_solve, hb0,
      (by rw [hfp1]; bound_solve), (by bound_solve), fits_mono (by bound_solve) hFit, ⟨hvFit, trivial⟩⟩
  have h12 := seq_det hK1' hEB fun c _ hc ⟨_, hTP⟩ => ⟨hFP_c1 c hc hTP, heFit⟩
  have hFinB := straight_spec (spec := wireSpec I) w M p (copyFin (dst + 2) dst) _ hFin
  rw [copyFin_length] at hFinB
  have hFinB' : BlockSpec (spec := wireSpec I) w M p (oG + ((lG + 4 + lD + 3) + lPost)) 6
      (SafeAll w (copyFin (dst + 2) dst))
      (fun c c' => c' = execs (copyFin (dst + 2) dst) c ∧ True) 6
      (fun c => pure (some (execs (copyFin (dst + 2) dst) c))) := by
    rw [show oG + ((lG + 4 + lD + 3) + lPost) = oG + (lG + 4 + lD + 3) + lPost by omega]
    exact hFinB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl
  have h123 := seq_det h12 hFinB' fun c _ hc ⟨⟨_, hTP⟩, _, hDisc⟩ =>
    (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom (hFP_c1 c hc hTP) hDisc).1
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by omega)⟩
  rintro c c₃ - hc - ⟨rfl, ⟨⟨_, hTP⟩, _, hDisc⟩, _⟩
  have hFinP := (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom (hFP_c1 c hc hTP) hDisc).2
  rw [copyFin_length, heVal] at hFinP
  obtain ⟨⟨_, _, hcC, _, _, _, _⟩, hwin⟩ := hc
  obtain ⟨hfp1, hle1, hle1', _, hmem1⟩ := hTP
  obtain ⟨hfp2, hle2, hle2', _, hmem2⟩ := hDisc
  obtain ⟨hfp3, hle3, hle3', hmem3, hR3⟩ := hFinP
  refine ⟨rfl, (by rw [hfp3, hfp2, hfp1]), (by bound_solve), (by bound_solve),
    (by rw [hfp2, hfp1] at hR3; exact hR3), fun i hi hout => ?_⟩
  rw [hmem3 i (by bound_solve) (by rw [hfp2, hfp1]; omega), hmem2 i (by bound_solve) (by rw [hfp1]; omega)]
  exact hmem1 i (by bound_solve) (by omega)

end TailBody

end TailHelpers

open Classical in
/-- `PrimOKC` for `codeQueryNPost` at tight multiplier `bPost w` (`35` on `w ≤ 192`). -/
theorem queryPrimOKN_post_bPost {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} {rawT : Ty S} (hw : 0 < w) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    (hPostEval : ∀ x a, A₀ g x a → ePost.eval (.cons (rawClamp x a) .nil) = clamp x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧ BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := bPost w * ePost.cost
    PrimOKC (O := O) w M enc A (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6) (max 3 (rPost + 2))
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by
  intro E0 lPost rPost TPost
  obtain ⟨hlP, tPost, htPost, okPost⟩ :=
    compileExpr_ok (w := w) (M := M) (enc := enc) E0 (emptyLoopBase_extOK (bPost_ge_28 w))
      (bPost_ge_28 w) (bPost_w_ok w) ePost
  have htPostLe : ∀ ρ : Env [rawT], tPost ρ ≤ TPost
    | .cons v .nil => by have := htPost (.cons v .nil); rw [heZero v] at this; bound_solve
  have hLenEq : (lS + lG + lD + 12) + lPost + 6 = 4 + lS + 1 + ((lG + 4 + lD + 3) + lPost + 6) := by omega
  rw [hLenEq]
  refine PrimOKC.mono_time (queryPrimOKN_core (O := O) (tExtra := TPost + 6) hw g
    (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
    (fun offs dst o => by rw [codeQueryNPost_length hlS hlG hlD hlP]; omega) (by omega)
    (le_trans (by decide : 1 ≤ 3) (Nat.le_max_left _ _))
    (A₀ g) clamp (fun x a h => (hA_imp x a h).1) (fun x a h => (hA_imp x a h).2) hA_clamp
    hKS2 hS hOut hdec (fun p o hblk x y => hG₀ p o hblk g x y (spec := wireSpec I))
    ?_ hL hmG hmD) (fun _ => by omega)
  intro p offs dst room o hr hblk
  have hroom3 : 3 ≤ room := le_trans (Nat.le_max_left _ _) hr
  have hroomP : rPost ≤ room - 2 := by have := le_trans (Nat.le_max_right _ _) hr; bound_solve
  let l1 := lS + lG + lD + 12
  simp only [codeQueryNPost] at hblk
  have hB1q : BlockAt p o (codeQueryN serC guardC desC lS lG offs (dst + 1) o) := hblk.left.left
  have hBP : BlockAt p (o + l1) (compileExpr w E0 ePost [dst + 1] (dst + 2) (o + l1)) :=
    blockAt_cast _ hblk.left.right (by rw [codeQueryN_length hlS hlG hlD])
  have hBF : BlockAt p (o + l1 + lPost) (copyFin (dst + 2) dst) :=
    blockAt_cast _ hblk.right (by simp [codeQueryN_length hlS hlG hlD, hlP]; omega)
  simp only [codeQueryN] at hB1q
  rw [show o + 4 + lS + 1 = o + (4 + lS) + 1 by omega] at hB1q
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hB1q.left.left.left.left.left.left
  have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
    hB1q.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hB1q.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
    hB1q.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hB1q.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hB1q.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)) :=
    blockAt_cast _ hB1q.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hoL1 : o + (4 + lS) + 1 + (lG + 4 + lD + 3) = o + l1 := by omega
  have hPostOK : ExprOK w M enc p (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) lPost ePost
      [dst + 1] (dst + 2) (room - 2) (fun _ => TPost) := by
    rw [hoL1]
    exact ExprOK.mono_time (okPost p [dst + 1] (dst + 2) (room - 2) (o + l1) hroomP hBP) htPostLe
  have hBF' : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst) := by
    rw [hoL1]; exact hBF
  refine ⟨hB1, hBS, hBQ, hBG, fun x hb a ha => ?_⟩
  obtain ⟨bs, hIn, hsp⟩ := hsplitN x a ha
  obtain ⟨gK, hTB⟩ := queryTailN_post hw hroom3 g x a (clamp x a) (rawClamp x a) ha
    (hRawFit x a ha) (hPostFit x a ha) (hPostEval x a ha)
    (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 hPostOK hBF' _ _ bs hIn rfl rfl hsp
  refine ⟨bs, gK, hsp, block_mono hTB ?_ ?_ (by dsimp only [Compile.QueryG.aEnc]; omega)⟩
  · intro c _ ⟨⟨h1, h2, h3, h4, h5, _, h7⟩, hwin⟩
    dsimp only [Compile.QueryG.aEnc] at h7
    exact ⟨⟨h1, h2, h3, h4, h5, by omega, by simpa [Nat.add_assoc] using h7⟩, hwin⟩
  · rintro c c' - _ - ⟨hEq, hfp, hle, hle', hR, hbel⟩
    dsimp only [Compile.QueryG.aEnc] at hle' ⊢
    exact ⟨hEq, hfp, hle, by omega, by rw [hfp]; exact hR, hbel⟩

/-- Build the challenger `QueryCode I` with a per-tag wire-answer bit-length cap `capTag g₀`. -/
abbrev mkNativeChalQueryCodeCap_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀ : I.Tag, adm ℓ Pt (I.cod g₀) = true) (w : ℕ) (hw0 : 0 < w)
    (capTag : I.Tag → ℕ) (capNat : ℕ)
    (chalSer : (g₀ : I.Tag) → NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) : QueryCode I :=
  Fig8ChallCodecs.mkNativeChalQueryCodeCap_at hI hadm w hw0 capTag capNat chalSer

end TightPostPrimOKC

/-! ## §2. Per-Tag `FsG` Challenger Kit (`fsChalAnsA_at`, `fsChalQC_at`, `fsSessQueryCode_at`) -/

section FsPerTag

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]

/-- Native challenger `QueryCode` for `fsaeadHeaderIface` (`FsG Pt ℓ`) with per-tag `capTag`. -/
abbrev fsChalQC_at (w : ℕ) (hw0 : 0 < w)
    (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) : QueryCode (fsaeadHeaderIface ℓ Pt) :=
  Fig8ChallCodecs.fsChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat

section FsSess

variable [DecidableEq Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FsBaseI" =>
  sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)

/-- Per-tag `AnsPred` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)`. -/
abbrev fsChalAnsA_at (w capPrim : ℕ) (capTag : FSAEADTag → ℕ)
    (capNat : ℕ := fsCapNat) : AnsPred FsBaseI :=
  Fig8ChallCodecs.fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w capPrim capTag capNat

/-- Full `QueryCode` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)` with `capPrim` and `capTag`. -/
abbrev fsSessQueryCode_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) : QueryCode FsBaseI :=
  Fig8ChallCodecs.fsSessQueryCode_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 capPrim capTag capNat

theorem fsChalAnsA_at_prim {w capPrim capNat : ℕ} (capTag : FSAEADTag → ℕ)
    (g : (FsBaseI).Tag) (x : ((FsBaseI).dom g).denote) (y : ((FsBaseI).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim g x y :=
  Fig8ChallCodecs.fsChalAnsA_at_prim capTag g x y hne

theorem sharedWF_fs_imp_fsChalAnsA_at {w n q capPrim : ℕ} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (hcap : fsAnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) (r : (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g₀ x))
    (hwf : sharedWF_fs Pt ℓ w n q (fsHdrToQ ℓ Pt g₀ x) r) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fsCapNat (.inr (.inr g₀)) x (fsHdrAnsBack ℓ Pt g₀ x r) :=
  Fig8ChallCodecs.sharedWF_fs_imp_fsChalAnsA_at g₀ hcap x r hwf

theorem fsDefault_chalAns_at {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) :=
  fsDefault_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem fs_gsuppFiniteAll_at {w capPrim capNat : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    (capTag : FSAEADTag → ℕ) (f : SampFn FsBaseI) :
    GsuppFiniteAll (reSampI FsBaseI f) (fsChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .cs)
      (max (capTag .cr) (max (capTag .dl) (capTag .ij))))))
  intro α oa
  exact gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
    (A := fsChalAnsA_at w capPrim capTag capNat) (cap := capMax) hLawfulPt
    (lawful_fsG_sigma Pt ℓ hLawfulPt) fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) f
    (fun g _ _ hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by bound_solve [capMax])) oa

theorem fsChalQC_at_ok {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat) (fsChalQC_at w hw0 capTag capNat) M :=
  Fig8ChallCodecs.fsChalQC_at_ok hw0 hcapTag hcapNat hLawfulPt hPt M

theorem fsSessQueryCode_at_okOn {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI FsBaseI f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (fsChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_at w hw0 capPrim capTag capNat)) :=
  Fig8ChallCodecs.fsSessQueryCode_at_okOn hw0 hcapPrim hcapTag hcapNat hLawfulPt hPt M

theorem fig8RedGenOK1_fs_at {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapPrim : Fits w capPrim)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI FsBaseI f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_at w hw0 capPrim capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) :=
  Fig8ChallCodecs.fig8RedGenOK1_fs_at hw64 hw192 hcapPrim hcapTag hcapNat hLawfulPt hPt R₀ hOps

theorem fsSessQueryCode_at_queryR {w capPrim capNat C_R : ℕ} (hw0 : 0 < w) (hC : 3 ≤ C_R)
    (capTag : FSAEADTag → ℕ) :
    QueryR C_R (reSampQC
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
      (fsSessQueryCode_at w hw0 capPrim capTag capNat)) :=
  mkSessQueryCodeOfChal_queryR hw0 hC (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_at w hw0 capTag capNat) (fun _ => by change 1 + 2 ≤ C_R; omega)

end FsSess

end FsPerTag

/-! ## §3. Shared `.cr` Raw Post-Processor Helpers & SM `PrimOKC` Combinators -/

section CrRawHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {S : Sig}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [Zero Pt] in
private theorem sLay_list_map_layEnc {α : Type} [BitCodec α]
    {msgT : Ty sSig} (hm : msgT.NoTbl) (f : msgT.denote → α)
    (hf : ∀ m, layEnc sEnc (sLay ℓ Pt msgT hm) m = BitCodec.encode (f m)) :
    ∀ xs : List msgT.denote,
      layEnc sEnc (sLay ℓ Pt (.list msgT) hm) xs = BitCodec.encode (xs.map f)
  | [] => by simp only [sLay, layEnc, layEncList, List.map]; rfl
  | x :: xs => by
      have ih := sLay_list_map_layEnc hm f hf xs
      simp only [sLay, layEnc] at ih
      simp only [sLay, layEnc, layEncList, List.map, hf x, ih]; rfl

omit [Zero Pt] in
private theorem layEnc_sLay_none {t : Ty sSig} (h : (Ty.opt t).NoTbl) :
    layEnc sEnc (sLay ℓ Pt (.opt t) h) none = [false] := by simp [sLay, layEnc]

omit [Zero Pt] in
private theorem layEnc_sLay_some {t : Ty sSig} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc sEnc (sLay ℓ Pt (.opt t) h) (some x) =
      true :: layEnc sEnc (sLay ℓ Pt t (show t.NoTbl from h)) x := by simp [sLay, layEnc]

omit [Zero Pt] in
private theorem layEnc_sLay_prod {t u : Ty sSig} (h : (Ty.prod t u).NoTbl)
    (x : (Ty.prod t u).denote) :
    layEnc sEnc (sLay ℓ Pt (.prod t u) h) x =
      layEnc sEnc (sLay ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
        layEnc sEnc (sLay ℓ Pt u (show u.NoTbl from h.2)) x.2 := by simp [sLay, layEnc]

private theorem layEnc_sLayPt_some {t : Ty sSig} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc sEnc (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc sEnc (sLayPt ℓ Pt t (show t.NoTbl from h)) x := by simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_prod {t u : Ty sSig} (h : (Ty.prod t u).NoTbl)
    (x : (Ty.prod t u).denote) :
    layEnc sEnc (sLayPt ℓ Pt (.prod t u) h) x =
      layEnc sEnc (sLayPt ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
        layEnc sEnc (sLayPt ℓ Pt u (show u.NoTbl from h.2)) x.2 := by simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_list {t : Ty sSig} (h : (Ty.list t).NoTbl) (xs : List t.denote) :
    layEnc sEnc (sLayPt ℓ Pt (.list t) h) xs =
      layEncList sEnc (sLayPt ℓ Pt t (show t.NoTbl from h)) xs := by simp [sLayPt, layEnc]

private theorem fig8St_layEnc_toCrRaw (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    BitCodec.encode (a.map fig8StOfV) =
      layEnc sEnc (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a) := by
  rw [sLayPt_layEnc_eq_sLay]
  cases a with
  | none =>
      have hnone : toCrRaw (ℓ := ℓ) (Pt := Pt) none = none := rfl
      rw [hnone, layEnc_sLay_none (Pt := Pt)]; rfl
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
      rw [hrawEq, layEnc_sLay_some (Pt := Pt), layEnc_sLay_prod (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt)]
      have hp : layEnc sEnc (sLay ℓ Pt .bool trivial) p = BitCodec.encode p := by
        simp [sLay, layEnc]; rfl
      have hrk : layEnc sEnc (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk := by
        simp [sLay, layEnc]; rfl
      have htc : layEnc sEnc (sLay ℓ Pt .nat trivial) tc = BitCodec.encode tc := by
        simp [sLay, layEnc]
      dsimp only; rw [hp, hrk, hvs, hvr, hcka, hcur, htc]
      change true :: (BitCodec.encode (ReductionDsl.boolToParty p) ++ (BitCodec.encode rk ++
        (BitCodec.encode (vs?.map fsSendStOfV) ++ (BitCodec.encode
          (List.map (Option.map fsRecvStOfV ∘ vrTbl) (List.range (tc + 1))) ++
          (BitCodec.encode (ckaStOfV γv) ++ (BitCodec.encode cur? ++ BitCodec.encode tc)))))) = _
      rw [encode_boolToParty]

private theorem layEncList_take_le (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) :
    ∀ (xs : List t.denote) (n : ℕ),
      (layEncList enc L (xs.take n)).length ≤ (layEncList enc L xs).length
  | [], _ | _ :: _, 0 => by simp [layEncList]
  | x :: xs, n + 1 => by
      have ih := layEncList_take_le enc L xs n
      simp only [List.take_succ_cons, layEncList]; list_solve

private theorem toCrRaw_clampCr_length_le {capNat : ℕ}
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (layEnc sEnc (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw (clampCr capNat a))).length ≤
    (layEnc sEnc (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a)).length := by
  refine le_trans
    (b := (layEnc sEnc (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (clampCrRaw capNat a)).length) ?_
    (layEnc_clampNat_length_le (capNat := capNat) fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a))
  cases a with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl := hntRaw.2.2.2.1
      let vrList' := ((List.range (tc + 1)).map vrTbl).map
        (clampNat capNat (.opt fsRecvStT) hntRecv)
      let tc' := min tc capNat
      have hmap : (List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none) =
          vrList'.take (tc' + 1) :=
        List.ext_getElem (by simp [vrList', tc']) fun i _ h2 => by
          simp only [List.getElem_map, List.getElem_range, List.getD,
            List.getElem?_eq_getElem h2, Option.getD_some]
      have hLHS : toCrRaw (clampCr capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?,
            (vrList'.take (tc' + 1), (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv,
              (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) := by
        change some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?,
          ((List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none),
            (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv,
              (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) = _
        rw [hmap]
      have hRHS : clampCrRaw capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?,
            (vrList', (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv,
              (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) := rfl
      have htake := layEncList_take_le sEnc (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv) vrList' (tc' + 1)
      rw [hLHS, hRHS]
      simp only [layEnc_sLayPt_some (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_list (Pt := Pt)]; list_solve

omit [BitCodec Pt] [Zero Pt] in
private theorem clampCr_eq_self {capNat : ℕ}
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
        exact ⟨hp, hrk, hvs, fun y hy => let ⟨k, _, hk⟩ := List.mem_map.1 hy; hk ▸ hvr k,
          hγ, hcur, htc⟩
  unfold clampCr clampCrRaw
  rw [clampNat_eq_self fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a) hnlRaw]
  cases a with
  | none => rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hcr' := hcr _ rfl
      dsimp only [toCrRaw, ofCrRaw, toCrRawSt, ofCrRawSt, Option.map]
      congr 5; funext k
      rw [List.take_of_length_le (show ((List.range (tc + 1)).map vrTbl).length ≤ tc + 1 by simp)]
      by_cases hk : k < tc + 1
      · have hlen : k < ((List.range (tc + 1)).map vrTbl).length := by simp [hk]
        simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · have hge : ((List.range (tc + 1)).map vrTbl).length ≤ k := by simp; omega
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
        have htc : (fig8StOfV (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))).tcur = tc := rfl
        have hnone : (vrTbl k).map fsRecvStOfV = none := hcr' k (by rw [htc]; omega)
        cases hvk : vrTbl k with
        | none => rfl
        | some r => rw [hvk] at hnone; cases hnone

private theorem foldr_step_tbl {α : Type} : ∀ (xs : List (Option α)) (m : ℕ), xs.length ≤ m →
      xs.foldr (fun x (acc : ℕ × (ℕ → Option α)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
        (m, fun _ => none) =
      (m - xs.length, fun j =>
        if m - xs.length ≤ j ∧ j < m then xs.getD (j - (m - xs.length)) none else none)
  | [], m, _ => Prod.ext (by simp) (funext fun j => by
      dsimp only [List.foldr, List.length_nil]; split <;> [omega; rfl])
  | x :: xs, m, hle => by
      simp only [List.length_cons] at hle
      have ih := foldr_step_tbl xs m (by omega)
      simp only [List.foldr_cons, ih, List.length_cons]
      refine Prod.ext (by omega) (funext fun j => ?_)
      dsimp only; split_ifs with h1 h2 h3 h4
      all_goals try omega
      all_goals try rfl
      · rw [show j - (m - (xs.length + 1)) = 0 by omega]; rfl
      · rw [show j - (m - (xs.length + 1)) = (j - (m - xs.length)) + 1 by omega]; rfl

private theorem crPost_ok_of_len {cap capNat : ℕ} (hw0 : 0 < w)
    (hcap : Fits w cap) (hcapNat : Fits w capNat)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc sEnc (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    ValFitsW w sEnc fig8CrRawT (clampCrRaw capNat a) ∧
    exprFitsW w sEnc (crPostExpr cap) (.cons (clampCrRaw capNat a) .nil) ∧
    (crPostExpr cap).eval (.cons (clampCrRaw capNat a) .nil) = clampCr capNat a ∧
    ValFitsW w sEnc (.opt fig8StT) (clampCr capNat a) ∧
    NatLeavesLt (capNat + 1) (.opt fig8StT) (clampCr capNat a) ∧
    (∀ yps, (clampCr capNat a).map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none) := by
  have hgetD : ∀ {α : Type} {P : Option α → Prop}, P none → ∀ (xs : List (Option α)),
      (∀ x ∈ xs, P x) → ∀ n k, P ((xs.take n).getD k none) := fun hnone xs hxs n k => by
    by_cases hk : k < (xs.take n).length
    · rw [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hxs _ (List.mem_of_mem_take (List.getElem_mem hk))
    · rw [List.getD, List.getElem?_eq_none (by omega), Option.getD_none]; exact hnone
  let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
  have hVF : ValFitsW w sEnc fig8CrRawT (clampCrRaw capNat a) :=
    valFitsW_clampNat hcapNat fig8CrRawT hntRaw (toCrRaw a) (fits_mono hlen hcap)
  have hNL : NatLeavesLt (capNat + 1) fig8CrRawT (clampCrRaw capNat a) :=
    natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw a)
  have h1 : Fits w 1 := by
    unfold Fits; have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw0; omega
  cases a with
  | none => exact ⟨hVF, ⟨trivial, trivial⟩, rfl, trivial, trivial, fun _ hy => nomatch hy⟩
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl := hntRaw.2.2.2.1
      have hgt := length_lt_layEncList (enc := sEnc) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
        ((List.range (tc + 1)).map vrTbl)
      simp only [List.length_map, List.length_range] at hgt
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLayPt_some (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_list (Pt := Pt)] at hlen
      dsimp only at hlen; simp only [List.length_cons, List.length_append] at hlen
      have hlenL : (layEncList sEnc (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
          ((List.range (tc + 1)).map vrTbl)).length ≤ cap := by omega
      have htcLe : min (tc : ℕ) capNat + 1 ≤ cap :=
        le_trans (Nat.add_le_add_right (Nat.min_le_left (tc : ℕ) capNat) 1)
          (le_trans (Nat.le_of_lt hgt) hlenL)
      let vrList' := ((List.range (tc + 1)).map vrTbl).map
        (clampNat capNat (.opt fsRecvStT) hntRecv)
      let tc' := min tc capNat
      let L := vrList'.take (tc' + 1)
      have hLle : L.length ≤ cap := le_trans (List.length_take_le _ _) htcLe
      obtain ⟨hvf1, hvf2, hvf3, ⟨hvf4a, hvf4⟩, hvf5, hvf6, hvf7⟩ := hVF
      obtain ⟨hnl1, hnl2, hnl3, hnl4, hnl5, hnl6, hnl7⟩ := hNL
      refine ⟨⟨hvf1, hvf2, hvf3, ⟨hvf4a, hvf4⟩, hvf5, hvf6, hvf7⟩, ?_, ?_,
        ⟨hvf1, hvf2, hvf3, fun k _ => hgetD trivial vrList' hvf4 (tc' + 1) k, hvf5, hvf6, hvf7⟩,
        ⟨hnl1, hnl2, hnl3, fun k => hgetD trivial vrList' hnl4 (tc' + 1) k, hnl5, hnl6, hnl7⟩, ?_⟩
      · exact ⟨trivial, trivial, trivial, trivial, ⟨⟨⟨trivial, h1, fits_mono htcLe hcap⟩, trivial⟩,
          hcap, trivial, ⟨trivial, trivial⟩, fun _ _ _ =>
            ⟨⟨trivial, h1⟩, trivial, ⟨trivial, h1⟩, trivial⟩⟩, trivial, trivial, trivial⟩
      · have hf := congrArg Prod.snd (foldr_step_tbl L L.length le_rfl)
        simp only [Nat.sub_self, Nat.zero_le, true_and, Nat.sub_zero] at hf
        have hf' : (L.foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
            (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
            (L.length, fun _ => none)).2 = fun k => L.getD k none := by
          rw [hf]; funext k; by_cases hk : k < L.length
          · simp only [hk, ↓reduceIte]
          · simp only [hk, ↓reduceIte]
            simp [List.getD, List.getElem?_eq_none (show L.length ≤ k by omega)]
        have heval : (crPostExpr cap).eval (.cons (clampCrRaw capNat
              (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) .nil) =
            some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?,
              (((L.take cap).foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
                  (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
                (L.length, fun _ => none)).2,
              (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv,
                (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) := rfl
        rw [heval, List.take_of_length_le hLle, hf']; rfl
      · intro yps hy k hk
        dsimp only [clampCr, clampCrRaw, ofCrRaw, Option.map] at hy; cases hy
        have hge : L.length ≤ k := le_trans (List.length_take_le (tc' + 1) vrList') hk
        change ((L.getD k none).map fsRecvStOfV) = none
        simp [List.getD, List.getElem?_eq_none hge]

/-! ### Shared SM (`Fig8G` / `Fig8DFG`) Answer-Encoding & `PrimOKC` Combinators -/

omit [Zero Pt] in
private theorem sLay_smRrOpt_layEnc
    (h : (Ty.opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT))).NoTbl)
    (y : (Ty.opt (smRrT (.prod lpubT PlainT))).denote) :
    BitCodec.encode (y.map (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))) =
      layEnc sEnc (sLay ℓ Pt (.opt (smRrT (.prod lpubT PlainT))) h) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc sEnc (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [layEnc_sLay_prod (Pt := Pt), sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT))
    (show (smRrT (.prod lpubT PlainT)).NoTbl from h)
    (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
    (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
      (show (smRrT (.prod lpubT PlainT)).NoTbl from h) (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm

section SmPrimOKC

variable [DecidableEq Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem smCr_primOKC_gen (hI : WireBij W I) {cap capNat B : ℕ}
    (crTag : I.Tag) (hCod : I.cod crTag = .opt fig8StT)
    (hw0 : 0 < w) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulW : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hSplit : ∀ q r, BitCodec.encode (⟨q, r⟩ : Σ q : W.Domain, W.Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode r)
    (S0 : NSerI w sEnc regQ (I.dom crTag) [])
    (hS0 : ∀ x, S0.bits x =
      BitCodec.encode (.inr (hI.toQ crTag x) : (sessPrimSpec ℓ Pt + W).Domain))
    (hLay : ∀ x (a : (I.cod crTag).denote),
      primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W)
        (.inr (hI.toQ crTag x)) (hI.ansFwd crTag x a) =
      layEnc sEnc (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw (hCod ▸ a)))
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hA : ∀ x (a : (I.cod crTag).denote), A (.inr (.inr crTag)) x a ↔
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI cap (.inr (.inr crTag)) x a ∧
      ValFitsW w sEnc (.opt fig8StT) (hCod ▸ a) ∧
      NatLeavesLt (capNat + 1) (.opt fig8StT) (hCod ▸ a) ∧
      (∀ yps, (hCod ▸ a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote).map fig8StOfV =
        some yps → ∀ k > yps.tcur, yps.vR k = none))
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
    let E0 := loopBase (emptyOps sSig)
    let ePost : Expr (emptyOps sSig) [fig8CrRawT] (I.cod crTag) := hCod.symm ▸ crPostExpr cap
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M sEnc A
      (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw) (compileExpr w E0 ePost)
        (5 + S0.len + 5) 5 (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw))
      (((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
        exprLen E0 ePost + 6)
      (max 3 (exprReq E0 ePost + 2))
      (J_re.dom (.inr (.inr crTag))) (J_re.cod (.inr (.inr crTag)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr crTag)) (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (.inr (hI.toQ crTag x) :
          (sessPrimSpec ℓ Pt + W).Domain)).length + cap
        B * J_re.qCost (.inr (.inr crTag)) +
          (2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 +
            bPost w * ePost.cost + 6)) := by
  intro f J_re BR hntRaw E0 ePost; let _ := BR.domCodec; let _ := BR.pairCodec
  have hcast : ∀ {u : Ty sSig} (hu : u = .opt fig8StT),
      (∀ v, exprExtra E0 (hu.symm ▸ crPostExpr (ℓ := ℓ) (Pt := Pt) cap) (.cons v .nil) = 0) ∧
      (∀ a, (layEnc sEnc (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw (hu ▸ a))).length ≤ cap →
        exprFitsW w sEnc (hu.symm ▸ crPostExpr cap) (.cons (clampCrRaw capNat (hu ▸ a)) .nil) ∧
        (hu.symm ▸ crPostExpr cap).eval (.cons (clampCrRaw capNat (hu ▸ a)) .nil) =
          hu.symm ▸ clampCr capNat (hu ▸ a)) ∧
      (∀ (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote), hu ▸ (hu.symm ▸ a : u.denote) = a) ∧
      (∀ (a : u.denote), hu.symm ▸ (hu ▸ a) = a) := by
    rintro u rfl
    have hf0 : ∀ {α β : Type} (g : α → β → β) (xs : List α) (z : β),
        foldrX g (fun _ _ => 0) xs z = 0 := by
      intro α β g xs; induction xs with | nil => exact fun _ => rfl | cons _ _ ih => exact fun z => by simp [foldrX, ih]
    refine ⟨fun v => by cases v with | none => rfl | some _ => simp [crPostExpr, exprExtra, Expr.eval, Option.elim, hf0],
      fun a h => let hok := crPost_ok_of_len hw0 hcap hcapNat h; ⟨hok.2.1, hok.2.2.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  obtain ⟨heExtra, hePost, hRt, hLt⟩ := hcast hCod
  have hlenEq : ∀ x (a : (I.cod crTag).denote),
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hI cap (.inr (.inr crTag)) x a ↔
        (layEnc sEnc (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw (hCod ▸ a))).length ≤ cap := by
    intro x a
    change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W)
      (.inr (hI.toQ crTag x)) (hI.ansFwd crTag x a)).length ≤ cap ↔ _
    rw [hLay x a]
  refine PrimOKC.mono_time ?_ (fun _ => Nat.le_add_left _ _)
  exact queryPrimOKN_post_bPost (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := sessWireAnsA hI cap) (rawT := fig8CrRawT)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y, bs = layEnc sEnc (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
      Fits w bs.length ∧ v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr crTag))
    (fun _ a => clampCrRaw capNat (hCod ▸ a)) (fun _ a => hCod.symm ▸ clampCr capNat (hCod ▸ a))
    ePost heExtra
    (fun x a ha0 => (crPost_ok_of_len hw0 hcap hcapNat ((hlenEq x a).mp ha0)).1)
    (fun x a ha0 => (hePost a ((hlenEq x a).mp ha0)).1)
    (fun x a ha0 => (hePost a ((hlenEq x a).mp ha0)).2)
    (fun x a ha =>
      let ⟨ha0, _, hnl, hcr⟩ := (hA x a).mp ha
      ⟨ha0, (congrArg (fun y => hCod.symm ▸ y) (clampCr_eq_self (hCod ▸ a) hnl hcr)).trans (hLt a)⟩)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      have hok := crPost_ok_of_len hw0 hcap hcapNat ha0'
      refine (hA x _).mpr ⟨(hlenEq x _).mpr ?_, ?_, ?_, ?_⟩
      · rw [hRt]; exact le_trans (toCrRaw_clampCr_length_le _) ha0'
      · rw [hRt]; exact hok.2.2.2.1
      · rw [hRt]; exact hok.2.2.2.2.1
      · rw [hRt]; exact hok.2.2.2.2.2)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (.inr (hI.toQ crTag x) :
          (sessPrimSpec ℓ Pt + W).Domain)) ∧
        n = (BitCodec.encode (.inr (hI.toQ crTag x) : (sessPrimSpec ℓ Pt + W).Domain)).length
      rw [← hS0 x]; exact ⟨hws, hn⟩)
    (fun x => by simpa using lawful_wireBij_domCodec BR hLawfulW ⟨(.inr (.inr crTag) : J_re.Tag), x⟩ [])
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplit hI M p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm M p o hb hblk)
    (fun x a ha0 =>
      ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W) (.inr (hI.toQ crTag x)) (hI.ansFwd crTag x a),
        ⟨toCrRaw (hCod ▸ a), hLay x a, by rw [hLay x a]; exact fits_mono ((hlenEq x a).mp ha0) hcap, rfl⟩,
        sessWire_pair_split hSplit hI (.inr (.inr crTag)) x a⟩)
    (fun x a ha0 => by
      let B0 := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
      have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hSplit hI (.inr (.inr crTag)) x a
      change (B0.pairCodec.encode ⟨⟨.inr (.inr crTag), x⟩, a⟩).length ≤
        (BitCodec.encode (B0.toQ (.inr (.inr crTag)) x)).length + cap
      rw [hsp, List.length_append]; exact Nat.add_le_add_left ha0 _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)

/-- Shared non-`.cr` entry builder for `f8ChalQC_at` and `dfChalQC_at`. -/
abbrev smChalNeEntry {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (toQ : (g₀ : I.Tag) → (I.dom g₀).denote → W.Domain) (w : ℕ) (hw0 : 0 < w) (cap capNat : ℕ)
    (g₀ : I.Tag) (hadm : adm ℓ Pt (I.cod g₀) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) :
    Gen × ℕ × ℕ × ((I.dom g₀).denote → ℕ) :=
  let hnt := adm_noTbl _ hadm
  (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
     (sLayPtDesCodeCap w hw0 capNat (I.cod g₀) hnt) (5 + S0.len + 5) 5,
   (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (I.cod g₀) hnt + 12, 1, fun x =>
     let Lx := (BitCodec.encode (.inr (toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length + cap
     2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt (I.cod g₀) hnt) w Lx + 12)

/-- Shared `.cr` entry builder for `f8ChalQC_at` and `dfChalQC_at`. -/
abbrev smChalCrEntry {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (toQ : (g₀ : I.Tag) → (I.dom g₀).denote → W.Domain) (w : ℕ) (hw0 : 0 < w) (cap capNat : ℕ)
    (crTag : I.Tag) (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom crTag) []) :
    Gen × ℕ × ℕ × ((I.dom crTag).denote → ℕ) :=
  let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
  let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
  let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
  (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
     (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw) (compileExpr w E0 ePost)
     (5 + S0.len + 5) 5 (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw),
   ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
     exprLen E0 ePost + 6,
   max 3 (exprReq E0 ePost + 2), fun x =>
     let Lx := (BitCodec.encode (.inr (toQ crTag x) : (sessPrimSpec ℓ Pt + W).Domain)).length + cap
     2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 +
       bPost w * ePost.cost + 6)

end SmPrimOKC

end CrRawHelpers

/-! ## §4. Per-Tag `Fig8G` Challenger Kit (`fig8ChalAnsA_at`, `f8ChalQC_at`, `f8SessQueryCode_at`) -/

section Fig8PerTag

section Fig8Code

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]

/-- Native challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`) with per-tag `capTag` and
`bPost w` (`35` on `w ≤ 192`) on `.cr`. -/
@[expose] def f8ChalQC_at (w : ℕ) (hw0 : 0 < w)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIface ℓ Pt) :=
  let mkNe (g₀ : SMTag) (hne : g₀ ≠ .cr) :=
    smChalNeEntry (I := fig8SmIface ℓ Pt) (fig8ToQ ℓ Pt) w hw0 (capTag g₀) capNat g₀
      (fig8Cod_adm_ne_cr g₀ hne) (fig8SmChalSer w regQ_ge13 [true] g₀)
  let entry : (g₀ : SMTag) → Gen × ℕ × ℕ × (((fig8SmIface ℓ Pt).dom g₀).denote → ℕ)
    | .tr => mkNe .tr (by decide)
    | .ch => mkNe .ch (by decide)
    | .dl => mkNe .dl (by decide)
    | .ij => mkNe .ij (by decide)
    | .cr => smChalCrEntry (I := fig8SmIface ℓ Pt) (fig8ToQ ℓ Pt) w hw0 (capTag .cr) capNat .cr
        (fig8SmChalSer w regQ_ge13 [true] .cr)
  { gQ := fun g₀ => (entry g₀).1, lQ := fun g₀ => (entry g₀).2.1,
    rQ := fun g₀ => (entry g₀).2.2.1, XQ := fun g₀ => (entry g₀).2.2.2 }

end Fig8Code

section Fig8Sess

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "F8BaseI" =>
  sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] in
private theorem fig8SmAns_layEnc_ne_cr (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt g₀ x)) (fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij => exact sLay_smRrOpt_layEnc _ y
  | cr => exact absurd rfl hne

/-- Per-tag `AnsPred` on `sessBaseIface … (fig8SmIface ℓ Pt)`. -/
@[expose] def fig8ChalAnsA_at (w capPrim : ℕ) (capTag : SMTag → ℕ)
    (capNat : ℕ := fig8CapNat) : AnsPred F8BaseI
  | .inl o, x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (capTag g₀) capNat (.inr (.inr g₀)) x y

theorem fig8ChalAnsA_at_prim {w capPrim capNat : ℕ} (capTag : SMTag → ℕ)
    (g : (F8BaseI).Tag) (x : ((F8BaseI).dom g).denote) (y : ((F8BaseI).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem sharedWF_f8_imp_fig8ChalAnsA_at {w n q capPrim : ℕ} {capTag : SMTag → ℕ}
    (g₀ : SMTag) (hcap : fig8AnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (r : (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g₀ x))
    (hwf : sharedWF_f8 Pt ℓ w n q (fig8ToQ ℓ Pt g₀ x) r) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fig8CapNat (.inr (.inr g₀)) x (fig8AnsBack ℓ Pt g₀ x r) :=
  sharedWF_f8_imp_fig8ChalAnsA g₀ hcap x r hwf

theorem f8Default_chalAns_at {w capPrim capNat : ℕ} {capTag : SMTag → ℕ}
    (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : SMTag) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) :=
  f8Default_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem f8_gsuppFiniteAll_at {w capPrim capNat : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    (capTag : SMTag → ℕ) (f : SampFn F8BaseI) :
    GsuppFiniteAll (reSampI F8BaseI f) (fig8ChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .dl) (max (capTag .ij) (capTag .cr)))))
  intro α oa
  exact f8_gsuppFiniteAll_of_wire_cr (A := fig8ChalAnsA_at w capPrim capTag capNat)
    (capMax := capMax) hLawfulPt f
    (fun g _ _ hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by bound_solve [capMax]))
    (fun _ _ _ hy ha => hy.2.2.2 _ ha) oa

/-- Flat-tag `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def f8SessQueryCode_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode F8BaseI :=
  mkSessQueryCodeOfChal (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_at w hw0 capTag capNat)

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def f8SessQueryCodeAll_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode F8BaseI :=
  mkSessQueryCodeAll (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_at w hw0 capTag capNat)

theorem f8ChalQC_at_cr_primOKC {w capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {A : AnsPred F8BaseI}
    (hA : ∀ x a, A (.inr (.inr .cr)) x a ↔
      fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr .cr)) x a)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI F8BaseI f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    let qc := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) A
      (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (J_re.dom (.inr (.inr .cr))) (J_re.cod (.inr (.inr .cr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) :=
  smCr_primOKC_gen (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) .cr rfl hw0 hcapTag hcapNat
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    hPt fig8G_sigma_split (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
    (fig8SmChalSer_bits_inr w regQ_ge13 .cr) (fun _ a => fig8St_layEnc_toCrRaw a) hA M

theorem f8ChalQC_at_ok {w capPrim capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_at w capPrim capTag capNat) (f8ChalQC_at w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
    by_cases hcr : g₀ = .cr
    · subst hcr
      exact f8ChalQC_at_cr_primOKC (B := B) (A := fig8ChalAnsA_at w capPrim capTag capNat)
        hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M
    · have hne := PrimOKC.mono_time
        (sessTag_primOKC_capNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
          (fig8Cod_adm_ne_cr g₀ hcr)
          (fun _ _ => by cases g₀ with | cr => exact absurd rfl hcr | _ => exact Iff.rfl)
          (fig8SmChalSer w regQ_ge13 [true] g₀) (fig8SmChalSer_bits_inr w regQ_ge13 g₀)
          (fig8SmAns_layEnc_ne_cr g₀ hcr))
        (fun _ => Nat.le_add_left _ (B * J_re.qCost (.inr (.inr g₀))))
      cases g₀ with
      | cr => exact absurd rfl hcr
      | tr | ch | dl | ij => exact hne

theorem f8SessQueryCode_at_okOn {w capPrim capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI F8BaseI f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (fig8ChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_at w hw0 capPrim capTag capNat)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_okOn_at hw0 hcapPrim hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    (fig8ChalAnsA_at_prim capTag) (f8ChalQC_at w hw0 capTag capNat) M
    (f8ChalQC_at_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

end Fig8Sess

end Fig8PerTag

/-! ## §5. Per-Tag `Fig8DFG` Challenger Kit (`dfChalAnsA_at`, `dfChalQC_at`, `dfSessQueryCodeAll_at`) -/

section Fig8DFPerTag

section Fig8DFCode

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]

/-- Native challenger `QueryCode` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`) with per-tag `capTag` and
`bPost w` (`35` on `w ≤ 192`) on `.cr`. -/
@[expose] def dfChalQC_at (w : ℕ) (hw0 : 0 < w)
    (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let mkNe (g₀ : SMTagDF) (hne : g₀ ≠ .cr) :=
    smChalNeEntry (I := fig8SmIfaceDF ℓ Pt) (fig8DFToQ ℓ Pt) w hw0 (capTag g₀) capNat g₀
      (fig8DFCod_adm_ne_cr g₀ hne) (fig8SmDFChalSer w regQ_ge13 [true] g₀)
  let entry : (g₀ : SMTagDF) → Gen × ℕ × ℕ × (((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ)
    | .tr => mkNe .tr (by decide)
    | .ch => mkNe .ch (by decide)
    | .dl => mkNe .dl (by decide)
    | .ij => mkNe .ij (by decide)
    | .df => mkNe .df (by decide)
    | .cr => smChalCrEntry (I := fig8SmIfaceDF ℓ Pt) (fig8DFToQ ℓ Pt) w hw0 (capTag .cr) capNat .cr
        (fig8SmDFChalSer w regQ_ge13 [true] .cr)
  { gQ := fun g₀ => (entry g₀).1, lQ := fun g₀ => (entry g₀).2.1,
    rQ := fun g₀ => (entry g₀).2.2.1, XQ := fun g₀ => (entry g₀).2.2.2 }

end Fig8DFCode

section Fig8DFSess

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "DFBaseI" =>
  sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)

/-- Per-tag `AnsPred` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
@[expose] def dfChalAnsA_at (w capPrim : ℕ) (capTag : SMTagDF → ℕ)
    (capNat : ℕ := fig8CapNat) : AnsPred DFBaseI
  | .inl o, x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (capTag g₀) capNat (.inr (.inr g₀)) x y

theorem sharedWF_df_imp_dfChalAnsA_at {w n q capPrim : ℕ} {capTag : SMTagDF → ℕ}
    (g₀ : SMTagDF) (hcap : fig8DFAnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (r : (Fig8DFG Pt ℓ).Range (fig8DFToQ ℓ Pt g₀ x))
    (hwf : sharedWF_df Pt ℓ w n q (fig8DFToQ ℓ Pt g₀ x) r) :
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fig8CapNat (.inr (.inr g₀)) x (fig8DFAnsBack ℓ Pt g₀ x r) :=
  sharedWF_df_imp_fig8DFChalAnsA g₀ hcap x r hwf

theorem dfDefault_chalAns_at {w capPrim capNat : ℕ} {capTag : SMTagDF → ℕ}
    (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : SMTagDF) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) :
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x default) :=
  dfDefault_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem df_gsuppFiniteAll_at {w capPrim capNat : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    (capTag : SMTagDF → ℕ) (f : SampFn DFBaseI) :
    GsuppFiniteAll (reSampI DFBaseI f) (dfChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .dl)
      (max (capTag .ij) (max (capTag .df) (capTag .cr))))))
  intro α oa
  exact df_gsuppFiniteAll_of_wire_cr (A := dfChalAnsA_at w capPrim capTag capNat)
    (capMax := capMax) hLawfulPt f
    (fun g _ _ hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by bound_solve [capMax]))
    (fun _ _ _ hy ha => hy.2.2.2 _ ha) oa

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def dfSessQueryCodeAll_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode DFBaseI :=
  mkSessQueryCodeAll (fig8SmDFWireBij ℓ Pt) w hw0 capPrim (dfChalQC_at w hw0 capTag capNat)

theorem dfChalQC_at_cr_primOKC {w capNat B : ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {A : AnsPred DFBaseI}
    (hA : ∀ x a, A (.inr (.inr .cr)) x a ↔
      dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr .cr)) x a)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI DFBaseI f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let qc := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) A
      (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (J_re.dom (.inr (.inr .cr))) (J_re.cod (.inr (.inr .cr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) :=
  smCr_primOKC_gen (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) .cr rfl hw0 hcapTag hcapNat
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    hPt fig8DFG_sigma_split (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
    (fig8SmDFChalSer_bits_inr w regQ_ge13 .cr) (fun _ a => fig8St_layEnc_toCrRaw a) hA M

end Fig8DFSess

theorem crPostExpr_exprReq_le {ℓ cap : ℕ} {Pt : Type} :
    exprReq (loopBase (emptyOps (atomicSig ℓ Pt))) (crPostExpr (ℓ := ℓ) (Pt := Pt) cap) ≤ 28 := by
  bound_solve [crPostExpr, exprReq, loopBase,
    Computational.Proofs.WordRAM.Compile.Templates.ListMap.foldrBReq]

theorem f8ChalQC_at_rQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : SMTag → ℕ) (g₀ : SMTag) :
    (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ ≤ 30 := by
  cases g₀ with
  | tr | ch | dl | ij => bound_solve [f8ChalQC_at]
  | cr => have := crPostExpr_exprReq_le (ℓ := ℓ) (Pt := Pt) (cap := capTag .cr); bound_solve [f8ChalQC_at]

theorem dfChalQC_at_rQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (g₀ : SMTagDF) :
    (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ ≤ 30 := by
  cases g₀ with
  | tr | ch | dl | ij | df => bound_solve [dfChalQC_at]
  | cr => have := crPostExpr_exprReq_le (ℓ := ℓ) (Pt := Pt) (cap := capTag .cr); bound_solve [dfChalQC_at]

end Fig8DFPerTag

end Computational.Proofs.WordRAM.Session.OuterDFChalAt
