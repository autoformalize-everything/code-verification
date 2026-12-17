/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg and ckaCertAns appear in exported signatures
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon
import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness
import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Zero-Residual `Fig8SimPkg` for CKA (`#42`, `#43`, `#44`) (`Fig8SimCkaInst`)

**Not trusted.** Instantiates `Fig8RegimeSimCommon` (`mkFig8ActiveSimPkg`, `mkFig8ClampedSimPkg`,
`bucketDispatch_sessOK`, `bucketTransmitArm_sessOK`, `bucketCorrArm_sessOK`),
`Fig8CkaEngineHandlers`, `OuterDFCkaHooksSOK`, and `AutoSessFig8FsDynFsOps` against the real
`ckaCertAns` and `ckaQC` across `64 ≤ w ≤ 192` to close all three CKA Figure-8 leaves:
* `#42` (`redCKAAuth tL`): `redCKAAuth_fig8SimPkg`
* `#43` (`redCKAPriv tL i`): `redCKAPriv_fig8SimPkg`
* `#44` (`redCKAPrivU tL i`): `redCKAPrivU_fig8SimPkg`

LEAVES: #42 (`redCKAAuth`), #43 (`redCKAPriv`), #44 (`redCKAPrivU`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKATag DHFun ckaHdrCtTy ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses leN)
open CryptoGames.SM.Construction (Mode bucketAuthCfgEC ckaBucketEsTy ckaEsTy ckaHsTy ckaRevealC
  ckaStartRecvAnsE ckaStartRecvBucketAnsE ckaStartRecvUAnsE ckaStartSendC ckaStartSendUC ckaUHsTy
  ckaVpTy healEpoch hooksCKABucketC hooksCKAC hooksCKAUC initCKAEStateC redCKAAuthBucketProg
  redCKAPrivProg redCKAPrivUProg)
open CryptoGames.SM.Engine (HooksC Policy cGsB cGsTy deliverEC esAbort esG esH esTy implEC
  injectEC modeCfgEC privOutC realPartyE vpΓ vpId vpMk vpRoot vpSetΓ vpTcur vpTcurNat vpVR vpVS)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (CkaG Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Env Expr IdKey Sig Ty UniformSamplerTag
  atomicSessionOps atomicSig ckaTargetIface fig8SmCodec fsRecvStT fsSendStT lctT)

namespace Computational.Proofs.WordRAM.Session.Fig8SimCkaInst

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle compileCkaAtomic fSortCKA
  fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps (fsRecvExpr_fits_of_head
  fsSendExpr_fits_of_head)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK (compilePureAuxExpr_hasNoOps
  cpaCompBud cpaExprBud cpaExprSafe cpaExpr_ok_triv liftReE_of_hasNoOps
  sessOK_liftReE_zero_with_eval)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprOps_ckaOpMacro exprOps_fig8AdaptQ
  exprOps_fig8AdaptR exprOps_fig8SplitIn redOps_compilePureAuxRed sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CPS CSMR CVP CommitSpec EsInv
  FsRecvSpec FsSendSpec InvMono RevealSpec StartRecvSpec StartSendSpec VpInv challEC_sessOK
  corrEC_sessOK cpaMB_bind₀ cpaMB_let₀ cpaMB_noOp₀ cpaMB_pair₀ cpaMB_ret₀ deliverEC_sessOK
  implEC_sessOK injectEC_sessOK modeCfgEC_challMsgE_sessOK modeCfgEC_challOKE_sessOK
  modeCfgEC_injectFullE_sessOK sessOK_le₀ transmitEC_sessOK validGuessE_optNatLit_sessOK vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CgsInv Fig8CkaSig cpaC cpaE
  fits_small_of_hw64 liftReE_cpa_noOp mkCkaBundle)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_compilePureAuxExpr_op)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8XF fig8XI fig8XS)
open Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon (BktDlT BktS1T BktS2T BktS3T BktTrT
  BucketDispatchArms adaptQVal_qenc_bounds admissible_some_le bucketCorrArm_sessOK
  bucketDispatch_sessOK bucketTransmitArm_sessOK bytesEq_msg_le_of_primQB
  bytesEq_ser_le_of_primQB ckaNonFsOps_ok_of_primQB engineFits_of_ramWidthOK fig8Bmax fig8CkaCodec
  fig8CtOK fig8FsRecvPost fig8FsRecvPost_to fig8FsRecvPre fig8FsRecvPre_of fig8FsSendPost
  fig8FsSendPost_to fig8FsSendPre fig8FsSendPre_of fig8HandleOutOK_of_lt fig8MCap fig8MsgOK
  fig8PsOK fig8RawCap fig8RawCap_eq fig8RrMsgOK fig8RrMsgOK_split fig8RsvCost fig8RsvOK fig8SsvOK
  fig8WLen fits_fig8_io_bundle fits_of_le_pow50_q mkFig8ActiveSimPkg mkFig8ClampedSimPkg
  pureOp_lit_bounds_of_primQB q_le_fig8Bmax sessOK_withValFitsW)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (bv256_valFitsW ckaCommitC_sessOK
  ckaRevealC_sessOK psSameShapeAsVp startSendAnsPost vpSameShape)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaQueryCert_gen ckaSrcSig
  ckaTagTightXQ)
open Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness (ckaBfsRecvOpCap
  ckaBfsRecvOpCap_le_of_queryMaxF8 ckaBfsSendOpCap ckaRsInitPost ckaSessQueryCode_opCap_chal_le
  ckaSsInitPost primAnsOk_cka_opCap primQueryBnd_cka_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (cAuthOKE_sessOK ckaSrcIface
  startRecvAnsPost)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_ret_eq
  liftReC_sample_bool_unit liftReC_sample_bv256_unit liftReE_and liftReE_bool liftReE_caseOpt
  liftReE_fst liftReE_ite liftReE_letE liftReE_none liftReE_not liftReE_pair liftReE_snd
  liftReE_some liftReE_tget liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (ckaInitBExpr_ok fsInitRecvExpr_ok
  fsInitSendExpr_ok prngInitExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_of_sessDynKit_opCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap cka_gsuppFiniteAll_opCap
  sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. Trivial-Precondition `RedCKA` Hook, Init, & Finish Certificates -/

section CkaHooksTriv

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI
    (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}

local notation "CSOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "EnvC" Γ:max =>
  Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation:max "OO_c" idOf:max B0:max => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "MB_c" idOf:max B0:max =>
  ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "cE_u" idOf:max B0:max e:max =>
  liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr (MB_c idOf B0) e)
local notation:max "cC_u" idOf:max B0:max c:max =>
  liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp (MB_c idOf B0) c)

private def ckaOpB (BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI : ℕ) : CKAOp → ℕ
  | .ckaInitA => BinitA | .ckaInitB => BinitB | .ckaSend => BckaSend | .ckaReceive => BckaRecv
  | .prngInit => BprngInit | .prngUp => BprngUp | .eqT => BeqT | .lamI => BlamI | _ => 0

private def ckaOpP : CKAOp → Prop
  | .ckaInitA | .ckaInitB | .ckaSend | .ckaReceive | .prngInit | .prngUp | .eqT | .lamI => True
  | _ => False

private def ckaQryB (BqCh BqS BqSB BqR BqCr : ℕ) : CKATag → ℕ
  | .chall => BqCh | .send => BqS | .sendBad => BqSB | .receive => BqR | .corr => BqCr

private def ckaSmpP : CKASamp → Prop | .bit | .k | .ccoins | .kr | .kc => True | _ => False

private theorem cka_sok_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {cm : Comp _ _ Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : CSOK P cm Q B) (hB : B ≤ B') : CSOK P cm Q B' :=
  h.conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem liftReE_ckaOp_triv {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : EnvC Γ → Prop}
    {a : Expr (OO_c idOf B0) Γ ((OO_c idOf B0).dom o)}
    {Qpost : (mapTy (fSortCKA ℓ Pt) ((OO_c idOf B0).cod o)).denote → Prop} {Ba Bop : ℕ}
    (hop : CSOK (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ y => Qpost y) Bop)
    (ha : CSOK P (cE_u idOf B0 a) (fun _ _ => True) Ba) :
    CSOK P (cE_u idOf B0 (.op o a)) (fun _ y => Qpost y) (Ba + Bop) :=
  liftReE_compilePureAuxExpr_op (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) o a ha
    (OpPre := fun _ _ => True) (OpPost := fun _ _ y => Qpost y) hop
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ hy => hy)

private theorem liftReE_ckaOp_rel_triv {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : EnvC Γ → Prop}
    {a : Expr (OO_c idOf B0) Γ ((OO_c idOf B0).dom o)}
    {Qarg : (mapTy (fSortCKA ℓ Pt) ((OO_c idOf B0).dom o)).denote → Prop}
    {Qpost : (mapTy (fSortCKA ℓ Pt) ((OO_c idOf B0).dom o)).denote →
      (mapTy (fSortCKA ℓ Pt) ((OO_c idOf B0).cod o)).denote → Prop} {Ba Bop : ℕ}
    (hop : CSOK (fun ρ => Qarg (envHd ρ))
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun ρ y => Qpost (envHd ρ) y) Bop)
    {Qpa : EnvC Γ → (mapTy (fSortCKA ℓ Pt) ((OO_c idOf B0).dom o)).denote → Prop}
    (ha : CSOK P (cE_u idOf B0 a) Qpa Ba)
    (hq : ∀ ρ x, P ρ → Qpa ρ x → Qarg x) :
    CSOK P (cE_u idOf B0 (.op o a)) (fun ρ y => ∃ x, Qpa ρ x ∧ Qpost x y) (Ba + Bop) :=
  liftReE_compilePureAuxExpr_op (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) o a ha
    (OpPre := fun x _ => Qarg x) (OpPost := fun x _ y => Qpost x y) hop
    (fun ρ x hp hqa => hq ρ x hp hqa) (fun _ x _ _ hqa hy => ⟨x, hqa, hy⟩)

private theorem ckaSmpCert_triv {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w) {Bs : ℕ}
    (hBit : Wd.s UniformSamplerTag.bool () ≤ Bs)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    ∀ s, ckaSmpP s → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).sampMacro s))
      (fun _ _ => True) Bs := fun s hs => by
  cases s with
  | bit =>
      exact (liftReC_sample_bool_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
        (fun _ _ => hBit)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  | k | ccoins | kr | kc =>
      exact (liftReC_sample_bv256_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
        (fun _ _ => hBv) (fun x => bv256_valFitsW hw64 x)).conseq
        (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  | _ => exact False.elim hs

private theorem ckaQryCert_triv {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {BqCh BqS BqSB BqR BqCr : ℕ}
    (hWCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ BqCh) (hWS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ BqS)
    (hWSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ BqSB)
    (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr) :
    ∀ g : CKATag, True → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) (ckaQryB BqCh BqS BqSB BqR BqCr g) := fun g _ => by
  cases g with
  | chall => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] .chall 512 0 le_rfl hWCh).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  | send => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] .send 512 0 le_rfl hWS).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  | sendBad => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] .sendBad 512 0 le_rfl hWSB).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  | receive => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] .receive 512 0 le_rfl hWR).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  | corr => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] .corr 512 0 le_rfl hWCr).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

local macro "cka_et " hOp:ident : tactic => `(tactic|
  (cpa_triv_expr _ ckaOpP $hOp
   simp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cpaExprSafe, ckaOpP]
   repeat first | exact trivial | constructor))

local macro "cka_ss_none" : tactic => `(tactic|
  (cpa_ret; cpa_noOp
   · intro _ _ _; repeat first | exact trivial | constructor
   · intro ρ _ _; repeat rcases ρ with _ | ⟨_, ρ⟩; trivial))

private abbrev ckaSsP3 (x : BitVec 256 × (BitVec 256 × ℕ)) : Prop := True ∧ x.2.2 = 0
private abbrev ckaSsP2 {Pt : Type} (x : Pt × BitVec 256 × (BitVec 256 × ℕ)) : Prop := True ∧ ckaSsP3 x.2
private abbrev ckaSsP1 {Pt : Type}
    (x : Option (Pt ⊕ BitVec 256) × Pt × BitVec 256 × (BitVec 256 × ℕ)) : Prop := True ∧ ckaSsP2 x.2
private abbrev ckaSsPO {Pt : Type}
    (o : Option (Option (Pt ⊕ BitVec 256) × Pt × BitVec 256 × (BitVec 256 × ℕ))) : Prop :=
  ∃ x, ckaSsP1 x ∧ o = some x

private theorem cka_ss_some_post {Γ : List (Ty (atomicSig ℓ Pt))} {hsT : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ Γ
      (.prod (.opt (.prod (.opt ReductionDsl.ckaStT) (.prod ReductionDsl.PtT (.prod ReductionDsl.BV256 ReductionDsl.fsSendStT)))) hsT)}
    {B : ℕ}
    (h : CSOK P cm (fun _ y => ckaSsPO y.1 ∧ True) B) :
    CSOK P cm (fun _ y => startSendAnsPost ckaSsInitPost y.1) B :=
  h.conseq (fun _ h => h) (fun _ _ _ ⟨⟨_, ⟨_, _, _, hss⟩, hEq⟩, _⟩ => by rw [hEq]; exact hss) le_rfl

private theorem liftReE_fsInitSender_triv {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI : ℕ}
    (hOp : ∀ o, ckaOpP o → CSOK (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ _ => True) (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI o))
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env (mapCtx (MB_c idOf B0).fSort (.prod IdKey IdKey) Γ) → Prop}
    (a : Expr (OO_c idOf B0) Γ (.base .k)) (hsafe : cpaExprSafe w ckaOpP a) :
    CSOK P (cE_u idOf B0 (Expr.op (O := OO_c idOf B0) CKAOp.fsInitSender a))
      (fun _ (s : BitVec 256 × ℕ) => s.2 = 0)
      (cpaExprBud (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI) a + 0) :=
  liftReE_ckaOp_triv (idOf := idOf) (B0 := B0) CKAOp.fsInitSender (fsInitSendExpr_ok hw64 _)
    (cpaExpr_ok_triv (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (MB_c idOf B0)
      (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI) ckaOpP hOp a P hsafe)

local macro "cka_ss_some " hw64:ident hOp:ident e4:term : tactic => `(tactic| (
  cpa_ret; apply cka_ss_some_post
  apply liftReE_pair
    (a := .opt (.prod (.opt ReductionDsl.ckaStT) (.prod ReductionDsl.PtT (.prod ReductionDsl.BV256 ReductionDsl.fsSendStT))))
    (Qa := fun _ o => ckaSsPO o) (Qb := fun _ _ => True)
  · apply liftReE_some
      (a := .prod (.opt ReductionDsl.ckaStT) (.prod ReductionDsl.PtT (.prod ReductionDsl.BV256 ReductionDsl.fsSendStT)))
      (Qa := fun _ x => ckaSsP1 x)
    apply liftReE_pair (a := .opt ReductionDsl.ckaStT)
      (b := .prod ReductionDsl.PtT (.prod ReductionDsl.BV256 ReductionDsl.fsSendStT))
      (Qa := fun _ _ => True) (Qb := fun _ x => ckaSsP2 x)
    · cka_et $hOp
    · apply liftReE_pair (a := ReductionDsl.PtT) (b := .prod ReductionDsl.BV256 ReductionDsl.fsSendStT)
        (Qa := fun _ _ => True) (Qb := fun _ x => ckaSsP3 x)
      · cka_et $hOp
      · apply liftReE_pair (a := ReductionDsl.BV256) (b := ReductionDsl.fsSendStT)
          (Qa := fun _ _ => True) (Qb := fun _ s => s.2 = 0)
        · cka_et $hOp
        · refine liftReE_fsInitSender_triv $hw64 $hOp $e4 ?_
          simp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cpaExprSafe, ckaOpP]
          repeat first | exact trivial | constructor
  · cka_et $hOp))

private theorem ckaStartRecvCore_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) (hw64 : 64 ≤ w)
    {hsT : Ty (ckaSrcSig ℓ Pt)} {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI : ℕ}
    (hOp : ∀ o, ckaOpP o → CSOK (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ _ => True) (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI o))
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (OO_c idOf B0) Γ hsT) (tE : Expr (OO_c idOf B0) Γ .nat)
    (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ))) (σE : Expr (OO_c idOf B0) Γ (.base .sig))
    (tnE : Expr (OO_c idOf B0) Γ (.base .t)) {P : EnvC Γ → Prop}
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0)
    (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0)
    (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0)
    (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0)
    (htn : CSOK P (cE_u idOf B0 tnE) (fun _ _ => True) 0)
    (eTbl : Expr (OO_c idOf B0)
      (.prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t)))) :: Γ)
      (.tbl (.opt (.prod (.base .t) (.base .i)))))
    (eCond : Expr (OO_c idOf B0)
      (.prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t)))) :: Γ) .bool)
    (eKEpoch : Expr (OO_c idOf B0)
      ((.base .i) :: .prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t)))) :: Γ)
      (.base .k))
    (hTbl : CSOK (fun ρ => P (envTl ρ) ∧ True) (cE_u idOf B0 eTbl) (fun _ _ => True) 0)
    (hCond : CSOK (fun ρ => (P (envTl ρ) ∧ True) ∧ True) (cE_u idOf B0 eCond) (fun _ _ => True) 0)
    (hKEpoch : CSOK (fun ρ => (P (envTl (envTl ρ)) ∧ True) ∧ True)
      (cE_u idOf B0 eKEpoch) (fun _ _ => True) BprngUp) :
    let argsSR : Ty (ckaSrcSig ℓ Pt) :=
      .prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
    let eBody : Expr (OO_c idOf B0) (argsSR :: Γ)
        (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) :=
      .caseOpt (.caseOpt (.tget eTbl (.fst (.snd .v0))) .none
          (.ite (Expr.op (O := OO_c idOf B0) CKAOp.eqT
            (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1)))))) (.some (.snd .v0)) .none))
        (.ite eCond (.caseOpt (.fst (.snd (.snd .v0))) .none
            (let eKOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .γ) (.base .i)) :=
               Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive (.pair .v0 (.snd (.snd (.snd (.snd .v1)))))
             let ePOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) :=
               Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd eKOut))
             .some (.some (.pair (.some (.fst eKOut))
               (.pair (.fst ePOut) (Expr.op (O := OO_c idOf B0) CKAOp.fsInitReceiver (.snd ePOut)))))))
          (.some .none))
        (let ePOut : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) :=
           Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)
         let eγ' : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.opt (.base .γ)) :=
           .caseOpt (.fst (.snd (.snd .v1))) .none
             (.some (.fst (Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive
               (.pair .v0 (.snd (.snd (.snd (.snd .v2))))))))
         .some (.some (.pair eγ'
           (.pair (.fst ePOut) (Expr.op (O := OO_c idOf B0) CKAOp.fsInitReceiver eKEpoch)))))
    CSOK P (cE_u idOf B0 (.letE (.pair hE (.pair tE (.pair γvE (.pair σE tnE)))) eBody))
      (fun _ y => startRecvAnsPost ckaRsInitPost y) (BeqT + (3 * BckaRecv + 2 * BprngUp)) := by
  intro argsSR eBody
  have hArgs := (liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ htn)))).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  dsimp only [eBody, Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr]
  refine (liftReE_letE hArgs ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
    (Be := BeqT) (Bbody := 3 * BckaRecv + 2 * BprngUp) ?_ (fun _ _ _ _ => trivial) ?_ ?_
  · refine (liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ _ => True)
      (Be := 0) (Bbody := BeqT)
      ((liftReE_tget hTbl (liftReE_fst (liftReE_snd (liftReE_var (I := ckaTargetIface ℓ Pt) _ _)))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (fun _ _ _ _ => trivial) ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)) ?_).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BeqT).le
    refine (liftReE_ite (Q := fun _ _ => True) (Bc := BeqT) (Bbody := 0)
      ((cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) _ ckaOpP hOp
        (Expr.op (O := OO_c idOf B0) CKAOp.eqT (.pair (.fst (.var .zero))
          (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))) _
        (by dsimp only [cpaExprSafe, ckaOpP]; exact ⟨trivial, trivial, trivial⟩)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [cpaExprBud, ckaOpB]; omega))
      ((liftReE_some (liftReE_snd (liftReE_var (I := ckaTargetIface ℓ Pt) _ _))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero BeqT).le
  · refine (liftReE_ite (Q := fun _ y => startRecvAnsPost ckaRsInitPost y)
      (Bc := 0) (Bbody := 3 * BckaRecv + 2 * BprngUp) hCond ?_
      ((liftReE_some (liftReE_none _)).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]; trivial) (Nat.zero_le _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    refine (liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      (Q := fun _ y => startRecvAnsPost ckaRsInitPost y)
      (Be := 0) (Bbody := 3 * BckaRecv + 2 * BprngUp)
      ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _)))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (fun _ _ _ _ => trivial)
      ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]; trivial) (Nat.zero_le _)) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    let eKOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .γ) (.base .i)) :=
      Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
    let ePOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) :=
      Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd eKOut))
    exact (liftReE_some (liftReE_some (liftReE_pair
      (cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) _ ckaOpP hOp (.some (.fst eKOut)) _
        ⟨trivial, trivial, trivial⟩)
      (liftReE_pair (cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) _ ckaOpP hOp
        (.fst ePOut) _ ⟨trivial, trivial, trivial, trivial, trivial⟩)
        (liftReE_ckaOp_triv .fsInitReceiver (fsInitRecvExpr_ok hw64 _) (a := .snd ePOut)
          (cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) _ ckaOpP hOp (.snd ePOut) _
            ⟨trivial, trivial, trivial, trivial, trivial⟩)))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, ⟨⟨_, _, _⟩, h1, hEq1⟩, hEq2⟩ => by rw [hEq2, hEq1]; exact h1.2.2)
      (by dsimp only [eKOut, ePOut, cpaExprBud, ckaOpB]; omega)
  · let ePOut : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) :=
      Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.var .zero))
    let eγ' : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.opt (.base .γ)) :=
      .caseOpt (.fst (.snd (.snd (.var (.succ .zero))))) .none
        (.some (.fst (Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive
          (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))))
    exact (liftReE_some (liftReE_some (liftReE_pair
      (cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) _ ckaOpP hOp eγ' _
        ⟨trivial, trivial, trivial, trivial, trivial⟩)
      (liftReE_pair (cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) _ ckaOpP hOp
        (.fst ePOut) _ ⟨trivial, trivial, trivial⟩)
        (liftReE_ckaOp_triv .fsInitReceiver (fsInitRecvExpr_ok hw64 _) hKEpoch))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, ⟨⟨_, _, _⟩, h1, hEq1⟩, hEq2⟩ => by rw [hEq2, hEq1]; exact h1.2.2)
      (by dsimp only [eγ', ePOut, cpaExprBud, ckaOpB]; omega)

private theorem ckaStartSendC_sessOK_triv (idOf : Party → IdentityKey) (B0 Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hTH : Fits w (mo.tH + Δcka)) (hTH0 : Fits w mo.tH)
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI Bs BqCh BqS BqSB BqR BqCr : ℕ}
    (hOp : ∀ o, ckaOpP o → CSOK (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ _ => True) (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI o))
    (hSmp : ∀ s, ckaSmpP s → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).sampMacro s))
      (fun _ _ => True) Bs)
    (hQry : ∀ g, True → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) (ckaQryB BqCh BqS BqSB BqR BqCr g))
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaHsTy)
    (ctxE : Expr (OO_c idOf B0) Γ (cGsTy ckaVpTy)) (pE : Expr (OO_c idOf B0) Γ .bool)
    (tE : Expr (OO_c idOf B0) Γ .nat) (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ)))
    (σE : Expr (OO_c idOf B0) Γ (.base .sig)) (rE : Expr (OO_c idOf B0) Γ (.opt (.base .ccoins)))
    {P : EnvC Γ → Prop} (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0)
    (hp : CSOK P (cE_u idOf B0 pE) (fun _ _ => True) 0) (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0)
    (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0) (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0)
    (hr : CSOK P (cE_u idOf B0 rE) (fun _ _ => True) 0) :
    CSOK P (cC_u idOf B0 (ckaStartSendC Δcka mo hE ctxE pE tE γvE σE rE))
      (fun _ y => startSendAnsPost ckaSsInitPost y.1)
      (max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp)) (Bs + (6 * BckaSend + 2 * BprngUp))) := by
  dsimp only [ckaStartSendC]; apply cka_sok_le
  · cpa_bind_u
    · cpa_ret; exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair ht
        (liftReE_pair hγ (liftReE_pair hσ hr))))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
    · cpa_caseOpt_u
      · cka_et hOp
      · cpa_bind_u
        · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp
          exact ⟨trivial, ⟨⟨trivial, hTH0⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial, trivial⟩⟩
        · cpa_caseOpt_u
          · cka_et hOp
          · cka_ss_none
          · cpa_ite_u
            · cpa_triv_expr _ ckaOpP hOp; exact ⟨trivial, hTH⟩
            · cpa_bind_u
              · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp; exact ⟨trivial, trivial⟩
              · cpa_caseOpt_u
                · cka_et hOp
                · cka_ss_none
                · cka_ss_some hw64 hOp
                    (Expr.op (O := OO_c idOf B0) CKAOp.prngUp
                      (Expr.v4.snd.snd.snd.snd.fst.pair Expr.v2.snd)).snd
            · cka_ss_some hw64 hOp
                (Expr.op (O := OO_c idOf B0) CKAOp.prngUp
                  (Expr.v2.snd.snd.snd.snd.fst.pair Expr.v0.snd)).snd
      · cpa_bind_u
        · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp
          exact ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
        · cka_ss_some hw64 hOp
            (Expr.op (O := OO_c idOf B0) CKAOp.prngUp
              (Expr.v2.snd.snd.snd.snd.fst.pair
                (Expr.op (O := OO_c idOf B0) CKAOp.ckaSend (Expr.v1.pair Expr.v0)).snd.snd)).snd
  · dsimp only [cpaCompBud, cpaExprBud, ckaOpB, ckaQryB, leN,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; omega

private theorem ckaStartSendUC_sessOK_triv (idOf : Party → IdentityKey) (B0 Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hTH : Fits w (mo.tH + Δcka)) (hTH0 : Fits w mo.tH) (htStar : Fits w mo.tStar)
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI Bs BqCh BqS BqSB BqR BqCr : ℕ}
    (hOp : ∀ o, ckaOpP o → CSOK (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ _ => True) (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI o))
    (hSmp : ∀ s, ckaSmpP s → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).sampMacro s))
      (fun _ _ => True) Bs)
    (hQry : ∀ g, True → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) (ckaQryB BqCh BqS BqSB BqR BqCr g))
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaUHsTy)
    (ctxE : Expr (OO_c idOf B0) Γ (cGsTy ckaVpTy)) (pE : Expr (OO_c idOf B0) Γ .bool)
    (tE : Expr (OO_c idOf B0) Γ .nat) (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ)))
    (σE : Expr (OO_c idOf B0) Γ (.base .sig)) (rE : Expr (OO_c idOf B0) Γ (.opt (.base .ccoins)))
    {P : EnvC Γ → Prop} (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0)
    (hp : CSOK P (cE_u idOf B0 pE) (fun _ _ => True) 0) (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0)
    (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0) (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0)
    (hr : CSOK P (cE_u idOf B0 rE) (fun _ _ => True) 0) :
    CSOK P (cC_u idOf B0 (ckaStartSendUC Δcka mo hE ctxE pE tE γvE σE rE))
      (fun _ y => startSendAnsPost ckaSsInitPost y.1)
      (max (max (max BqCh BqS) BqSB + (Bs + BprngUp + BqCr + BprngUp))
        (Bs + (Bs + (BckaSend + BprngUp) + (6 * BckaSend + BprngUp)))) := by
  dsimp only [ckaStartSendUC]; apply cka_sok_le
  · cpa_bind_u
    · cpa_ret; exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair ht
        (liftReE_pair hγ (liftReE_pair hσ hr))))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
    · cpa_caseOpt_u
      · cka_et hOp
      · cpa_bind_u
        · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp
          exact ⟨trivial, ⟨⟨trivial, hTH0⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial, trivial⟩⟩
        · cpa_caseOpt_u
          · cka_et hOp
          · cka_ss_none
          · cpa_bind_u
            · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp
              exact ⟨⟨trivial, htStar⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩
            · cpa_ite_u
              · cpa_triv_expr _ ckaOpP hOp; exact ⟨trivial, hTH⟩
              · cpa_bind_u
                · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp; exact ⟨trivial, trivial⟩
                · cpa_caseOpt_u
                  · cka_et hOp
                  · cka_ss_none
                  · cka_ss_some hw64 hOp Expr.v2.fst
              · cka_ss_some hw64 hOp Expr.v0.fst
      · cpa_bind_u
        · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp
          exact ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
        · cpa_bind_u
          · cpa_triv_comp _ _ _ ckaOpP (fun _ => True) ckaSmpP hOp hQry hSmp
            exact ⟨⟨trivial, htStar⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
              ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩
          · cka_ss_some hw64 hOp Expr.v0.fst
  · dsimp only [cpaCompBud, cpaExprBud, ckaOpB, ckaQryB, leN,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; omega

local macro "cka_noop_none_arm" : tactic => `(tactic|
  (cpa_ret; cpa_noOp
   · intro _ _ _; exact ⟨trivial, trivial⟩
   · intro ρ _ _; repeat rcases ρ with _ | ⟨_, ρ⟩; intro _ h; cases h))

private theorem hooksCKAUC_commit_sessOK (idOf : Party → IdentityKey) (B0 B Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hTH : Fits w (mo.tH + Δcka))
    {BqR BqCr : ℕ} (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR)
    (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaUHsTy)
    (ctxE : Expr (OO_c idOf B0) Γ (cGsTy ckaVpTy)) (pE : Expr (OO_c idOf B0) Γ .bool)
    (oldE newE : Expr (OO_c idOf B0) Γ ckaVpTy) {P : EnvC Γ → Prop} {Qnew}
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (hp : CSOK P (cE_u idOf B0 pE) (fun _ _ => True) 0)
    (hold : CSOK P (cE_u idOf B0 oldE) (fun _ _ => True) 0) (hnew : CSOK P (cE_u idOf B0 newE) Qnew 0) :
    CSOK P (cC_u idOf B0 ((hooksCKAUC B Δcka mo).commit hE ctxE pE oldE newE))
      (fun ρ y => ∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0) (BqR + BqCr) := by
  have hQry : ∀ g, g = .receive ∨ g = .corr → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) (ckaQryB 0 0 0 BqR BqCr g) := by
    rintro g (rfl | rfl)
    · exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] .receive 512 0 le_rfl hWR).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
    · exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] .corr 512 0 le_rfl hWCr).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  dsimp only [hooksCKAUC]; apply cka_sok_le
  · cpa_bind_a (fun ρ v => Qnew ρ v.2.2.2)
    · cpa_ret; exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair hold hnew))).conseq (fun _ h => h) (fun _ _ _ h => h.2.2.2) le_rfl
    · cpa_ite_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
      · cpa_bind_u
        · cpa_triv_comp (fun _ => 0) (ckaQryB 0 0 0 BqR BqCr) (fun _ => 0) (fun _ => False) (fun g => g = .receive ∨ g = .corr) (fun _ => False) (fun _ h => False.elim h) hQry (fun _ h => False.elim h); exact ⟨Or.inl rfl, trivial⟩
        · cpa_caseOpt_u
          · exact (liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · cka_noop_none_arm
          · cpa_ite_u
            · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); exact ⟨trivial, hTH⟩
            · cpa_bind_u
              · cpa_triv_comp (fun _ => 0) (ckaQryB 0 0 0 BqR BqCr) (fun _ => 0) (fun _ => False) (fun g => g = .receive ∨ g = .corr) (fun _ => False) (fun _ h => False.elim h) hQry (fun _ h => False.elim h); exact ⟨Or.inr rfl, trivial⟩
              · cpa_caseOpt_u
                · exact (liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                · cka_noop_none_arm
                · cpa_ret; cpa_noOp
                  · intro _ _ _; simp [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v4, compilePureAuxExpr, exprFitsW]
                  · intro ρ hP _ v hv; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, _⟩⟩⟩⟩⟩; cases Option.some.inj hv; exact ⟨new0, hP.1.1.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · cpa_ret; cpa_noOp
              · intro _ _ _; exact ⟨trivial, trivial⟩
              · intro ρ hP _ v hv; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, _⟩⟩⟩; cases Option.some.inj hv; exact ⟨new0, hP.1.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cpa_ret; cpa_noOp
        · intro _ _ _; exact ⟨trivial, trivial⟩
        · intro ρ hP _ v hv; rcases ρ with _ | ⟨⟨_, _, _, new0⟩, _⟩; cases Option.some.inj hv; exact ⟨new0, hP.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [cpaCompBud, cpaExprBud, ckaQryB, vpTcurNat, vpTcur, CryptoGames.SM.isSomeE, vpΓ, leN, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; omega

private theorem hooksCKAUC_reveal_sessOK (idOf : Party → IdentityKey) (B0 B Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {BqCr : ℕ} (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaUHsTy)
    (ctxE : Expr (OO_c idOf B0) Γ (cGsTy ckaVpTy)) (pE : Expr (OO_c idOf B0) Γ .bool)
    (vpE : Expr (OO_c idOf B0) Γ ckaVpTy) {P : EnvC Γ → Prop} {Qvp}
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0)
    (hp : CSOK P (cE_u idOf B0 pE) (fun _ _ => True) 0) (hvp : CSOK P (cE_u idOf B0 vpE) Qvp 0) :
    CSOK P (cC_u idOf B0 ((hooksCKAUC B Δcka mo).reveal hE ctxE pE vpE))
      (fun ρ y => ∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) BqCr := by
  have hQCr : ∀ g, g = .corr → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) BqCr := by
    rintro _ rfl
    exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWCr).conseq
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  dsimp only [hooksCKAUC]; apply cka_sok_le
  · cpa_bind_a (fun ρ v => Qvp ρ v.2.2)
    · cpa_ret; exact (liftReE_pair hh (liftReE_pair hp hvp)).conseq (fun _ h => h) (fun _ _ _ h => h.2.2) le_rfl
    · cpa_caseOpt_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); trivial
      · cpa_bind_u
        · cpa_triv_comp (fun _ => 0) (fun _ => BqCr) (fun _ => 0) (fun _ => False) (· = .corr) (fun _ => False) (fun _ h => False.elim h) hQCr (fun _ h => False.elim h); exact ⟨rfl, trivial⟩
        · cpa_caseOpt_u
          · exact (liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · cka_noop_none_arm
          · cpa_ret; cpa_noOp
            · intro _ _ _; simp [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v2, compilePureAuxExpr, exprFitsW]
            · intro ρ hP _ ps hps; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, vp0⟩, _⟩⟩⟩; cases Option.some.inj hps; exact ⟨vp0, hP.1.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cpa_ret; cpa_noOp
        · intro _ _ _; simp [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, exprFitsW]
        · intro ρ hP _ ps hps; rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, vp0⟩, _⟩⟩; cases Option.some.inj hps; exact ⟨vp0, hP.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [cpaCompBud, cpaExprBud, vpΓ, Expr.v0, Expr.v1, Expr.v2]; omega

private theorem initCKAEStateC_esInv_sessOK_triv (idOf : Party → IdentityKey) (B0 qep' : ℕ)
    (hw64 : 64 ≤ w) (mo : Mode)
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI Bs : ℕ}
    (hOp : ∀ o, ckaOpP o → CSOK (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ _ => True) (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI o))
    (hSmp : ∀ s, ckaSmpP s → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).sampMacro s))
      (fun _ _ => True) Bs)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (bE : Expr (OO_c idOf B0) Γ .bool) {P : EnvC Γ → Prop}
    {Bb : ℕ} (hb : CSOK P (cE_u idOf B0 bE) (fun _ _ => True) Bb) :
    CSOK P (cC_u idOf B0 (initCKAEStateC mo bE))
      (fun _ es => EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig)
        (ssvT := .base .ss) (rsvT := .base .rs) (hsT := ckaHsTy)
        (fun _ _ => True) (fun _ _ => True) fig8SsvOK fig8RsvOK fig8RsvCost (fun _ _ => True)
        0 maxForwardJumps qep' 0 (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0 es)
      (Bb + (2 * Bs + (BinitA + BinitB) + 6 * (BprngInit + BlamI + BprngUp))) := by
  have h0 : Fits w 0 := fits_small_of_hw64 hw64 (by decide)
  have hNoQ : ∀ g : CKATag, False → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) 0 := fun _ h => False.elim h
  dsimp only [initCKAEStateC]; apply cka_sok_le
  · cpa_bind_u
    · cpa_ret; exact hb
    · cpa_bind_u
      · cpa_triv_comp _ (fun _ => 0) (fun _ => Bs) ckaOpP (fun _ => False) ckaSmpP hOp hNoQ hSmp
        exact ⟨trivial, trivial⟩
      · cpa_bind_u
        · cpa_triv_comp _ (fun _ => 0) (fun _ => Bs) ckaOpP (fun _ => False) ckaSmpP hOp hNoQ hSmp
          exact ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩, ⟨trivial, trivial⟩⟩
        · cpa_ret
          let Γp : List (Ty (ckaSrcSig ℓ Pt)) :=
            (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ
          let eOut := Expr.op (O := OO_c idOf B0) (Γ := Γp) CKAOp.prngUp
            (.pair (Expr.op (O := OO_c idOf B0) CKAOp.prngInit (.var (.succ .zero)))
              (Expr.op (O := OO_c idOf B0) CKAOp.lamI .unit))
          let P3 : EnvC Γp → Prop := fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True
          have hOut := cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) _ ckaOpP hOp eOut P3
            ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
          have hSS := liftReE_ckaOp_triv .fsInitSender (fsInitSendExpr_ok hw64 _) (a := .snd eOut)
            ((liftReE_snd hOut).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          have hRS := liftReE_ckaOp_triv .fsInitReceiver (fsInitRecvExpr_ok hw64 _) (a := .snd eOut)
            ((liftReE_snd hOut).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          let vpOK0 := VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig)
            (ssvT := .base .ss) (rsvT := .base .rs) (fun _ _ => True) (fun _ _ => True)
            fig8SsvOK fig8RsvOK fig8RsvCost 0 maxForwardJumps 512 0
          have hMk : CSOK (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True)
              (cE_u idOf B0 (CryptoGames.SM.Engine.mkPartiesE (.fst (.var .zero)) (.snd (.var .zero)) (.fst eOut)
                (Expr.op (O := OO_c idOf B0) CKAOp.fsInitSender (.snd eOut))
                (Expr.op (O := OO_c idOf B0) CKAOp.fsInitReceiver (.snd eOut))))
              (fun _ (p : CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ×
                CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs)) => vpOK0 p.1 ∧ vpOK0 p.2)
              (3 * (BprngInit + BlamI + BprngUp)) := by
            dsimp only [CryptoGames.SM.Engine.mkPartiesE]; apply cka_sok_le
            · apply liftReE_letE ((liftReE_pair (liftReE_fst (liftReE_var _ _))
                (liftReE_pair (liftReE_snd (liftReE_var _ _))
                  (liftReE_pair (liftReE_fst hOut) (liftReE_pair hSS hRS)))).conseq
                (fun _ h => h) (fun _ _ _ hy => And.intro hy.2.2.2.1 hy.2.2.2.2) le_rfl)
              apply liftReE_of_hasNoOps; · exact compilePureAuxExpr_hasNoOps (MB_c idOf B0) _ rfl
              · intro _ _ _; simp [vpMk, compilePureAuxExpr, exprFitsW, Expr.v0, h0]
              · intro ρ hp _; rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, _⟩
                obtain ⟨hss0, hrs0, hrsSk⟩ := hp.2; simp only [Fig8LiftSOK.envHd_cons] at hss0 hrs0 hrsSk
                change vpOK0 (false, σ, none, (fun j => if j = 0 then some rsA else none), γA, none, 0) ∧
                  vpOK0 (true, σ, some ssB, (fun _ => none), γB, none, 0)
                dsimp only [vpOK0, VpInv, fig8SsvOK, fig8RsvOK, fig8RsvCost]
                refine ⟨⟨le_rfl, trivial, fun j hj => by simp [Nat.ne_of_gt hj], trivial, trivial,
                  (fun _ h => by cases h),
                  (fun j hj rs hget => by have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simp at hget; subst hget; simp [hrs0]),
                  by dsimp only [vrCostSum, fig8RsvCost, List.range, List.range.loop, List.map, List.sum]; simp [hrsSk]⟩,
                  ⟨le_rfl, trivial, fun _ _ => rfl, trivial, trivial,
                    (fun ss hget => by injection hget with hget; subst hget; exact Nat.le_of_eq hss0),
                    (fun _ _ _ h => by cases h),
                    by dsimp only [vrCostSum, List.range, List.range.loop, List.map, List.sum]; simp⟩⟩
            · dsimp only [eOut, cpaExprBud, ckaOpB]; omega
          apply SessOK.conseq (hP := fun _ h => h)
          · apply liftReE_pair
            · apply liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk))
              apply liftReE_of_hasNoOps (Q := fun ρ y =>
                y = (envHd (envTl (envTl ρ)), false, (0, 0), (0, 0), none, [], [],
                  ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))
              · exact compilePureAuxExpr_hasNoOps (MB_c idOf B0) _ rfl
              · intro _ _ _; simp [compilePureAuxExpr, exprFitsW, Expr.v2, h0]
              · intro ρ _ _; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl
            · apply liftReE_of_hasNoOps (Q := fun _ _ => True)
              · exact compilePureAuxExpr_hasNoOps (MB_c idOf B0) _ rfl
              · intro _ _ _; dsimp only [compilePureAuxExpr, exprFitsW]; exact ⟨trivial, trivial⟩
              · intro _ _ _; trivial
          · rintro _ ⟨⟨⟨p1, p2⟩, rest⟩, _, _⟩ _ ⟨⟨⟨⟨_, hp1, hp1Eq⟩, ⟨_, hp2, hp2Eq⟩⟩, hrest⟩, _⟩
            dsimp only at hp1Eq hp2Eq hrest; rw [hp1Eq, hp2Eq, hrest]
            exact ⟨⟨hp1.1, hp2.2, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl,
              (fun _ h => by cases h), le_rfl, (fun _ h => by cases h), le_rfl,
              (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩), le_rfl, (fun _ h => by cases h),
              le_rfl, (fun _ h => by cases h)⟩, trivial⟩
          · exact le_rfl
  · dsimp only [cpaCompBud, cpaExprBud, ckaOpB, Expr.v0]; omega

private theorem redCKAAuthBucketProg_finish_sessOK {B0 L B Δcka qep maxSkip : ℕ}
    (idOf : Party → IdentityKey) (tL : Option ℕ) (hw64 : 64 ≤ w) (hL : Fits w L)
    (hΔ : Fits w (2 + Δcka)) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + Δcka)))
    (P : EnvC [ckaBucketEsTy, .bool] → Prop) :
    let R : CostedReduction (OO_c idOf B0) (ckaSrcIface ℓ Pt) _ _ .unit .unit .bool .bool :=
      redCKAAuthBucketProg L B Δcka qep maxSkip tL
    CSOK P (cC_u idOf B0 R.finish) (fun _ _ => True) 0 := by
  intro R; dsimp only [R, redCKAAuthBucketProg]; apply cka_sok_le
  · cpa_bind_u
    · cpa_ret; cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); exact ⟨trivial, trivial⟩
    · cpa_caseOpt_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); trivial
      · cpa_ret; exact (liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      · cpa_ret
        exact (liftReE_and (liftReE_and
          (liftReE_not (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_var _ _)))))
          (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_fst (liftReE_var _ _)))))))
          (cAuthOKE_sessOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
            (Γ := [.nat, ckaBucketEsTy, ckaBucketEsTy, .bool]) (MB_c idOf B0) hw64 L (2 + Δcka)
            hL hΔ tL htL (.var .zero) (esG (.fst (.var (.succ .zero)))) (by trivial) (by trivial) _
            (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => by simp only [esG, compilePureAuxExpr, exprFitsW]))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  · dsimp only [cpaExprBud, Expr.v0, Expr.v1]; omega

private theorem privOutC_finish_sessOK {B0 L Δ : ℕ} {hsT : Ty (ckaSrcSig ℓ Pt)}
    (idOf : Party → IdentityKey) (π : Policy) (hL : Fits w L) (hΔ : Fits w Δ)
    (htStar : Fits w π.tStar) (htL : ∀ l, π.tL = some l → Fits w l ∧ Fits w (l + Δ))
    {BsBit : ℕ} (hBit : Wd.s UniformSamplerTag.bool () ≤ BsBit)
    (P : EnvC [esTy ckaVpTy hsT, .bool] → Prop) :
    CSOK P (cC_u idOf B0 (privOutC L Δ π
      (fun {_} => Comp.sample (O := OO_c idOf B0) (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit)
      (cGsB (esG (.var .zero))) (.var (.succ .zero)) (.var .zero))) (fun _ _ => True) BsBit := by
  let Mb := mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
    (MB_c idOf B0).sampMacro (MB_c idOf B0).queryMacro
  have hDraw : CSOK P (cC_u idOf B0 (Comp.sample (O := OO_c idOf B0) (I := ckaSrcIface ℓ Pt)
      (Γ := [esTy ckaVpTy hsT, .bool]) .bit .unit)) (fun _ _ => True) BsBit := by
    dsimp only [compilePureAuxComp, Computational.Proofs.ReductionDsl.MacroLift.callMacroAux,
      ckaPureAuxBundle, Computational.Proofs.SessionCostedFig8.Bundles.ckaSampMacro,
      Comp.renameM, Expr.renameM]
    exact (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (Bc := 0) (Bk := BsBit)
      (by rw [liftReC_ret_eq]; exact (liftReE_unit P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (liftReC_sample_bool_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (fun _ _ => hBit))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BsBit).le
  exact (Fig8CkaEngineSOK.privOutC_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
    (sMac := (MB_c idOf B0).sampMacro) (qMac := (MB_c idOf B0).queryMacro)
    (vpT := ckaVpTy) (hsT := hsT) L Δ π
    (fun {_} => Comp.sample (O := OO_c idOf B0) (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit)
    hL hΔ htStar (fun l hl => (htL l hl).2) (Γ := [esTy ckaVpTy hsT, .bool]) (P := P)
    (Bb := 0) (Bb' := 0) (Bes := 0) (Bdraw := BsBit)
    (liftReE_cpa_noOp Mb (cGsB (esG (.var .zero))) rfl (fun _ _ _ => by simp [cGsB, esG, compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    (liftReE_cpa_noOp Mb (.var (.succ .zero)) rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    (liftReE_cpa_noOp Mb (.var .zero) rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    hDraw).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end CkaHooksTriv

/-! ## §2. Concrete CKA Regime Packages (`#42`, `#43`, `#44`) -/

section CorePackages

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
local instance : Inhabited Pt := ⟨0⟩

private def ckaStepBudget (ℓ n q : ℕ) : ℕ := 489 * n + 200000 * ℓ + 2 ^ 38 * (q + 2)
private theorem ckaStepBudget_le_fig8XS (ℓ n q : ℕ) : ckaStepBudget ℓ n q ≤ fig8XS ℓ n q := by
  dsimp only [ckaStepBudget, fig8XS]; omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ckaMono (hsT : Ty (Fig8CkaSig ℓ Pt)) :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig)
      (ssvT := .base .ss) (rsvT := .base .rs) (hsT := hsT)
      (fun _ _ => True) (fun _ _ => True) fig8SsvOK fig8RsvOK (fun _ _ => True) where
  γ_mono _ _ h := h; sv_mono _ _ h := h
  ssv_mono hk _ h := h.trans hk; rsv_mono hk _ h := h.trans (Nat.mul_le_mul_right _ hk)
  hs_mono _ _ h := h

@[reducible] private def ckaVpInv (ke : ℕ) :=
  VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig)
    (ssvT := .base .ss) (rsvT := .base .rs)
    (fun _ _ => True) (fun _ _ => True) fig8SsvOK fig8RsvOK fig8RsvCost 0 maxForwardJumps 512 ke

@[reducible] private def ckaEsInv (hsT : Ty (Fig8CkaSig ℓ Pt)) (qep' ke B0 : ℕ) :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig)
    (ssvT := .base .ss) (rsvT := .base .rs) (hsT := hsT)
    (fun _ _ => True) (fun _ _ => True) fig8SsvOK fig8RsvOK fig8RsvCost (fun _ _ => True)
    0 maxForwardJumps qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0

private abbrev ckaMB (idOf : Party → IdentityKey) (B0 : ℕ) :=
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (W := CkaG Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt)
    (I₁ := ckaSrcIface ℓ Pt)
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro

private noncomputable def ckaW (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam)) :
    SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) :=
  (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
    (ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).W

private noncomputable def ckaQB (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam)) :
    OuterDFPrngOps.PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (pos_of_ramWordWindow hWin) (ckaW hWin hfin) :=
  primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hfin
    (fun p => (hPt p).trans (by decide))

private theorem ckaQB_eqs (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam)) :
    let qb := ckaQB (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hWin hPt hfin
    (qb.qPtBase = 3089048 + w ∧ qb.qPtLam = 3089048 + w ∧ qb.qPtDh = 3189048 + w ∧
      qb.qExtractPrf = 3189048 + w ∧ qb.qRootExpand = 3114048 + w ∧ qb.qPtEq = 3239048 + w) ∧
    (qb.qPtEnc = 3164048 + w ∧ qb.qHmac1 = 3114048 + w ∧ qb.qDerive = 3144048 + w ∧
      qb.qAesEnc = 54812 * ℓ + 49234768 + w ∧ qb.qSigEncBase = 54036 * ℓ + 49314768 + w ∧
      qb.qSigEncSlope = 873 ∧ qb.qMacBase = 3164048 + w ∧ qb.qMacSlope = 873 ∧
      qb.qAesDecBase = 54036 * ℓ + 49234768 + w ∧ qb.qAesDecSlope = 873) := by
  dsimp only [ckaQB, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, rfl⟩⟩ <;> omega

private theorem cka_hfin (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) :
    GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam) :=
  cka_gsuppFiniteAll_opCap (capMax := 18 * ℓ + 2 ^ 23) hLawfulPt (sessOpAnsCap_le_primCap ℓ)
    (by dsimp only [ckaPrngAnsCap]; omega) (sessReSampFn _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem cka_chal_q_le (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam)) :
    let Wd := ckaW hWin hfin
    (∀ x, Wd.q (.inr (.inr .chall)) x ≤ 46000000) ∧ (∀ x, Wd.q (.inr (.inr .send)) x ≤ 46000000) ∧
    (∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ 46000000) ∧ (∀ x, Wd.q (.inr (.inr .receive)) x ≤ 5000000) ∧
    (∀ x, Wd.q (.inr (.inr .corr)) x ≤ 50000000) := by
  have hw192 := hWin.2
  have h := fun t x => ckaSessQueryCode_opCap_chal_le (ℓ := ℓ) (Pt := Pt)
    (capOp := sessOpAnsCap ℓ) (capChal := ckaPrngAnsCap)
    C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin) t x
  refine ⟨fun x => (h .chall x).trans ?_, fun x => (h .send x).trans ?_,
    fun x => (h .sendBad x).trans ?_, fun x => (h .receive x).trans ?_,
    fun x => (h .corr x).trans ?_⟩ <;> (dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)

private theorem ckaW_eq (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam)) :
    ckaW (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hfin =
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).W := rfl

attribute [local irreducible] ckaW ckaQB

private theorem cka_step_arith_le {ke : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hke : ke < q) :
    let Bsend := ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)
    let Brecv := ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n)
    let Btr := 110000000 + max (50000 + 10000 + 10000) Bsend
    let Bdl := ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 + Brecv + 55000000 +
      (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))
    let Bij := ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 + Brecv + 55000000
    max Btr (max Btr (max Bdl (max Bij 50000000))) ≤ ckaStepBudget ℓ n q := by
  have hmcap : fig8MCap ℓ ≤ 4 * ℓ + 116509 := by dsimp only [fig8MCap, sessSendMaxF8]; omega
  have hSend : ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ) ≤ 119000 * ℓ + 324000000 := by
    dsimp only [ckaBfsSendOpCap]; omega
  have hRecv : ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n) ≤ 489 * n + 64000 * ℓ + 158100000000 :=
    ckaBfsRecvOpCap_le_of_queryMaxF8 hw64 (Nat.mul_div_le (sessQueryMaxF8 ℓ n) 9)
  have hkeq : ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) ≤ q * 48000000 :=
    Nat.mul_le_mul (le_of_lt hke) (by omega)
  have h238 : (2 : ℕ) ^ 38 = 274877906944 := by decide
  dsimp only [ckaStepBudget]; rw [h238]
  have h1 : 110000000 + max (50000 + 10000 + 10000) (ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)) ≤
      489 * n + 200000 * ℓ + 274877906944 * (q + 2) := by
    have : max (50000 + 10000 + 10000) (ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)) ≤
        119000 * ℓ + 324000000 := max_le (by omega) hSend
    nlinarith
  have h2 : ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 +
      ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n) + 55000000 +
      (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)) ≤
      489 * n + 200000 * ℓ + 274877906944 * (q + 2) := by nlinarith
  have h3 : ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 +
      ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n) + 55000000 ≤
      489 * n + 200000 * ℓ + 274877906944 * (q + 2) := by nlinarith
  exact max_le h1 (max_le h1 (max_le h2 (max_le h3 (by nlinarith))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem vpInv_of_sameShape {ke : ℕ}
    {v v0 : CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs)}
    (hv0 : ckaVpInv (ke + 1) v0) (hsh : vpSameShape (ℓ := ℓ) (Pt := Pt) v v0) :
    ckaVpInv (ke + 1) v := by
  rcases hsh with ⟨_, _, hvs, hvr, hcur, htc⟩
  dsimp only [ckaVpInv, VpInv] at hv0 ⊢; rw [htc, hvs, hvr, hcur]
  exact ⟨hv0.1, hv0.2.1, hv0.2.2.1, trivial, hv0.2.2.2.2.1, hv0.2.2.2.2.2.1,
    hv0.2.2.2.2.2.2.1, hv0.2.2.2.2.2.2.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem fig8PsOK_of_sameShape {ke : ℕ} (hke : ke < q) {ps : CPS ℓ Pt}
    {vp : CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs)}
    (hvp : ckaVpInv ke vp) (hsh : psSameShapeAsVp (ℓ := ℓ) (Pt := Pt) ps vp) :
    fig8PsOK q ps := by
  rcases hsh with ⟨_, _, _, hvr, _, htc⟩
  dsimp only [ckaVpInv, VpInv] at hvp; dsimp only [fig8PsOK]; rw [htc, hvr]
  have h1 := hvp.2.2.2.2.2.2.2; have hmf : maxForwardJumps = 25000 := rfl; rw [hmf] at h1
  exact ⟨hvp.1.trans (le_of_lt hke), hvp.2.2.1, by nlinarith⟩

private theorem cka_mode_fits (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' : ℕ} (hqep' : qep' ≤ q + 5) (auth : Bool) (i : ℕ) (hi : i ≤ qep' + 1)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (if auth then qep' + 1 else i)) :
    let mo : Mode := ⟨auth, tL, i⟩
    (∀ l, tL = some l → l + 3 ≤ qep' + 3) ∧ (∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) ∧
    Fits w mo.tH ∧ Fits w (mo.tH + 1) ∧ Fits w mo.tStar := by
  intro mo
  have htlBnd : ∀ l, tL = some l → l + 3 ≤ qep' + 3 := fun l hl => by
    have h := admissible_some_le (hl ▸ htL); cases auth <;> simp at h <;> omega
  have h10 : 10 ≤ 2 ^ 50 := by decide
  refine ⟨htlBnd, fun l hl => by have := htlBnd l hl; exact ⟨fits_of_le_pow50_q hWin.1 hW (by nlinarith),
    fits_of_le_pow50_q hWin.1 hW (by nlinarith)⟩, fits_of_le_pow50_q hWin.1 hW ?_,
    fits_of_le_pow50_q hWin.1 hW ?_, fits_of_le_pow50_q hWin.1 hW (by dsimp only [mo]; nlinarith)⟩
  · dsimp only [mo, Mode.tH, healEpoch]; cases htl : tL with
    | none => simp | some l => have := htlBnd l htl; simp only; nlinarith
  · dsimp only [mo, Mode.tH, healEpoch]; cases htl : tL with
    | none => simp only; nlinarith | some l => have := htlBnd l htl; simp only; nlinarith

private abbrev ckaReAns (hWin : RAMWordWindow w) :
    AnsPred (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin))) :=
  ckaCertAns C K Dh encPt encT decT lam

section ConcreteCtx

variable (hWin : RAMWordWindow w)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hfin : GsuppFiniteAll (reSampI
    (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam))
  (idOf : Party → IdentityKey)

include hWin hPt hfin idOf

local notation "B0_c" => fig8Bmax q
local notation "hw0_c" => pos_of_ramWordWindow hWin
local notation "A_c" => ckaReAns (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) hWin
local notation "W_c" => ckaW hWin hfin
local notation "SOK_c" => SessOK w (aEnc ℓ Pt) A_c W_c
local notation "MB_k" => ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0_c
local notation "OO_k" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c
local notation "MB_u" => ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0_c ($ᵗ (BitVec 256))
local notation "cE_k" => cpaE (W := CkaG Pt) (K := K) (decT := decT) (I := ckaTargetIface ℓ Pt) (hw0 := hw0_c) MB_k
local notation "cC_k" => cpaC (W := CkaG Pt) (K := K) (decT := decT) (I := ckaTargetIface ℓ Pt) (hw0 := hw0_c) MB_k
local notation:max "cE_u" e:max => liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0_c (compilePureAuxExpr MB_u e)
local notation:max "cC_u" c:max => liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0_c (compilePureAuxComp MB_u c)
local notation "E_c" => Expr OO_k
local notation "Env_c" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)

local macro "ckaHk " f:ident : term =>
  `($f (ℓ := ℓ) (w := w) (Pt := Pt) (W := CkaG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0_c) (I := ckaTargetIface ℓ Pt)
    (hw0 := hw0_c) (A := A_c) (Wd := W_c) (I₁ := ckaSrcIface ℓ Pt) (sMac := (MB_k).sampMacro)
    (qMac := (MB_k).queryMacro) (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss)
    (rsvT := .base .rs) (γOK := fun _ _ => True) (svOK := fun _ _ => True) (ssvOK := fig8SsvOK)
    (rsvOK := fig8RsvOK) (rsvCost := fig8RsvCost) (hsOK := fun _ _ => True) (rsvInit := 0)
    (rsvStep := maxForwardJumps))

private theorem ckaOpAll_triv : ∀ o, ckaOpP o → SOK_c (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0_c ((MB_k).opMacro o))
    (fun _ _ => True) (ckaOpB 6360000 0 9500000 3200000 0 6350000 3250000 3100000 o) := by
  have hOps := ckaNonFsOps_ok_of_primQB (A := A_c) hWin.1 hWin.2 hPt
    (ckaQB hWin hPt hfin) (ckaQB_eqs hWin hPt hfin).1 idOf B0_c
  intro o ho; cases o with
  | ckaInitA => exact hOps.1 _ | ckaInitB => exact ckaInitBExpr_ok _
  | ckaSend => exact hOps.2.1 _ | ckaReceive => exact hOps.2.2.1 _
  | prngInit => exact prngInitExpr_ok _ | prngUp => exact hOps.2.2.2.1 _
  | eqT => exact hOps.2.2.2.2.2.1 _ | lamI => exact hOps.2.2.2.2.1 _
  | _ => exact False.elim ho

private theorem cka_fsSend_cb {hsT : Ty (Fig8CkaSig ℓ Pt)} {qep' ke : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hke : ke < q)
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT}
    (hEq : ∀ {Γ'} hE ctxE pE tE ssE hdrE mE pairE,
      hk.fsSend (Γ' := Γ') hE ctxE pE tE ssE hdrE mE pairE =
        .ret (.pair (.some (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c)
          CKAOp.fsSend (.pair ssE (.pair hdrE mE)))) hE)) :
    ∀ {pairOK}, (ckaHk FsSendSpec) hk qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c
      (ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)) (fun _ => True) fig8MsgOK pairOK fig8CtOK := by
  intro pairOK Γh Ph hE ctxE pE tE ssE hdrE mE pairE hh _ _ _ hss hhdr hm _; rw [hEq]
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have heq := (ckaQB_eqs (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hWin hPt hfin).2
  have hraw := fig8RawCap_eq ℓ; have hw192 := hWin.2
  have hFsS := fsSendExpr_fits_of_head (A := A_c) hWin.1 hWin.2 (fig8RawCap ℓ) (fig8MCap ℓ) (fig8MCap ℓ)
    (ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ))
    (primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0_c)
    (ckaQB hWin hPt hfin) hio.2.2.1 (by
      rcases heq with ⟨hpt, hhmac, hder, haenc, hsbase, hsslope, _⟩
      rw [hpt, hhmac, hder, haenc, hsbase, hsslope]; dsimp only [ckaBfsSendOpCap]; omega)
  dsimp only [cpaC, compilePureAuxComp]; rw [liftReC_ret_eq]
  have hOp := liftReE_compilePureAuxExpr_op (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) MB_k .fsSend
    (.pair ssE (.pair hdrE mE)) (liftReE_pair hss (liftReE_pair hhdr hm))
    (OpPre := fun x _ => fig8FsSendPre ℓ w x) (OpPost := fun x _ y => fig8FsSendPost ℓ x y)
    (Q := fun _ y => fig8SsvOK (ke + 1) y.1 ∧ fig8CtOK y.2) hFsS
    (fun _ _ _ h => fig8FsSendPre_of hWin hW (le_of_lt hke) h.1 h.2.1 h.2.2)
    (fun _ _ _ _ hqa hy => fig8FsSendPost_to hqa.1 hy)
  exact (liftReE_pair (liftReE_some hOp) hh).conseq (fun _ h => h)
    (fun _ _ _ hRes => ⟨trivial, fun _ _ hy => by
      rcases hRes with ⟨⟨_, hPost, hyEq⟩, _⟩; rw [hyEq] at hy; cases Option.some.inj hy; exact hPost⟩) (by omega)

private theorem cka_fsRecv_cb {hsT : Ty (Fig8CkaSig ℓ Pt)} {qep' ke : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hke : ke < q)
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT}
    (hEq : ∀ {Γ'} hE ctxE pE tE rsE hdrE eE recE,
      hk.fsRecv (Γ' := Γ') hE ctxE pE tE rsE hdrE eE recE =
        .ret (.pair (.some (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c)
          (CKAOp.fsReceive B0_c) (.pair rsE (.pair hdrE eE)))) hE)) :
    (ckaHk FsRecvSpec) hk qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 (fig8WLen ℓ n) B0_c
      (ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n)) (fun _ => True) (fig8RrMsgOK q ℓ n)
      (fun _ _ rsv => fig8RsvOK ke rsv) := by
  intro Γh Ph hE ctxE pE tE rsE hdrE eE recE hh _ _ _ hrs hhdr he _; rw [hEq]
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have heq := (ckaQB_eqs (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hWin hPt hfin).2
  have hw192 := hWin.2
  have hFsR := fsRecvExpr_fits_of_head (A := A_c) hWin.1 hWin.2 hℓ B0_c B0_c (fig8WLen ℓ n)
    (ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n)) (ckaQB hWin hPt hfin) hio.2.1 hio.1 hio.2.2.2.1 (by
      rcases heq with ⟨hpt, hhmac, hder, _, _, _, hmacB, hmacS, hadecB, hadecS⟩
      rw [hpt, hhmac, hder, hmacB, hmacS, hadecB, hadecS]; dsimp only [ckaBfsRecvOpCap]; omega)
  have hrsEq := sessOK_liftReE_zero_with_eval (ckaTargetIface ℓ Pt) (fun _ => rfl) hw0_c hfin
    (A := A_c) (Wd := W_c) (fun _ _ => by unfold ckaW; exact Nat.succ_pos _)
    (fun _ _ => by unfold ckaW; exact Nat.succ_pos _) hrs
  dsimp only [cpaC, compilePureAuxComp]; rw [liftReC_ret_eq]
  have hOp := liftReE_compilePureAuxExpr_op (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) MB_k (.fsReceive B0_c)
    (.pair rsE (.pair hdrE eE)) (liftReE_pair hrsEq (liftReE_pair hhdr he))
    (OpPre := fun x _ => fig8FsRecvPre ℓ w n q x) (OpPost := fun x _ y => fig8FsRecvPost ℓ q x y)
    (Q := fun ρ y => ∀ v' idx mOut, y = some (v', idx, mOut) →
      fig8RsvOK (ke + 1) v' ∧
      fig8RsvCost v' ≤ fig8RsvCost ((compilePureAuxExpr MB_k rsE).eval ρ) + maxForwardJumps ∧
      fig8RrMsgOK q ℓ n (idx, mOut)) hFsR
    (fun _ _ _ h => fig8FsRecvPre_of hWin hW (le_of_lt hke) h.1.1 h.2.1 h.2.2)
    (fun _ _ _ _ hqa hy v' idx mOut hEq => by
      have h := fig8FsRecvPost_to hqa.1.1 hqa.2.2 hy hEq
      have hrsEval := hqa.1.2; dsimp only at hrsEval; rw [hrsEval] at h
      exact ⟨h.1, h.2.1, h.2.2⟩)
  exact (liftReE_pair (liftReE_some hOp) hh).conseq (fun _ h => h)
    (fun _ _ _ hRes => ⟨trivial, fun _ _ _ _ hy1 hy2 => by
      rcases hRes with ⟨⟨_, hPost, hyEq⟩, _⟩; rw [hyEq] at hy1; cases Option.some.inj hy1
      exact hPost _ _ _ hy2⟩) (by omega)

omit hPt hfin in
private theorem cka_cE_k_eq {Γ t} (e : E_c Γ t) : cE_k e = cE_u e := rfl

omit hPt hfin in
private theorem cka_cC_k_eq {Γ t} (c : Comp OO_k (ckaSrcIface ℓ Pt) Γ t) :
    cC_k c = cC_u c := rfl

private theorem cka_startSend_cb {hsT : Ty (Fig8CkaSig ℓ Pt)} {qep' ke : ℕ}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT)
    (hCore : ∀ {Γh} {Ph : Env_c Γh → Prop} (hE : E_c Γh hsT) (ctxE : E_c Γh (cGsTy ckaVpTy))
      (pE : E_c Γh .bool) (tE : E_c Γh .nat) (γE : E_c Γh (.opt (.base .γ)))
      (σE : E_c Γh (.base .sig)) (rE : E_c Γh (.opt (.base .ccoins))),
      SOK_c Ph (cE_u hE) (fun _ _ => True) 0 → SOK_c Ph (cE_u pE) (fun _ _ => True) 0 →
      SOK_c Ph (cE_u tE) (fun _ _ => True) 0 → SOK_c Ph (cE_u γE) (fun _ _ => True) 0 →
      SOK_c Ph (cE_u σE) (fun _ _ => True) 0 → SOK_c Ph (cE_u rE) (fun _ _ => True) 0 →
      SOK_c Ph (cC_u (hk.startSend hE ctxE pE tE γE σE rE))
        (fun _ (y : Option _ × _) => startSendAnsPost ckaSsInitPost y.1) 110000000) :
    (ckaHk StartSendSpec) hk qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c 110000000
      (fun _ => True) (fun _ => True) := by
  intro Γh Ph hE ctxE pE tE γE σE rE hh _ hp ht hγ hσ hr
  rw [cka_cC_k_eq hWin idOf]
  rw [cka_cE_k_eq hWin idOf] at hh hp ht hγ hσ hr
  exact (hCore hE ctxE pE tE γE σE rE hh hp (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    hγ hσ hr).conseq (fun _ h => h) (fun _ (y : Option _ × _) _ hpost => ⟨trivial, fun _ T' _ ss hy => by
      rw [hy] at hpost; exact ⟨hPt T', trivial, trivial, by dsimp only [fig8SsvOK]; rw [hpost]; exact Nat.zero_le ke⟩⟩) le_rfl

omit hPt in
private theorem cka_startRecv_cb {hsT : Ty (Fig8CkaSig ℓ Pt)} {qep' ke : ℕ}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT)
    (ansE : ∀ {Γh}, E_c Γh hsT → E_c Γh .nat → E_c Γh (.opt (.base .γ)) →
      E_c Γh (.base .sig) → E_c Γh (.base .t) →
      E_c Γh (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))))
    (hEq : ∀ {Γh} hE ctxE pE tE γE σE tnE,
      hk.startRecv (Γ' := Γh) hE ctxE pE tE γE σE tnE = .ret (.pair (ansE hE tE γE σE tnE) hE))
    (hCore : ∀ {Γh} {Ph : Env_c Γh → Prop} (hE : E_c Γh hsT) (tE : E_c Γh .nat)
      (γE : E_c Γh (.opt (.base .γ))) (σE : E_c Γh (.base .sig)) (tnE : E_c Γh (.base .t)),
      SOK_c Ph (cE_u hE) (fun _ _ => True) 0 → SOK_c Ph (cE_u tE) (fun _ _ => True) 0 →
      SOK_c Ph (cE_u γE) (fun _ _ => True) 0 → SOK_c Ph (cE_u σE) (fun _ _ => True) 0 →
      SOK_c Ph (cE_u tnE) (fun _ _ => True) 0 →
      SOK_c Ph (cE_u (ansE hE tE γE σE tnE)) (fun _ o => startRecvAnsPost ckaRsInitPost o) 25550000) :
    (ckaHk StartRecvSpec) hk qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 B0_c 25550000
      (fun _ => True) := by
  intro Γh Ph hE ctxE pE tE γE σE tnE hh _ _ ht hγ hσ htn; rw [hEq]
  have hh_k := hh
  dsimp only [cpaC, compilePureAuxComp]; rw [liftReC_ret_eq]
  rw [cka_cE_k_eq hWin idOf] at hh ht hγ hσ htn
  have hAns : SOK_c Ph (cE_k (ansE hE tE γE σE tnE)) (fun _ o => startRecvAnsPost ckaRsInitPost o) 25550000 := by
    rw [cka_cE_k_eq hWin idOf]
    exact hCore hE tE γE σE tnE hh (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      hγ hσ (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  exact (liftReE_pair hAns hh_k).conseq (fun _ h => h)
    (fun _ _ _ ⟨hpost, _⟩ => ⟨trivial, fun _ _ _ _ hy1 hy2 => by
      rw [hy1, hy2] at hpost; dsimp only [fig8RsvOK, fig8RsvCost]
      exact ⟨trivial, trivial, by rw [hpost.1]; exact Nat.zero_le _, by simp [hpost.2]⟩⟩) (by omega)

private theorem cka_commit_std_cb {qep' ke : ℕ} (mo : Mode) (hTH : Fits w (mo.tH + 1))
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy)
    (hEq : ∀ {Γh}, hk.commit (Γ' := Γh) = CryptoGames.SM.Construction.ckaCommitC 1 mo) :
    (ckaHk CommitSpec) hk qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c 55000000 := by
  have hcq := cka_chal_q_le hWin hfin
  intro Γh Ph hE ctxE pE oldE newE hh _ hp hold hnew; rw [hEq]
  exact (ckaCommitC_sessOK idOf B0_c 1 mo hWin.1 hPt hTH hcq.2.2.2.1 hcq.2.2.2.2
    hE ctxE pE oldE newE hh hp (hold.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hnew).conseq
    (fun _ h => h) (fun _ _ _ ⟨hv, _⟩ => ⟨trivial, fun new' hn => by
      obtain ⟨v0, hv0, hsh⟩ := hv new' hn; exact vpInv_of_sameShape hv0 hsh⟩) (by omega)

private theorem cka_reveal_std_cb {qep' ke : ℕ} (hke : ke < q) :
    ∀ {Γh} {Ph : Env_c Γh → Prop} (hE : E_c Γh ckaHsTy) (ctxE : E_c Γh (cGsTy ckaVpTy))
      (pE : E_c Γh .bool) (vpE : E_c Γh ckaVpTy),
      SOK_c Ph (cE_k hE) (fun _ _ => True) 0 →
      SOK_c Ph (cE_k ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c gv) 0 →
      SOK_c Ph (cE_k pE) (fun _ _ => True) 0 → SOK_c Ph (cE_k vpE) (fun _ v => ckaVpInv ke v) 0 →
      SOK_c Ph (cC_k (ckaRevealC hE ctxE pE vpE))
        (fun _ (y : Option (CPS ℓ Pt) × _) => True ∧ ∀ st, y.1 = some st → fig8PsOK q st) 50000000 := by
  have hcq := cka_chal_q_le hWin hfin
  intro Γh Ph hE ctxE pE vpE hh _ hp hvp
  exact (ckaRevealC_sessOK idOf B0_c hWin.1 hPt hcq.2.2.2.2 hE ctxE pE vpE hh hp hvp).conseq
    (fun _ h => h) (fun _ _ _ ⟨hps, _⟩ => ⟨trivial, fun st hst => by
      obtain ⟨vp0, hvp0, hsh⟩ := hps st hst; exact fig8PsOK_of_sameShape hke hvp0 hsh⟩) (by omega)

private noncomputable def ckaPrivProg_fig8SimPkg (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' : ℕ} (hqep' : qep' ≤ q + 5) (i : ℕ)
    (hi : i ≤ qep' + 1) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i)
    {hsT : Ty (Fig8CkaSig ℓ Pt)}
    (hooks : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT)
    (initRet : E_c [ckaEsTy, .bool, .unit] (.prod .unit (esTy ckaVpTy hsT)))
    (Rsrc : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (Fig8G Pt ℓ) (fig8CkaCodec ℓ Pt) .unit .unit .bool .bool)
    (hRsrc : Rsrc =
      { σ := esTy ckaVpTy hsT,
        init := .bind (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit)
          (.bind (initCKAEStateC ⟨false, tL, i⟩ (.var .zero)) (.ret initRet)),
        handle := implEC hooks (q + 1) (2 + 1) qep' maxForwardJumps
          (modeCfgEC _ ⟨false, tL, i⟩) (⟨false, tL, i⟩ : Mode).policy (.var .zero) (.var (.succ .zero)),
        finish := privOutC (q + 1) (2 + 1) (⟨false, tL, i⟩ : Mode).policy
          (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit) (cGsB (esG (.var .zero))) (.var (.succ .zero)) (.var .zero) })
    (hInitRet : SOK_c (fun (ρ : Env_c [ckaEsTy, .bool, .unit]) =>
        (envHd (envTl (envTl (envTl ρ))) = (idOf .A, idOf .B) ∧ True) ∧ ckaEsInv ckaHsTy qep' 0 B0_c (envHd ρ))
      (cE_k initRet) (fun _ (y : PUnit × _) => ckaEsInv hsT qep' 0 B0_c y.2) 0)
    (hStartSend : ∀ ke, (ckaHk StartSendSpec) hooks qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c 110000000 (fun _ => True) (fun _ => True))
    (hFsSend : ∀ {ke}, ke < q → ∀ {pairOK}, (ckaHk FsSendSpec) hooks qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c (ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)) (fun _ => True) fig8MsgOK pairOK fig8CtOK)
    (hStartRecv : ∀ ke, (ckaHk StartRecvSpec) hooks qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 B0_c 25550000 (fun _ => True))
    (hFsRecv : ∀ {ke}, ke < q → (ckaHk FsRecvSpec) hooks qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 (fig8WLen ℓ n) B0_c (ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n)) (fun _ => True) (fig8RrMsgOK q ℓ n) (fun _ _ rsv => fig8RsvOK ke rsv))
    (hCommit : ∀ ke, (ckaHk CommitSpec) hooks qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c 55000000)
    (hReveal : ∀ {ke}, ke < q → (ckaHk RevealSpec) hooks qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c 50000000 (fig8PsOK q)) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0_c n q
      (ckaCertAns C K Dh encPt encT decT lam) (ckaQC C K Dh encPt encT decT lam w hw0_c)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0_c Rsrc) := by
  subst hRsrc; let mo : Mode := ⟨false, tL, i⟩
  let Rsrc : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (Fig8G Pt ℓ) (fig8CkaCodec ℓ Pt) .unit .unit .bool .bool :=
    { σ := esTy ckaVpTy hsT,
      init := .bind (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit)
        (.bind (initCKAEStateC mo (.var .zero)) (.ret initRet)),
      handle := implEC hooks (q + 1) (2 + 1) qep' maxForwardJumps (modeCfgEC _ mo) mo.policy (.var .zero) (.var (.succ .zero)),
      finish := privOutC (q + 1) (2 + 1) mo.policy (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit)
        (cGsB (esG (.var .zero))) (.var (.succ .zero)) (.var .zero) }
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  obtain ⟨htlBnd, htlFits, _, _, htStar⟩ := cka_mode_fits hWin hW hqep' false i hi tL htL
  let qc := ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0_c
  let M0 := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0_c ($ᵗ (BitVec 256))
  exact mkFig8ActiveSimPkg hWin hℓ hW C K Dh encPt encT decT lam hfin qc hPt idOf
    M0.opMacro M0.sampMacro M0.queryMacro Rsrc
    (redOps_compilePureAuxRed _ _ Rsrc (exprOps_ckaOpMacro idOf B0_c) (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ
      exprOps_fig8AdaptR trivial trivial)
    (fun k s => ckaEsInv hsT qep' k B0_c s) 63060018 (by dsimp only [fig8XI]; omega)
    (by
      rw [← ckaW_eq hWin hfin]
      dsimp only [Rsrc, compilePureAuxComp]
      have hBit : SOK_c (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0_c
            (compilePureAuxComp M0 (.sample (I := ckaSrcIface ℓ Pt) (Γ := [.unit]) CKASamp.bit .unit)))
          (fun _ _ => True) 6 := by
        dsimp only [compilePureAuxComp, Computational.Proofs.ReductionDsl.MacroLift.callMacroAux,
          M0, ckaPureAuxBundle, Computational.Proofs.SessionCostedFig8.Bundles.ckaSampMacro,
          Comp.renameM, Expr.renameM]
        exact (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := 0) (Bk := 6)
          (by rw [liftReC_ret_eq]; exact (liftReE_unit _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (liftReC_sample_bool_unit (I := ckaTargetIface ℓ Pt) (A := A_c) (Wd := W_c)
            ((fun _ _ => by unfold ckaW; exact le_rfl) : ∀ _ _, (W_c).s .bool () ≤ 6))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add 6).le
      refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := 6) (Bk := 63060012) hBit ?_
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := 0 + 63060012) (Bk := 0)
        (initCKAEStateC_esInv_sessOK_triv (Γ := [.bool, .unit]) idOf B0_c qep' hWin.1 mo
          (ckaOpAll_triv (q := q) hWin hPt hfin idOf)
          (ckaSmpCert_triv hWin.1 (Bs := 6) (by unfold ckaW; exact le_rfl) (by unfold ckaW; exact le_rfl))
          (.var .zero) ((liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) ?_).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
      rw [liftReC_ret_eq]; exact hInitRet)
    (fun m hm t ht => by
      rw [← ckaW_eq hWin hfin]
      let ke := q - (m + 1); have hke : ke < q := by omega
      have hkeEq : q - m = ke + 1 := by omega
      have hf := engineFits_of_ramWidthOK (ℓ := ℓ) (n := n) (qep := qep) (π := mo.policy)
        hWin hW hqep' (le_of_lt hke) (by dsimp only [mo, Mode.policy]; omega)
        (fun l hl => by have := htlBnd l hl; omega)
      let qb := ckaQB (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hWin hPt hfin
      have hLit := pureOp_lit_bounds_of_primQB qb
      have hPtEq : ∀ p1 p2 : Pt, (BitCodec.encode p1).length ≤ 512 → (BitCodec.encode p2).length ≤ 512 →
          (W_c).q (grpTag C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000 :=
        fun p1 p2 _ _ => (qb.ok_ptEq (p1, p2)).trans (by
          have hEq : qb.qPtEq = 3239048 + w := (ckaQB_eqs (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hPt hfin).1.2.2.2.2.2
          have := hWin.2; omega)
      let Bsend := ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)
      let Brecv := ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n)
      let Btr := 110000000 + max (50000 + 10000 + 10000) Bsend
      let Bdl := ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 + Brecv + 55000000 +
        (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))
      let Bij := ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 + Brecv + 55000000
      let P0 : Env_c [esTy ckaVpTy hsT, (fig8CkaCodec ℓ Pt).Q] → Prop :=
        fun ρ => ckaEsInv hsT qep' ke B0_c (envHd ρ) ∧
          envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧
          envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
      have himpl := implEC_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
        (sMac := (MB_k).sampMacro) (qMac := (MB_k).queryMacro)
        (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs)
        (γOK := fun _ _ => True) (svOK := fun _ _ => True) (ssvOK := fig8SsvOK) (rsvOK := fig8RsvOK)
        (rsvCost := fig8RsvCost) (hsOK := fun _ _ => True) (rsvInit := 0) (rsvStep := maxForwardJumps)
        hooks (q + 1) (2 + 1) qep' maxForwardJumps (modeCfgEC _ mo) mo.policy (k := ke)
        (rawCap := fig8RawCap ℓ) (mCap := fig8MCap ℓ) (ptCap := 512) (wPtCap := 512)
        (wLen := fig8WLen ℓ n) (Bmax := B0_c) (Btr := Btr) (Bch := Btr) (Bdl := Bdl) (Bij := Bij) (Bcr := 50000000)
        (rOK := fun _ => True) (mOK := fig8MsgOK) (ctOK := fig8CtOK) (rrMsgOK := fig8RrMsgOK q ℓ n) (psOK := fig8PsOK q)
        (fun _ _ hes hx => (transmitEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := (MB_k).sampMacro)
          (qMac := (MB_k).queryMacro) (ckaMono hsT) hooks hf (hsMid := fun _ => True)
          (fun _ _ => trivial) (fun _ _ => trivial) hLit.1 hLit.2.1 hLit.2.2.1 (pairOK := fun _ => True)
          trivial (Nat.zero_le _) (fun _ hm => hm) (fun _ hc => hc) (hStartSend ke) (hFsSend hke)
          hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Btr, Bsend]; clear * -; omega))
        (fun _ _ hes hx => (challEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := (MB_k).sampMacro)
          (qMac := (MB_k).queryMacro) (ckaMono hsT) hooks (modeCfgEC _ mo) hf (hsMid := fun _ => True)
          (fun _ _ => trivial) (fun _ _ => trivial) hLit.1 hLit.2.1 hLit.2.2.1 (pairOK := fun _ => True)
          (fun _ _ _ _ => trivial) (Nat.zero_le _) (fun _ hm => hm) (fun _ hc => hc)
          (fun _ he => modeCfgEC_challOKE_sessOK mo htStar he)
          (fun _ _ _ _ hb hm0 hm1 => modeCfgEC_challMsgE_sessOK mo hb hm0 hm1)
          (hStartSend ke) (hFsSend hke) hes hx).conseq (fun _ h => h) (fun _ _ _ h => h)
          (by dsimp only [Btr, Bsend]; clear * -; omega))
        (fun _ _ hes hx => (deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := (MB_k).sampMacro)
          (qMac := (MB_k).queryMacro) (ckaMono hsT) hooks (modeCfgEC _ mo) hf
          (le_trans (le_of_lt hke) (q_le_fig8Bmax q)) hio.2.2.2.2.1 hio.2.2.2.2.2.1 hio.2.2.2.2.2.2 hPtEq
          (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
          hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 hLit.2.2.2.1
          (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.1
          (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.2
          fig8RrMsgOK_split (hStartRecv ke) (hFsRecv hke) (hCommit ke) hes hx).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bdl, Brecv]; clear * -; omega))
        (fun _ _ hes hx => (injectEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := (MB_k).sampMacro)
          (qMac := (MB_k).queryMacro) (ckaMono hsT) hooks (modeCfgEC _ mo) hf hio.2.2.2.2.1 hPtEq
          (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
          hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 fig8RrMsgOK_split
          (fun _ he => modeCfgEC_injectFullE_sessOK mo htStar he)
          (hStartRecv ke) (hFsRecv hke) (hCommit ke) hes hx).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bij, Brecv]; clear * -; omega))
        (fun _ _ hes hx => (corrEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := (MB_k).sampMacro)
          (qMac := (MB_k).queryMacro) (ckaMono hsT) hooks hf (hReveal hke) hes hx).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
        (P := P0) (Bes := 0) (Bq := 0) (es := .var .zero) (q := .var (.succ .zero))
        (liftReE_cpa_noOp MB_k (P := P0) (.var .zero) rfl
          (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
          (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.1))
        (liftReE_cpa_noOp MB_k (P := P0) (.var (.succ .zero)) rfl
          (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
          (fun ρ hP _ => by
            rcases ρ with _ | ⟨_, _ | ⟨qv, _⟩⟩; have hqv : qv = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) := hP.2.1
            subst hqv; exact adaptQVal_qenc_bounds hPt t ht))
      refine (sessOK_withValFitsW himpl).conseq (fun _ h => h)
        (fun _ y _ h => by
          rcases h with ⟨⟨hes', htr, hch, hdl, hij, hcr⟩, hvf⟩
          exact ⟨by rw [hkeEq]; exact hes', fig8HandleOutOK_of_lt hke htr hch hdl hij hcr, hvf.1⟩)
        (le_trans ((Nat.zero_add _).le.trans (cka_step_arith_le (w := w) (n := n) (q := q) hWin.1 hℓ hke))
          (ckaStepBudget_le_fig8XS ℓ n q)))
    (by
      rw [← ckaW_eq hWin hfin]
      exact (privOutC_finish_sessOK idOf mo.policy
        (fits_of_le_pow50_q hWin.1 hW (by have : 2 ≤ 2 ^ 50 := by decide
                                          nlinarith))
        (fits_small_of_hw64 hWin.1 (by decide)) htStar htlFits (BsBit := 6)
        (by unfold ckaW; exact le_rfl) _).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [fig8XF]; omega))

private noncomputable def redCKAPrivProg_fig8SimPkg (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' : ℕ} (hqep' : qep' ≤ q + 5) (i : ℕ)
    (hi : i ≤ qep' + 1) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0_c n q
      (ckaCertAns C K Dh encPt encT decT lam) (ckaQC C K Dh encPt encT decT lam w hw0_c)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0_c
        (redCKAPrivProg (q + 1) B0_c 1 qep' maxForwardJumps tL i)) := by
  let mo : Mode := ⟨false, tL, i⟩
  obtain ⟨_, _, hTH0, hTH, htStar⟩ := cka_mode_fits hWin hW hqep' false i hi tL htL
  have hOp := ckaOpAll_triv (q := q) hWin hPt hfin idOf
  have hSmp := ckaSmpCert_triv (A := A_c) (Wd := W_c) (idOf := idOf) (B0 := B0_c) hWin.1 (Bs := 6)
    (by unfold ckaW; exact le_rfl) (by unfold ckaW; exact le_rfl)
  have hcq := cka_chal_q_le hWin hfin
  have hQry := ckaQryCert_triv (A := A_c) (Wd := W_c) (idOf := idOf) (B0 := B0_c) hWin.1 hPt
    hcq.1 hcq.2.1 hcq.2.2.1 hcq.2.2.2.1 hcq.2.2.2.2
  exact ckaPrivProg_fig8SimPkg hWin hPt hfin idOf hℓ hW hqep' i hi tL htL (hsT := ckaHsTy)
    (hooksCKAC B0_c 1 mo) (.pair .unit (.var .zero))
    (redCKAPrivProg (q + 1) B0_c 1 qep' maxForwardJumps tL i) rfl
    ((liftReE_pair (liftReE_unit _) (liftReE_var _ .zero)).conseq (fun _ h => h)
      (fun ρ _ hp hy => by rcases ρ with _ | ⟨_, _⟩; rw [hy.2]; exact hp.2) le_rfl)
    (fun _ => cka_startSend_cb hWin hPt hfin idOf _ fun hE ctxE pE tE γE σE rE hh hp ht hγ hσ hr =>
      (ckaStartSendC_sessOK_triv idOf B0_c 1 mo hWin.1 hTH hTH0 hOp hSmp hQry
        hE ctxE pE tE γE σE rE hh hp ht hγ hσ hr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    (fun hke => cka_fsSend_cb hWin hPt hfin idOf hℓ hW hke fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ => cka_startRecv_cb hWin hfin idOf _ (ckaStartRecvAnsE mo)
      (fun _ _ _ _ _ _ _ => rfl) fun {Γh} {Ph} hE tE γE σE tnE hh ht hγ hσ htn => by
        let argsSR : Ty (ckaSrcSig ℓ Pt) :=
          .prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
        let eCond : E_c (argsSR :: Γh) .bool := .and (.bool mo.auth) (.eqN (.fst (.snd .v0)) (.nat mo.tStar))
        let eK : E_c ((.base .i) :: argsSR :: Γh) (.base .k) :=
          .snd (Expr.op (O := OO_k) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))
        exact (ckaStartRecvCore_sessOK idOf B0_c hWin.1 hOp hE tE γE σE tnE hh ht hγ hσ htn
          (.fst .v0) eCond eK
          ((liftReE_fst (liftReE_var _ _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          ((cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) MB_u _ ckaOpP hOp eCond _
            (by dsimp only [eCond, cpaExprSafe, Expr.v0]; exact ⟨trivial, trivial, htStar⟩)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [eCond, cpaExprBud, ckaOpB, Expr.v0]; omega))
          ((cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) MB_u _ ckaOpP hOp eK _
            (by dsimp only [eK, cpaExprSafe, ckaOpP, Expr.v0, Expr.v1]; exact ⟨trivial, trivial, trivial⟩)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [eK, cpaExprBud, ckaOpB, Expr.v0, Expr.v1]; omega))).conseq
          (B' := 25550000) (fun _ h => h) (fun _ _ _ h => h) (by omega))
    (fun hke => cka_fsRecv_cb hWin hPt hfin idOf hℓ hW hke fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ => cka_commit_std_cb hWin hPt hfin idOf mo hTH _ fun {_} => rfl)
    (fun hke => cka_reveal_std_cb hWin hPt hfin idOf hke)

private noncomputable def redCKAPrivUProg_fig8SimPkg (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' : ℕ} (hqep' : qep' ≤ q + 5) (i : ℕ)
    (hi : i ≤ qep' + 1) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0_c n q
      (ckaCertAns C K Dh encPt encT decT lam) (ckaQC C K Dh encPt encT decT lam w hw0_c)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0_c
        (redCKAPrivUProg (q + 1) B0_c 1 qep' maxForwardJumps tL i)) := by
  let mo : Mode := ⟨false, tL, i⟩
  obtain ⟨_, _, hTH0, hTH, htStar⟩ := cka_mode_fits hWin hW hqep' false i hi tL htL
  have hOp := ckaOpAll_triv (q := q) hWin hPt hfin idOf
  have hSmp := ckaSmpCert_triv (A := A_c) (Wd := W_c) (idOf := idOf) (B0 := B0_c) hWin.1 (Bs := 6)
    (by unfold ckaW; exact le_rfl) (by unfold ckaW; exact le_rfl)
  have hcq := cka_chal_q_le hWin hfin
  have hQry := ckaQryCert_triv (A := A_c) (Wd := W_c) (idOf := idOf) (B0 := B0_c) hWin.1 hPt
    hcq.1 hcq.2.1 hcq.2.2.1 hcq.2.2.2.1 hcq.2.2.2.2
  exact ckaPrivProg_fig8SimPkg hWin hPt hfin idOf hℓ hW hqep' i hi tL htL (hsT := ckaUHsTy)
    (hooksCKAUC B0_c 1 mo)
    (.pair .unit (.pair (esG (.var .zero)) (.pair (.pair (esH (.var .zero)) .none) (esAbort (.var .zero)))))
    (redCKAPrivUProg (q + 1) B0_c 1 qep' maxForwardJumps tL i) rfl
    ((liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_fst (liftReE_var _ .zero))
      (liftReE_pair (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_var _ .zero))) (liftReE_none _))
        (liftReE_snd (liftReE_snd (liftReE_var _ .zero)))))).conseq (fun _ h => h)
      (fun ρ _ hp hy => by rcases ρ with _ | ⟨_, _⟩; rcases hy with ⟨_, ⟨_, rfl, hg⟩, _⟩
                           dsimp only [ckaEsInv, EsInv]; rw [hg]; exact ⟨hp.2.1, trivial⟩) (by omega))
    (fun _ => cka_startSend_cb hWin hPt hfin idOf _ fun hE ctxE pE tE γE σE rE hh hp ht hγ hσ hr =>
      (ckaStartSendUC_sessOK_triv idOf B0_c 1 mo hWin.1 hTH hTH0 htStar hOp hSmp hQry
        hE ctxE pE tE γE σE rE hh hp ht hγ hσ hr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    (fun hke => cka_fsSend_cb hWin hPt hfin idOf hℓ hW hke fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ => cka_startRecv_cb hWin hfin idOf _ (ckaStartRecvUAnsE mo)
      (fun _ _ _ _ _ _ _ => rfl) fun {Γh} {Ph} hE tE γE σE tnE hh ht hγ hσ htn => by
        let argsSR : Ty (ckaSrcSig ℓ Pt) :=
          .prod ckaUHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
        let eCond : E_c (argsSR :: Γh) .bool := .and (.bool mo.auth) (.eqN (.fst (.snd .v0)) (.nat mo.tStar))
        let eK : E_c ((.base .i) :: argsSR :: Γh) (.base .k) :=
          .ite (.eqN (.fst (.snd .v1)) (.nat mo.tStar))
            (.caseOpt (.snd (.fst .v1))
              (.snd (Expr.op (O := OO_k) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))) .v0)
            (.snd (Expr.op (O := OO_k) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)))
        exact (ckaStartRecvCore_sessOK idOf B0_c hWin.1 hOp hE tE γE σE tnE hh ht hγ hσ htn
          (.fst (.fst .v0)) eCond eK
          ((liftReE_fst (liftReE_fst (liftReE_var _ _))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          ((cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) MB_u _ ckaOpP hOp eCond _
            (by dsimp only [eCond, cpaExprSafe, Expr.v0]; exact ⟨trivial, trivial, htStar⟩)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [eCond, cpaExprBud, ckaOpB, Expr.v0]; omega))
          ((cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) MB_u _ ckaOpP hOp eK _
            (by dsimp only [eK, cpaExprSafe, ckaOpP, Expr.v0, Expr.v1]; exact ⟨⟨trivial, htStar⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, ⟨trivial, trivial, trivial⟩⟩)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [eK, cpaExprBud, ckaOpB, Expr.v0, Expr.v1]; omega))).conseq
          (B' := 25550000) (fun _ h => h) (fun _ _ _ h => h) (by omega))
    (fun hke => cka_fsRecv_cb hWin hPt hfin idOf hℓ hW hke fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ {_} {_} hE ctxE pE oldE newE hh _ hp hold hnew =>
      (hooksCKAUC_commit_sessOK idOf B0_c B0_c 1 mo hWin.1 hPt hTH hcq.2.2.2.1 hcq.2.2.2.2
        hE ctxE pE oldE newE hh hp (hold.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hnew).conseq
        (fun _ h => h) (fun _ _ _ hv => ⟨trivial, fun new' hn => by
          obtain ⟨v0, hv0, hsh⟩ := hv new' hn; exact vpInv_of_sameShape hv0 hsh⟩) (by omega))
    (fun {_} hke {_} {_} hE ctxE pE vpE hh _ hp hvp =>
      (hooksCKAUC_reveal_sessOK idOf B0_c B0_c 1 mo hWin.1 hPt hcq.2.2.2.2 hE ctxE pE vpE hh hp hvp).conseq
        (fun _ h => h) (fun _ _ _ hps => ⟨trivial, fun st hst => by
          obtain ⟨vp0, hvp0, hsh⟩ := hps st hst; exact fig8PsOK_of_sameShape hke hvp0 hsh⟩) (by omega))

private noncomputable def redCKAAuthBucketProg_fig8SimPkg (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' : ℕ} (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep' + 1)) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0_c n q
      (ckaCertAns C K Dh encPt encT decT lam) (ckaQC C K Dh encPt encT decT lam w hw0_c)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0_c
        (redCKAAuthBucketProg (q + 1) B0_c 1 qep' maxForwardJumps tL)) := by
  let qc := ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0_c
  let Rsrc : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
      (Fig8G Pt ℓ) (fig8CkaCodec ℓ Pt) .unit .unit .bool .bool :=
    redCKAAuthBucketProg (q + 1) B0_c 1 qep' maxForwardJumps tL
  let M0 := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0_c ($ᵗ (BitVec 256))
  let mo : Mode := ⟨true, tL, 0⟩
  obtain ⟨htlBnd, htlFits, hTH0, hTH, _⟩ := cka_mode_fits hWin hW hqep' true 0 (Nat.zero_le _) tL htL
  have hOp := ckaOpAll_triv (q := q) hWin hPt hfin idOf
  have hSmp := ckaSmpCert_triv (A := A_c) (Wd := W_c) (idOf := idOf) (B0 := B0_c) hWin.1 (Bs := 6)
    (by unfold ckaW; exact le_rfl) (by unfold ckaW; exact le_rfl)
  have hcq := cka_chal_q_le hWin hfin
  have hQry := ckaQryCert_triv (A := A_c) (Wd := W_c) (idOf := idOf) (B0 := B0_c) hWin.1 hPt
    hcq.1 hcq.2.1 hcq.2.2.1 hcq.2.2.2.1 hcq.2.2.2.2
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  let qb := ckaQB (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hWin hPt hfin
  have hLit := pureOp_lit_bounds_of_primQB qb
  have hPtEq : ∀ p1 p2 : Pt, (BitCodec.encode p1).length ≤ 512 → (BitCodec.encode p2).length ≤ 512 →
      (W_c).q (grpTag C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000 :=
    fun p1 p2 _ _ => (qb.ok_ptEq (p1, p2)).trans (by
      have hEq : qb.qPtEq = 3239048 + w := (ckaQB_eqs (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hPt hfin).1.2.2.2.2.2
      have := hWin.2; omega)
  exact mkFig8ActiveSimPkg hWin hℓ hW C K Dh encPt encT decT lam hfin qc hPt idOf
    M0.opMacro M0.sampMacro M0.queryMacro Rsrc
    (redOps_compilePureAuxRed _ _ Rsrc (exprOps_ckaOpMacro idOf B0_c) (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ
      exprOps_fig8AdaptR trivial trivial)
    (fun k st => ckaEsInv ckaHsTy qep' k B0_c st.1) 63060012 (by dsimp only [fig8XI]; omega)
    (by
      rw [← ckaW_eq hWin hfin]
      dsimp only [Rsrc, redCKAAuthBucketProg, compilePureAuxComp]
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := 0 + 63060012) (Bk := 0)
        (initCKAEStateC_esInv_sessOK_triv (Γ := [.unit]) idOf B0_c qep' hWin.1 mo hOp hSmp
          (.bool false) ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) ?_).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
      rw [liftReC_ret_eq]
      exact (liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_var _ .zero) (liftReE_none _))).conseq
        (fun _ h => h) (fun ρ _ hp hy => by rcases ρ with _ | ⟨_, _⟩; rcases hy with ⟨_, hesEq, _⟩; rw [hesEq]; exact hp.2) (by omega))
    (fun m hm t ht => by
      rw [← ckaW_eq hWin hfin]
      let ke := q - (m + 1); have hke : ke < q := by omega
      have hkeEq : q - m = ke + 1 := by omega
      have hf := engineFits_of_ramWidthOK (ℓ := ℓ) (n := n) (qep := qep) (π := mo.policy)
        hWin hW hqep' (le_of_lt hke) (by dsimp only [mo, Mode.policy]; omega)
        (fun l hl => by have := htlBnd l hl; omega)
      let Bsend := ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)
      let Brecv := ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n)
      let Btr := 110000000 + max (50000 + 10000 + 10000) Bsend
      let Bdl := ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 + Brecv + 55000000 +
        (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))
      let Bij := ke * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 25550000 + Brecv + 55000000
      let Bmax5 := max Btr (max Btr (max Bdl (max Bij 50000000)))
      let hkB : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c) (ckaSrcIface ℓ Pt)
          (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy :=
        hooksCKABucketC B0_c 1 tL
      have hSS : (ckaHk StartSendSpec) hkB qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c 110000000
          (fun _ => True) (fun _ => True) :=
        cka_startSend_cb (qep' := qep') (ke := ke) hWin hPt hfin idOf hkB
          fun hE ctxE pE tE γE σE rE hh hp ht hγ hσ hr =>
            (ckaStartSendC_sessOK_triv idOf B0_c 1 mo hWin.1 hTH hTH0 hOp hSmp hQry
              hE ctxE pE tE γE σE rE hh hp ht hγ hσ hr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hFS : (ckaHk FsSendSpec) hkB qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c
          (ckaBfsSendOpCap ℓ (fig8MCap ℓ) (fig8MCap ℓ)) (fun _ => True) fig8MsgOK (fun _ => True) fig8CtOK :=
        cka_fsSend_cb (qep' := qep') (hk := hkB) hWin hPt hfin idOf hℓ hW hke
          (fun _ _ _ _ _ _ _ _ => rfl) (pairOK := fun _ => True)
      have hSR : (ckaHk StartRecvSpec) hkB qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 B0_c 25550000 (fun _ => True) :=
        cka_startRecv_cb (qep' := qep') (ke := ke) hWin hfin idOf hkB
          (ckaStartRecvBucketAnsE 1 tL) (fun _ _ _ _ _ _ _ => rfl) fun {Γh} {Ph} hE tE γE σE tnE hh ht hγ hσ htn => by
            let argsSR : Ty (ckaSrcSig ℓ Pt) :=
              .prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
            let eK : E_c ((.base .i) :: argsSR :: Γh) (.base .k) :=
              .snd (Expr.op (O := OO_k) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))
            exact (ckaStartRecvCore_sessOK idOf B0_c hWin.1 hOp hE tE γE σE tnE hh ht hγ hσ htn
              (.fst .v0) (CryptoGames.SM.validGuessE (2 + 1) (CryptoGames.SM.Engine.optNatLit tL) (.fst (.snd .v0))) eK
              ((liftReE_fst (liftReE_var _ _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
              (by
                rw [← cka_cE_k_eq hWin idOf]
                exact validGuessE_optNatLit_sessOK (Pt := Pt) (I := ckaTargetIface ℓ Pt) (hw0 := hw0_c)
                  (A := A_c) (Wd := W_c) (I₁ := ckaSrcIface ℓ Pt) (sMac := (MB_k).sampMacro)
                  (qMac := (MB_k).queryMacro) (2 + 1) tL (fits_small_of_hw64 hWin.1 (by decide))
                  (fun l hl => (htlFits l hl).2) (t := .fst (.snd .v0))
                  ((liftReE_fst (liftReE_snd (liftReE_var (I := ckaTargetIface ℓ Pt) _ _))).conseq
                    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
              ((cpaExpr_ok_triv (I := ckaTargetIface ℓ Pt) MB_u _ ckaOpP hOp eK _
                (by dsimp only [eK, cpaExprSafe, ckaOpP, Expr.v0, Expr.v1]; exact ⟨trivial, trivial, trivial⟩)).conseq
                (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [eK, cpaExprBud, ckaOpB, Expr.v0, Expr.v1]; omega))).conseq
              (B' := 25550000) (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hFR : (ckaHk FsRecvSpec) hkB qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 (fig8WLen ℓ n) B0_c
          (ckaBfsRecvOpCap ℓ w (fig8WLen ℓ n)) (fun _ => True) (fig8RrMsgOK q ℓ n) (fun _ _ rsv => fig8RsvOK ke rsv) :=
        cka_fsRecv_cb (qep' := qep') (hk := hkB) hWin hPt hfin idOf hℓ hW hke fun _ _ _ _ _ _ _ _ => rfl
      have hCm : (ckaHk CommitSpec) hkB qep' ke (fig8RawCap ℓ) (fig8MCap ℓ) 512 B0_c 55000000 :=
        cka_commit_std_cb (qep' := qep') (ke := ke) hWin hPt hfin idOf mo hTH hkB fun {_} => rfl
      let restT : Ty (Fig8CkaSig ℓ Pt) := .prod (.opt .nat) (fig8CkaCodec ℓ Pt).Q
      let wrapSt : ∀ {Γ'}, ReductionDsl.Var Γ' (.prod ckaEsTy restT) → E_c Γ' ckaEsTy → E_c Γ' ckaBucketEsTy :=
        fun v esE => .pair esE (.fst (.snd (.var v)))
      have hWrap : ∀ {Γ'} {P' : Env_c Γ' → Prop} (v : ReductionDsl.Var Γ' (.prod ckaEsTy restT))
          {esE : E_c Γ' ckaEsTy} {Qes : Env_c Γ' → _ → Prop},
          SOK_c P' (cE_k esE) Qes 0 →
          SOK_c P' (cE_k (wrapSt v esE)) (fun ρ (st : (mapTy (fSortCKA ℓ Pt) ckaBucketEsTy).denote) => Qes ρ st.1) 0 := by
        intro _ _ _ _ _ hes
        exact (cpaMB_pair₀ hes ((liftReE_fst (liftReE_snd (liftReE_var _ _))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h.1) (Nat.add_zero 0).le
      have hBkt : SOK_c (fun (ρ : Env_c [ckaBucketEsTy, (fig8CkaCodec ℓ Pt).Q]) =>
            ckaEsInv ckaHsTy qep' ke B0_c (envHd ρ).1 ∧
            envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧
            envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
          (cC_k Rsrc.handle)
          (fun _ out => Fig8CkaEngineHandlers.ImplOutP (fun st => ckaEsInv ckaHsTy qep' (ke + 1) B0_c st.1)
            ke 512 B0_c fig8CtOK (fig8RrMsgOK q ℓ n) (fig8PsOK q) out) Bmax5 := by
        dsimp only [Rsrc, redCKAAuthBucketProg]
        refine sessOK_le₀ (Nat.zero_add Bmax5).le (cpaMB_let₀ (a := .prod ckaEsTy restT) Bmax5
          (Qa := fun _ tup => ckaEsInv ckaHsTy qep' ke B0_c tup.1 ∧ tup.2.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
          (cpaMB_noOp₀ _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
            (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨hP.1, hP.2.1⟩)) ?_)
        refine (ckaHk bucketDispatch_sessOK) (ckaMono ckaHsTy) (restT := restT) (stT := ckaBucketEsTy)
          Prod.fst wrapSt hWrap (.snd (.snd (.var .zero))) (fun _ h => h.2.1)
          (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun ρ hP _ => by
            rcases ρ with _ | ⟨⟨_, _, qv⟩, _⟩; have hq : qv = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) := hP.2.2
            subst hq; have hQ := adaptQVal_qenc_bounds hPt t ht
            rcases hqv : adaptQVal ((fig8SmCodec ℓ Pt).qenc t) with (((_ | _) | _) | _) | _ <;>
              simp only [hqv] at hQ
            · exact hQ.1
            · exact trivial
            · exact hQ
            · exact hQ
            · exact trivial))
          ⟨fun hPtr => (bucketTransmitArm_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
              (sMac := (MB_k).sampMacro) (qMac := (MB_k).queryMacro) (ckaMono ckaHsTy) hkB hf
              (hsMid := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) hLit.1 hLit.2.1 hLit.2.2.1
              (mOK := fig8MsgOK) (ctOK := fig8CtOK) (rrMsgOK := fig8RrMsgOK q ℓ n) (psOK := fig8PsOK q)
              (by dsimp only [fig8CtOK]; simp) (fun _ hm => hm) (fun _ hc => hc) hSS hFS
              Prod.fst wrapSt hWrap hPtr).conseq (fun _ h => h) (fun _ _ _ h => h)
              (le_trans (by dsimp only [Btr, Bsend]; clear * -; omega) (le_max_left _ _)),
           fun hPdlEs hPdlArg => (deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := (MB_k).sampMacro)
              (qMac := (MB_k).queryMacro) (ckaMono ckaHsTy) hkB (bucketAuthCfgEC 1 tL) hf
              (le_trans (le_of_lt hke) (q_le_fig8Bmax q)) hio.2.2.2.2.1 hio.2.2.2.2.2.1 hio.2.2.2.2.2.2 hPtEq
              (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
              hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 hLit.2.2.2.1
              (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.1
              (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.2
              fig8RrMsgOK_split hSR hFR hCm
              (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW, Expr.v3]) (fun ρ h _ => by
                have he := hPdlEs ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact he))
              (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW, Expr.v0]) (fun ρ h _ => by
                have ha := hPdlArg ρ h; rcases ρ with _ | ⟨_, _⟩; exact ha))).conseq
              (fun _ h => h) (fun _ _ _ h => h)
              (le_trans (by dsimp only [Bdl, Brecv]; clear * -; omega) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
           fun hPij => by
            refine sessOK_le₀ ((Nat.add_zero Bij).le.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
              (cpaMB_bind₀ 0 ((injectEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := (MB_k).sampMacro)
                (qMac := (MB_k).queryMacro) (ckaMono ckaHsTy) hkB (bucketAuthCfgEC 1 tL) hf hio.2.2.2.2.1 hPtEq
                (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
                hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 fig8RrMsgOK_split
                (fun _ he => validGuessE_optNatLit_sessOK 3 tL (fits_small_of_hw64 hWin.1 (by decide))
                  (fun l hl => (htlFits l hl).2) he)
                hSR hFR hCm
                (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW, Expr.v2]) (fun ρ h _ => by
                  have he := (hPij ρ h).1; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact he))
                (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW, Expr.v0]) (fun ρ h _ => by
                  have ha := (hPij ρ h).2; rcases ρ with _ | ⟨_, _⟩; exact ha))).conseq
                (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bij, Brecv]; clear * -; omega)) ?_)
            exact (cpaMB_ret₀ (cpaMB_pair₀
              (cpaMB_noOp₀ (Q := fun _ (v : CSMR ℓ Pt) => ∃ out, v = .inl (.inr out) ∧
                  ∀ rr, out = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
                    t' ≤ ke + 1 ∧ i' ≤ B0_c ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m')))
                (.inl (.inr (.fst (.var .zero)))) rfl
                (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
                (fun ρ h _ => by rcases ρ with _ | ⟨⟨out, _⟩, _⟩; exact ⟨out, rfl, h.2.2⟩))
              (cpaMB_pair₀
                (cpaMB_noOp₀ (Q := fun _ st => ckaEsInv ckaHsTy qep' (ke + 1) B0_c st)
                  (.snd (.var .zero)) rfl
                  (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
                  (fun ρ h _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.1))
                (cpaMB_noOp₀ (Q := fun _ _ => True) _ rfl
                  (fun _ _ _ => by
                    simp only [compilePureAuxExpr, exprFitsW, CryptoGames.SM.Engine.cGsWin, esG, Expr.v0, Expr.v1, Expr.v3, ite_self]
                    exact ⟨⟨trivial, trivial⟩, trivial⟩)
                  (fun _ _ _ => trivial))))).conseq (fun _ h => h)
              (fun _ ⟨_, _, _⟩ _ ⟨⟨_, hEq, hout⟩, hes', _⟩ => by
                subst hEq; exact ⟨hes', by simp, by simp, by simp,
                  fun rr t' i' mo' h1 h2 => by cases h1; exact hout rr rfl t' i' mo' h2, by simp⟩) (by omega),
           fun hPcr => (bucketCorrArm_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
              (sMac := (MB_k).sampMacro) (qMac := (MB_k).queryMacro) (ckaMono ckaHsTy) hf
              (ctOK := fig8CtOK) (rrMsgOK := fig8RrMsgOK q ℓ n) (psOK := fig8PsOK q)
              (fun hE ctxE pE vpE => ckaRevealC hE ctxE pE vpE)
              (fun hE ctxE pE vpE => cka_reveal_std_cb hWin hPt hfin idOf hke hE ctxE pE vpE)
              Prod.fst wrapSt hWrap hPcr).conseq (fun _ h => h) (fun _ _ _ h => h)
              ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩
      exact (sessOK_withValFitsW hBkt).conseq (fun _ h => h)
        (fun _ y _ ⟨⟨hes', htr, hch, hdl, hij, hcr⟩, hvf⟩ =>
          ⟨by rw [hkeEq]; exact hes', fig8HandleOutOK_of_lt hke htr hch hdl hij hcr, hvf.1⟩)
        (le_trans (cka_step_arith_le (w := w) (n := n) (q := q) hWin.1 hℓ hke)
          (ckaStepBudget_le_fig8XS ℓ n q)))
    (by
      rw [← ckaW_eq hWin hfin]
      exact (redCKAAuthBucketProg_finish_sessOK idOf tL hWin.1
        (fits_of_le_pow50_q hWin.1 hW (by have : 2 ≤ 2 ^ 50 := by decide
                                          nlinarith))
        (fits_small_of_hw64 hWin.1 (by decide)) htlFits _).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))

end ConcreteCtx
end CorePackages

/-! ## §3. Clamped Zero-Residual `Fig8SimPkg` Witnesses (`#42`, `#43`, `#44`) -/

public section

/-- **`#42` (`redCKAAuth tL`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `fig8XI` / `fig8XS` / `fig8XF`
on the REAL `ckaCertAns` and REAL `ckaQC`, valid across all `w` in `RAMWordWindow` (`64 ≤ w ≤ 192`). -/
noncomputable def redCKAAuth_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL) := by
  have hfin : GsuppFiniteAll _ _ := cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt
  exact mkFig8ClampedSimPkg hWin hℓ hW C K Dh encPt encT decT lam hfin
    (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
    (fun F => F.redCKAAuth tL) (tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1))
    (fun hq => redCKAAuthBucketProg_fig8SimPkg (hPt := hPt) (hfin := hfin) hWin (idsOf idA idB) hℓ hW (by omega) tL htL)
    rfl
    (fun hc => redCKAAuthBucketProg_fig8SimPkg (hPt := hPt) (hfin := hfin) hWin (idsOf idA idB) hℓ hW le_rfl tL hc)

/-- **`#43` (`redCKAPriv tL i`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `fig8XI` / `fig8XS` / `fig8XF`
on the REAL `ckaCertAns` and REAL `ckaQC`, valid across all `w` in `RAMWordWindow` (`64 ≤ w ≤ 192`). -/
noncomputable def redCKAPriv_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i) := by
  have hfin : GsuppFiniteAll _ _ := cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt
  exact mkFig8ClampedSimPkg hWin hℓ hW C K Dh encPt encT decT lam hfin
    (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
    (fun F => F.redCKAPriv tL i) (i < q + 4 + 1 + 1)
    (fun hq => redCKAPrivProg_fig8SimPkg (hPt := hPt) (hfin := hfin) hWin (idsOf idA idB) hℓ hW (by omega) i (by omega) tL htL)
    rfl
    (fun hc => redCKAPrivProg_fig8SimPkg (hPt := hPt) (hfin := hfin) hWin (idsOf idA idB) hℓ hW le_rfl i (by omega) tL htL)

/-- **`#44` (`redCKAPrivU tL i`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `fig8XI` / `fig8XS` / `fig8XF`
on the REAL `ckaCertAns` and REAL `ckaQC`, valid across all `w` in `RAMWordWindow` (`64 ≤ w ≤ 192`). -/
noncomputable def redCKAPrivU_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i) := by
  have hfin : GsuppFiniteAll _ _ := cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt
  exact mkFig8ClampedSimPkg hWin hℓ hW C K Dh encPt encT decT lam hfin
    (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
    (fun F => F.redCKAPrivU tL i) (i < q + 4 + 1 + 1)
    (fun hq => redCKAPrivUProg_fig8SimPkg (hPt := hPt) (hfin := hfin) hWin (idsOf idA idB) hℓ hW (by omega) i (by omega) tL htL)
    rfl
    (fun hc => redCKAPrivUProg_fig8SimPkg (hPt := hPt) (hfin := hfin) hWin (idsOf idA idB) hℓ hW le_rfl i (by omega) tL htL)

end

end Computational.Proofs.WordRAM.Session.Fig8SimCkaInst
