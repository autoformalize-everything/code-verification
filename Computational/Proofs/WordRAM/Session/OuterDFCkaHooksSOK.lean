/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket  -- proof-setup: allow-public-import ckaSrcIface, StartRecvOpCerts, and redCKAAuthDFPaperBucketProgGen appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaQueryCert_gen / ckaSrcSig appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import liftReE / liftReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import pureAux_of_noOps appears in shifted hook proofs
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK and authOutE_sessOK appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedCKA  -- proof-setup: allow-public-import initCKAEStateC, ckaStartSendC, ckaFsSendC, ckaFsRecvC, ckaCommitC, ckaRevealC appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import redCKAAuthDFShiftedPaperGenProg, hooksCKAShiftedC, initCKAShiftedEStateC appear in exported signatures

/-!
# Shared Unshifted & Shifted `RedCKA` Hook `SessOK` Certificates

**Not trusted.** Unified `SessOK` layer for both unshifted (`B_cka_u`, `RedCKA`) and shifted
(`B_cka2`/`B_cka3`, `hooksCKAShiftedC`) CKA hooks via shared `hsT`-polymorphic cores
(`initCkaEs_outer_core`, `ckaStartSend_*`, `ckaFsOp_core`, `ckaCommit_*`, `ckaReveal_*`)
and `OuterDFCkaUBucket.ckaStartRecvAns_core_sessOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Engine (cGsTy cRecTy mkPartiesE realPartyE vpId vpMk vpRoot vpSetΓ vpTcur
  vpTcurNat vpTy vpVR vpVS)
open CryptoGames.SM.Construction (Mode ckaEsTy ckaHsTy ckaVpTy ckaCommitC ckaFsRecvC ckaFsSendC
  ckaRevealC ckaShiftedCommitC ckaShiftedEsTy ckaShiftedFsRecvC ckaShiftedFsSendC ckaShiftedHsTy
  ckaShiftedRevealC ckaShiftedSetCache ckaShiftedSetΓPre ckaShiftedStartRecvC
  ckaShiftedStartSendC ckaStartRecvAnsE ckaStartSendC hooksCKAShiftedC initCKAEStateC
  initCKAShiftedEStateC redCKAAuthDFShiftedPaperGenProg)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif CKATag Comp CostedReduction Env Expr IdKey Iface PtT Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig ckaStT ckaTargetIface
  fsRecvStT fsSendStT lctT lpubT PlainT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  ckaPureAuxBundle ckaSampMacro fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
  (ckaDFCompilePureAuxRed_finish_sessOK sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (aEnc_bv256_len ckaQueryCert_gen
  ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (StartRecvOpCerts ckaSrcIface
  ckaStartRecvAns_core_sessOK fits_small startRecvAnsPost)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK authOutE_sessOK
  exprFitsW_pSet gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_ret_eq
  liftReC_sample_bv256_unit liftReE_add liftReE_and liftReE_bool liftReE_callPureMacroAux
  liftReE_eqN liftReE_fst liftReE_letE liftReE_lt liftReE_nat liftReE_none liftReE_not
  liftReE_pair liftReE_snd liftReE_some liftReE_tset liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_iteC pureAux_of_noOps pureAux_ret)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

@[simp] private theorem c_auxVar_cons {ℓ : ℕ} {Pt : Type} {t : Ty (ckaSrcSig ℓ Pt)}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (t :: Γ))) :
    ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (t :: Γ)) =
      (envTl ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) := by cases ρ; rfl

section SharedHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}

local notation "sEnc" => aEnc ℓ Pt
local notation "ckaTgt" => ckaTargetIface ℓ Pt
local notation "lREc" => liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
local notation "lRCc" => liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "cOps[" idOf "," B0 "]" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "cM[" idOf "," B0 "]" =>
  ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "cCtx[" Γ "]" =>
  mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "cVal[" t "]" => Ty.denote (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) t)
local notation "cAux[" idOf "," Γ "]" =>
  fun ρ : Env cCtx[Γ] =>
    Env.get ρ (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ) =
      (idOf Party.A, idOf Party.B)
local notation "cOpSOK[" idOf "," B0 "]" o:arg Q:arg B:arg =>
  SOK (fun ρ => envHd (envTl ρ) = (idOf Party.A, idOf Party.B))
    (lREc (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o)) Q B
local notation "cE[" idOf "," B0 "]" P:arg e:arg Q:arg B:arg =>
  SOK P (lREc (compilePureAuxExpr cM[idOf, B0] e)) Q B
local notation "cC[" idOf "," B0 "]" P:arg c:arg Q:arg B:arg =>
  SOK P (lRCc (compilePureAuxComp cM[idOf, B0] c)) Q B

/-! ### Source-level `SessOK` combinators -/

private theorem cNoOps {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    (e : Expr cOps[idOf, B0] Γ t) {Q : Env cCtx[Γ] → cVal[t] → Prop}
    (hno : ExprOps (fun _ => False) e)
    (hf : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] e) ρ)
    (hp : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ ((compilePureAuxExpr cM[idOf, B0] e).eval ρ)) :
    cE[idOf, B0] P e Q 0 := pureAux_of_noOps (I := ckaTgt) cM[idOf, B0] e hno hf hp

private theorem cPure {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    (e : Expr cOps[idOf, B0] Γ t)
    (hno : ExprOps (fun _ => False) e := by
      simp only [ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, and_self]; try trivial)
    (hf : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] e) ρ := by
      intro _ _ _
      simp only [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, and_self]
      try trivial) :
    cE[idOf, B0] P e (fun _ _ => True) 0 := cNoOps e hno hf (fun _ _ _ => trivial)

private theorem cRet {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {e : Expr cOps[idOf, B0] Γ t} {Q : Env cCtx[Γ] → cVal[t] → Prop} {B : ℕ}
    (he : cE[idOf, B0] P e Q B) : cC[idOf, B0] P (.ret e) Q B :=
  pureAux_ret (I := ckaTgt) cM[idOf, B0] he

private theorem cBind {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {a b : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ a} {Qa : Env cCtx[Γ] → cVal[a] → Prop}
    {k : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) (a :: Γ) b} {Q : Env cCtx[Γ] → cVal[b] → Prop}
    {Bc Bk : ℕ} (hc : cC[idOf, B0] P c Qa Bc)
    (hk : cC[idOf, B0] (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Q (envTl ρ') y) Bk) : cC[idOf, B0] P (.bind c k) Q (Bc + Bk) :=
  pureAux_bind (I := ckaTgt) cM[idOf, B0] hc hk

private theorem cIte0 {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {b : Expr cOps[idOf, B0] Γ .bool} {c₁ c₂ : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ t}
    {Q : Env cCtx[Γ] → cVal[t] → Prop} {B : ℕ}
    (hb : cE[idOf, B0] P b (fun _ _ => True) 0) (h₁ : cC[idOf, B0] P c₁ Q B)
    (h₂ : cC[idOf, B0] P c₂ Q B) : cC[idOf, B0] P (.ite b c₁ c₂) Q B :=
  (pureAux_iteC (I := ckaTgt) cM[idOf, B0] (Bbody := B) hb
    (h₁.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (h₂.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add B).le

private theorem cCaseOpt0 {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {a t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {e : Expr cOps[idOf, B0] Γ (.opt a)} {cn : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ t}
    {cs : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) (a :: Γ) t}
    {Q : Env cCtx[Γ] → cVal[t] → Prop} {B : ℕ}
    (he : cE[idOf, B0] P e (fun _ _ => True) 0) (hn : cC[idOf, B0] P cn Q B)
    (hs : cC[idOf, B0] (fun ρ' => P (envTl ρ')) cs (fun ρ' y => Q (envTl ρ') y) B) :
    cC[idOf, B0] P (.caseOpt e cn cs) Q B :=
  (pureAux_caseOptC (I := ckaTgt) cM[idOf, B0] (Bbody := B) he (fun _ _ _ _ => trivial)
    (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add B).le

private theorem cBindOpt {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {a t : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ (.opt a)}
    {cn : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) (.opt a :: Γ) t}
    {cs : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) (a :: .opt a :: Γ) t}
    {Q : Env cCtx[Γ] → cVal[t] → Prop} {Bc Bbody B : ℕ}
    (hc : cC[idOf, B0] P c (fun _ _ => True) Bc)
    (hn : cC[idOf, B0] (fun ρ => P (envTl ρ)) cn (fun ρ y => Q (envTl ρ) y) Bbody)
    (hs : cC[idOf, B0] (fun ρ => P (envTl (envTl ρ))) cs (fun ρ y => Q (envTl (envTl ρ)) y) Bbody)
    (hB : Bc + Bbody ≤ B := by omega) :
    cC[idOf, B0] P (.bind c (.caseOpt .v0 cn cs)) Q B :=
  (cBind hc (cCaseOpt0 (cPure .v0) (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl))) <~ hB

private theorem cRetNonePair {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {a b : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {e : Expr cOps[idOf, B0] Γ b} {Qe : Env cCtx[Γ] → cVal[b] → Prop}
    {Qout : Env cCtx[Γ] → cVal[.prod (.opt a) b] → Prop} {B : ℕ}
    (he : cE[idOf, B0] P e Qe 0) (hq : ∀ ρ x, P ρ → Qe ρ x → Qout ρ (none, x)) :
    cC[idOf, B0] P (.ret (.pair .none e)) Qout B :=
  (cRet (liftReE_pair (liftReE_none P) he)).conseq (fun _ h => h)
    (fun ρ y hp ⟨hn, h2⟩ => by rcases y with ⟨y1, y2⟩; dsimp only at hn h2; rw [hn]; exact hq ρ y2 hp h2)
    (Nat.zero_le B)

/-! ## §0. Parametric `CkaOpCerts` + query/sampler helpers -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem bv256_valFitsW (hw64 : 64 ≤ w) (x : BitVec 256) : ValFitsW w sEnc (.base .bv256) x := by
  change (aEnc ℓ Pt .bv256 x).length < 2 ^ w
  rw [aEnc_bv256_len]
  exact lt_of_lt_of_le (by norm_num : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

/-- Reusable `ckaOpMacro` `SessOK` certificate bundle. -/
structure CkaOpCerts (idOf : Party → IdentityKey) (B0 B : ℕ)
    (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (FsSendPre : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop)
    (FsSendPost : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) →
      ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop)
    (FsRecvPre : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop)
    (FsRecvPost : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ ×
        ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop)
    (BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI : ℕ) : Prop where
  ckaInitA : cOpSOK[idOf, B0] .ckaInitA (fun _ _ => True) BinitA
  ckaInitB : cOpSOK[idOf, B0] .ckaInitB (fun _ _ => True) BinitB
  ckaSend : cOpSOK[idOf, B0] .ckaSend (fun _ _ => True) BckaSend
  ckaReceive : cOpSOK[idOf, B0] .ckaReceive (fun _ _ => True) BckaRecv
  prngInit : cOpSOK[idOf, B0] .prngInit (fun _ _ => True) BprngInit
  prngUp : cOpSOK[idOf, B0] .prngUp (fun _ _ => True) BprngUp
  fsInitSender : cOpSOK[idOf, B0] .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS
  fsInitReceiver : cOpSOK[idOf, B0] .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR
  fsSend : SOK (fun ρ => FsSendPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (lREc (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsSend))
    (fun ρ y => FsSendPost (envHd ρ) y) BfsSend
  fsReceive : SOK (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (lREc (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B)))
    (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv
  eqT : cOpSOK[idOf, B0] .eqT (fun _ _ => True) BeqT
  lamI : cOpSOK[idOf, B0] .lamI (fun _ _ => True) BlamI

theorem CkaOpCerts.toStartRecv {idOf : Party → IdentityKey} {B0 B : ℕ}
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI : ℕ}
    (h : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI) :
    StartRecvOpCerts (I := ckaTgt) (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR :=
  ⟨h.eqT, h.ckaReceive, h.prngUp, h.fsInitReceiver⟩

theorem liftReE_ckaOp_rel {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop}
    {a : Expr cOps[idOf, B0] Γ (cOps[idOf, B0].dom o)}
    {Qarg : cVal[cOps[idOf, B0].dom o] → Prop}
    {Qpost : cVal[cOps[idOf, B0].dom o] → cVal[cOps[idOf, B0].cod o] → Prop} {Ba Bop : ℕ}
    (hop : SOK (fun ρ => Qarg (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (lREc (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o))
      (fun ρ y => Qpost (envHd ρ) y) Bop)
    {Qpa : Env cCtx[Γ] → cVal[cOps[idOf, B0].dom o] → Prop}
    (ha : cE[idOf, B0] P a Qpa Ba) (hq : ∀ ρ x, P ρ → Qpa ρ x → Qarg x)
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ) :
    let M := cM[idOf, B0]
    SOK P (lREc (compilePureAuxExpr M (.op o a))) (fun ρ y => ∃ x, Qpa ρ x ∧ Qpost x y) (Ba + Bop) :=
  liftReE_letE ha ((liftReE_callPureMacroAux (I := ckaTgt) (A := A) (Wd := Wd)
    (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ hop).conseq
    (fun ρ h => by simpa [envHd, envTl] using ⟨hq (envTl ρ) (envHd ρ) h.1 h.2, haux (envTl ρ) h.1⟩)
    (fun ρ y h hy => ⟨envHd ρ, h.2, hy⟩) le_rfl)

theorem liftReE_ckaOp {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop}
    {a : Expr cOps[idOf, B0] Γ (cOps[idOf, B0].dom o)}
    {Qpost : cVal[cOps[idOf, B0].cod o] → Prop} {Ba Bop : ℕ}
    (hop : cOpSOK[idOf, B0] o (fun _ y => Qpost y) Bop)
    (ha : cE[idOf, B0] P a (fun _ _ => True) Ba) (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ) :
    let M := cM[idOf, B0]
    SOK P (lREc (compilePureAuxExpr M (.op o a))) (fun _ y => Qpost y) (Ba + Bop) :=
  (liftReE_ckaOp_rel o (hop.conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl)
    ha (fun _ _ _ _ => trivial) haux).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl

@[expose] def toRedCKATag : CryptoGames.CKA.CKATag → CKATag
  | .send => .send | .sendBad => .sendBad | .chall => .chall | .receive => .receive | .corr => .corr

private theorem liftReC_ckaSamp_any {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop} {Bs : ℕ}
    (s : CryptoGames.CKA.CKASamp) (hs : s = .kr ∨ s = .kc ∨ s = .ccoins)
    (hBs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    cC[idOf, B0] P (Comp.sample (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt) (Γ := Γ) s .unit)
      (fun _ _ => True) Bs := by
  rcases hs with rfl | rfl | rfl <;>
  · dsimp only [compilePureAuxComp, callMacroAux, ckaPureAuxBundle, ckaSampMacro, Comp.renameM,
      Expr.renameM]
    exact (liftReC_bind_ok (I := ckaTgt) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (Bc := 0) (Bk := Bs) (by rw [liftReC_ret_eq]; exact (liftReE_unit P) <~T le_rfl)
      (liftReC_sample_bv256_unit (I := ckaTgt) (A := A) (Wd := Wd)
        (fun _ _ => hBs) (fun x => bv256_valFitsW hw64 x))) <~T (Nat.zero_add Bs).le

theorem liftReC_ckaSamp_kr {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop} {Bs : ℕ}
    (hBs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    let M := cM[idOf, B0]
    SOK P (lRCc (compilePureAuxComp M
      (Comp.sample (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt) (Γ := Γ) .kr .unit)))
      (fun _ _ => True) Bs := liftReC_ckaSamp_any hw64 .kr (.inl rfl) hBs

theorem liftReC_ckaSamp_kc {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop} {Bs : ℕ}
    (hBs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    let M := cM[idOf, B0]
    SOK P (lRCc (compilePureAuxComp M
      (Comp.sample (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt) (Γ := Γ) .kc .unit)))
      (fun _ _ => True) Bs := liftReC_ckaSamp_any hw64 .kc (.inr (.inl rfl)) hBs

theorem liftReC_ckaSamp_ccoins {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop} {Bs : ℕ}
    (hBs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    let M := cM[idOf, B0]
    SOK P (lRCc (compilePureAuxComp M
      (Comp.sample (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt) (Γ := Γ) .ccoins .unit)))
      (fun _ _ => True) Bs := liftReC_ckaSamp_any hw64 .ccoins (.inr (.inr rfl)) hBs

theorem liftReC_ckaQuery (idOf : Party → IdentityKey) (B0 : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (g : CryptoGames.CKA.CKATag) {Bq Ba : ℕ}
    (hWq : ∀ x, Wd.q (.inr (.inr (toRedCKATag g))) x ≤ Bq)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop}
    (a : Expr cOps[idOf, B0] Γ ((ckaSrcIface ℓ Pt).dom g))
    (ha : cE[idOf, B0] P a (fun _ _ => True) Ba) :
    let M := cM[idOf, B0]
    SOK P (lRCc (compilePureAuxComp M
      (Comp.query (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt) g a))) (fun _ _ => True) (Ba + Bq) := by
  intro M
  cases g <;>
    (dsimp only [compilePureAuxComp, M, ckaPureAuxBundle]
     exact liftReC_bind_ok (I := ckaTgt) (by rw [liftReC_ret_eq]; exact ha)
       ((ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) Γ _ 512 0 le_rfl hWq).conseq
         (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))

private theorem cQuery0 {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (g : CryptoGames.CKA.CKATag) {Bq : ℕ}
    (hWq : ∀ x, Wd.q (.inr (.inr (toRedCKATag g))) x ≤ Bq)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env cCtx[Γ] → Prop}
    (a : Expr cOps[idOf, B0] Γ ((ckaSrcIface ℓ Pt).dom g))
    (hno : ExprOps (fun _ => False) a := by
      simp only [ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, and_self]; try trivial)
    (hf : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] a) ρ := by
      intro _ _ _
      simp only [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, and_self]
      try trivial) :
    cC[idOf, B0] P (Comp.query (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt) g a) (fun _ _ => True) Bq :=
  (liftReC_ckaQuery idOf B0 hw64 hPt g hWq a (cPure a hno hf)) <~T (Nat.zero_add Bq).le

/-! ## §1. Unified `initCKAEStateC` & `initCKAShiftedEStateC` -/

@[expose] def initCkaEsPost
    (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (es : cVal[ckaEsTy]) : Prop :=
  let vA := es.1.1.1; let vB := es.1.1.2
  es.2.2 = false ∧ es.1.2.2.1 = false ∧
    es.1.2.2.2.1 = (0, 0) ∧ es.1.2.2.2.2.1 = (0, 0) ∧
    es.1.2.2.2.2.2.2.1 = [] ∧ es.1.2.2.2.2.2.2.2.1 = [] ∧
    es.1.2.2.2.2.2.2.2.2.2.2.1 = [] ∧ es.1.2.2.2.2.2.2.2.2.2.2.2 = [] ∧
    vA.2.2.1 = none ∧ vA.2.2.2.2.2.2 = 0 ∧
    (∃ rs, (∀ k, vA.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
    (∃ ss, vB.2.2.1 = some ss ∧ SsInitPost ss) ∧ vB.2.2.2.2.2.2 = 0 ∧ (∀ k, vB.2.2.2.1 k = none)

abbrev ckaShiftedSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    Iface (ckaSrcSig ℓ Pt) (unifSpec + CkaG Pt) := ckaSrcIface ℓ Pt

private theorem initCkaEs_outer_core {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    {SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {BprngInit BprngUp BfsInitS BfsInitR BlamI BsBv256 Bb Bpair : ℕ}
    (hPrngInitOp : cOpSOK[idOf, B0] .prngInit (fun _ _ => True) BprngInit)
    (hLamOp : cOpSOK[idOf, B0] .lamI (fun _ _ => True) BlamI)
    (hPrngUpOp : cOpSOK[idOf, B0] .prngUp (fun _ _ => True) BprngUp)
    (hFsInitSOp : cOpSOK[idOf, B0] .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hFsInitROp : cOpSOK[idOf, B0] .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {hsT : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ)
    (bE : Expr cOps[idOf, B0] Γ .bool) (hb : cE[idOf, B0] P bE (fun _ _ => True) Bb)
    (pairC : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) ((.base .kr) :: .bool :: Γ)
      (.prod (.opt (.base .γ)) (.opt (.base .γ))))
    (hPair : cC[idOf, B0] (fun ρ => (P (envTl (envTl ρ)) ∧ True) ∧ True) pairC (fun _ _ => True) Bpair)
    (γAE γBE : Expr cOps[idOf, B0]
      ((.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ) (.opt (.base .γ)))
    (hγA : cE[idOf, B0] (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True) γAE (fun _ _ => True) 0)
    (hγB : cE[idOf, B0] (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True) γBE (fun _ _ => True) 0)
    (hsE : Expr cOps[idOf, B0]
      ((.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ) hsT)
    (hhsNo : ExprOps (fun _ => False) hsE)
    (hhsFit : ∀ ρ, ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] hsE) ρ) :
    let O' := cOps[idOf, B0]
    let Γp := (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ
    let eOut : Expr O' Γp (.prod (.base .sig) (.base .k)) :=
      Expr.op (O := O') CKAOp.prngUp (.pair (Expr.op (O := O') CKAOp.prngInit .v1)
        (Expr.op (O := O') CKAOp.lamI .unit))
    let eMk := mkPartiesE (O' := O') (γvT := .opt (.base .γ)) γAE γBE (.fst eOut)
      (Expr.op (O := O') CKAOp.fsInitSender (.snd eOut))
      (Expr.op (O := O') CKAOp.fsInitReceiver (.snd eOut))
    let eEs : Expr O' Γp (.prod (cGsTy ckaVpTy) (.prod hsT .bool)) :=
      .pair (.pair (.pair (.fst eMk) (.snd eMk))
        (.pair .v2 (.pair (.bool false) (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 0))
          (.pair .none (.pair .nil (.pair .nil
            (.pair (.pair (.tconst (.tconst (.bool false))) (.tconst (.tconst (.bool false))))
              (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) (.pair .nil .nil)))))))))))
        (.pair hsE (.bool false))
    cC[idOf, B0] P (.bind (.ret bE) (.bind (.sample (I := ckaSrcIface ℓ Pt) CKASamp.kr .unit)
        (.bind pairC (.ret eEs))) : Comp O' (ckaSrcIface ℓ Pt) Γ _)
      (fun _ (es : cVal[.prod (cGsTy ckaVpTy) (.prod hsT .bool)]) =>
        let vA := es.1.1.1; let vB := es.1.1.2
        es.2.2 = false ∧
        es.1.2.2 = (false, (0, 0), (0, 0), none, [], [],
          (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) ∧
        vA.2.2.1 = none ∧ vA.2.2.2.2.2.2 = 0 ∧
        (∃ rs, (∀ k, vA.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
        (∃ ss, vB.2.2.1 = some ss ∧ SsInitPost ss) ∧ vB.2.2.2.2.2.2 = 0 ∧
        (∀ k, vB.2.2.2.1 k = none))
      (Bb + (BsBv256 + Bpair +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))) := by
  intro O' Γp eOut eMk eEs
  have h0 : Fits w 0 := fits_small hw64 (by norm_num)
  refine (cBind (Bk := BsBv256 + (Bpair + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)))
    (cRet hb) ?_) <~ (by omega)
  refine cBind (liftReC_ckaSamp_any (idOf := idOf) (B0 := B0) (Γ := .bool :: Γ) hw64 .kr (.inl rfl) hBv) ?_
  refine cBind (idOf := idOf) (B0 := B0) (Γ := (.base .kr) :: .bool :: Γ)
    (Bk := 6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR) hPair ?_
  refine cRet (idOf := idOf) (B0 := B0) (Γ := Γp) ?_
  let Pp : Env cCtx[Γp] → Prop := fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True
  have hAuxP : ∀ ρ, Pp ρ → cAux[idOf, Γp] ρ := fun ρ h => by simp only [Γp, c_auxVar_cons]; exact haux _ h.1.1.1
  have hOut : cE[idOf, B0] Pp eOut (fun _ _ => True) (BprngInit + BlamI + BprngUp) :=
    (liftReE_ckaOp .prngUp hPrngUpOp (a := .pair (Expr.op (O := O') .prngInit .v1) (Expr.op (O := O') .lamI .unit))
      ((liftReE_pair
        ((liftReE_ckaOp .prngInit hPrngInitOp (a := .v1) (cPure (idOf := idOf) (B0 := B0) (Γ := Γp) .v1) hAuxP) <~T
          (Nat.zero_add _).le)
        ((liftReE_ckaOp .lamI hLamOp (a := .unit) (cPure (idOf := idOf) (B0 := B0) (Γ := Γp) .unit) hAuxP) <~T
          (Nat.zero_add _).le)) <~T le_rfl) hAuxP) <~T le_rfl
  have hSS := liftReE_ckaOp .fsInitSender hFsInitSOp (a := .snd eOut) ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hRS := liftReE_ckaOp .fsInitReceiver hFsInitROp (a := .snd eOut) ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hMk : cE[idOf, B0] Pp eMk
      (fun _ p => p.1.2.2.1 = none ∧ p.1.2.2.2.2.2.2 = 0 ∧
        (∃ rs, (∀ k, p.1.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
        (∃ ss, p.2.2.2.1 = some ss ∧ SsInitPost ss) ∧ p.2.2.2.2.2.2.2 = 0 ∧
        (∀ k, p.2.2.2.2.1 k = none))
      (3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) := by
    let S5 : Ty (ckaSrcSig ℓ Pt) := .prod (.opt (.base .γ)) (.prod (.opt (.base .γ))
      (.prod (.base .sig) (.prod (.base .ss) (.base .rs))))
    dsimp only [eMk, mkPartiesE]
    refine (liftReE_letE (Be := 3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) (Bb := 0)
      (Qa := fun _ (y : cVal[S5]) => SsInitPost y.2.2.2.1 ∧ RsInitPost y.2.2.2.2)
      ((liftReE_pair hγA (liftReE_pair hγB (liftReE_pair (liftReE_fst hOut)
        (liftReE_pair hSS hRS)))).conseq (fun _ h => h) (fun _ _ _ hy => ⟨hy.2.2.2.1, hy.2.2.2.2⟩)
        (by omega)) ?_) <~ (by omega)
    refine cNoOps (idOf := idOf) (B0 := B0) (Γ := S5 :: Γp) _ ?_ ?_ ?_
    · simp [vpMk, ExprOps, Expr.v0]
    · intro _ _ _; simp [vpMk, compilePureAuxExpr, exprFitsW, Expr.v0, h0]
    · intro ρ hp _
      rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, r⟩
      refine ⟨rfl, rfl, ⟨rsA, fun k => ?_, hp.2.2⟩, ⟨ssB, rfl, hp.2.1⟩, rfl, fun _ => rfl⟩
      simp only [vpMk, compilePureAuxExpr, Expr.eval, Expr.v0, ReductionDsl.MacroLift.mapVarAux,
        Env.get_cons_zero]
      by_cases hk : k = 0 <;> simp [hk]
  let r1T : Ty (ckaSrcSig ℓ Pt) := .prod .bool (.prod .bool (.prod (.prod .nat .nat)
    (.prod (.prod .nat .nat) (.prod (.opt .nat) (.prod (.list cRecTy)
      (.prod (.list (.prod .bool (.prod .nat .nat))) (.prod (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool)))
        (.prod (.prod (.tbl .nat) (.tbl .nat)) (.prod (.list .nat) (.list (.prod .bool .nat)))))))))))
  let eRest1 : Expr O' Γp r1T := .pair .v2 (.pair (.bool false) (.pair (.pair (.nat 0) (.nat 0))
    (.pair (.pair (.nat 0) (.nat 0)) (.pair .none (.pair .nil (.pair .nil
      (.pair (.pair (.tconst (.tconst (.bool false))) (.tconst (.tconst (.bool false))))
        (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) (.pair .nil .nil)))))))))
  have hRest1 : cE[idOf, B0] Pp eRest1
      (fun _ r1 => r1.2 = (false, (0, 0), (0, 0), none, [], [],
        (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], [])) 0 :=
    cNoOps eRest1 (by simp [eRest1, ExprOps, Expr.v2])
      (fun _ _ _ => by simp [eRest1, compilePureAuxExpr, exprFitsW, Expr.v2, h0])
      (fun _ _ _ => by simp [eRest1, compilePureAuxExpr, Expr.eval])
  have hRest2 : cE[idOf, B0] Pp (.pair hsE (.bool false)) (fun _ r2 => r2.2 = false) 0 :=
    cNoOps (.pair hsE (.bool false)) ⟨hhsNo, trivial⟩ (fun ρ hp hρ => ⟨hhsFit ρ hp hρ, trivial⟩) (fun _ _ _ => rfl)
  refine (liftReE_pair (liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk)) hRest1) hRest2).conseq
    (fun _ h => h) ?_ (by omega)
  rintro _ y _ ⟨⟨⟨⟨p1, hp1, hp1Eq⟩, ⟨p2, hp2, hp2Eq⟩⟩, hr1⟩, hr2⟩
  exact ⟨hr2, hr1, by rw [hp1Eq]; exact hp1.1, by rw [hp1Eq]; exact hp1.2.1,
    by rw [hp1Eq]; exact hp1.2.2.1, by rw [hp2Eq]; exact hp2.2.2.2.1,
    by rw [hp2Eq]; exact hp2.2.2.2.2.1, by rw [hp2Eq]; exact hp2.2.2.2.2.2⟩

private theorem initCKAEStateC_full (idOf : Party → IdentityKey) (B0 B : ℕ) (hw64 : 64 ≤ w)
    (mo : Mode) {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (bE : Expr cOps[idOf, B0] Γ .bool) {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ) {Bb : ℕ} (hb : cE[idOf, B0] P bE (fun _ _ => True) Bb) :
    cC[idOf, B0] P (initCKAEStateC mo bE : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ ckaEsTy)
      (fun _ es =>
        let vA := es.1.1.1; let vB := es.1.1.2
        es.2.2 = false ∧
        es.1.2.2 = (false, (0, 0), (0, 0), none, [], [],
          (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) ∧
        vA.2.2.1 = none ∧ vA.2.2.2.2.2.2 = 0 ∧
        (∃ rs, (∀ k, vA.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
        (∃ ss, vB.2.2.1 = some ss ∧ SsInitPost ss) ∧ vB.2.2.2.2.2.2 = 0 ∧
        (∀ k, vB.2.2.2.1 k = none))
      (Bb + (2 * BsBv256 + (BinitA + BinitB) +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))) := by
  let Γp := (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ
  refine (initCkaEs_outer_core (Bpair := BsBv256 + (BinitA + BinitB)) hw64 hOps.prngInit hOps.lamI
    hOps.prngUp hOps.fsInitSender hOps.fsInitReceiver hBv haux bE hb _ ?_ (.fst .v0) (.snd .v0)
    (cPure (idOf := idOf) (B0 := B0) (Γ := Γp) (.fst .v0))
    (cPure (idOf := idOf) (B0 := B0) (Γ := Γp) (.snd .v0)) (.tconst .none) (by simp [ExprOps])
    (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW])) <~ (by omega)
  refine cIte0 (B := BsBv256 + (BinitA + BinitB)) (cPure (.bool mo.tL.isNone)) ?_
    ((cRet (cPure (idOf := idOf) (B0 := B0) (Γ := (.base .kr) :: .bool :: Γ) (.pair .none .none))) <~T
      (Nat.zero_le _))
  refine cBind (liftReC_ckaSamp_any (idOf := idOf) (B0 := B0) (Γ := (.base .kr) :: .bool :: Γ) hw64 .kc (.inr (.inl rfl)) hBv) ?_
  refine cRet (idOf := idOf) (B0 := B0) (Γ := (.base .kc) :: (.base .kr) :: .bool :: Γ) ?_
  have hAuxKC : ∀ ρ : Env cCtx[(.base .kc) :: (.base .kr) :: .bool :: Γ],
      (((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True) → cAux[idOf, _] ρ :=
    fun ρ h => by simp only [c_auxVar_cons]; exact haux _ h.1.1.1
  exact (liftReE_pair (liftReE_some (liftReE_ckaOp .ckaInitA hOps.ckaInitA (cPure .v0) hAuxKC))
    (liftReE_some (liftReE_ckaOp .ckaInitB hOps.ckaInitB (cPure .v0) hAuxKC))) <~T (by omega)

theorem initCKAEStateC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ) (hw64 : 64 ≤ w) (mo : Mode)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (bE : Expr cOps[idOf, B0] Γ .bool) {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ) {Bb : ℕ} (hb : cE[idOf, B0] P bE (fun _ _ => True) Bb) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ ckaEsTy := initCKAEStateC mo bE
    SOK P (lRCc (compilePureAuxComp M c)) (fun _ es => initCkaEsPost SsInitPost RsInitPost es)
      (Bb + (2 * BsBv256 + (BinitA + BinitB) +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))) :=
  (initCKAEStateC_full idOf B0 B hw64 mo hOps hBv bE haux hb).conseq (fun _ h => h)
    (fun _ _ _ ⟨h1, hr1, h3, h4, h5, h6, h7, h8⟩ =>
      ⟨h1, congrArg Prod.fst hr1, congrArg (fun z => z.2.1) hr1,
        congrArg (fun z => z.2.2.1) hr1, congrArg (fun z => z.2.2.2.2.1) hr1,
        congrArg (fun z => z.2.2.2.2.2.1) hr1, congrArg (fun z => z.2.2.2.2.2.2.2.2.1) hr1,
        congrArg (fun z => z.2.2.2.2.2.2.2.2.2) hr1, h3, h4, h5, h6, h7, h8⟩) le_rfl

theorem initCKAEStateC_gsOK_sessOK (idOf : Party → IdentityKey) (B0 B epCap maxAccCap : ℕ)
    (hw64 : 64 ≤ w) (mo : Mode)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {VpOK : cVal[ckaVpTy] → Prop} {RecOK : cVal[cRecTy] → Prop}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {P : Env cCtx[[.unit]] → Prop} (haux : ∀ ρ, P ρ → cAux[idOf, [.unit]] ρ)
    (hvA : ∀ v : cVal[ckaVpTy], v.2.2.1 = none → v.2.2.2.2.2.2 = 0 →
      (∃ rs, (∀ k, v.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) → VpOK v)
    (hvB : ∀ v : cVal[ckaVpTy], (∃ ss, v.2.2.1 = some ss ∧ SsInitPost ss) → v.2.2.2.2.2.2 = 0 →
      (∀ k, v.2.2.2.1 k = none) → VpOK v) :
    let M := cM[idOf, B0]
    SOK P (lRCc (compilePureAuxComp M (initCKAEStateC mo (.bool false))))
      (fun _ es => GsOK (fSortCKA ℓ Pt) epCap 0 maxAccCap 0 VpOK RecOK es.1)
      (2 * BsBv256 + (BinitA + BinitB) +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)) :=
  (initCKAEStateC_full idOf B0 B hw64 mo hOps hBv (.bool false) haux (cPure (.bool false))).conseq
    (fun _ h => h) (fun _ y _ ⟨_, hr1, hA1, hA2, hA3, hB1, hB2, hB3⟩ => by
      rcases y with ⟨⟨⟨vA, vB⟩, b, rest⟩, _⟩; change rest = _ at hr1; rw [hr1]
      exact gsOK_init vA vB b (hvA vA hA1 hA2 hA3) (hvB vB hB1 hB2 hB3)) (Nat.zero_add _).le

/-- **`GsOK`-producing `SessOK` for `(redCKAAuthDFShiftedPaperGenProg …).init`**. -/
theorem redCKAAuthDFShiftedPaperGenProg_init_gsOK_sessOK
    {B0 L B Δcka qep maxSkip l tStarH tStar epCap maxAccCap : ℕ}
    (idOf : Party → IdentityKey) (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {VpOK : cVal[ckaVpTy] → Prop} {RecOK : cVal[cRecTy] → Prop}
    {BprngInit BprngUp BfsInitS BfsInitR BlamI BsBv256 BqCr : ℕ}
    (hPrngInitOp : cOpSOK[idOf, B0] .prngInit (fun _ _ => True) BprngInit)
    (hLamOp : cOpSOK[idOf, B0] .lamI (fun _ _ => True) BlamI)
    (hPrngUpOp : cOpSOK[idOf, B0] .prngUp (fun _ _ => True) BprngUp)
    (hFsInitSOp : cOpSOK[idOf, B0] .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hFsInitROp : cOpSOK[idOf, B0] .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {P : Env cCtx[[.unit]] → Prop} (haux : ∀ ρ, P ρ → cAux[idOf, [.unit]] ρ)
    (hvA : ∀ v : cVal[ckaVpTy], v.2.2.1 = none → v.2.2.2.2.2.2 = 0 →
      (∃ rs, (∀ k, v.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) → VpOK v)
    (hvB : ∀ v : cVal[ckaVpTy], (∃ ss, v.2.2.1 = some ss ∧ SsInitPost ss) → v.2.2.2.2.2.2 = 0 →
      (∀ k, v.2.2.2.1 k = none) → VpOK v) :
    let R : CostedReduction cOps[idOf, B0] (ckaShiftedSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _
        .unit .unit .bool .bool :=
      redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar
    SOK P (lRCc (compilePureAuxComp cM[idOf, B0] R.init))
      (fun _ y => GsOK (fSortCKA ℓ Pt) epCap 0 maxAccCap 0 VpOK RecOK y.2.1)
      (BsBv256 + 2 * BqCr + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)) := by
  intro R; dsimp only [R, redCKAAuthDFShiftedPaperGenProg]
  refine (cBind (Qa := fun _ (es : cVal[ckaShiftedEsTy]) => GsOK (fSortCKA ℓ Pt) epCap 0 maxAccCap 0 VpOK RecOK es.1)
    ?_ (cRet (cNoOps (.pair .unit .v0) (by simp [ExprOps, Expr.v0])
      (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
      (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)))) <~ (Nat.add_zero _).le
  let Γp : List (Ty (ckaSrcSig ℓ Pt)) :=
    (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: [.unit]
  refine (initCkaEs_outer_core (Bpair := 2 * BqCr) hw64 hPrngInitOp hLamOp hPrngUpOp hFsInitSOp
    hFsInitROp hBv haux (.bool false) (cPure (.bool false)) _ ?_ .none .none
    (cPure (idOf := idOf) (B0 := B0) (Γ := Γp) .none) (cPure (idOf := idOf) (B0 := B0) (Γ := Γp) .none)
    (.pair (.tconst .none) .v0) (by simp [ExprOps, Expr.v0])
    (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])).conseq (fun _ h => h)
    (fun _ y _ ⟨_, hr1, hA1, hA2, hA3, hB1, hB2, hB3⟩ => by
      rcases y with ⟨⟨⟨vA, vB⟩, b, rest⟩, _⟩; change rest = _ at hr1; rw [hr1]
      exact gsOK_init vA vB b (hvA vA hA1 hA2 hA3) (hvB vB hB1 hB2 hB3)) (Nat.zero_add _).le
  refine cIte0 (B := 2 * BqCr) (cPure (.bool (decide (1 ≤ l)))) ?_
    ((cRet (cPure (idOf := idOf) (B0 := B0) (Γ := (.base .kr) :: .bool :: [.unit]) (.pair .none .none))) <~T
      (Nat.zero_le _))
  refine SessOK.conseq (Q := fun _ _ => True) (cBind (Bk := BqCr + 0) (cQuery0 hw64 hPt .corr hWCr (.bool false)) ?_)
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  refine cBind (Bk := 0) (cQuery0 (idOf := idOf) (B0 := B0)
    (Γ := (.opt (.base .γ)) :: (.base .kr) :: .bool :: [.unit]) hw64 hPt .corr hWCr (.bool true)) ?_
  exact cRet (cPure (.pair .v1 .v0))

/-! ## §2. Unified `ckaStartSendC` & `ckaShiftedStartSendC` -/

@[expose] def startSendAnsPost (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop) :
    Option (Option (ckaStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (Pt × (BitVec 256 × (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote))) → Prop
  | some (_, (_, (_, ss))) => SsInitPost ss
  | none => True

abbrev shiftedStartSendAnsPost := @startSendAnsPost

/-- Shared shifted guard `¬ (l < x + 1)` with `x ≤ epCap` (`0` work, shared by StartSend/Commit/Reveal). -/
private theorem ckaShifted_le_add1_sessOK {idOf : Party → IdentityKey} {B0 : ℕ} (l epCap : ℕ)
    (hL0 : Fits w l) (hEp1 : Fits w (epCap + 1)) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env cCtx[Γ] → Prop} (xE : Expr cOps[idOf, B0] Γ .nat)
    (hx : cE[idOf, B0] P xE (fun _ x => x ≤ epCap) 0) :
    cE[idOf, B0] P (.not (.lt (.nat l) (.add xE (.nat 1)))) (fun _ _ => True) 0 :=
  (liftReE_not (liftReE_lt (liftReE_nat P l hL0) (liftReE_add hx
    (liftReE_nat P 1 (lt_of_le_of_lt (by omega) hEp1))
    (fun _ _ _ _ hx' hy => by subst hy; exact lt_of_le_of_lt (Nat.succ_le_succ hx') hEp1)))) <~T le_rfl

private theorem ckaStartSend_emit {idOf : Party → IdentityKey} {B0 : ℕ}
    {SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop} {BprngUp BfsInitS : ℕ}
    (hPrngUpOp : cOpSOK[idOf, B0] .prngUp (fun _ _ => True) BprngUp)
    (hFsInitSOp : cOpSOK[idOf, B0] .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    {Γs : List (Ty (ckaSrcSig ℓ Pt))} {hsT : Ty (ckaSrcSig ℓ Pt)} {Ps : Env cCtx[Γs] → Prop}
    (hAuxS : ∀ ρ, Ps ρ → cAux[idOf, Γs] ρ)
    (γE : Expr cOps[idOf, B0] Γs (.opt (.base .γ))) (tE : Expr cOps[idOf, B0] Γs (.base .t))
    (σE : Expr cOps[idOf, B0] Γs (.base .sig)) (iE : Expr cOps[idOf, B0] Γs (.base .i))
    (hsE : Expr cOps[idOf, B0] Γs hsT)
    (hγ : cE[idOf, B0] Ps γE (fun _ _ => True) 0)
    (ht : cE[idOf, B0] Ps tE (fun _ _ => True) 0)
    (hσ : cE[idOf, B0] Ps σE (fun _ _ => True) 0)
    (hi : cE[idOf, B0] Ps iE (fun _ _ => True) 0)
    (hhs : cE[idOf, B0] Ps hsE (fun _ _ => True) 0) :
    let eP : Expr cOps[idOf, B0] Γs (.prod (.base .sig) (.base .k)) :=
      Expr.op (O := cOps[idOf, B0]) CKAOp.prngUp (.pair σE iE)
    cE[idOf, B0] Ps (.pair (.some (.pair γE (.pair tE (.pair (.fst eP)
        (Expr.op (O := cOps[idOf, B0]) CKAOp.fsInitSender (.snd eP)))))) hsE)
      (fun _ y => startSendAnsPost SsInitPost y.1) (2 * BprngUp + BfsInitS) := by
  intro eP
  have hP := (liftReE_ckaOp .prngUp hPrngUpOp (a := .pair σE iE) ((liftReE_pair hσ hi) <~T le_rfl) hAuxS) <~T
    (Nat.zero_add _).le
  have hSS := liftReE_ckaOp .fsInitSender hFsInitSOp (a := .snd eP) ((liftReE_snd hP) <~T le_rfl) hAuxS
  exact (liftReE_pair (liftReE_some (liftReE_pair hγ (liftReE_pair ht
    (liftReE_pair (liftReE_fst hP) hSS)))) hhs).conseq (fun _ h => h)
    (fun _ _ _ hy => by rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩; rw [hEq]; exact h1.2.2.2) (by omega)

private theorem ckaStartSend_corrArm {idOf : Party → IdentityKey} {B0 : ℕ}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop} {BprngUp BfsInitS BqCr : ℕ}
    (hPrngUpOp : cOpSOK[idOf, B0] .prngUp (fun _ _ => True) BprngUp)
    (hFsInitSOp : cOpSOK[idOf, B0] .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hsT : Ty (ckaSrcSig ℓ Pt)) {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ)
    (eNoneHs : Expr cOps[idOf, B0] ((.opt (.base .γ)) :: (.prod (.base .t) (.base .i)) ::
      (.opt (.prod (.base .t) (.base .i))) :: (.prod hsT (.prod .bool (.prod .nat
        (.prod (.opt (.base .γ)) (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ) hsT)
    (hNoneNo : ExprOps (fun _ => False) eNoneHs)
    (hNoneFit : ∀ ρ, EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] eNoneHs) ρ)
    (eSomeγ : Expr cOps[idOf, B0] ((.base .γ) :: (.opt (.base .γ)) :: (.prod (.base .t) (.base .i)) ::
      (.opt (.prod (.base .t) (.base .i))) :: (.prod hsT (.prod .bool (.prod .nat
        (.prod (.opt (.base .γ)) (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ) (.opt (.base .γ)))
    (eSomeHs : Expr cOps[idOf, B0] ((.base .γ) :: (.opt (.base .γ)) :: (.prod (.base .t) (.base .i)) ::
      (.opt (.prod (.base .t) (.base .i))) :: (.prod hsT (.prod .bool (.prod .nat
        (.prod (.opt (.base .γ)) (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ) hsT)
    (hSomeγ : cE[idOf, B0] (fun ρ => P (envTl (envTl (envTl (envTl (envTl ρ)))))) eSomeγ (fun _ _ => True) 0)
    (hSomeHsNo : ExprOps (fun _ => False) eSomeHs)
    (hSomeHsFit : ∀ ρ, EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] eSomeHs) ρ) :
    let O' := cOps[idOf, B0]
    let argsT : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
      (.prod (.base .sig) (.opt (.base .ccoins))))))
    let Γti := (.prod (.base .t) (.base .i)) :: (.opt (.prod (.base .t) (.base .i))) :: argsT :: Γ
    let Γ4 := (.base .γ) :: (.opt (.base .γ)) :: Γti
    let eP4 : Expr O' Γ4 (.prod (.base .sig) (.base .k)) :=
      Expr.op (O := O') CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) (.snd .v2))
    cC[idOf, B0] (fun ρ => P (envTl (envTl (envTl ρ))))
      (.bind (Comp.query (O := O') (I := ckaSrcIface ℓ Pt) CryptoGames.CKA.CKATag.corr (.fst (.snd .v2)))
        (.caseOpt .v0 (.ret (.pair .none eNoneHs))
          (.ret (.pair (.some (.pair eSomeγ (.pair (.fst .v2)
            (.pair (.fst eP4) (Expr.op (O := O') CKAOp.fsInitSender (.snd eP4)))))) eSomeHs))) :
        Comp O' (ckaSrcIface ℓ Pt) Γti
          (.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) hsT))
      (fun _ y => startSendAnsPost SsInitPost y.1) (BqCr + 2 * BprngUp + BfsInitS) := by
  intro O' argsT Γti Γ4 eP4
  refine cBindOpt (Bbody := 2 * BprngUp + BfsInitS) (cQuery0 hw64 hPt .corr hWCr (.fst (.snd .v2)))
    (cRetNonePair (cPure eNoneHs hNoneNo (fun ρ _ hρ => hNoneFit ρ hρ)) (fun _ _ _ _ => trivial))
    (cRet (ckaStartSend_emit hPrngUpOp hFsInitSOp
      (fun ρ h => by simp only [c_auxVar_cons]; exact haux _ h) eSomeγ (.fst .v2)
      (.fst (.snd (.snd (.snd (.snd .v4))))) (.snd .v2) eSomeHs hSomeγ
      (cPure (idOf := idOf) (B0 := B0) (Γ := Γ4) (.fst .v2))
      (cPure (.fst (.snd (.snd (.snd (.snd .v4)))))) (cPure (idOf := idOf) (B0 := B0) (Γ := Γ4) (.snd .v2))
      (cPure eSomeHs hSomeHsNo (fun ρ _ hρ => hSomeHsFit ρ hρ)))) (by omega)

private theorem ckaStartSend_outer_core {idOf : Party → IdentityKey} {B0 : ℕ}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (tH : ℕ) (htH : Fits w tH)
    {SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {BckaSend BprngUp BfsInitS BsBv256 BqCh BqS BqSB BqCr : ℕ}
    (hCkaSendOp : cOpSOK[idOf, B0] .ckaSend (fun _ _ => True) BckaSend)
    (hPrngUpOp : cOpSOK[idOf, B0] .prngUp (fun _ _ => True) BprngUp)
    (hFsInitSOp : cOpSOK[idOf, B0] .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ BqCh) (hWS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ BqS)
    (hWSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ BqSB)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hsT : Ty (ckaSrcSig ℓ Pt))
    (hE : Expr cOps[idOf, B0] Γ hsT) (pE : Expr cOps[idOf, B0] Γ .bool)
    (tE : Expr cOps[idOf, B0] Γ .nat) (γvE : Expr cOps[idOf, B0] Γ (.opt (.base .γ)))
    (σE : Expr cOps[idOf, B0] Γ (.base .sig)) (rE : Expr cOps[idOf, B0] Γ (.opt (.base .ccoins)))
    {P : Env cCtx[Γ] → Prop} {Qt : ℕ → Prop} (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ)
    {Bh Bp Bt Bγ Bσ Br : ℕ}
    (hh : cE[idOf, B0] P hE (fun _ _ => True) Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (ht : cE[idOf, B0] P tE (fun _ t => Qt t) Bt) (hγ : cE[idOf, B0] P γvE (fun _ _ => True) Bγ)
    (hσ : cE[idOf, B0] P σE (fun _ _ => True) Bσ) (hr : cE[idOf, B0] P rE (fun _ _ => True) Br)
    (kTi : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt)
      ((.prod (.base .t) (.base .i)) :: (.opt (.prod (.base .t) (.base .i))) ::
        (.prod hsT (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
          (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ)
      (.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) hsT))
    (hkTi : cC[idOf, B0]
      (fun ρ : Env cCtx[(.prod (.base .t) (.base .i)) :: (.opt (.prod (.base .t) (.base .i))) ::
          (.prod hsT (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
            (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ] =>
        P (envTl (envTl (envTl ρ))) ∧ Qt (envHd (envTl (envTl ρ))).2.2.1)
      kTi (fun _ y => startSendAnsPost SsInitPost y.1) (BqCr + 2 * BprngUp + BfsInitS))
    (hsUpd : Expr cOps[idOf, B0]
      ((.base .ccoins) :: (.base .γ) :: (.prod hsT (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
        (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ) hsT)
    (hHsUpd : cE[idOf, B0]
      (fun ρ : Env cCtx[(.base .ccoins) :: (.base .γ) :: (.prod hsT (.prod .bool (.prod .nat
          (.prod (.opt (.base .γ)) (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ] =>
        P (envTl (envTl (envTl ρ))) ∧ Qt (envHd (envTl (envTl ρ))).2.2.1)
      hsUpd (fun _ _ => True) (2 * BckaSend)) :
    let O' := cOps[idOf, B0]
    let argsT : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
      (.prod (.base .sig) (.opt (.base .ccoins))))))
    let Γs := (.base .ccoins) :: (.base .γ) :: argsT :: Γ
    let eC : Expr O' Γs (.prod (.base .γ) (.prod (.base .t) (.base .i))) :=
      Expr.op (O := O') CKAOp.ckaSend (.pair .v1 .v0)
    let eP : Expr O' Γs (.prod (.base .sig) (.base .k)) :=
      Expr.op (O := O') CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd eC)))
    let qDisp : Comp O' (ckaSrcIface ℓ Pt) (argsT :: Γ) (.opt (.prod (.base .t) (.base .i))) :=
      .caseOpt (.snd (.snd (.snd (.snd (.snd .v0)))))
        (.ite (.eqN (.fst (.snd (.snd .v0))) (.nat tH))
          (Comp.query (O := O') (I := ckaSrcIface ℓ Pt) CryptoGames.CKA.CKATag.chall (.fst (.snd .v0)))
          (Comp.query (O := O') (I := ckaSrcIface ℓ Pt) CryptoGames.CKA.CKATag.send (.fst (.snd .v0))))
        (Comp.query (O := O') (I := ckaSrcIface ℓ Pt) CryptoGames.CKA.CKATag.sendBad
          (.pair (.fst (.snd .v1)) .v0))
    let someC : Comp O' (ckaSrcIface ℓ Pt) ((.base .γ) :: argsT :: Γ)
        (.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) hsT) :=
      .bind (.caseOpt (.snd (.snd (.snd (.snd (.snd .v1)))))
          (Comp.sample (O := O') (I := ckaSrcIface ℓ Pt) CKASamp.ccoins .unit) (.ret .v0))
        (.ret (.pair (.some (.pair (.some (.fst eC)) (.pair (.fst (.snd eC))
          (.pair (.fst eP) (Expr.op (O := O') CKAOp.fsInitSender (.snd eP)))))) hsUpd))
    cC[idOf, B0] P (.bind (.ret (.pair hE (.pair pE (.pair tE (.pair γvE (.pair σE rE))))))
        (.caseOpt (.fst (.snd (.snd (.snd .v0))))
          (.bind qDisp (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) kTi)) someC))
      (fun _ y => startSendAnsPost SsInitPost y.1)
      ((Bh + Bp + Bt + Bγ + Bσ + Br) +
        max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
          (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS))) := by
  intro O' argsT Γs eC eP qDisp someC
  refine cBind (Qa := fun _ (a : cVal[argsT]) => Qt a.2.2.1)
    ((cRet (liftReE_pair hh (liftReE_pair hp (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ hr)))))).conseq
      (fun _ h => h) (fun _ _ _ hy => hy.2.2.1) (by omega))
    (cCaseOpt0 (cPure (.fst (.snd (.snd (.snd .v0))))) ?_ ?_)
  · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (le_max_left _ _)
    refine cBindOpt (Bbody := BqCr + 2 * BprngUp + BfsInitS) ?_
      (cRetNonePair (cPure (.fst .v1)) (fun _ _ _ _ => trivial)) hkTi le_rfl
    exact cCaseOpt0 (B := max (max BqCh BqS) BqSB) (cPure (.snd (.snd (.snd (.snd (.snd .v0))))))
      (cIte0 (cPure (.eqN (.fst (.snd (.snd .v0))) (.nat tH))
          (hf := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH]))
        ((cQuery0 hw64 hPt .chall hWCh (.fst (.snd .v0))) <~T (by omega))
        ((cQuery0 hw64 hPt .send hWS (.fst (.snd .v0))) <~T (by omega)))
      ((cQuery0 hw64 hPt .sendBad hWSB (.pair (.fst (.snd .v1)) .v0)) <~T (by omega))
  · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (le_max_right _ _)
    refine (cBind (Bk := 6 * BckaSend + 2 * BprngUp + BfsInitS)
      (cCaseOpt0 (B := BsBv256) (cPure (.snd (.snd (.snd (.snd (.snd .v1))))))
        (liftReC_ckaSamp_ccoins hw64 hBv) ((cRet (cPure .v0)) <~T (Nat.zero_le _))) ?_) <~ (by omega)
    refine cRet (idOf := idOf) (B0 := B0) (Γ := Γs) ?_
    have hAuxS : ∀ ρ : Env cCtx[Γs], (P (envTl (envTl (envTl ρ))) ∧ Qt (envHd (envTl (envTl ρ))).2.2.1) ∧ True →
        cAux[idOf, Γs] ρ := fun ρ h => by simp only [Γs, c_auxVar_cons]; exact haux _ h.1.1
    have hC : cE[idOf, B0] (fun ρ : Env cCtx[Γs] => (P (envTl (envTl (envTl ρ))) ∧
        Qt (envHd (envTl (envTl ρ))).2.2.1) ∧ True) eC (fun _ _ => True) BckaSend :=
      (liftReE_ckaOp .ckaSend hCkaSendOp (a := .pair .v1 .v0)
        (cPure (idOf := idOf) (B0 := B0) (Γ := Γs) (.pair .v1 .v0)) hAuxS) <~T (Nat.zero_add _).le
    have hP : cE[idOf, B0] (fun ρ : Env cCtx[Γs] => (P (envTl (envTl (envTl ρ))) ∧
        Qt (envHd (envTl (envTl ρ))).2.2.1) ∧ True) eP (fun _ _ => True) (BckaSend + BprngUp) :=
      (liftReE_ckaOp .prngUp hPrngUpOp (a := .pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd eC)))
        ((liftReE_pair (cPure (idOf := idOf) (B0 := B0) (Γ := Γs) (.fst (.snd (.snd (.snd (.snd .v2))))))
          (liftReE_snd (liftReE_snd hC))) <~T (Nat.zero_add _).le) hAuxS) <~T le_rfl
    have hSS := liftReE_ckaOp .fsInitSender hFsInitSOp (a := .snd eP) ((liftReE_snd hP) <~T le_rfl) hAuxS
    exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_some (liftReE_fst hC))
      (liftReE_pair (liftReE_fst (liftReE_snd hC)) (liftReE_pair (liftReE_fst hP) hSS))))
      (hHsUpd.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ hy => by rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩; rw [hEq]; exact h1.2.2.2)
      (by omega)

/-- Shared `tset` cache update under `ckaSend` for both `ckaStartSendC` and `ckaShiftedStartSendC`. -/
private theorem ckaStartSend_cacheUpd {idOf : Party → IdentityKey} {B0 : ℕ} {BckaSend : ℕ}
    (hCkaSendOp : cOpSOK[idOf, B0] .ckaSend (fun _ _ => True) BckaSend)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {hsT : Ty (ckaSrcSig ℓ Pt)}
    {P : Env cCtx[(.base .ccoins) :: (.base .γ) ::
      (.prod hsT (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
        (.prod (.base .sig) (.opt (.base .ccoins))))))) :: Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, _] ρ)
    (tblE : Expr cOps[idOf, B0] _ ckaHsTy) (htbl : cE[idOf, B0] P tblE (fun _ _ => True) 0) :
    let eC : Expr cOps[idOf, B0] _ (.prod (.base .γ) (.prod (.base .t) (.base .i))) :=
      Expr.op (O := cOps[idOf, B0]) CKAOp.ckaSend (.pair .v1 .v0)
    cE[idOf, B0] P (.tset tblE (.fst (.snd (.snd .v2))) (.some (.pair (.fst (.snd eC)) (.snd (.snd eC)))))
      (fun _ _ => True) (2 * BckaSend) := by
  intro eC
  have hC := (liftReE_ckaOp .ckaSend hCkaSendOp (cPure (.pair .v1 .v0)) haux) <~T (Nat.zero_add _).le
  exact (liftReE_tset htbl (cPure (.fst (.snd (.snd .v2))))
    (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hC)) (liftReE_snd (liftReE_snd hC))))) <~T (by omega)

theorem ckaStartSendC_sessOK (idOf : Party → IdentityKey) (B0 B Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hTH : Fits w (mo.tH + Δcka)) (hTH0 : Fits w mo.tH)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI BsBv256 BqCh BqS BqSB BqCr : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ BqCh) (hWS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ BqS)
    (hWSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ BqSB) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (tE : Expr cOps[idOf, B0] Γ .nat)
    (γvE : Expr cOps[idOf, B0] Γ (.opt (.base .γ))) (σE : Expr cOps[idOf, B0] Γ (.base .sig))
    (rE : Expr cOps[idOf, B0] Γ (.opt (.base .ccoins))) {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ) {Bh Bp Bt Bγ Bσ Br : ℕ}
    (hh : cE[idOf, B0] P hE (fun _ _ => True) Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (ht : cE[idOf, B0] P tE (fun _ _ => True) Bt) (hγ : cE[idOf, B0] P γvE (fun _ _ => True) Bγ)
    (hσ : cE[idOf, B0] P σE (fun _ _ => True) Bσ) (hr : cE[idOf, B0] P rE (fun _ _ => True) Br) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss)))))
          ckaHsTy) := ckaStartSendC Δcka mo hE ctxE pE tE γvE σE rE
    SOK P (lRCc (compilePureAuxComp M c)) (fun _ y => startSendAnsPost SsInitPost y.1)
      ((Bh + Bp + Bt + Bγ + Bσ + Br) +
        max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
          (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS))) := by
  intro M c; dsimp only [c, ckaStartSendC]
  refine ckaStartSend_outer_core hw64 hPt mo.tH hTH0 hOps.ckaSend hOps.prngUp hOps.fsInitSender
    hBv hWCh hWS hWSB ckaHsTy hE pE tE γvE σE rE (Qt := fun _ => True) haux hh hp ht hγ hσ hr _ ?_ _ ?_
  · let argsT : Ty (ckaSrcSig ℓ Pt) := .prod ckaHsTy (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
      (.prod (.base .sig) (.opt (.base .ccoins))))))
    let Γ4 := (.base .γ) :: (.opt (.base .γ)) :: (.prod (.base .t) (.base .i)) ::
      (.opt (.prod (.base .t) (.base .i))) :: argsT :: Γ
    refine cIte0 (cPure (.not (.lt (.fst (.snd (.snd .v2))) (.nat (mo.tH + Δcka))))
        (hf := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v2, hTH]))
      ((ckaStartSend_corrArm hw64 hPt hOps.prngUp hOps.fsInitSender hWCr ckaHsTy haux
        (.tset (.fst .v3) (.fst (.snd (.snd .v3))) (.some (.pair (.fst .v1) (.snd .v1))))
        (by simp [ExprOps, Expr.v1, Expr.v3]) (fun _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1, Expr.v3])
        (.some .v0) (.tset (.fst .v4) (.fst (.snd (.snd .v4))) (.some (.pair (.fst .v2) (.snd .v2))))
        (cPure (idOf := idOf) (B0 := B0) (Γ := Γ4) (.some .v0)) (by simp [ExprOps, Expr.v2, Expr.v4])
        (fun _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v2, Expr.v4])).conseq
        (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      ((cRet (ckaStartSend_emit hOps.prngUp hOps.fsInitSender
        (fun ρ h => by simp only [c_auxVar_cons]; exact haux _ h.1) .none (.fst .v0)
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd .v0)
        (.tset (.fst .v2) (.fst (.snd (.snd .v2))) (.some (.pair (.fst .v0) (.snd .v0))))
        (cPure .none) (cPure (.fst .v0)) (cPure (.fst (.snd (.snd (.snd (.snd .v2)))))) (cPure (.snd .v0))
        (cPure (.tset (.fst .v2) (.fst (.snd (.snd .v2))) (.some (.pair (.fst .v0) (.snd .v0))))))) <~ (by omega))
  · exact ckaStartSend_cacheUpd hOps.ckaSend (fun ρ h => by simp only [c_auxVar_cons]; exact haux _ h.1)
      (.fst .v2) (cPure (.fst .v2))

theorem ckaShiftedStartSendC_sessOK (idOf : Party → IdentityKey) (B0 l epCap : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hL2 : Fits w (l + 2)) (hEp1 : Fits w (epCap + 1))
    {SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {BckaSend BprngUp BfsInitS BsBv256 BqCh BqS BqSB BqCr : ℕ}
    (hCkaSendOp : cOpSOK[idOf, B0] .ckaSend (fun _ _ => True) BckaSend)
    (hPrngUpOp : cOpSOK[idOf, B0] .prngUp (fun _ _ => True) BprngUp)
    (hFsInitSOp : cOpSOK[idOf, B0] .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ BqCh) (hWS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ BqS)
    (hWSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ BqSB) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaShiftedHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (tE : Expr cOps[idOf, B0] Γ .nat)
    (γvE : Expr cOps[idOf, B0] Γ (.opt (.base .γ))) (σE : Expr cOps[idOf, B0] Γ (.base .sig))
    (rE : Expr cOps[idOf, B0] Γ (.opt (.base .ccoins))) {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ) {Bh Bp Bt Bγ Bσ Br : ℕ}
    (hh : cE[idOf, B0] P hE (fun _ _ => True) Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (ht : cE[idOf, B0] P tE (fun _ t => t ≤ epCap) Bt) (hγ : cE[idOf, B0] P γvE (fun _ _ => True) Bγ)
    (hσ : cE[idOf, B0] P σE (fun _ _ => True) Bσ) (hr : cE[idOf, B0] P rE (fun _ _ => True) Br) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss)))))
          ckaShiftedHsTy) := ckaShiftedStartSendC l hE ctxE pE tE γvE σE rE
    SOK P (lRCc (compilePureAuxComp M c)) (fun _ y => shiftedStartSendAnsPost SsInitPost y.1)
      ((Bh + Bp + Bt + Bγ + Bσ + Br) +
        max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
          (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS))) := by
  intro M c; dsimp only [c, ckaShiftedStartSendC]
  refine ckaStartSend_outer_core hw64 hPt (l + 1) (lt_of_le_of_lt (by omega) hL2)
    hCkaSendOp hPrngUpOp hFsInitSOp hBv hWCh hWS hWSB ckaShiftedHsTy hE pE tE γvE σE rE
    (Qt := fun t => t ≤ epCap) haux hh hp ht hγ hσ hr _ ?_ _ ?_
  · let argsT : Ty (ckaSrcSig ℓ Pt) := .prod ckaShiftedHsTy (.prod .bool (.prod .nat (.prod (.opt (.base .γ))
      (.prod (.base .sig) (.opt (.base .ccoins))))))
    let Γti := (.prod (.base .t) (.base .i)) :: (.opt (.prod (.base .t) (.base .i))) :: argsT :: Γ
    let eH1_3 : Expr cOps[idOf, B0] ((.opt (.base .γ)) :: Γti) ckaShiftedHsTy :=
      ckaShiftedSetCache (.fst .v3) (.fst (.snd (.snd .v3))) (.some (.pair (.fst .v1) (.snd .v1)))
    let eH1_4 : Expr cOps[idOf, B0] ((.base .γ) :: (.opt (.base .γ)) :: Γti) ckaShiftedHsTy :=
      ckaShiftedSetCache (.fst .v4) (.fst (.snd (.snd .v4))) (.some (.pair (.fst .v2) (.snd .v2)))
    have hH1_3No : ExprOps (fun _ => False) eH1_3 := by simp [eH1_3, ckaShiftedSetCache, ExprOps, Expr.v1, Expr.v3]
    have hH1_3Fit : ∀ ρ, EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr M eH1_3) ρ :=
      fun _ _ => by simp [eH1_3, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW, Expr.v1, Expr.v3]
    let Γ4 := (.base .γ) :: (.opt (.base .γ)) :: Γti
    refine cIte0 (cPure (.not (.lt (.fst (.snd (.snd .v2))) (.nat (l + 2))))
        (hf := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v2, hL2]))
      ((ckaStartSend_corrArm hw64 hPt hPrngUpOp hFsInitSOp hWCr ckaShiftedHsTy haux eH1_3 hH1_3No hH1_3Fit
        (.some .v0) eH1_4 (cPure (idOf := idOf) (B0 := B0) (Γ := Γ4) (.some .v0))
        (by simp [eH1_4, ckaShiftedSetCache, ExprOps, Expr.v2, Expr.v4])
        (fun _ _ => by simp [eH1_4, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW, Expr.v2, Expr.v4])).conseq
        (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) ?_
    refine cIte0 (ckaShifted_le_add1_sessOK l epCap (lt_of_le_of_lt (by omega) hL2) hEp1
        (.fst (.snd (.snd .v2))) (cNoOps (.fst (.snd (.snd .v2))) (by simp [ExprOps, Expr.v2])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v2])
          (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2)))
      ((ckaStartSend_corrArm hw64 hPt hPrngUpOp hFsInitSOp hWCr ckaShiftedHsTy haux eH1_3 hH1_3No hH1_3Fit .none
        (ckaShiftedSetΓPre eH1_4 (.fst (.snd .v4)) (.some .v0))
        (cPure (idOf := idOf) (B0 := B0) (Γ := Γ4) .none)
        (by simp [eH1_4, ckaShiftedSetΓPre, ckaShiftedSetCache, CryptoGames.SM.pSet, ExprOps, Expr.v0, Expr.v2, Expr.v4])
        (fun _ _ => by
          simp only [eH1_4, ckaShiftedSetΓPre, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2, Expr.v4]
          exact ⟨⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩,
            exprFitsW_pSet (by simp [compilePureAuxExpr, exprFitsW]) trivial trivial⟩)).conseq
        (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      ((cRet (ckaStartSend_emit hPrngUpOp hFsInitSOp
        (fun ρ h => by simp only [c_auxVar_cons]; exact haux _ h.1) .none (.fst .v0)
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd .v0)
        (ckaShiftedSetCache (.fst .v2) (.fst (.snd (.snd .v2))) (.some (.pair (.fst .v0) (.snd .v0))))
        (cPure .none) (cPure (.fst .v0)) (cPure (.fst (.snd (.snd (.snd (.snd .v2)))))) (cPure (.snd .v0))
        (cPure _ (by simp [ckaShiftedSetCache, ExprOps, Expr.v0, Expr.v2])
          (fun _ _ _ => by simp [ckaShiftedSetCache, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2])))) <~
        (by omega))
  · exact (liftReE_pair (ckaStartSend_cacheUpd hCkaSendOp
      (fun ρ h => by simp only [c_auxVar_cons]; exact haux _ h.1) (.fst (.fst .v2))
      (cPure (.fst (.fst .v2)))) (cPure (.snd (.fst .v2)))) <~T (by omega)

/-! ## §3. Unified `ckaFsOp_core` + `ckaFsSendC` / `ckaFsRecvC` -/

/-- Polymorphic FS-op hook core shared by unshifted and shifted `fsSend` and `fsReceive`. -/
theorem ckaFsOp_core {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp)
    {Qarg : cVal[cOps[idOf, B0].dom o] → Prop}
    {Qpost : cVal[cOps[idOf, B0].dom o] → cVal[cOps[idOf, B0].cod o] → Prop} {Bop : ℕ}
    (hop : SOK (fun ρ => Qarg (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (lREc (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o)) (fun ρ y => Qpost (envHd ρ) y) Bop)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {hsT : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ)
    {hE : Expr cOps[idOf, B0] Γ hsT} {eArg : Expr cOps[idOf, B0] Γ (cOps[idOf, B0].dom o)}
    {Qh Qx} {Bh Barg : ℕ} (hh : cE[idOf, B0] P hE Qh Bh) (hArg : cE[idOf, B0] P eArg Qx Barg)
    (hPre : ∀ ρ x, P ρ → Qx ρ x → Qarg x) :
    cE[idOf, B0] P (.pair (.some (Expr.op (O := cOps[idOf, B0]) o eArg)) hE)
      (fun ρ y => (∃ x out, Qx ρ x ∧ Qpost x out ∧ y.1 = some out) ∧ Qh ρ y.2) (Barg + Bop + Bh) :=
  (liftReE_pair (liftReE_some (liftReE_ckaOp_rel o hop hArg hPre haux)) hh).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨out, ⟨x, hqx, hpost⟩, hEq⟩, hQh⟩ =>
      ⟨⟨x, out, hqx, hpost, hEq⟩, hQh⟩) le_rfl

theorem ckaFsSendC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (tE : Expr cOps[idOf, B0] Γ .nat)
    (ssE : Expr cOps[idOf, B0] Γ (.base .ss))
    (hdrE : Expr cOps[idOf, B0] Γ (.prod .nat (.opt (.base .t))))
    (mE : Expr cOps[idOf, B0] Γ (.base .msg))
    (pairE : Expr cOps[idOf, B0] Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env cCtx[Γ] → Prop} (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ)
    {Qss Qhdr Qm Qh} {Bh Bss Bhdr Bm : ℕ}
    (hh : cE[idOf, B0] P hE Qh Bh) (hss : cE[idOf, B0] P ssE Qss Bss)
    (hhdr : cE[idOf, B0] P hdrE Qhdr Bhdr) (hm : cE[idOf, B0] P mE Qm Bm)
    (hPre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m → FsSendPre (ss, hdr, m)) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (.prod (.base .ss) (.base .ct))) ckaHsTy) :=
      ckaFsSendC hE ctxE pE tE ssE hdrE mE pairE
    SOK P (lRCc (compilePureAuxComp M c))
      (fun ρ y =>
        (∃ ss hdr m out, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ FsSendPost (ss, hdr, m) out ∧
          y.1 = some out) ∧ Qh ρ y.2) ((Bss + (Bhdr + Bm)) + BfsSend + Bh) :=
  (cRet (ckaFsOp_core .fsSend hOps.fsSend haux hh (eArg := .pair ssE (.pair hdrE mE))
    (liftReE_pair hss (liftReE_pair hhdr hm))
    (fun ρ x hp hx => hPre ρ x.1 x.2.1 x.2.2 hp hx.1 hx.2.1 hx.2.2))).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨ss, hdr, m⟩, out, ⟨h1, h2, h3⟩, hpost, hEq⟩, hQh⟩ =>
      ⟨⟨ss, hdr, m, out, h1, h2, h3, hpost, hEq⟩, hQh⟩) le_rfl

theorem ckaFsRecvC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (tE : Expr cOps[idOf, B0] Γ .nat)
    (rsE : Expr cOps[idOf, B0] Γ (.base .rs))
    (hdrE : Expr cOps[idOf, B0] Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr cOps[idOf, B0] Γ (.base .ct)) (recE : Expr cOps[idOf, B0] Γ (.opt cRecTy))
    {P : Env cCtx[Γ] → Prop} (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ)
    {Qrs Qhdr Qe Qh} {Bh Brs Bhdr Be : ℕ}
    (hh : cE[idOf, B0] P hE Qh Bh) (hrs : cE[idOf, B0] P rsE Qrs Brs)
    (hhdr : cE[idOf, B0] P hdrE Qhdr Bhdr) (he : cE[idOf, B0] P eE Qe Be)
    (hPre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e → FsRecvPre (rs, hdr, e)) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) ckaHsTy) :=
      ckaFsRecvC B hE ctxE pE tE rsE hdrE eE recE
    SOK P (lRCc (compilePureAuxComp M c))
      (fun ρ y =>
        (∃ rs hdr e out, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ FsRecvPost (rs, hdr, e) out ∧
          y.1 = some out) ∧ Qh ρ y.2) ((Brs + (Bhdr + Be)) + BfsRecv + Bh) :=
  (cRet (ckaFsOp_core (.fsReceive B) hOps.fsReceive haux hh (eArg := .pair rsE (.pair hdrE eE))
    (liftReE_pair hrs (liftReE_pair hhdr he))
    (fun ρ x hp hx => hPre ρ x.1 x.2.1 x.2.2 hp hx.1 hx.2.1 hx.2.2))).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨rs, hdr, e⟩, out, ⟨h1, h2, h3⟩, hpost, hEq⟩, hQh⟩ =>
      ⟨⟨rs, hdr, e, out, h1, h2, h3, hpost, hEq⟩, hQh⟩) le_rfl

/-! ## §4. Unified `ckaCommitC` & `ckaShiftedCommitC` -/

@[expose] def vpSameShape (v₁ v₂ : cVal[ckaVpTy]) : Prop :=
  v₁.1 = v₂.1 ∧ v₁.2.1 = v₂.2.1 ∧ v₁.2.2.1 = v₂.2.2.1 ∧ v₁.2.2.2.1 = v₂.2.2.2.1 ∧
    v₁.2.2.2.2.2.1 = v₂.2.2.2.2.2.1 ∧ v₁.2.2.2.2.2.2 = v₂.2.2.2.2.2.2

private theorem ckaCommit_corrStep {idOf : Party → IdentityKey} {B0 : ℕ}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {BqCr : ℕ} (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hsT : Ty (ckaSrcSig ℓ Pt))
    {Qh : Env cCtx[Γ] → cVal[hsT] → Prop} {Qnew : Env cCtx[Γ] → cVal[ckaVpTy] → Prop}
    {Qout : Env cCtx[Γ] → cVal[.prod (.opt ckaVpTy) hsT] → Prop}
    (hQNone : ∀ ρ h0, Qh ρ h0 → Qout ρ (none, h0))
    (eSome : Expr cOps[idOf, B0] ((.base .γ) :: (.opt (.base .γ)) :: .unit :: (.opt .unit) ::
      (.prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))) :: Γ) (.prod (.opt ckaVpTy) hsT))
    (hNo : ExprOps (fun _ => False) eSome)
    (hFit : ∀ ρ, EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr cM[idOf, B0] eSome) ρ)
    (hPost : ∀ ρ : Env cCtx[(.base .γ) :: (.opt (.base .γ)) :: .unit :: (.opt .unit) ::
        (.prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))) :: Γ],
      Qh (envTl (envTl (envTl (envTl (envTl ρ))))) (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧
      Qnew (envTl (envTl (envTl (envTl (envTl ρ))))) (envHd (envTl (envTl (envTl (envTl ρ))))).2.2.2 →
      Qout (envTl (envTl (envTl (envTl (envTl ρ))))) ((compilePureAuxExpr cM[idOf, B0] eSome).eval ρ)) :
    let argsT : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))
    let Γu := .unit :: (.opt .unit) :: argsT :: Γ
    cC[idOf, B0] (fun ρ : Env cCtx[Γu] => Qh (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).1 ∧
        Qnew (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).2.2.2)
      (.bind (Comp.query (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt)
          CryptoGames.CKA.CKATag.corr (.fst (.snd .v2)))
        (.caseOpt .v0 (.ret (.pair .none (.fst .v3))) (.ret eSome)) : Comp _ (ckaSrcIface ℓ Pt) Γu _)
      (fun ρ y => Qout (envTl (envTl (envTl ρ))) y) BqCr :=
  cBindOpt (Bbody := 0) (cQuery0 hw64 hPt .corr hWCr (.fst (.snd .v2)))
    (cRetNonePair (cNoOps (.fst .v3) (by simp [ExprOps, Expr.v3])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v3])
        (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩; exact hp.1))
      (fun _ _ _ hh0 => hQNone _ _ hh0))
    (cRet (cNoOps eSome hNo (fun ρ _ hρ => hFit ρ hρ) (fun ρ h _ => hPost ρ h))) (by omega)

private theorem ckaCommit_outer_core {idOf : Party → IdentityKey} {B0 : ℕ}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {BqR BqCr : ℕ} (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hsT : Ty (ckaSrcSig ℓ Pt))
    (hE : Expr cOps[idOf, B0] Γ hsT) (pE : Expr cOps[idOf, B0] Γ .bool)
    (oldE newE : Expr cOps[idOf, B0] Γ ckaVpTy)
    {P : Env cCtx[Γ] → Prop} {Qh : Env cCtx[Γ] → cVal[hsT] → Prop}
    {Qnew : Env cCtx[Γ] → cVal[ckaVpTy] → Prop}
    {Qout : Env cCtx[Γ] → cVal[.prod (.opt ckaVpTy) hsT] → Prop} {Bh Bp Bold Bnew : ℕ}
    (hh : cE[idOf, B0] P hE Qh Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (hold : cE[idOf, B0] P oldE (fun _ _ => True) Bold) (hnew : cE[idOf, B0] P newE Qnew Bnew)
    (hQNone : ∀ ρ h0, Qh ρ h0 → Qout ρ (none, h0))
    (hQSame : ∀ ρ h0 new0, Qh ρ h0 → Qnew ρ new0 → Qout ρ (some new0, h0))
    (kRecv : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt)
      (.unit :: (.opt .unit) :: (.prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))) :: Γ)
      (.prod (.opt ckaVpTy) hsT))
    (hkRecv : cC[idOf, B0] (fun ρ : Env cCtx[.unit :: (.opt .unit) ::
        (.prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))) :: Γ] =>
        P (envTl (envTl (envTl ρ))) ∧
        (Qh (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).1 ∧
         Qnew (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).2.2.2))
      kRecv (fun ρ y => Qout (envTl (envTl (envTl ρ))) y) BqCr) :
    let c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ (.prod (.opt ckaVpTy) hsT) :=
      .bind (.ret (.pair hE (.pair pE (.pair oldE newE))))
        (.ite (.and (.lt (vpTcurNat (.fst (.snd (.snd .v0)))) (vpTcurNat (.snd (.snd (.snd .v0)))))
          (.not (.caseOpt (.fst (.snd (.snd (.snd (.snd (.fst (.snd (.snd .v0)))))))) (.bool false) (.bool true))))
          (.bind (Comp.query (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt)
              CryptoGames.CKA.CKATag.receive (.fst (.snd .v0)))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) kRecv))
          (.ret (.pair (.some (.snd (.snd (.snd .v0)))) (.fst .v0))))
    cC[idOf, B0] P c Qout ((Bh + Bp + Bold + Bnew) + (BqR + BqCr)) := by
  let argsT : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))
  refine cBind (Qa := fun ρ (a : cVal[argsT]) => Qh ρ a.1 ∧ Qnew ρ a.2.2.2)
    ((cRet (liftReE_pair hh (liftReE_pair hp (liftReE_pair hold hnew)))).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2.2⟩) (by omega))
    (cIte0 (cPure _ (by simp [vpTcurNat, ExprOps, Expr.v0]) (fun _ _ _ => by
        simp only [vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, and_self, true_and]; split <;> trivial))
      (cBindOpt (Bbody := BqCr) (cQuery0 hw64 hPt .receive hWR (.fst (.snd .v0)))
        (cRetNonePair (cNoOps (.fst .v1) (by simp [ExprOps, Expr.v1])
            (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1])
            (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩; exact hp.2.1))
          (fun _ _ _ hh0 => hQNone _ _ hh0)) hkRecv le_rfl)
      ((cRet (cNoOps (.pair (.some (.snd (.snd (.snd .v0)))) (.fst .v0)) (by simp [ExprOps, Expr.v0])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
        (fun ρ h _ => by rcases ρ with _ | ⟨⟨h0, _, _, new0⟩, r⟩; exact hQSame r h0 new0 h.2.1 h.2.2))) <~
        (Nat.zero_le _)))

private theorem ckaCommit_corrVpSetΓ {idOf : Party → IdentityKey} {B0 : ℕ}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {BqCr : ℕ} (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hsT : Ty (ckaSrcSig ℓ Pt))
    {Qh : Env cCtx[Γ] → cVal[hsT] → Prop} {Qnew : Env cCtx[Γ] → cVal[ckaVpTy] → Prop} :
    let argsT : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))
    let Γu := .unit :: (.opt .unit) :: argsT :: Γ
    cC[idOf, B0] (fun ρ : Env cCtx[Γu] => Qh (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).1 ∧
        Qnew (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).2.2.2)
      (.bind (Comp.query (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt)
          CryptoGames.CKA.CKATag.corr (.fst (.snd .v2)))
        (.caseOpt .v0 (.ret (.pair .none (.fst .v3)))
          (.ret (.pair (.some (vpSetΓ (.snd (.snd (.snd .v4))) (.some .v0))) (.fst .v4)))) :
        Comp _ (ckaSrcIface ℓ Pt) Γu _)
      (fun ρ y => (∀ v, y.1 = some v → ∃ v0, Qnew (envTl (envTl (envTl ρ))) v0 ∧ vpSameShape v v0) ∧
        Qh (envTl (envTl (envTl ρ))) y.2) BqCr :=
  ckaCommit_corrStep hw64 hPt hWCr hsT (Qh := Qh) (Qnew := Qnew)
    (Qout := fun ρ y => (∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0) ∧ Qh ρ y.2)
    (fun _ _ hh0 => ⟨fun _ hv => (by cases hv), hh0⟩)
    (.pair (.some (vpSetΓ (.snd (.snd (.snd .v4))) (.some .v0))) (.fst .v4))
    (by simp [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, ExprOps, Expr.v0, Expr.v4])
    (fun _ _ => by simp [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
      compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v4])
    (fun ρ ⟨hh0, hnew0⟩ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, r⟩⟩⟩⟩⟩
      exact ⟨fun _ hv => ⟨new0, hnew0, by cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hh0⟩)

private theorem ckaCommit_retSame {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hsT : Ty (ckaSrcSig ℓ Pt))
    {Qh : Env cCtx[Γ] → cVal[hsT] → Prop} {Qnew : Env cCtx[Γ] → cVal[ckaVpTy] → Prop} :
    let argsT : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .bool (.prod ckaVpTy ckaVpTy))
    let Γu := .unit :: (.opt .unit) :: argsT :: Γ
    cC[idOf, B0] (fun ρ : Env cCtx[Γu] => Qh (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).1 ∧
        Qnew (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).2.2.2)
      (.ret (.pair (.some (.snd (.snd (.snd .v2)))) (.fst .v2)) : Comp _ (ckaSrcIface ℓ Pt) Γu _)
      (fun ρ y => (∀ v, y.1 = some v → ∃ v0, Qnew (envTl (envTl (envTl ρ))) v0 ∧ vpSameShape v v0) ∧
        Qh (envTl (envTl (envTl ρ))) y.2) 0 :=
  cRet (cNoOps _ (by simp [ExprOps, Expr.v2]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v2])
    (fun ρ h _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, r⟩⟩⟩
      exact ⟨fun _ hv => ⟨new0, h.2, by cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, h.1⟩))

theorem ckaCommitC_sessOK (idOf : Party → IdentityKey) (B0 Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hTH : Fits w (mo.tH + Δcka)) {BqR BqCr : ℕ}
    (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (oldE newE : Expr cOps[idOf, B0] Γ ckaVpTy)
    {P : Env cCtx[Γ] → Prop} {Qh Qnew} {Bh Bp Bold Bnew : ℕ}
    (hh : cE[idOf, B0] P hE Qh Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (hold : cE[idOf, B0] P oldE (fun _ _ => True) Bold) (hnew : cE[idOf, B0] P newE Qnew Bnew) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ (.prod (.opt ckaVpTy) ckaHsTy) :=
      ckaCommitC Δcka mo hE ctxE pE oldE newE
    SOK P (lRCc (compilePureAuxComp M c))
      (fun ρ y => (∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0) ∧ Qh ρ y.2)
      ((Bh + Bp + Bold + Bnew) + (BqR + BqCr)) := by
  intro M c; dsimp only [c, ckaCommitC]
  refine ckaCommit_outer_core hw64 hPt hWR ckaHsTy hE pE oldE newE hh hp hold hnew
    (fun _ _ hh0 => ⟨fun _ hv => (by cases hv), hh0⟩)
    (fun _ _ new0 hh0 hnew0 => ⟨fun _ hv => ⟨new0, hnew0, by
      cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hh0⟩) _ ?_
  exact cIte0 (cPure (.not (.lt (vpTcurNat (.snd (.snd (.snd .v2)))) (.nat (mo.tH + Δcka))))
      (by simp [vpTcurNat, ExprOps, Expr.v2])
      (fun _ _ _ => by simp [vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v2, hTH]))
    ((ckaCommit_corrVpSetΓ hw64 hPt hWCr ckaHsTy (Qh := Qh) (Qnew := Qnew)).conseq
      (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
    ((ckaCommit_retSame ckaHsTy (Qh := Qh) (Qnew := Qnew)).conseq
      (fun _ h => h.2) (fun _ _ _ h => h) (Nat.zero_le _))

theorem ckaShiftedCommitC_sessOK (idOf : Party → IdentityKey) (B0 l epCap : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hL2 : Fits w (l + 2)) (hEp1 : Fits w (epCap + 1)) {BqR BqCr : ℕ}
    (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaShiftedHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (oldE newE : Expr cOps[idOf, B0] Γ ckaVpTy)
    {P : Env cCtx[Γ] → Prop} {Qnew} {Bh Bp Bold Bnew : ℕ}
    (hh : cE[idOf, B0] P hE (fun _ _ => True) Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (hold : cE[idOf, B0] P oldE (fun _ _ => True) Bold) (hnew : cE[idOf, B0] P newE Qnew Bnew)
    (htc : ∀ ρ v, P ρ → Qnew ρ v → v.2.2.2.2.2.2 ≤ epCap) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaShiftedSrcIface ℓ Pt) Γ (.prod (.opt ckaVpTy) ckaShiftedHsTy) :=
      ckaShiftedCommitC l hE ctxE pE oldE newE
    SOK P (lRCc (compilePureAuxComp M c))
      (fun ρ y => ∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0)
      ((Bh + Bp + Bold + Bnew) + (BqR + BqCr)) := by
  intro M c; dsimp only [c, ckaShiftedCommitC]
  refine ckaCommit_outer_core hw64 hPt hWR ckaShiftedHsTy hE pE oldE newE hh hp hold hnew
    (fun _ _ _ _ hv => by cases hv)
    (fun _ _ new0 _ hnew0 _ hv => ⟨new0, hnew0, by
      cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) _ ?_
  refine cIte0 (cPure (.not (.lt (vpTcurNat (.snd (.snd (.snd .v2)))) (.nat (l + 2))))
      (by simp [vpTcurNat, ExprOps, Expr.v2])
      (fun _ _ _ => by simp [vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v2, hL2]))
    ((ckaCommit_corrVpSetΓ hw64 hPt hWCr ckaShiftedHsTy (Qh := fun _ _ => True) (Qnew := Qnew)).conseq
      (fun _ h => h.2) (fun _ _ _ h => h.1) le_rfl) ?_
  refine cIte0 (ckaShifted_le_add1_sessOK l epCap (lt_of_le_of_lt (by omega) hL2) hEp1
      (vpTcurNat (.snd (.snd (.snd .v2)))) (cNoOps _ (by simp [vpTcurNat, ExprOps, Expr.v2])
        (fun _ _ _ => by simp [vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v2])
        (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, r⟩⟩⟩; exact htc r new0 hp.1 hp.2.2)))
    ((ckaCommit_corrStep hw64 hPt hWCr ckaShiftedHsTy (Qh := fun _ _ => True) (Qnew := Qnew)
      (Qout := fun ρ y => ∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0)
      (fun _ _ _ _ hv => by cases hv)
      (.pair (.some (.snd (.snd (.snd .v4)))) (ckaShiftedSetΓPre (.fst .v4) (.fst (.snd .v4)) (.some .v0)))
      (by dsimp only [ckaShiftedSetΓPre, CryptoGames.SM.pSet, Expr.v0, Expr.v4]; simp [ExprOps])
      (fun _ _ => by
        dsimp only [ckaShiftedSetΓPre, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v4]
        exact ⟨trivial, trivial, exprFitsW_pSet trivial trivial trivial⟩)
      (fun ρ ⟨_, hnew0⟩ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, r⟩⟩⟩⟩⟩
        exact fun _ hv => ⟨new0, hnew0, by cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)).conseq
      (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
    ((ckaCommit_retSame ckaShiftedHsTy (Qh := fun _ _ => True) (Qnew := Qnew)).conseq
      (fun _ h => h.2) (fun _ _ _ h => h.1) (Nat.zero_le _))

/-! ## §5. Unified `ckaRevealC` & `ckaShiftedRevealC` -/

@[expose] def psSameShapeAsVp
    (ps : cVal[vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
      (vrT := .tbl (.opt (.base .rs)))])
    (vp : cVal[ckaVpTy]) : Prop :=
  ps.1 = vp.1 ∧ ps.2.1 = vp.2.1 ∧ ps.2.2.1 = vp.2.2.1 ∧ ps.2.2.2.1 = vp.2.2.2.1 ∧
    ps.2.2.2.2.2.1 = vp.2.2.2.2.2.1 ∧ ps.2.2.2.2.2.2 = vp.2.2.2.2.2.2

private theorem ckaReveal_retReal {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {hsT : Ty (ckaSrcSig ℓ Pt)} {P : Env cCtx[Γ] → Prop}
    {Qh : Env cCtx[Γ] → cVal[hsT] → Prop} {Qvp : Env cCtx[Γ] → cVal[ckaVpTy] → Prop} {B : ℕ}
    (v : Var Γ (.prod hsT (.prod .bool ckaVpTy))) (γv : Var Γ (.base .γ))
    (hP : ∀ ρ, P ρ →
      Qh ρ (ρ.get (ReductionDsl.MacroLift.mapVarAux (S₁ := ckaSrcSig ℓ Pt)
        (fSortCKA ℓ Pt) (.prod IdKey IdKey) v)).1 ∧
      Qvp ρ (ρ.get (ReductionDsl.MacroLift.mapVarAux (S₁ := ckaSrcSig ℓ Pt)
        (fSortCKA ℓ Pt) (.prod IdKey IdKey) v)).2.2) :
    let psT : Ty (ckaSrcSig ℓ Pt) := vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
      (vrT := .tbl (.opt (.base .rs)))
    cC[idOf, B0] P (.ret (.pair (.some (realPartyE (.snd (.snd (.var v))) (.var γv)
        (vpRoot (.snd (.snd (.var v)))) (vpVS (.snd (.snd (.var v)))) (vpVR (.snd (.snd (.var v))))))
      (.fst (.var v))) : Comp _ (ckaSrcIface ℓ Pt) Γ (.prod (.opt psT) hsT))
      (fun ρ y => (∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) ∧ Qh ρ y.2) B :=
  (cRet (cNoOps _ (by simp [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, ExprOps, Expr.v0])
    (fun _ _ _ => by simp [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
      compilePureAuxExpr, exprFitsW, Expr.v0])
    (fun ρ h _ => by
      have ⟨hh0, hvp0⟩ := hP ρ h
      exact ⟨fun _ hps => ⟨_, hvp0, by cases Option.some.inj hps; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
        hh0⟩))) <~ (Nat.zero_le B)

private theorem ckaReveal_caseOpt_core {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hsT : Ty (ckaSrcSig ℓ Pt))
    {Qh : Env cCtx[Γ] → cVal[hsT] → Prop} {Qvp : Env cCtx[Γ] → cVal[ckaVpTy] → Prop} :
    let argsT : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .bool ckaVpTy)
    let psT : Ty (ckaSrcSig ℓ Pt) := vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
      (vrT := .tbl (.opt (.base .rs)))
    cC[idOf, B0] (fun ρ : Env cCtx[(.opt (.base .γ)) :: argsT :: Γ] =>
        Qh (envTl (envTl ρ)) (envHd (envTl ρ)).1 ∧ Qvp (envTl (envTl ρ)) (envHd (envTl ρ)).2.2)
      (Comp.caseOpt (O := cOps[idOf, B0]) (I := ckaSrcIface ℓ Pt) .v0 (.ret (.pair .none (.fst .v1)))
        (.ret (.pair (.some (realPartyE (.snd (.snd .v2)) .v0 (vpRoot (.snd (.snd .v2)))
          (vpVS (.snd (.snd .v2))) (vpVR (.snd (.snd .v2))))) (.fst .v2)) :
          Comp _ (ckaSrcIface ℓ Pt) _ (.prod (.opt psT) hsT)))
      (fun ρ y =>
        (∀ ps, y.1 = some ps → ∃ vp, Qvp (envTl (envTl ρ)) vp ∧ psSameShapeAsVp ps vp) ∧
        Qh (envTl (envTl ρ)) y.2) 0 :=
  cCaseOpt0 (cPure .v0)
    (cRetNonePair (cNoOps (.fst .v1) (by simp [ExprOps, Expr.v1])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1])
        (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact hp.1))
      (fun _ _ _ hh0 => ⟨fun _ hv => (by cases hv), hh0⟩))
    (ckaReveal_retReal (.succ (.succ .zero)) .zero
      (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩; exact hp))

theorem ckaRevealC_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {BqCr : ℕ} (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (vpE : Expr cOps[idOf, B0] Γ ckaVpTy)
    {P : Env cCtx[Γ] → Prop} {Qh Qvp} {Bh Bp Bvp : ℕ}
    (hh : cE[idOf, B0] P hE Qh Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (hvp : cE[idOf, B0] P vpE Qvp Bvp) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
          (vrT := .tbl (.opt (.base .rs))))) ckaHsTy) := ckaRevealC hE ctxE pE vpE
    SOK P (lRCc (compilePureAuxComp M c))
      (fun ρ y => (∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) ∧ Qh ρ y.2)
      ((Bh + Bp + Bvp) + BqCr) := by
  intro M c; dsimp only [c, ckaRevealC]
  refine cBind (Qa := fun ρ (a : cVal[.prod ckaHsTy (.prod .bool ckaVpTy)]) => Qh ρ a.1 ∧ Qvp ρ a.2.2)
    ((cRet (liftReE_pair hh (liftReE_pair hp hvp))).conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1, h.2.2⟩) (by omega))
    (cCaseOpt0 (B := BqCr) (cPure (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
      ((cBind (cQuery0 hw64 hPt .corr hWCr (.fst (.snd .v0)))
        ((ckaReveal_caseOpt_core ckaHsTy (Qh := Qh) (Qvp := Qvp)).conseq
          (fun _ h => h.1.2) (fun _ _ _ h => h) le_rfl)) <~ (Nat.add_zero _).le)
      (ckaReveal_retReal (.succ .zero) .zero
        (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact hp.2)))

theorem ckaShiftedRevealC_sessOK (idOf : Party → IdentityKey) (B0 l epCap : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hL0 : Fits w l) (hEp1 : Fits w (epCap + 1)) {BqCr : ℕ}
    (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaShiftedHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (vpE : Expr cOps[idOf, B0] Γ ckaVpTy)
    {P : Env cCtx[Γ] → Prop} {Qh Qvp} {Bh Bp Bvp : ℕ}
    (hh : cE[idOf, B0] P hE Qh Bh) (hp : cE[idOf, B0] P pE (fun _ _ => True) Bp)
    (hvp : cE[idOf, B0] P vpE Qvp Bvp)
    (htc : ∀ ρ v, P ρ → Qvp ρ v → v.2.2.2.2.2.2 ≤ epCap) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
          (vrT := .tbl (.opt (.base .rs))))) ckaShiftedHsTy) := ckaShiftedRevealC l hE ctxE pE vpE
    SOK P (lRCc (compilePureAuxComp M c))
      (fun ρ y => (∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) ∧ Qh ρ y.2)
      ((Bh + Bp + Bvp) + BqCr) := by
  intro M c; dsimp only [c, ckaShiftedRevealC]
  refine cBind (Qa := fun ρ (a : cVal[.prod ckaShiftedHsTy (.prod .bool ckaVpTy)]) => Qh ρ a.1 ∧ Qvp ρ a.2.2)
    ((cRet (liftReE_pair hh (liftReE_pair hp hvp))).conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1, h.2.2⟩) (by omega))
    ((cBind (Qa := fun _ _ => True) ?_ ((ckaReveal_caseOpt_core ckaShiftedHsTy (Qh := Qh) (Qvp := Qvp)).conseq
      (fun _ h => h.1.2) (fun _ _ _ h => h) le_rfl)) <~ (Nat.add_zero _).le)
  refine cCaseOpt0 (B := BqCr) (cPure (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) ?_
    ((cRet (cPure (.some .v0))) <~T (Nat.zero_le _))
  exact cIte0 (ckaShifted_le_add1_sessOK l epCap hL0 hEp1 (vpTcurNat (.snd (.snd .v0)))
      (cNoOps _ (by simp [vpTcurNat, ExprOps, Expr.v0])
        (fun _ _ _ => by simp [vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0])
        (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _, vp0⟩, r⟩; exact htc r vp0 hp.1 hp.2.2)))
    ((cRet (cPure (CryptoGames.SM.pGet (.snd (.fst .v0)) (.fst (.snd .v0)))
      (by simp [CryptoGames.SM.pGet, ExprOps, Expr.v0])
      (fun _ _ _ => by
        dsimp only [CryptoGames.SM.pGet, compilePureAuxExpr, exprFitsW, Expr.v0]
        exact ⟨⟨trivial, trivial⟩, trivial, by split_ifs⟩))) <~T (Nat.zero_le _))
    (cQuery0 hw64 hPt .corr hWCr (.fst (.snd .v0)))

/-! ## §6. Shifted `startRecv` & `finish` -/

abbrev shiftedStartRecvAnsPost := @startRecvAnsPost

theorem ckaShiftedStartRecvC_sessOK (idOf : Party → IdentityKey) (B0 tStarH : ℕ)
    (htStarH : Fits w tStarH) {RsInitPost} {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTgt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost
      BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr cOps[idOf, B0] Γ ckaShiftedHsTy) (ctxE : Expr cOps[idOf, B0] Γ (cGsTy ckaVpTy))
    (pE : Expr cOps[idOf, B0] Γ .bool) (tE : Expr cOps[idOf, B0] Γ .nat)
    (γvE : Expr cOps[idOf, B0] Γ (.opt (.base .γ))) (σE : Expr cOps[idOf, B0] Γ (.base .sig))
    (tnE : Expr cOps[idOf, B0] Γ (.base .t)) {P : Env cCtx[Γ] → Prop}
    (haux : ∀ ρ, P ρ → cAux[idOf, Γ] ρ) {Qh} {Bh Bt Bγ Bσ Btn : ℕ}
    (hh : cE[idOf, B0] P hE Qh Bh) (ht : cE[idOf, B0] P tE (fun _ _ => True) Bt)
    (hγ : cE[idOf, B0] P γvE (fun _ _ => True) Bγ) (hσ : cE[idOf, B0] P σE (fun _ _ => True) Bσ)
    (htn : cE[idOf, B0] P tnE (fun _ _ => True) Btn) :
    let M := cM[idOf, B0]
    let c : Comp cOps[idOf, B0] (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs)))))
          ckaShiftedHsTy) := ckaShiftedStartRecvC tStarH hE ctxE pE tE γvE σE tnE
    SOK P (lRCc (compilePureAuxComp M c)) (fun ρ y => shiftedStartRecvAnsPost RsInitPost y.1 ∧ Qh ρ y.2)
      (((Bh + (Bt + (Bγ + (Bσ + Btn)))) + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))) + Bh) :=
  let argsT : Ty (ckaSrcSig ℓ Pt) :=
    .prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
  let gE : Expr cOps[idOf, B0] (argsT :: Γ) .bool :=
    .and (.bool true) (.eqN (.fst (.snd .v0)) (.nat tStarH))
  (cRet (liftReE_pair (ckaStartRecvAns_core_sessOK idOf B0 hOps (.fst hE) tE γvE σE tnE gE haux
    ((liftReE_fst hh) <~T le_rfl) ht hγ hσ htn
    (cPure gE (hf := fun _ _ _ => by simp [gE, compilePureAuxExpr, exprFitsW, Expr.v0, htStarH]))) hh)) <~
    le_rfl

theorem compileCkaDF_shifted_finish_sessOK
    (idOf : Party → IdentityKey) (B0 L B Δcka qep maxSkip l tStarH tStar : ℕ)
    (h2 : Fits w 2) (hL : Fits w L) (htStar : Fits w tStar)
    (hDelta : Fits w (2 + Δcka)) (hlDelta : Fits w (l - 1 + (2 + Δcka)))
    {Pst : cVal[ckaShiftedEsTy] → Prop} :
    let M := cM[idOf, B0]
    let R : CostedReduction cOps[idOf, B0] (ckaShiftedSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _
        .unit .unit .bool .bool :=
      redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SOK (fun ρ => Pst (show cVal[R.σ] × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show cVal[R.σ] × (IdentityKey × IdentityKey) from envHd ρ).2 = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam ckaTgt hw0 R'.finish) (fun _ _ => True) 0 := by
  intro M R R'
  refine ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam ckaTgt
    (A := A) (Wd := Wd) idOf M.opMacro M.sampMacro M.queryMacro R (Pst := Pst) ?_
  dsimp only [R, redCKAAuthDFShiftedPaperGenProg]
  exact cRet (authOutE_sessOK (I := ckaTgt) M (vpT := ckaVpTy) (hsT := ckaShiftedHsTy)
    (Γ := [ckaShiftedEsTy, .bool]) L (2 + Δcka) (⟨true, some (l - 1), tStar⟩ : Mode).policy
    (.var .zero : Expr cOps[idOf, B0] [ckaShiftedEsTy, .bool] ckaShiftedEsTy) _
    h2 hL htStar (fun x hx => by
      cases Option.some.inj hx.symm; exact ⟨lt_of_le_of_lt (by omega) hlDelta, hDelta, hlDelta⟩)
    trivial (fun _ _ _ => trivial))

end SharedHooks

end Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK
