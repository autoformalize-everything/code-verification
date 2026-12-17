/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import bucket-auth PRNG hooks and init appear in exported theorem statements
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import RedPRNG hooks and init appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE  -- proof-setup: allow-public-import liftReC, liftReE, and SessOK appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.Fig8RegimeQueryCerts  -- proof-setup: allow-public-import shared PRNG query-cert imports exported for downstream callers
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK

/-!
# Parametric `SessOK` Hook Certificates for `RedPRNG` & `BucketPRNGAuthDefs` (`Fig8PrngHooksSOK`)

**Not trusted.** Compact parametric `SessOK` certificates for the lifted source hooks and
initialization computations supporting:
* **#46 `redPRNGPriv`** (`RedPRNG` hooks + `initPRNGEStateC`)
* **#43 `redPRNGAuth`** (`BucketPRNGAuthDefs` hooks + `initPRNGBucketAuthEStateC`)

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrTy)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (PRNGTag prngIface prngOps prngSig)
open CryptoGames.SM (healedByE isSomeE ltOptE maxN orE partyEnc validGuessE)
open CryptoGames.SM.Engine (cGsInitE cGsTy cRecTy mkPartiesE optNatLit realPartyE vpMk)
open CryptoGames.SM.Construction (Header abortedPartiesE healEpoch initPRNGEStateC
  prngCommitC prngFsRecvC prngFsSendC prngHsTy prngProcessCorrC
  prngRevealC prngStartRecvC prngStartSendC prngVpTy rootPRNGC)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (initPRNGBucketAuthEStateC isHonestHdrPRNGBucketE lookupPRNGBucketAuthFC
   pbaHsCache pbaHsCorrRoot pbaHsEmptyE pbaHsFTbl pbaHsSetCache pbaHsSetCorrRoot pbaHsSetFTblAt
   pbaTableLookupE postLeakBucketE prngBucketAuthCommitC
   prngBucketAuthForgedHdrRevealC prngBucketAuthFsRecvC prngBucketAuthFsSendC
   prngBucketAuthHsTy prngBucketAuthMainStartRecvC prngBucketAuthRevealC
   prngBucketAuthStartRecvC prngBucketAuthStartSendC resolveCorrRootE
   rootPRNGBucketAuthHybridC)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_compilePureAuxExpr_op liftReE_cons liftReE_fst liftReE_lt liftReE_nat
  liftReE_none liftReE_not liftReE_pair liftReE_snd liftReE_some liftReE_tset liftReE_unit)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK (cpaC_ret cpaCompBud
  cpaCompSafe cpaExprBud cpaExprSafe fits_one get_auxVar_cons liftReE_cpa_noOp liftReE_fst_eq
  liftReE_snd_eq liftReE_some_eq liftReE_tconst_eq liftReE_tget_eq liftReE_v0 liftReE_v1
  liftReE_v2 liftReE_v3 liftReE_v4)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)

/-- `0 < 2 ^ w` for every `w : ℕ`. -/
theorem fits_zero {w : ℕ} : Fits w 0 := AutoSessFig8FsDynSessOK.fits_zero

/-- Closed tight `max` budget for `rootPRNGBucketAuthHybridC`. -/
@[expose] def pbaRootBudget (L Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ) : ℕ :=
  max (Bcorr + 2 * Bup) (max (Bprng + Bcorr)
    (max Bprf (max (Bproc + L * BeqI + BsK) (Bproc + Bcorr))))

/-- Closed tight `max` budget for the inner arms of `prngBucketAuthStartRecvC`. -/
@[expose] def pbaStartRecvBranchBudget (L Brecv Bup Bprf BeqI BsK BfsInitR : ℕ) : ℕ :=
  max (3 * Brecv + 2 * Bup + BfsInitR)
    (max (2 * Brecv + Bprf + BfsInitR) (2 * Brecv + L * BeqI + BsK + BfsInitR))

section PrngHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t : Type}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + CryptoGames.PRFPRNG.spec RSt I_t K_t)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
      C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
      C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
        C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
        C K Dh encPt encT decT lam I w hw0))}
  {ckaInitA ckaInitB : KC → Γt}
  {ckaSend : Γt → CCoins → Γt × T × I_t} {ckaReceive : Γt → T → Γt × I_t}
  {prngInit : KR → RSt} {prngUp : RSt → I_t → RSt × K_t}
  {fsInitSender : K_t → SS} {fsInitReceiver : K_t → RS}
  {fsSend : SS → Header T → M_t → SS × E_t}
  {fsReceive : RS → Header T → E_t → Option (RS × ℕ × M_t)}
  {eqT : T → T → Bool} {eqI : I_t → I_t → Bool}
  {eqM : M_t → M_t → Bool} {eqE : E_t → E_t → Bool}
  {lamSrc : I_t} {defaultE : E_t}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I_t} {sampK : ProbComp K_t}
  {auxT : Ty (atomicSig ℓ Pt)}

attribute [local simp]
  Expr.v0 Expr.v1 Expr.v2 Expr.v3 Expr.v4 CryptoGames.SM.leN ReductionDsl.MacroLift.mapVarAux
  CryptoGames.SM.Engine.esMk CryptoGames.SM.Engine.cGsMk CryptoGames.SM.Engine.cGsTL
  CryptoGames.SM.Engine.cGsEpoch CryptoGames.SM.Engine.cGsIdx CryptoGames.SM.Engine.vpMk
  CryptoGames.SM.Engine.vpId CryptoGames.SM.Engine.vpRoot CryptoGames.SM.Engine.vpVS
  CryptoGames.SM.Engine.vpVR CryptoGames.SM.Engine.vpΓ CryptoGames.SM.Engine.vpTcur
  CryptoGames.SM.Engine.vpTcurNat pbaHsSetCache pbaHsSetFTblAt pbaHsSetCorrRoot pbaHsFTbl
  pbaHsCache pbaHsCorrRoot pbaHsEmptyE

local notation "SP" => prngSig KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t
local notation "OP" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamSrc defaultE
local notation "IP" =>
  prngIface KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t sampKR sampKC sampCCoins sampI sampK
local notation "SOK" => SessOK w enc A Wd
local notation "lE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lC" => liftReC C K Dh encPt encT decT lam I hw0
local notation "PB" =>
  PureAuxBundle SP (atomicSig ℓ Pt) OP (atomicFig8Ops ℓ Pt C Dh encPt encT lam) IP (withAtomicSmp I) auxT
local notation "pbaHs" => @prngBucketAuthHsTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t
local notation "hdrT" => ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t

local macro "MEnv" MB:term:max Γ:term:max : term => `(Env (mapCtx ($MB).fSort auxT $Γ))
local macro "EOK" MB:term:max P:term:max e:term:max Q:term:max B:term:max : term =>
  `(SOK $P (lE (compilePureAuxExpr $MB $e)) $Q $B)
local macro "EOKT" MB:term:max P:term:max e:term:max B:term:max : term =>
  `(SOK $P (lE (compilePureAuxExpr $MB $e)) (fun _ _ => True) $B)
local macro "COK" MB:term:max P:term:max c:term:max Q:term:max B:term:max : term =>
  `(SOK $P (lC (compilePureAuxComp $MB $c)) $Q $B)
local macro "OpOK" MB:term:max o:term:max Pre:term:max Post:term:max B:term:max : term =>
  `(SOK (fun ρ => $Pre (envHd ρ) (envHd (envTl ρ))) (lE (PureAuxBundle.opMacro $MB $o))
    (fun ρ y => $Post (envHd ρ) (envHd (envTl ρ)) y) $B)
local macro "OpOKT" MB:term:max o:term:max B:term:max : term =>
  `(SOK (fun _ => True) (lE (PureAuxBundle.opMacro $MB $o)) (fun _ _ => True) $B)
local macro "QOKT" MB:term:max g:term:max B:term:max : term =>
  `(SOK (fun _ => True) (lC (PureAuxBundle.queryMacro $MB $g)) (fun _ _ => True) $B)
local macro "SmpOKT" MB:term:max s:term:max B:term:max : term =>
  `(SOK (fun _ => True) (lC (PureAuxBundle.sampMacro $MB $s)) (fun _ _ => True) $B)
local macro "realSt" vp:term:max σ:term:max : term =>
  `((($vp).1, $σ, ($vp).2.2.1, ($vp).2.2.2.1, ($vp).2.2.2.2.1, ($vp).2.2.2.2.2.1, ($vp).2.2.2.2.2.2))
local macro "InitEsPost" MB:term:max Γ:term:max FsS:term:max FsR:term:max ρ:term:max es:term:max : term =>
  `((∃ b γA γB,
      ($es).1 = (((partyEnc .A, none, none, (fun _ => none), γA, none, 0),
                (partyEnc .B, none, none, (fun _ => none), γB, none, 0)),
               b, false, (0, 0), (0, 0), none, [], [],
               ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])) ∨
    (∃ b γA γB σv kVal ssB rsA,
      $FsS kVal (($ρ).get (auxVar ($MB).fSort auxT $Γ)) ssB ∧
      $FsR kVal (($ρ).get (auxVar ($MB).fSort auxT $Γ)) rsA ∧
      ($es).1 = (((partyEnc .A, σv, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
                (partyEnc .B, σv, some ssB, (fun _ => none), γB, none, 0)),
               b, false, (0, 0), (0, 0), none, [], [],
               ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])))
local macro "FsSDom" MB:term:max : term =>
  `((($MB).fSort .ss).denote × (ℕ × Option (($MB).fSort .t).denote) × (($MB).fSort .msg).denote)
local macro "FsRDom" MB:term:max : term =>
  `((($MB).fSort .rs).denote × (ℕ × Option (($MB).fSort .t).denote) × (($MB).fSort .ct).denote)
local macro "InitRPost" MB:term:max Γ:term:max FsR:term:max ρ:term:max y:term:max : term =>
  `(∀ γ' σ' rs, ($y).1 = some (some (γ', σ', rs)) →
    ∃ kVal, $FsR kVal (($ρ).get (auxVar ($MB).fSort auxT $Γ)) rs)
local macro "max_bud" : tactic => `(tactic| (
  have hml : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
  have hmr : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
  conv_lhs => simp only [Nat.zero_add, Nat.add_zero, max_self, hml, hmr]
  repeat (first | apply max_le | omega)))

/-! ### §0. Shared Internal Combinators -/

private theorem sok_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SOK P c Q B) (hB : B ≤ B') : SOK P c Q B' :=
  h.conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem sok_post {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c} {Q Q' : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SOK P c Q B) (hQ : ∀ ρ y, P ρ → Q ρ y → Q' ρ y) : SOK P c Q' B :=
  h.conseq (fun _ h => h) hQ le_rfl

private theorem sok_pre_post {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {c} {Q Q' : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SOK P' c Q' B) (hP : ∀ ρ, P ρ → P' ρ) (hQ : ∀ ρ y, P ρ → Q' ρ y → Q ρ y) :
    SOK P c Q B :=
  h.conseq hP hQ le_rfl

private theorem sok_triv {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SOK P c Q B) : SOK P c (fun _ _ => True) B :=
  sok_post h (fun _ _ _ _ => trivial)

private theorem cpaE_op_ex (MB : PB) {Γ : List (Ty SP)} (o : (OP).Op)
    (a : Expr OP Γ ((OP).dom o)) {P : MEnv MB Γ → Prop}
    {Qa : MEnv MB Γ → (mapTy MB.fSort ((OP).dom o)).denote → Prop}
    {OpPost : (mapTy MB.fSort ((OP).dom o)).denote → auxT.denote →
      (mapTy MB.fSort ((OP).cod o)).denote → Prop} {Ba Bop : ℕ}
    (hop : OpOK MB o (fun _ _ => True) OpPost Bop) (ha : EOK MB P a Qa Ba) :
    EOK MB P (.op (O := OP) o a)
      (fun ρ y => ∃ x, OpPost x (ρ.get (auxVar MB.fSort auxT Γ)) y) (Ba + Bop) :=
  liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True) (OpPost := OpPost)
    MB o a ha hop (fun _ _ _ _ => trivial) (fun _ x _ _ _ hy => ⟨x, hy⟩)

private theorem cpaE_optNatLit_safe {Γ : List (Ty SP)} (o : Option ℕ)
    (ho : ∀ m, o = some m → Fits w m) (opP : (OP).Op → Prop) :
    cpaExprSafe w opP (optNatLit (O' := OP) (Γ' := Γ) o) := by
  cases o with | none => trivial | some m => exact ho m rfl

private theorem cpaE_optNatLit_bud {Γ : List (Ty SP)} (o : Option ℕ) (opB : (OP).Op → ℕ) :
    cpaExprBud opB (optNatLit (O' := OP) (Γ' := Γ) o) = 0 := by
  cases o <;> rfl

private theorem cpaE_validGuessE_triv (MB : PB) {Γ : List (Ty SP)}
    {P : MEnv MB Γ → Prop} (Δ : ℕ) (tL : Option ℕ)
    (hΔ : Fits w Δ) (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + Δ))
    {tE : Expr OP Γ .nat} {Bt : ℕ} (ht : EOKT MB P tE Bt) :
    EOKT MB P (validGuessE Δ (optNatLit tL) tE) Bt := by
  dsimp only [validGuessE, healedByE, CryptoGames.SM.leN]
  have hOpt : EOK MB P (optNatLit (O' := OP) (Γ' := Γ) tL) (fun _ (o : Option ℕ) => o = tL) 0 := by
    cases tL with
    | none => exact liftReE_none P
    | some m => exact liftReE_some_eq (liftReE_nat P m (htL m rfl).1)
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hOpt ht
    · refine liftReE_caseOpt
        (Qa := fun (ρ' : MEnv MB (.prod (.opt .nat) .nat :: Γ)) x => (envHd ρ').1 = some x)
        (liftReE_fst_eq (liftReE_v0 _)) (fun _ _ _ h => h.symm)
        (sok_triv (liftReE_bool _ true)) ?_
      refine (liftReE_not (liftReE_lt (liftReE_snd_eq (liftReE_v1 _))
        (liftReE_add (liftReE_v0 _) (liftReE_nat _ Δ hΔ) ?_))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
      intro ρ'' x y ⟨⟨_, ho, _⟩, hsome⟩ hx hy
      subst hx hy; exact (htL (envHd ρ'') (ho.symm.trans hsome)).2
  · omega

private theorem cpaE_realPartyE_det (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    (vpE : Expr OP Γ prngVpTy) (σE : Expr OP Γ (.base .sig))
    {fvp : MEnv MB Γ → (mapTy MB.fSort prngVpTy).denote}
    (hvp : EOK MB P vpE (fun ρ vp => vp = fvp ρ) 0) (hσ : EOKT MB P σE 0) :
    EOK MB P (realPartyE vpE (.fst (.snd (.snd (.snd (.snd vpE))))) σE
        (.fst (.snd (.snd vpE))) (.fst (.snd (.snd (.snd vpE)))))
      (fun ρ st => ∃ σ, st = realSt (fvp ρ) σ) 0 := by
  dsimp only [realPartyE]
  have hγ := liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hvp))))
  have hvS := liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq hvp))
  have hvR := liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hvp)))
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hvp (liftReE_pair hγ (liftReE_pair hσ (liftReE_pair hvS hvR)))
    · cpa_noOp
      · intro _ _ _; simp [compilePureAuxExpr, exprFitsW]
      · rintro (_ | ⟨x, _⟩) ⟨_, h1, h2, _, h4, h5⟩ _
        refine ⟨x.2.2.1, ?_⟩
        dsimp [compilePureAuxExpr, Expr.eval, Env.get, envHd, envTl] at h1 h2 h4 h5 ⊢
        rw [h1, h2, h4, h5]
  · omega

private theorem cpaE_cGsInitE (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {vAE vBE : Expr OP Γ prngVpTy} {bE : Expr OP Γ .bool} {QvA QvB} {BvA BvB Bb : ℕ}
    (hvA : EOK MB P vAE QvA BvA) (hvB : EOK MB P vBE QvB BvB) (hb : EOKT MB P bE Bb) :
    EOK MB P (cGsInitE vAE vBE bE)
      (fun ρ g => ∃ vA vB b, QvA ρ vA ∧ QvB ρ vB ∧
        g = ((vA, vB), b, false, (0, 0), (0, 0), none, [], [],
          ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))
      (BvA + BvB + Bb) := by
  dsimp only [cGsInitE, CryptoGames.SM.Engine.cGsMk]
  refine (liftReE_pair (liftReE_pair hvA hvB) (liftReE_pair hb
    (liftReE_cpa_noOp MB _ rfl
      (Q := fun _ r => r = (false, (0, 0), (0, 0), none, [], [],
        ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))
      (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, fits_zero])
      (fun _ _ _ => rfl)))).conseq (fun _ h => h) ?_ (by omega)
  rintro ρ ⟨⟨vA, vB⟩, b, rest⟩ _ ⟨⟨hvA', hvB'⟩, _, hr⟩
  exact ⟨vA, vB, b, hvA', hvB', by dsimp only at hr; rw [hr]⟩

private theorem cpaE_abortedParty (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    (b : Bool) {γE : Expr OP Γ (.base .γ)} {Bγ : ℕ} (hγ : EOKT MB P γE Bγ) :
    EOK MB P (.pair (.bool b) (.pair (.none : Expr OP Γ (.opt (.base .sig)))
        (.pair (.none : Expr OP Γ (.opt (.base .ss)))
          (.pair (.tconst (.none : Expr OP Γ (.opt (.base .rs))))
            (.pair γE (.pair (.none : Expr OP Γ (.opt (.base .t))) (.nat 0)))))))
      (fun _ v => ∃ γ, v = (b, none, none, (fun _ => none), γ, none, 0)) Bγ := by
  have htail : EOK MB P (.pair (.none : Expr OP Γ (.opt (.base .t))) (.nat 0))
      (fun _ x => x = (none, 0)) 0 :=
    liftReE_cpa_noOp MB _ rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, fits_zero])
      (fun _ _ _ => rfl)
  refine (liftReE_pair (liftReE_bool P b)
    (liftReE_pair (liftReE_none (t := MB.fSort .sig) P)
      (liftReE_pair (liftReE_none (t := MB.fSort .ss) P)
        (liftReE_pair (liftReE_tconst_eq (liftReE_none (t := MB.fSort .rs) P))
          (liftReE_pair hγ htail))))).conseq (fun _ h => h) ?_ (by omega)
  rintro _ ⟨a1, a2, a3, a4, γ, a6, a7⟩ _ ⟨h1, h2, h3, h4, _, h67⟩
  dsimp only at h1 h2 h3 h4 h67
  rcases Prod.mk.inj h67 with ⟨h6, h7⟩; subst h1 h2 h3 h4 h6 h7; exact ⟨γ, rfl⟩

private theorem cpaE_mkPartiesE (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {γAE γBE : Expr OP Γ (.base .γ)} {σE : Expr OP Γ (.opt (.base .sig))}
    {ssBE : Expr OP Γ (.base .ss)} {rsAE : Expr OP Γ (.base .rs)}
    {Qσ Qss Qrs} {BγA BγB Bσ Bss Brs : ℕ}
    (hγA : EOKT MB P γAE BγA) (hγB : EOKT MB P γBE BγB)
    (hσ : EOK MB P σE Qσ Bσ) (hss : EOK MB P ssBE Qss Bss) (hrs : EOK MB P rsAE Qrs Brs) :
    EOK MB P (mkPartiesE γAE γBE σE ssBE rsAE)
      (fun ρ y => ∃ γA γB σ ssB rsA, Qσ ρ σ ∧ Qss ρ ssB ∧ Qrs ρ rsA ∧
        y = ((partyEnc .A, σ, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
             (partyEnc .B, σ, some ssB, (fun _ => none), γB, none, 0)))
      (BγA + BγB + Bσ + Bss + Brs) := by
  dsimp only [mkPartiesE]
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hγA (liftReE_pair hγB (liftReE_pair hσ (liftReE_pair hss hrs)))
    · cpa_noOp
      · intro _ _ _; simp [compilePureAuxExpr, exprFitsW, fits_zero]
      · rintro (_ | ⟨x, _⟩) ⟨_, _, _, hσ', hss', hrs'⟩ _
        refine ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, hσ', hss', hrs', ?_⟩
        dsimp [compilePureAuxExpr, Expr.eval, Env.get, envHd, envTl]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))) rfl
        funext j; rfl
  · omega

/-- Shared `caseOpt stepOpt` body for BOTH `initPRNGEStateC` and `initPRNGBucketAuthEStateC`. -/
private theorem initPartiesBody_sessOK (MB : PB) {hsT : Ty SP} {Γ : List (Ty SP)}
    {P : MEnv MB Γ → Prop}
    {bE : Expr OP Γ .bool} {kcE : Expr OP Γ (.base .kc)}
    {stepE : Expr OP Γ (.opt (.prod (.opt (.base .sig)) (.base .k)))}
    {hE : Expr OP Γ hsT} {Qh}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {BinitA BinitB BfsInitS BfsInitR : ℕ}
    {bE' : Expr OP (.prod (.opt (.base .sig)) (.base .k) :: Γ) .bool}
    {kcE' : Expr OP (.prod (.opt (.base .sig)) (.base .k) :: Γ) (.base .kc)}
    {hE' : Expr OP (.prod (.opt (.base .sig)) (.base .k) :: Γ) hsT}
    (hinitA : OpOKT MB CKAOp.ckaInitA BinitA) (hinitB : OpOKT MB CKAOp.ckaInitB BinitB)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hb : EOKT MB P bE 0) (hkc : EOKT MB P kcE 0) (hstep : EOKT MB P stepE 0)
    (hh : EOK MB P hE Qh 0)
    (hb' : EOKT MB (fun ρ' => P (envTl ρ')) bE' 0)
    (hkc' : EOKT MB (fun ρ' => P (envTl ρ')) kcE' 0)
    (hh' : EOK MB (fun ρ' => P (envTl ρ')) hE' (fun ρ' h => Qh (envTl ρ') h) 0) :
    COK MB P (.caseOpt stepE
      (.ret (.pair (cGsInitE
          (.fst (abortedPartiesE (.op (O := OP) CKAOp.ckaInitA kcE) (.op (O := OP) CKAOp.ckaInitB kcE)))
          (.snd (abortedPartiesE (.op (O := OP) CKAOp.ckaInitA kcE) (.op (O := OP) CKAOp.ckaInitB kcE))) bE)
        (.pair hE (.bool true))))
      (.ret (.pair (cGsInitE
          (.fst (mkPartiesE (.op (O := OP) CKAOp.ckaInitA kcE') (.op (O := OP) CKAOp.ckaInitB kcE')
            (.fst (.var .zero)) (.op (O := OP) CKAOp.fsInitSender (.snd (.var .zero)))
            (.op (O := OP) CKAOp.fsInitReceiver (.snd (.var .zero)))))
          (.snd (mkPartiesE (.op (O := OP) CKAOp.ckaInitA kcE') (.op (O := OP) CKAOp.ckaInitB kcE')
            (.fst (.var .zero)) (.op (O := OP) CKAOp.fsInitSender (.snd (.var .zero)))
            (.op (O := OP) CKAOp.fsInitReceiver (.snd (.var .zero))))) bE')
        (.pair hE' (.bool false)))))
      (fun ρ es => Qh ρ es.2.1 ∧ InitEsPost MB Γ FsInitSPost FsInitRPost ρ es)
      (2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  have mkOpT : ∀ {Δ : List (Ty SP)} {Q0 : MEnv MB Δ → Prop} {Bo : ℕ}
      (o : (OP).Op) (a : Expr OP Δ ((OP).dom o)), EOKT MB Q0 a 0 → OpOKT MB o Bo →
      EOKT MB Q0 (.op (O := OP) o a) Bo :=
    fun o a ha ho => (liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True)
      (OpPost := fun _ _ _ => True) MB o a ha ho (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  apply sok_le
  · cpa_caseOpt_u
    · exact hstep
    · cpa_ret; apply sok_post
      · cpa_pair
        · have hAb : EOK MB P (abortedPartiesE (.op (O := OP) CKAOp.ckaInitA kcE)
              (.op (O := OP) CKAOp.ckaInitB kcE))
              (fun _ y => ∃ γA γB,
                y = ((partyEnc .A, none, none, (fun _ => none), γA, none, 0),
                     (partyEnc .B, none, none, (fun _ => none), γB, none, 0))) (BinitA + BinitB) :=
            (liftReE_pair (cpaE_abortedParty MB _ (mkOpT CKAOp.ckaInitA kcE hkc hinitA))
              (cpaE_abortedParty MB _ (mkOpT CKAOp.ckaInitB kcE hkc hinitB))).conseq (fun _ h => h)
              (fun _ _ _ ⟨⟨γA, hA⟩, ⟨γB, hB⟩⟩ => ⟨γA, γB, Prod.ext hA hB⟩) le_rfl
          exact cpaE_cGsInitE MB (liftReE_fst hAb) (liftReE_snd hAb) hb
        · exact liftReE_pair hh (liftReE_bool P true)
      · rintro ρ ⟨g, h, ab⟩ _ ⟨⟨vA, vB, b, ⟨_, ⟨γA, _, h1⟩, hvA⟩, ⟨_, ⟨_, γB, h2⟩, hvB⟩, hg⟩, hh0, _⟩
        subst h1 h2; dsimp only at hvA hvB; subst hvA hvB; exact ⟨hh0, Or.inl ⟨b, γA, γB, hg⟩⟩
    · cpa_ret; apply sok_post
      · cpa_pair
        · let P' : MEnv MB (.prod (.opt (.base .sig)) (.base .k) :: Γ) → Prop := fun ρ' => P (envTl ρ')
          have hS := liftReE_compilePureAuxExpr_op (Γ := .prod (.opt (.base .sig)) (.base .k) :: Γ)
            (OpPre := fun _ _ => True) (OpPost := FsInitSPost)
            (Q := fun ρ' ss => FsInitSPost (envHd ρ').2 ((envTl ρ').get (auxVar MB.fSort auxT Γ)) ss)
            MB CKAOp.fsInitSender (.snd (.var .zero)) (liftReE_snd_eq (liftReE_v0 P')) hfsInitS
            (fun _ _ _ _ => trivial) (fun ρ' _ _ _ hx hy => by subst hx; rw [get_auxVar_cons] at hy; exact hy)
          have hR := liftReE_compilePureAuxExpr_op (Γ := .prod (.opt (.base .sig)) (.base .k) :: Γ)
            (OpPre := fun _ _ => True) (OpPost := FsInitRPost)
            (Q := fun ρ' rs => FsInitRPost (envHd ρ').2 ((envTl ρ').get (auxVar MB.fSort auxT Γ)) rs)
            MB CKAOp.fsInitReceiver (.snd (.var .zero)) (liftReE_snd_eq (liftReE_v0 P')) hfsInitR
            (fun _ _ _ _ => trivial) (fun ρ' _ _ _ hx hy => by subst hx; rw [get_auxVar_cons] at hy; exact hy)
          have hMk := cpaE_mkPartiesE MB (σE := .fst (.var .zero))
            (mkOpT CKAOp.ckaInitA kcE' hkc' hinitA) (mkOpT CKAOp.ckaInitB kcE' hkc' hinitB)
            (liftReE_fst_eq (liftReE_v0 P')) hS hR
          exact cpaE_cGsInitE MB (Γ := .prod (.opt (.base .sig)) (.base .k) :: Γ)
            (liftReE_fst hMk) (liftReE_snd hMk) hb'
        · exact liftReE_pair hh' (liftReE_bool _ false)
      · rintro ρ' ⟨g, h, ab⟩ _ ⟨⟨vA, vB, b, ⟨_, ⟨γA, _, σ1, _, rsA, hσ1, _, hR1, h1⟩, hvA⟩,
          ⟨_, ⟨_, γB, σ2, ssB, _, hσ2, hS2, _, h2⟩, hvB⟩, hg⟩, hh0, _⟩
        subst h1 h2 hσ1 hσ2 hvA hvB
        exact ⟨hh0, Or.inr ⟨b, γA, γB, (envHd ρ').1, (envHd ρ').2, ssB, rsA, hS2, hR1, hg⟩⟩
  · omega

/-- Unified `fsSend` / `fsReceive B` op-hook certificate (shared by `#46` and `#43`). -/
private theorem fsOpHook_sessOK (MB : PB) {hsT : Ty SP} {Γ : List (Ty SP)}
    {P : MEnv MB Γ → Prop} (o : (OP).Op) (hE : Expr OP Γ hsT) (aE : Expr OP Γ ((OP).dom o))
    {Qh : MEnv MB Γ → (mapTy MB.fSort hsT).denote → Prop}
    {Qa : MEnv MB Γ → (mapTy MB.fSort ((OP).dom o)).denote → Prop}
    {OpPre : (mapTy MB.fSort ((OP).dom o)).denote → auxT.denote → Prop}
    {OpPost : (mapTy MB.fSort ((OP).dom o)).denote → auxT.denote →
      (mapTy MB.fSort ((OP).cod o)).denote → Prop} {Bh Ba Bop : ℕ}
    (hh : EOK MB P hE Qh Bh) (ha : EOK MB P aE Qa Ba)
    (hop : OpOK MB o OpPre OpPost Bop)
    (hpre : ∀ ρ x, P ρ → Qa ρ x → OpPre x (ρ.get (auxVar MB.fSort auxT Γ))) :
    COK MB P (.ret (.pair (.some (.op (O := OP) o aE)) hE))
      (fun ρ y => ∃ x r h, Qa ρ x ∧ Qh ρ h ∧
        OpPost x (ρ.get (auxVar MB.fSort auxT Γ)) r ∧ y = (some r, h)) (Bh + Ba + Bop) := by
  have hop' := liftReE_compilePureAuxExpr_op (OpPre := OpPre) (OpPost := OpPost)
    (Q := fun ρ r => ∃ x, Qa ρ x ∧ OpPost x (ρ.get (auxVar MB.fSort auxT Γ)) r)
    MB o aE ha hop hpre (fun _ x _ _ hq hy => ⟨x, hq, hy⟩)
  apply cpaC_ret MB
  refine (liftReE_pair (liftReE_some hop') hh).conseq (fun _ h => h) ?_ (by omega)
  rintro ρ ⟨r?, h⟩ _ ⟨⟨r, ⟨x, hq, hpost⟩, hsome⟩, hh'⟩
  exact ⟨x, r, h, hq, hh', hpost, Prod.ext hsome rfl⟩

/-- Unified commit-hook certificate (`prngCommitC` & `prngBucketAuthCommitC`). -/
private theorem commitHook_sessOK (MB : PB) {hsT : Ty SP} {Γ : List (Ty SP)}
    {P : MEnv MB Γ → Prop} (hE : Expr OP Γ hsT) (newE : Expr OP Γ prngVpTy)
    {Qh Qnew} {Bh Bnew : ℕ} (hh : EOK MB P hE Qh Bh) (hnew : EOK MB P newE Qnew Bnew) :
    COK MB P (.ret (.pair (.some newE) hE))
      (fun ρ y => ∃ vp h, Qnew ρ vp ∧ Qh ρ h ∧ y = (some vp, h)) (Bh + Bnew) := by
  apply cpaC_ret MB
  exact (liftReE_pair (liftReE_some hnew) hh).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨vp, hvp, hEq⟩, hh'⟩ => ⟨vp, _, hvp, hh', Prod.ext hEq rfl⟩) (by omega)

/-- Shared `caseOpt vpRoot` reveal tail (`prngRevealC` & `prngBucketAuthForgedHdrRevealC`). -/
private theorem revealOpt_sessOK (MB : PB) {hsT : Ty SP} {Γ : List (Ty SP)}
    {P : MEnv MB Γ → Prop} (hE : Expr OP Γ hsT) (vpE : Expr OP Γ prngVpTy)
    (hE1 : Expr OP (.base .sig :: Γ) hsT) (vpE1 : Expr OP (.base .sig :: Γ) prngVpTy)
    {fh : MEnv MB Γ → (mapTy MB.fSort hsT).denote}
    {fvp : MEnv MB Γ → (mapTy MB.fSort prngVpTy).denote}
    (hh : EOK MB P hE (fun ρ h => h = fh ρ) 0)
    (hvp : EOK MB P vpE (fun ρ vp => vp = fvp ρ) 0)
    (hh1 : EOK MB (fun ρ' => P (envTl ρ')) hE1 (fun ρ' h => h = fh (envTl ρ')) 0)
    (hvp1 : EOK MB (fun ρ' => P (envTl ρ')) vpE1 (fun ρ' vp => vp = fvp (envTl ρ')) 0) :
    COK MB P (.caseOpt (.fst (.snd vpE)) (.ret (.pair .none hE))
        (.ret (.pair (.some (realPartyE vpE1 (.fst (.snd (.snd (.snd (.snd vpE1))))) .v0
          (.fst (.snd (.snd vpE1))) (.fst (.snd (.snd (.snd vpE1)))))) hE1)))
      (fun ρ y => y.2 = fh ρ ∧ ∀ st, y.1 = some st → ∃ σ, st = realSt (fvp ρ) σ) 0 := by
  apply sok_le
  · cpa_caseOpt_u
    · exact sok_triv (liftReE_fst_eq (liftReE_snd_eq hvp))
    · cpa_ret
      exact (liftReE_pair (liftReE_none _) hh).conseq (fun _ h => h)
        (fun _ _ _ ⟨h1, h2⟩ => ⟨h2, fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
    · cpa_ret
      refine (liftReE_pair (liftReE_some (cpaE_realPartyE_det MB vpE1 .v0 hvp1
        (sok_triv (liftReE_v0 _)))) hh1).conseq (fun _ h => h) ?_ le_rfl
      rintro _ ⟨st?, h⟩ _ ⟨⟨st0, ⟨σ, hst0⟩, h1⟩, h2⟩
      refine ⟨h2, fun st hst => ?_⟩
      rw [h1] at hst; injection hst with hst; subst hst; exact ⟨σ, hst0⟩
  · omega

/-- Shared constructor-headed `startRecv` `some (some (γ, σ, rs))` return helper. -/
private theorem ret_startRecv_some_lift {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {γT σT rsT hsT : Ty (atomicSig ℓ Pt)}
    {γE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ γT}
    {σE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ σT}
    {rsE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ rsT}
    {hE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ hsT} {Qγ Qσ Qrs Qh} {Bγ Bσ Brs Bh : ℕ}
    (hγ : SOK P (lE γE) Qγ Bγ) (hσ : SOK P (lE σE) Qσ Bσ)
    (hrs : SOK P (lE rsE) Qrs Brs) (hh : SOK P (lE hE) Qh Bh) :
    SOK P (lE (.pair (.some (.some (.pair γE (.pair σE rsE)))) hE))
      (fun ρ y => Qh ρ y.2 ∧ ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → Qrs ρ rs)
      (Bγ + Bσ + Brs + Bh) := by
  refine (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair hγ (liftReE_pair hσ hrs)))) hh).conseq
    (fun _ h => h) ?_ (by omega)
  rintro _ ⟨r?, h⟩ _ ⟨⟨_, ⟨_, ⟨_, _, hrs'⟩, h2⟩, h1⟩, hh'⟩
  refine ⟨hh', fun _ _ _ hEq => ?_⟩
  rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
  rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact hrs'

/-- Shared `ret (.pair (.none | .some .none) hE)` abort arm for `startRecv`. -/
private theorem ret_startRecv_abort (MB : PB) {hsT t : Ty SP} {Γ : List (Ty SP)}
    {P : MEnv MB Γ → Prop} (isSomeNone : Bool) (hE : Expr OP Γ hsT)
    {Qh : MEnv MB Γ → (mapTy MB.fSort hsT).denote → Prop} (hh : EOK MB P hE Qh 0) :
    COK MB P (.ret (.pair (if isSomeNone then .some .none else .none :
        Expr OP Γ (.opt (.opt t))) hE))
      (fun ρ y => Qh ρ y.2 ∧ ∀ z, y.1 = some (some z) → False) 0 := by
  cases isSomeNone <;> apply cpaC_ret MB
  · exact (liftReE_pair (liftReE_none _) hh).conseq (fun _ h => h)
      (fun _ _ _ ⟨h1, h2⟩ => ⟨h2, fun _ hEq => by rw [h1] at hEq; cases hEq⟩) (by omega)
  · exact (liftReE_pair (liftReE_some (liftReE_none _)) hh).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨_, h2, h1⟩, h3⟩ => ⟨h3, fun _ hEq => by rw [h1, h2] at hEq; cases hEq⟩) (by omega)

/-- Shared `pbaHs` table-length-preservation helper for `pbaHsSetCorrRoot hE cE`. -/
private theorem pba_setCorrRoot_ftbl (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    (hE : Expr OP Γ pbaHs) {cE : Expr OP Γ (.opt (.prod .nat (.base .sig)))}
    {fh : MEnv MB Γ → (mapTy MB.fSort pbaHs).denote} {Bc : ℕ}
    (hh : EOK MB P hE (fun ρ h => h = fh ρ) 0) (hc : EOKT MB P cE Bc) :
    EOK MB P (pbaHsSetCorrRoot hE cE) (fun ρ h => h.2.1 = (fh ρ).2.1) Bc := by
  dsimp only [pbaHsSetCorrRoot, pbaHsCache, pbaHsFTbl]
  exact (liftReE_pair (liftReE_fst_eq hh) (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq hh)) hc)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, hf, _⟩ => hf) (by omega)

/-- Shared `bind qC (caseOpt .v0 (.ret (.pair .none hNone)) someC)` combinator for
`rootPRNGBucketAuthHybridC_sessOK`. -/
private theorem pba_qOpt_bind (MB : PB) {t rT : Ty SP} {Γ : List (Ty SP)}
    {P : MEnv MB Γ → Prop} {qC : Comp OP IP Γ (.opt t)}
    {hNone : Expr OP (.opt t :: Γ) pbaHs}
    {someC : Comp OP IP (t :: .opt t :: Γ) (.prod (.opt rT) pbaHs)}
    (f0 : MEnv MB Γ → (mapTy MB.fSort pbaHs).denote) {Bq Bs : ℕ}
    (hq : COK MB P qC (fun _ _ => True) Bq)
    (hNh : EOK MB (fun ρ' => P (envTl ρ')) hNone (fun ρ' h => h = f0 (envTl ρ')) 0)
    (hs : COK MB (fun ρ2 => P (envTl (envTl ρ2))) someC
      (fun ρ2 y => ∃ h0, h0 = f0 (envTl (envTl ρ2)) ∧
        ∀ j, (y.2.2.1 j).length ≤ (h0.2.1 j).length + 1) Bs) :
    COK MB P (.bind qC (.caseOpt .v0 (.ret (.pair .none hNone)) someC))
      (fun ρ y => ∃ h0, h0 = f0 ρ ∧ ∀ j, (y.2.2.1 j).length ≤ (h0.2.1 j).length + 1)
      (Bq + Bs) := by
  apply sok_le
  · cpa_bind_u
    · exact hq
    · cpa_caseOpt_u
      · exact sok_triv (liftReE_v0 _)
      · cpa_ret
        exact (liftReE_pair (liftReE_none _)
          (hNh.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq (fun _ h => h)
          (fun _ _ _ ⟨_, hf⟩ => ⟨_, rfl, fun j => by rw [hf]; exact Nat.le_succ _⟩) le_rfl
      · exact hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  · omega

/-! ### §1. `#46` (`RedPRNG`) Hook & Init Certificates -/

/-- Parametric `SessOK` for lifted **`prngFsSendC`**. -/
theorem prngFsSendC_sessOK (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {ssE : Expr OP Γ (.base .ss)}
    {hdrE : Expr OP Γ hdrT} {mE : Expr OP Γ (.base .msg)}
    {pairE : Expr OP Γ (.opt (.prod (.base .msg) (.base .msg)))} {Qh Qss Qhdr Qm}
    {OpPre : FsSDom MB → auxT.denote → Prop}
    {OpPost : FsSDom MB → auxT.denote → (MB.fSort .ss).denote × (MB.fSort .ct).denote → Prop}
    {Bh Bss Bhdr Bm Bop : ℕ}
    (hh : EOK MB P hE Qh Bh) (hss : EOK MB P ssE Qss Bss)
    (hhdr : EOK MB P hdrE Qhdr Bhdr) (hm : EOK MB P mE Qm Bm)
    (hfsS : OpOK MB CKAOp.fsSend OpPre OpPost Bop)
    (hpre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m →
      OpPre (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ))) :
    COK MB P (prngFsSendC hE ctxE pE tE ssE hdrE mE pairE)
      (fun ρ y => ∃ ss hdr m sc h, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ Qh ρ h ∧
        OpPost (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ)) sc ∧ y = (some sc, h))
      (Bh + Bss + Bhdr + Bm + Bop) :=
  (fsOpHook_sessOK MB CKAOp.fsSend hE (.pair ssE (.pair hdrE mE)) hh
    (liftReE_pair hss (liftReE_pair hhdr hm)) hfsS
    (fun ρ ⟨ss, hdr, m⟩ hP ⟨h1, h2, h3⟩ => hpre ρ ss hdr m hP h1 h2 h3)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨ss, hdr, m⟩, sc, h, ⟨h1, h2, h3⟩, hh', hp, he⟩ =>
      ⟨ss, hdr, m, sc, h, h1, h2, h3, hh', hp, he⟩) (by omega)

/-- Parametric `SessOK` for lifted **`prngFsRecvC`**. -/
theorem prngFsRecvC_sessOK (MB : PB) (B : ℕ) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {rsE : Expr OP Γ (.base .rs)}
    {hdrE : Expr OP Γ hdrT} {eE : Expr OP Γ (.base .ct)} {recE : Expr OP Γ (.opt cRecTy)}
    {Qh Qrs Qhdr Qe}
    {OpPre : FsRDom MB → auxT.denote → Prop}
    {OpPost : FsRDom MB → auxT.denote → Option ((MB.fSort .rs).denote × ℕ × (MB.fSort .msg).denote) → Prop}
    {Bh Brs Bhdr Be Bop : ℕ}
    (hh : EOK MB P hE Qh Bh) (hrs : EOK MB P rsE Qrs Brs)
    (hhdr : EOK MB P hdrE Qhdr Bhdr) (he : EOK MB P eE Qe Be)
    (hfsR : OpOK MB (CKAOp.fsReceive B) OpPre OpPost Bop)
    (hpre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e →
      OpPre (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ))) :
    COK MB P (prngFsRecvC B hE ctxE pE tE rsE hdrE eE recE)
      (fun ρ y => ∃ rs hdr e r h, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ Qh ρ h ∧
        OpPost (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ)) r ∧ y = (some r, h))
      (Bh + Brs + Bhdr + Be + Bop) :=
  (fsOpHook_sessOK MB (CKAOp.fsReceive B) hE (.pair rsE (.pair hdrE eE)) hh
    (liftReE_pair hrs (liftReE_pair hhdr he)) hfsR
    (fun ρ ⟨rs, hdr, e⟩ hP ⟨h1, h2, h3⟩ => hpre ρ rs hdr e hP h1 h2 h3)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨rs, hdr, e⟩, r, h, ⟨h1, h2, h3⟩, hh', hp, heq⟩ =>
      ⟨rs, hdr, e, r, h, h1, h2, h3, hh', hp, heq⟩) (by omega)

/-- Parametric `SessOK` for lifted **`prngCommitC`**. -/
theorem prngCommitC_sessOK (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {oldE newE : Expr OP Γ prngVpTy} {Qh Qnew} {Bh Bnew : ℕ}
    (hh : EOK MB P hE Qh Bh) (hnew : EOK MB P newE Qnew Bnew) :
    COK MB P (prngCommitC hE ctxE pE oldE newE)
      (fun ρ y => ∃ vp h, Qnew ρ vp ∧ Qh ρ h ∧ y = (some vp, h)) (Bh + Bnew) :=
  commitHook_sessOK MB hE newE hh hnew

/-- Parametric `SessOK` for lifted **`prngRevealC`**. -/
theorem prngRevealC_sessOK (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {vpE : Expr OP Γ prngVpTy} {Qh Qvp} {Bh Bvp : ℕ}
    (hh : EOK MB P hE Qh Bh) (hvp : EOK MB P vpE Qvp Bvp) :
    COK MB P (prngRevealC hE ctxE pE vpE)
      (fun ρ y => ∃ h vp, Qh ρ h ∧ Qvp ρ vp ∧ y.2 = h ∧
        ∀ st, y.1 = some st → ∃ σ, st = realSt vp σ) (Bh + Bvp) := by
  dsimp only [prngRevealC, CryptoGames.SM.Engine.vpRoot, CryptoGames.SM.Engine.vpΓ,
    CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR]
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh hvp
    · apply sok_post
      · exact revealOpt_sessOK MB (.fst .v0) (.snd .v0) (.fst .v1) (.snd .v1)
          (liftReE_fst_eq (liftReE_v0 _)) (liftReE_snd_eq (liftReE_v0 _))
          (liftReE_fst_eq (liftReE_v1 _)) (liftReE_snd_eq (liftReE_v1 _))
      · exact fun _ _ ⟨_, hh', hvp'⟩ ⟨h2, hst⟩ => ⟨_, _, hh', hvp', h2, hst⟩
  · omega

/-- Parametric `SessOK` for lifted **`prngStartSendC`** (tracks `FsInitSPost`). -/
theorem prngStartSendC_sessOK (MB : PB)
    (mo : CryptoGames.SM.Construction.Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {γE : Expr OP Γ (.base .γ)}
    {σvE : Expr OP Γ (.opt (.base .sig))} {rE : Expr OP Γ (.opt (.base .ccoins))}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {Bh Bt Bγ Bσv Br BsCC Bsend BfsInitS Bup Bproc Bprng Bprf Bcorr : ℕ}
    (hh : EOKT MB P hE Bh) (ht : EOKT MB P tE Bt) (hγ : EOKT MB P γE Bγ)
    (hσv : EOKT MB P σvE Bσv) (hr : EOKT MB P rE Br)
    (hcc : SmpOKT MB CKASamp.ccoins BsCC) (hsend : OpOKT MB CKAOp.ckaSend Bsend)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hup : OpOKT MB CKAOp.prngUp Bup) (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng) (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) :
    COK MB P (prngStartSendC mo hE ctxE pE tE γE σvE rE)
      (fun ρ y => ∀ γ' tMsg σ' ss, y.1 = some (γ', tMsg, σ', ss) →
        ∃ kVal, FsInitSPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) ss)
      (Bh + Bt + Bγ + Bσv + Br + BsCC + 4 * Bsend + BfsInitS +
        max (2 * Bup) (max (Bprng + Bcorr) (max Bprf (Bproc + Bcorr)))) := by
  dsimp only [prngStartSendC]
  let opB : (OP).Op → ℕ := fun | .ckaSend => Bsend | .prngUp => Bup | _ => 0
  let qryB : (IP).Tag → ℕ := fun | .process => Bproc | .challPrng => Bprng | .challPrf => Bprf | .corr => Bcorr
  let smpB : (IP).smp.Samp → ℕ := fun | .ccoins => BsCC | _ => 0
  have hop : ∀ o, (o = .ckaSend ∨ o = .prngUp) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact hsend; exact hup
  have hqry : ∀ g, True → QOKT MB g (qryB g) := by
    rintro g _; cases g; exact hproc; exact hprng; exact hprf; exact hcorr
  have hsmp : ∀ s, s = .ccoins → SmpOKT MB s (smpB s) := by rintro s rfl; exact hcc
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσv hr)))
    · cpa_bind_u
      · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp; simp [cpaCompSafe, cpaExprSafe]
      · cpa_bind_u
        · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp
          simp [rootPRNGC, prngProcessCorrC, cpaCompSafe, cpaExprSafe, htStar, htH]
        · cpa_caseOpt_u
          · exact sok_triv (liftReE_v0 _)
          · cpa_ret
            exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v2 _))).conseq
              (fun _ h => h) (fun _ _ _ ⟨h1, _⟩ _ _ _ _ hEq => by rw [h1] at hEq; cases hEq) le_rfl
          · cpa_ret; apply sok_post
            · cpa_pair
              · cpa_some; cpa_pair
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · cpa_pair
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · cpa_pair
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · exact cpaE_op_ex MB CKAOp.fsInitSender (.snd .v0) hfsInitS
                        (liftReE_snd_eq (liftReE_v0 _))
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
            · rintro _ ⟨r?, _⟩ _ ⟨⟨⟨_, _, _, ss⟩, ⟨_, _, _, hss⟩, h1⟩, _⟩ _ _ _ _ hEq
              rw [h1] at hEq; injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨_, hEq⟩
              rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
              rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at hss; exact hss
  · dsimp [cpaCompBud, cpaExprBud, rootPRNGC, prngProcessCorrC, opB, qryB, smpB]; omega

/-- Parametric `SessOK` for lifted **`prngStartRecvC`** (tracks `FsInitRPost`). -/
theorem prngStartRecvC_sessOK (MB : PB)
    (mo : CryptoGames.SM.Construction.Mode) (htStar : Fits w mo.tStar)
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {γE : Expr OP Γ (.base .γ)}
    {σvE : Expr OP Γ (.opt (.base .sig))} {tnE : Expr OP Γ (.base .t)}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bh Bt Bγ Btn BeqT Brecv BfsInitR Bprf : ℕ}
    (hh : EOKT MB P hE Bh) (ht : EOKT MB P tE Bt) (hγ : EOKT MB P γE Bγ)
    (htn : EOKT MB P tnE Btn) (heqT : OpOKT MB CKAOp.eqT BeqT)
    (hrecv : OpOKT MB CKAOp.ckaReceive Brecv)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hprf : QOKT MB PRNGTag.challPrf Bprf) :
    COK MB P (prngStartRecvC mo hE ctxE pE tE γE σvE tnE)
      (fun ρ y => InitRPost MB Γ FsInitRPost ρ y)
      (Bh + Bt + Bγ + Btn + BeqT + 2 * Brecv + Bprf + BfsInitR) := by
  dsimp only [prngStartRecvC]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | .ckaReceive => Brecv | _ => 0
  have hop : ∀ o, (o = .eqT ∨ o = .ckaReceive) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact heqT; exact hrecv
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ htn))
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
      · cpa_ite_u
        · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htStar]
        · cpa_bind_u
          · cpa_query_triv hprf; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
          · cpa_caseOpt_u
            · exact sok_triv (liftReE_v0 _)
            · apply sok_post
              · exact ret_startRecv_abort MB false (.fst .v1) (liftReE_fst_eq (liftReE_v1 _))
              · exact fun _ _ _ h _ _ _ heq => (h.2 _ heq).elim
            · cpa_ret; apply sok_post
              · apply ret_startRecv_some_lift
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · exact liftReE_some (liftReE_fst_eq (liftReE_v0 _))
                · exact cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
                    (liftReE_snd_eq (liftReE_v0 _))
                · exact liftReE_fst_eq (liftReE_v2 _)
              · exact fun _ _ _ h _ _ _ heq => by
                  have := h.2 _ _ _ heq
                  rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at this; exact this
        · apply sok_post
          · exact ret_startRecv_abort MB true (.fst .v0) (liftReE_fst_eq (liftReE_v0 _))
          · exact fun _ _ _ h _ _ _ heq => (h.2 _ heq).elim
      · cpa_ret; apply sok_post
        · apply ret_startRecv_some_lift
          · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
          · exact liftReE_fst_eq (liftReE_v0 _)
          · exact cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
              (liftReE_snd_eq (liftReE_v0 _))
          · exact liftReE_fst_eq (liftReE_v1 _)
        · exact fun _ _ _ h _ _ _ heq => by
            have := h.2 _ _ _ heq; rw [get_auxVar_cons, get_auxVar_cons] at this; exact this
  · dsimp [cpaExprBud, opB]; omega

/-- Parametric `SessOK` for lifted **`initPRNGEStateC`**. -/
theorem initPRNGEStateC_sessOK (MB : PB)
    (mo : CryptoGames.SM.Construction.Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop} {bE : Expr OP Γ .bool}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bb BsKC Blam BinitA BinitB BfsInitS BfsInitR Bup Bproc Bprng Bprf Bcorr : ℕ}
    (hb : EOKT MB P bE Bb) (hkc : SmpOKT MB CKASamp.kc BsKC) (hlam : OpOKT MB CKAOp.lamI Blam)
    (hinitA : OpOKT MB CKAOp.ckaInitA BinitA) (hinitB : OpOKT MB CKAOp.ckaInitB BinitB)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hup : OpOKT MB CKAOp.prngUp Bup) (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng) (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) :
    COK MB P (initPRNGEStateC mo bE)
      (fun ρ es => InitEsPost MB Γ FsInitSPost FsInitRPost ρ es)
      (Bb + BsKC + Blam +
        max (2 * Bup) (max (Bprng + Bcorr) (max Bprf (Bproc + Bcorr))) +
        2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  dsimp only [initPRNGEStateC]
  let opB : (OP).Op → ℕ := fun | .lamI => Blam | .prngUp => Bup | _ => 0
  let qryB : (IP).Tag → ℕ := fun | .process => Bproc | .challPrng => Bprng | .challPrf => Bprf | .corr => Bcorr
  let smpB : (IP).smp.Samp → ℕ := fun | .kc => BsKC | _ => 0
  have hop : ∀ o, (o = .lamI ∨ o = .prngUp) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact hlam; exact hup
  have hqry : ∀ g, True → QOKT MB g (qryB g) := by
    rintro g _; cases g; exact hproc; exact hprng; exact hprf; exact hcorr
  have hsmp : ∀ s, s = .kc → SmpOKT MB s (smpB s) := by rintro s rfl; exact hkc
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact hb
    · cpa_bind_u
      · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp; simp [cpaCompSafe, cpaExprSafe]
      · cpa_bind_u
        · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp
          simp [rootPRNGC, prngProcessCorrC, cpaCompSafe, cpaExprSafe, htStar, htH, fits_zero]
        · dsimp only [CryptoGames.SM.Engine.esMk]
          apply sok_post
          · exact initPartiesBody_sessOK MB (hsT := prngHsTy)
              (Γ := .opt (.prod (.opt (.base .sig)) (.base .k)) :: .base .kc :: .bool :: Γ)
              (bE := .v2) (kcE := .v1) (stepE := .v0) (hE := .tconst .none)
              (bE' := .v3) (kcE' := .v2) (hE' := .tconst .none)
              (Qh := fun _ _ => True) hinitA hinitB hfsInitS hfsInitR
              (sok_triv (liftReE_v2 _)) (sok_triv (liftReE_v1 _)) (sok_triv (liftReE_v0 _))
              (sok_triv (liftReE_tconst_eq (liftReE_none _)))
              (sok_triv (liftReE_v3 _)) (sok_triv (liftReE_v2 _))
              (sok_triv (liftReE_tconst_eq (liftReE_none _)))
          · rintro _ _ _ ⟨_, h⟩; rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at h; exact h
  · dsimp [cpaCompBud, cpaExprBud, rootPRNGC, prngProcessCorrC, opB, qryB, smpB]; omega

/-! ### §2. `#45` (`BucketPRNGAuthDefs`) Hook & Init Certificates -/

/-- Parametric `SessOK` for lifted **`prngBucketAuthFsSendC`**. -/
theorem prngBucketAuthFsSendC_sessOK (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {ssE : Expr OP Γ (.base .ss)}
    {hdrE : Expr OP Γ hdrT} {mE : Expr OP Γ (.base .msg)}
    {pairE : Expr OP Γ (.opt (.prod (.base .msg) (.base .msg)))} {Qh Qss Qhdr Qm}
    {OpPre : FsSDom MB → auxT.denote → Prop}
    {OpPost : FsSDom MB → auxT.denote → (MB.fSort .ss).denote × (MB.fSort .ct).denote → Prop}
    {Bh Bss Bhdr Bm Bop : ℕ}
    (hh : EOK MB P hE Qh Bh) (hss : EOK MB P ssE Qss Bss)
    (hhdr : EOK MB P hdrE Qhdr Bhdr) (hm : EOK MB P mE Qm Bm)
    (hfsS : OpOK MB CKAOp.fsSend OpPre OpPost Bop)
    (hpre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m →
      OpPre (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ))) :
    COK MB P (prngBucketAuthFsSendC hE ctxE pE tE ssE hdrE mE pairE)
      (fun ρ y => ∃ ss hdr m sc h, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ Qh ρ h ∧
        OpPost (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ)) sc ∧ y = (some sc, h))
      (Bh + Bss + Bhdr + Bm + Bop) :=
  (fsOpHook_sessOK MB CKAOp.fsSend hE (.pair ssE (.pair hdrE mE)) hh
    (liftReE_pair hss (liftReE_pair hhdr hm)) hfsS
    (fun ρ ⟨ss, hdr, m⟩ hP ⟨h1, h2, h3⟩ => hpre ρ ss hdr m hP h1 h2 h3)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨ss, hdr, m⟩, sc, h, ⟨h1, h2, h3⟩, hh', hp, he⟩ =>
      ⟨ss, hdr, m, sc, h, h1, h2, h3, hh', hp, he⟩) (by omega)

/-- Parametric `SessOK` for lifted **`prngBucketAuthFsRecvC`**. -/
theorem prngBucketAuthFsRecvC_sessOK (MB : PB) (B : ℕ) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {rsE : Expr OP Γ (.base .rs)}
    {hdrE : Expr OP Γ hdrT} {eE : Expr OP Γ (.base .ct)} {recE : Expr OP Γ (.opt cRecTy)}
    {Qh Qrs Qhdr Qe}
    {OpPre : FsRDom MB → auxT.denote → Prop}
    {OpPost : FsRDom MB → auxT.denote → Option ((MB.fSort .rs).denote × ℕ × (MB.fSort .msg).denote) → Prop}
    {Bh Brs Bhdr Be Bop : ℕ}
    (hh : EOK MB P hE Qh Bh) (hrs : EOK MB P rsE Qrs Brs)
    (hhdr : EOK MB P hdrE Qhdr Bhdr) (he : EOK MB P eE Qe Be)
    (hfsR : OpOK MB (CKAOp.fsReceive B) OpPre OpPost Bop)
    (hpre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e →
      OpPre (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ))) :
    COK MB P (prngBucketAuthFsRecvC B hE ctxE pE tE rsE hdrE eE recE)
      (fun ρ y => ∃ rs hdr e r h, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ Qh ρ h ∧
        OpPost (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ)) r ∧ y = (some r, h))
      (Bh + Brs + Bhdr + Be + Bop) :=
  (fsOpHook_sessOK MB (CKAOp.fsReceive B) hE (.pair rsE (.pair hdrE eE)) hh
    (liftReE_pair hrs (liftReE_pair hhdr he)) hfsR
    (fun ρ ⟨rs, hdr, e⟩ hP ⟨h1, h2, h3⟩ => hpre ρ rs hdr e hP h1 h2 h3)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨rs, hdr, e⟩, r, h, ⟨h1, h2, h3⟩, hh', hp, heq⟩ =>
      ⟨rs, hdr, e, r, h, h1, h2, h3, hh', hp, heq⟩) (by omega)

/-- Parametric `SessOK` for lifted **`prngBucketAuthCommitC`**. -/
theorem prngBucketAuthCommitC_sessOK (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {oldE newE : Expr OP Γ prngVpTy} {Qh Qnew} {Bh Bnew : ℕ}
    (hh : EOK MB P hE Qh Bh) (hnew : EOK MB P newE Qnew Bnew) :
    COK MB P (prngBucketAuthCommitC hE ctxE pE oldE newE)
      (fun ρ y => ∃ vp h, Qnew ρ vp ∧ Qh ρ h ∧ y = (some vp, h)) (Bh + Bnew) :=
  commitHook_sessOK MB hE newE hh hnew

/-- Parametric `SessOK` for lifted **`isHonestHdrPRNGBucketE`**. -/
theorem isHonestHdrPRNGBucketE_sessOK (MB : PB) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {hdrE : Expr OP Γ hdrT} {Bh Bhdr BeqT : ℕ}
    (hh : EOKT MB P hE Bh) (hhdr : EOKT MB P hdrE Bhdr) (heqT : OpOKT MB CKAOp.eqT BeqT) :
    EOKT MB P (isHonestHdrPRNGBucketE hE hdrE) (Bh + Bhdr + BeqT) := by
  dsimp only [isHonestHdrPRNGBucketE]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | _ => 0
  have hop : ∀ o, o = .eqT → OpOKT MB o (opB o) := by rintro o rfl; exact heqT
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hh hhdr
    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
  · dsimp [cpaExprBud, opB]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthForgedHdrRevealC`**. -/
theorem prngBucketAuthForgedHdrRevealC_sessOK (MB : PB) (tL : Option ℕ)
    (htH : Fits w (healEpoch tL)) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {vpE : Expr OP Γ prngVpTy} {Qh Qvp} {Bh Bctx Bvp : ℕ}
    (hh : EOK MB P hE Qh Bh) (hctx : EOKT MB P ctxE Bctx) (hvp : EOK MB P vpE Qvp Bvp) :
    COK MB P (prngBucketAuthForgedHdrRevealC tL hE ctxE pE vpE)
      (fun ρ y => ∃ h vp, Qh ρ h ∧ Qvp ρ vp ∧ y.2 = h ∧
        ∀ st, y.1 = some st → ∃ σ, st = realSt vp σ) (Bh + Bctx + Bvp) := by
  dsimp only [prngBucketAuthForgedHdrRevealC, CryptoGames.SM.Engine.vpRoot,
    CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR]
  have hop0 : ∀ o : (OP).Op, False → OpOKT MB o 0 := fun _ h => h.elim
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx hvp)
    · cpa_ite_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [orE, maxN, cpaExprSafe, htH]
      · cpa_ret
        exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
          (fun _ _ ⟨_, hh', _, hvp'⟩ ⟨h1, h2⟩ =>
            ⟨_, _, hh', hvp', h2, fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
      · apply sok_post
        · exact revealOpt_sessOK MB (.fst .v0) (.snd (.snd .v0)) (.fst .v1) (.snd (.snd .v1))
            (liftReE_fst_eq (liftReE_v0 _)) (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _)))
            (liftReE_fst_eq (liftReE_v1 _)) (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _)))
        · exact fun _ _ ⟨_, hh', _, hvp'⟩ ⟨h2, hst⟩ => ⟨_, _, hh', hvp', h2, hst⟩
  · dsimp [orE, maxN, cpaExprBud]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthRevealC`**. -/
theorem prngBucketAuthRevealC_sessOK (MB : PB) (tL : Option ℕ)
    (htL : ∀ m, tL = some m → Fits w m) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {vpE : Expr OP Γ prngVpTy} {Qh Qvp} {Bh Bctx Bvp Bcorr : ℕ}
    (hh : EOK MB P hE Qh Bh) (hctx : EOKT MB P ctxE Bctx) (hvp : EOK MB P vpE Qvp Bvp)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) :
    COK MB P (prngBucketAuthRevealC tL hE ctxE pE vpE)
      (fun ρ y => ∃ h vp, Qh ρ h ∧ Qvp ρ vp ∧ y.2.2.1 = h.2.1 ∧
        ∀ st, y.1 = some st → ∃ σ, st = realSt vp σ) (Bh + Bctx + Bvp + Bcorr) := by
  dsimp only [prngBucketAuthRevealC, CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpVS,
    CryptoGames.SM.Engine.vpVR]
  have hop0 : ∀ o : (OP).Op, False → OpOKT MB o 0 := fun _ h => h.elim
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx hvp)
    · cpa_caseOpt_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [resolveCorrRootE, cpaExprSafe]
      · cpa_ite_u
        · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0
          simp [postLeakBucketE, ltOptE, isSomeE, maxN, cpaExprSafe, htH, cpaE_optNatLit_safe tL htL]
        · cpa_bind_u
          · cpa_query_triv hcorr; exact liftReE_unit _
          · cpa_caseOpt_u
            · exact sok_triv (liftReE_v0 _)
            · cpa_ret
              exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq
                (fun _ h => h) (fun _ _ ⟨⟨_, hh', _, hvp'⟩, _⟩ ⟨h1, h2⟩ =>
                  ⟨_, _, hh', hvp', by rw [h2], fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
            · cpa_ret; apply sok_post
              · cpa_pair
                · exact liftReE_some (cpaE_realPartyE_det MB (.snd (.snd .v2)) .v0
                    (liftReE_snd_eq (liftReE_snd_eq (liftReE_v2 _))) (sok_triv (liftReE_v0 _)))
                · exact pba_setCorrRoot_ftbl MB (.fst .v2) (liftReE_fst_eq (liftReE_v2 _))
                    (by cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [cpaExprSafe])
              · rintro _ ⟨st?, _⟩ ⟨⟨_, hh', _, hvp'⟩, _⟩ ⟨⟨st0, ⟨σ, hst0⟩, h1⟩, hf⟩
                refine ⟨_, _, hh', hvp', hf, fun st hst => ?_⟩
                rw [h1] at hst; injection hst with hst; subst hst; exact ⟨σ, hst0⟩
        · cpa_ret
          exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq
            (fun _ h => h) (fun _ _ ⟨_, hh', _, hvp'⟩ ⟨h1, h2⟩ =>
              ⟨_, _, hh', hvp', by rw [h2], fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
      · cpa_ret; apply sok_post
        · cpa_pair
          · exact liftReE_some (cpaE_realPartyE_det MB (.snd (.snd .v1)) .v0
              (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))) (sok_triv (liftReE_v0 _)))
          · refine (?_ : EOK MB _ _
                (fun (ρ2 : MEnv MB (.base .sig :: .prod pbaHs (.prod (cGsTy prngVpTy) prngVpTy) :: Γ))
                  (h : (mapTy MB.fSort pbaHs).denote) => h.2.1 = (envHd (envTl ρ2)).1.2.1) 0)
            apply sok_le
            · cpa_iteE_u
              · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [isSomeE, cpaExprSafe, htH]
              · exact pba_setCorrRoot_ftbl MB (.fst .v1) (liftReE_fst_eq (liftReE_v1 _))
                  (by cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [cpaExprSafe])
              · exact (liftReE_fst_eq (liftReE_v1 _)).conseq (fun _ h => h)
                  (fun _ _ _ h => by rw [h]) le_rfl
            · dsimp [isSomeE, cpaExprBud]; omega
        · rintro _ ⟨st?, _⟩ ⟨_, hh', _, hvp'⟩ ⟨⟨st0, ⟨σ, hst0⟩, h1⟩, hf⟩
          refine ⟨_, _, hh', hvp', hf, fun st hst => ?_⟩
          rw [h1] at hst; injection hst with hst; subst hst; exact ⟨σ, hst0⟩
  · dsimp [resolveCorrRootE, postLeakBucketE, ltOptE, isSomeE, maxN, cpaExprBud]
    rw [cpaE_optNatLit_bud]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthMainStartRecvC`**. -/
theorem prngBucketAuthMainStartRecvC_sessOK (MB : PB)
    (Δcka qep : ℕ) (tL : Option ℕ) (hqep1 : Fits w (qep + 1)) (hΔ : Fits w (2 + Δcka))
    (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + (2 + Δcka))) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {γE : Expr OP Γ (.base .γ)}
    {σvE : Expr OP Γ (.opt (.base .sig))} {tnE : Expr OP Γ (.base .t)}
    {Qh} {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bh Bt Bγ Btn BeqT Brecv BfsInitR : ℕ}
    (hh : EOK MB P hE Qh Bh) (ht : EOKT MB P tE Bt) (hγ : EOKT MB P γE Bγ)
    (htn : EOKT MB P tnE Btn) (heqT : OpOKT MB CKAOp.eqT BeqT)
    (hrecv : OpOKT MB CKAOp.ckaReceive Brecv)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR) :
    COK MB P (prngBucketAuthMainStartRecvC Δcka qep tL hE ctxE pE tE γE σvE tnE)
      (fun ρ y => ∃ h, Qh ρ h ∧ y.2 = h ∧ InitRPost MB Γ FsInitRPost ρ y)
      (Bh + Bt + Bγ + Btn + BeqT + Brecv + BfsInitR) := by
  dsimp only [prngBucketAuthMainStartRecvC]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | .ckaReceive => Brecv | _ => 0
  have hop : ∀ o, (o = .eqT ∨ o = .ckaReceive) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact heqT; exact hrecv
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ htn))
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
      · cpa_ite_u
        · apply sok_post
          · apply liftReE_and
            · apply liftReE_and
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe, hqep1]
              · exact cpaE_validGuessE_triv MB (2 + Δcka) tL hΔ htL (tE := .fst (.snd .v0))
                  (sok_triv (liftReE_fst_eq (liftReE_snd_eq (liftReE_v0 _))))
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
          · exact fun _ _ _ _ => trivial
        · apply sok_post
          · exact ret_startRecv_abort MB false (.fst .v0) (liftReE_fst_eq (liftReE_v0 _))
          · exact fun _ _ ⟨_, hh', _⟩ ⟨h2, hab⟩ => ⟨_, hh', h2, fun _ _ _ heq => (hab _ heq).elim⟩
        · apply sok_post
          · exact ret_startRecv_abort MB true (.fst .v0) (liftReE_fst_eq (liftReE_v0 _))
          · exact fun _ _ ⟨_, hh', _⟩ ⟨h2, hab⟩ => ⟨_, hh', h2, fun _ _ _ heq => (hab _ heq).elim⟩
      · cpa_ret; apply sok_post
        · apply ret_startRecv_some_lift
          · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
          · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe]
          · exact cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
              (liftReE_snd_eq (liftReE_v0 _))
          · exact liftReE_fst_eq (liftReE_v1 _)
        · exact fun _ _ ⟨_, hh', _⟩ ⟨h2, hrs⟩ => ⟨_, hh', h2, fun _ _ _ heq => by
            have := hrs _ _ _ heq; rw [get_auxVar_cons, get_auxVar_cons] at this; exact this⟩
  · dsimp [resolveCorrRootE, cpaExprBud, opB]; omega

private theorem lookupPRNGBucketAuthFC_sessOK (MB : PB) (L : ℕ)
    (hL : Fits w L) (hL1 : Fits w (L + 1)) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {tE : Expr OP Γ .nat} {ikE : Expr OP Γ (.base .i)}
    {Qh Qt} {Bh Bt Bik BeqI BsK : ℕ}
    (heqI : OpOKT MB CKAOp.eqI BeqI) (hsk : SmpOKT MB CKASamp.k BsK)
    (hh : EOK MB P hE Qh Bh) (ht : EOK MB P tE Qt Bt) (hik : EOKT MB P ikE Bik)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    COK MB P (lookupPRNGBucketAuthFC L hE tE ikE)
      (fun ρ y => ∃ h, Qh ρ h ∧ ∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1)
      (Bh + Bt + Bik + L * BeqI + BsK) := by
  dsimp only [lookupPRNGBucketAuthFC]
  let opB : (OP).Op → ℕ := fun | .eqI => BeqI | _ => 0
  have hop : ∀ o, o = .eqI → OpOKT MB o (opB o) := by rintro o rfl; exact heqI
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht hik)
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [pbaTableLookupE, cpaExprSafe, hL, hL1]
      · cpa_bind_u
        · cpa_sample_triv hsk; exact liftReE_unit _
        · cpa_ret; apply sok_post
          · dsimp only [pbaHsSetFTblAt, pbaHsCache, pbaHsFTbl, pbaHsCorrRoot]
            refine liftReE_pair (sok_triv (liftReE_v0 _))
              (liftReE_pair (liftReE_fst_eq (liftReE_fst_eq (liftReE_v1 _)))
                (liftReE_pair (liftReE_tset (liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v1 _))))
                  (liftReE_fst_eq (liftReE_snd_eq (liftReE_v1 _)))
                  (liftReE_cons (liftReE_pair (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))) (liftReE_v0 _))
                    (liftReE_tget_eq (liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v1 _))))
                      (liftReE_fst_eq (liftReE_snd_eq (liftReE_v1 _))))
                    (fun _ _ ⟨⟨hP, hh', ht', _⟩, _⟩ hys => by rw [hys]; exact hTblFit _ _ _ hP hh' ht')))
                  (liftReE_snd_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v1 _))))))
          · rintro _ ⟨_, _, fTbl, _⟩ ⟨⟨_, hh', _⟩, _⟩ ⟨_, _, ⟨f0, t0, xs, hf0, ht0, ⟨_, ys, _, hys, hxs⟩, hfTbl⟩, _⟩
            refine ⟨_, hh', fun j => ?_⟩
            subst hf0 ht0 hys hxs hfTbl; dsimp only; split_ifs with hjt
            · subst hjt; simp
            · exact Nat.le_succ _
      · cpa_ret
        exact (liftReE_pair (sok_triv (liftReE_v0 _)) (liftReE_fst_eq (liftReE_v1 _))).conseq
          (fun _ h => h) (fun _ _ ⟨_, hh', _⟩ ⟨_, h2⟩ => ⟨_, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
  · dsimp only [pbaTableLookupE, cpaExprBud, opB, Expr.v0, Expr.v1, Expr.v2, pbaHsFTbl]
    simp only [Nat.zero_add, Nat.add_zero, max_self]; omega

private theorem rootPRNGBucketAuthHybridC_sessOK (MB : PB) (L : ℕ) (tL : Option ℕ) (t : ℕ)
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL)) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {tE : Expr OP Γ .nat} {plE : Expr OP Γ .bool}
    {ikE : Expr OP Γ (.base .i)} {σvE : Expr OP Γ (.opt (.base .sig))}
    {Qh Qt} {Bh Bt Bpl Bik Bσv Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ}
    (hup : OpOKT MB CKAOp.prngUp Bup) (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng) (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK)
    (hh : EOK MB P hE Qh Bh) (ht : EOK MB P tE Qt Bt) (hpl : EOKT MB P plE Bpl)
    (hik : EOKT MB P ikE Bik) (hσv : EOKT MB P σvE Bσv)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    COK MB P (rootPRNGBucketAuthHybridC L tL t hE tE plE ikE σvE)
      (fun ρ y => ∃ h, Qh ρ h ∧ ∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1)
      (Bh + Bt + Bpl + Bik + Bσv + pbaRootBudget L Bup Bproc Bprng Bprf Bcorr BeqI BsK) := by
  dsimp only [rootPRNGBucketAuthHybridC]
  let opB : (OP).Op → ℕ := fun | .prngUp => Bup | _ => 0
  have hop : ∀ o, o = .prngUp → OpOKT MB o (opB o) := by rintro o rfl; exact hup
  let Δ1 := .prod pbaHs (.prod .nat (.prod .bool (.prod (.base .i) (.opt (.base .sig))))) :: Γ
  let P1 : MEnv MB Δ1 → Prop := fun ρ1 =>
    P (envTl ρ1) ∧ Qh (envTl ρ1) (envHd ρ1).1 ∧ Qt (envTl ρ1) (envHd ρ1).2.1
  have mkRet : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {Q0 : Env Δ → Prop} {eT : Ty (atomicSig ℓ Pt)}
      {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ eT}
      {hX : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (mapTy MB.fSort pbaHs)}
      {f0 : Env Δ → (mapTy MB.fSort pbaHs).denote} {Be : ℕ},
      SOK Q0 (lE e) (fun _ _ => True) Be → SOK Q0 (lE hX) (fun ρ h => h.2.1 = (f0 ρ).2.1) 0 →
      SOK Q0 (lE (.pair e hX))
        (fun ρ y => ∃ h0, h0 = f0 ρ ∧ ∀ j, (y.2.2.1 j).length ≤ (h0.2.1 j).length + 1) Be :=
    fun he hh' => (liftReE_pair he hh').conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hf⟩ => ⟨_, rfl, fun j => by rw [hf]; exact Nat.le_succ _⟩) (by omega)
  have mkEqF : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {Q0 : Env Δ → Prop}
      {hX : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (mapTy MB.fSort pbaHs)}
      {f0 : Env Δ → (mapTy MB.fSort pbaHs).denote},
      SOK Q0 (lE hX) (fun ρ h => h = f0 ρ) 0 → SOK Q0 (lE hX) (fun ρ h => h.2.1 = (f0 ρ).2.1) 0 :=
    fun h => h.conseq (fun _ h => h) (fun _ _ _ h => by rw [h]) le_rfl
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hpl (liftReE_pair hik hσv)))
    · apply sok_pre_post (P' := P1)
        (Q' := fun ρ1 y => ∃ h0, h0 = (envHd ρ1).1 ∧ ∀ j, (y.2.2.1 j).length ≤ (h0.2.1 j).length + 1)
      · cpa_ite_u
        · cpa_triv_expr opB _ hop; simp [cpaExprSafe, ht0]
        · cpa_caseOpt_u
          · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe, fits_one hw0]
          · cpa_ret; exact mkRet (sok_triv (liftReE_none _)) (mkEqF (liftReE_fst_eq (liftReE_v0 _)))
          · cpa_ret; apply mkRet
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
            · exact mkEqF (liftReE_fst_eq (liftReE_v1 _))
        · cpa_ite_u
          · cpa_triv_expr opB _ hop; simp [orE, isSomeE, cpaExprSafe]
          · cpa_caseOpt_u
            · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe, fits_one hw0]
            · apply pba_qOpt_bind MB (fun (ρ1 : MEnv MB Δ1) => (envHd ρ1).1)
              · cpa_query_triv hcorr; exact liftReE_unit _
              · exact liftReE_fst_eq (liftReE_v1 _)
              · cpa_ret; apply mkRet
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · apply pba_setCorrRoot_ftbl MB (.fst .v2) (liftReE_fst_eq (liftReE_v2 _))
                  cpa_triv_expr opB _ hop; simp [cpaExprSafe, fits_one hw0]
            · cpa_ret; apply mkRet
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
              · exact mkEqF (liftReE_fst_eq (liftReE_v1 _))
          · cpa_ite_u
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe, ht0]
            · cpa_ite_u
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
              · apply pba_qOpt_bind MB (fun (ρ1 : MEnv MB Δ1) => (envHd ρ1).1)
                · cpa_query_triv hprng; exact sok_triv (liftReE_none _)
                · exact liftReE_fst_eq (liftReE_v1 _)
                · apply pba_qOpt_bind MB
                    (fun (ρ2 : MEnv MB (.base .k :: .opt (.base .k) :: Δ1)) => (envHd (envTl (envTl ρ2))).1)
                  · cpa_query_triv hcorr; exact liftReE_unit _
                  · exact liftReE_fst_eq (liftReE_v3 _)
                  · cpa_ret; apply mkRet
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · exact mkEqF (liftReE_fst_eq (liftReE_v4 _))
              · apply pba_qOpt_bind MB (fun (ρ1 : MEnv MB Δ1) => (envHd ρ1).1)
                · cpa_query_triv hprf; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · exact liftReE_fst_eq (liftReE_v1 _)
                · cpa_ret; apply mkRet
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · exact mkEqF (liftReE_fst_eq (liftReE_v2 _))
            · cpa_ite_u
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
              · cpa_ite_u
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
                · apply pba_qOpt_bind MB (fun (ρ1 : MEnv MB Δ1) => (envHd ρ1).1)
                  · cpa_query_triv hproc; exact sok_triv (liftReE_none _)
                  · exact liftReE_fst_eq (liftReE_v1 _)
                  · cpa_bind_u
                    · cpa_sample_triv hsk; exact liftReE_unit _
                    · cpa_ret; apply mkRet
                      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                      · exact mkEqF (liftReE_fst_eq (liftReE_v3 _))
                · apply pba_qOpt_bind MB (fun (ρ1 : MEnv MB Δ1) => (envHd ρ1).1)
                  · cpa_query_triv hproc; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · exact liftReE_fst_eq (liftReE_v1 _)
                  · cpa_bind_u
                    · exact lookupPRNGBucketAuthFC_sessOK MB L hL hL1 (hE := .fst .v2)
                        (tE := .fst (.snd .v2)) (ikE := .fst (.snd (.snd (.snd .v2)))) heqI hsk
                        (liftReE_fst_eq (liftReE_v2 _)) (liftReE_fst_eq (liftReE_snd_eq (liftReE_v2 _)))
                        (sok_triv (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v2 _))))))
                        (fun _ _ _ ⟨hP, hh', ht'⟩ hhEq htEq => by subst hhEq htEq; exact hTblFit _ _ _ hP hh' ht')
                    · cpa_ret; apply sok_post
                      · cpa_pair
                        · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                        · exact liftReE_snd_eq (liftReE_v0 _)
                      · exact fun _ _ ⟨_, _, rfl, hlen⟩ ⟨_, h2⟩ => ⟨_, rfl, fun j => by rw [h2]; exact hlen j⟩
              · apply pba_qOpt_bind MB (fun (ρ1 : MEnv MB Δ1) => (envHd ρ1).1)
                · cpa_query_triv hproc; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · exact liftReE_fst_eq (liftReE_v1 _)
                · apply pba_qOpt_bind MB
                    (fun (ρ2 : MEnv MB (.base .k :: .opt (.base .k) :: Δ1)) => (envHd (envTl (envTl ρ2))).1)
                  · cpa_query_triv hcorr; exact liftReE_unit _
                  · exact liftReE_fst_eq (liftReE_v3 _)
                  · cpa_ret; apply mkRet
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · exact mkEqF (liftReE_fst_eq (liftReE_v4 _))
      · exact fun _ ⟨hP, hh', ht', _⟩ => ⟨hP, hh', ht'⟩
      · exact fun _ _ ⟨_, hh', _⟩ ⟨_, rfl, hlen⟩ => ⟨_, hh', hlen⟩
  · dsimp only [pbaRootBudget, resolveCorrRootE, orE, isSomeE, cpaExprBud, opB,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CryptoGames.SM.leN,
      pbaHsCache, pbaHsFTbl, pbaHsCorrRoot, pbaHsSetCache, pbaHsSetFTblAt, pbaHsSetCorrRoot]
    max_bud

/-- Parametric `SessOK` for lifted **`prngBucketAuthStartSendC`**. -/
theorem prngBucketAuthStartSendC_sessOK (MB : PB) (L : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : ∀ m, tL = some m → Fits w m) (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    (hL : Fits w L) (hL1 : Fits w (L + 1)) {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {γE : Expr OP Γ (.base .γ)}
    {σvE : Expr OP Γ (.opt (.base .sig))} {rE : Expr OP Γ (.opt (.base .ccoins))}
    {Qh Qt} {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {Bh Bctx Bt Bγ Bσv Br BsCC Bsend BfsInitS Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ}
    (hh : EOK MB P hE Qh Bh) (hctx : EOKT MB P ctxE Bctx) (ht : EOK MB P tE Qt Bt)
    (hγ : EOKT MB P γE Bγ) (hσv : EOKT MB P σvE Bσv) (hr : EOKT MB P rE Br)
    (hcc : SmpOKT MB CKASamp.ccoins BsCC) (hsend : OpOKT MB CKAOp.ckaSend Bsend)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hup : OpOKT MB CKAOp.prngUp Bup) (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng) (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    COK MB P (prngBucketAuthStartSendC L tL t hE ctxE pE tE γE σvE rE)
      (fun ρ y => ∃ h, Qh ρ h ∧ (∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1) ∧
        ∀ γ' tMsg σ' ss, y.1 = some (γ', tMsg, σ', ss) →
          ∃ kVal, FsInitSPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) ss)
      (Bh + Bctx + Bt + Bγ + Bσv + Br + BsCC + 4 * Bsend + BfsInitS +
        pbaRootBudget L Bup Bproc Bprng Bprf Bcorr BeqI BsK) := by
  dsimp only [prngBucketAuthStartSendC]
  let opB : (OP).Op → ℕ := fun | .ckaSend => Bsend | _ => 0
  let smpB : (IP).smp.Samp → ℕ := fun | .ccoins => BsCC | _ => 0
  have hop : ∀ o, o = .ckaSend → OpOKT MB o (opB o) := by rintro o rfl; exact hsend
  have hsmp : ∀ s, s = .ccoins → SmpOKT MB s (smpB s) := by rintro s rfl; exact hcc
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσv hr))))
    · cpa_bind_u
      · cpa_triv_comp opB (fun _ => 0) smpB _ (fun _ => False) _ hop (fun _ h => h.elim) hsmp
        simp [cpaCompSafe, cpaExprSafe]
      · cpa_bind_u
        · exact rootPRNGBucketAuthHybridC_sessOK MB L tL t ht0 htH hL hL1
            (hE := .fst .v1) (tE := .fst (.snd (.snd .v1)))
            (plE := postLeakBucketE tL (.fst (.snd .v1)))
            (ikE := .snd (.snd (.op (O := OP) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
            (σvE := .fst (.snd (.snd (.snd (.snd .v1)))))
            hup hproc hprng hprf hcorr heqI hsk
            (liftReE_fst_eq (liftReE_v1 _)) (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))))
            (by cpa_triv_expr opB _ hop; simp [postLeakBucketE, ltOptE, cpaExprSafe, cpaE_optNatLit_safe tL htL])
            (by cpa_triv_expr opB _ hop; simp [cpaExprSafe])
            (sok_triv (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _)))))))
            (fun _ _ _ ⟨⟨hP, hh', _, ht', _⟩, _⟩ hhEq htEq => by subst hhEq htEq; exact hTblFit _ _ _ hP hh' ht')
        · cpa_caseOpt_u
          · exact sok_triv (liftReE_fst_eq (liftReE_v0 _))
          · cpa_ret
            exact (liftReE_pair (liftReE_none _) (liftReE_snd_eq (liftReE_v0 _))).conseq
              (fun _ h => h) (fun _ _ ⟨⟨⟨_, hh', _⟩, _⟩, ⟨_, rfl, hlen⟩⟩ ⟨h1, h2⟩ =>
                ⟨_, hh', fun j => by rw [h2]; exact hlen j, fun _ _ _ _ hEq => by rw [h1] at hEq; cases hEq⟩) le_rfl
          · cpa_ret; apply sok_post
            · cpa_pair
              · cpa_some; cpa_pair
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · cpa_pair
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · cpa_pair
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · exact cpaE_op_ex MB CKAOp.fsInitSender (.snd .v0) hfsInitS
                        (liftReE_snd_eq (liftReE_v0 _))
              · dsimp only [pbaHsSetCache, pbaHsFTbl, pbaHsCorrRoot]
                exact liftReE_pair (by cpa_triv_expr opB _ hop; simp [cpaExprSafe])
                  (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _)))
            · rintro _ ⟨r?, _, h2⟩ ⟨⟨⟨_, hh', _⟩, _⟩, ⟨_, rfl, hlen⟩⟩ ⟨⟨⟨_, _, _, ss⟩, ⟨_, _, _, hss⟩, h1⟩, _, hh2⟩
              refine ⟨_, hh', fun j => by rw [hh2]; exact hlen j, fun _ _ _ _ hEq => ?_⟩
              rw [h1] at hEq; injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨_, hEq⟩
              rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
              rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at hss; exact hss
  · dsimp [postLeakBucketE, ltOptE, cpaCompBud, cpaExprBud, opB, smpB]; rw [cpaE_optNatLit_bud]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthStartRecvC`**. -/
theorem prngBucketAuthStartRecvC_sessOK (MB : PB) (L Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep1 : Fits w (qep + 1)) (hΔ : Fits w (2 + Δcka))
    (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + (2 + Δcka)))
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL)) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat} {γE : Expr OP Γ (.base .γ)}
    {σvE : Expr OP Γ (.opt (.base .sig))} {tnE : Expr OP Γ (.base .t)}
    {Qh Qt} {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bh Bctx Bt Bγ Bσv Btn BeqT Brecv Bup Bprf BeqI BsK BfsInitR : ℕ}
    (hh : EOK MB P hE Qh Bh) (hctx : EOKT MB P ctxE Bctx) (ht : EOK MB P tE Qt Bt)
    (hγ : EOKT MB P γE Bγ) (hσv : EOKT MB P σvE Bσv) (htn : EOKT MB P tnE Btn)
    (heqT : OpOKT MB CKAOp.eqT BeqT) (hrecv : OpOKT MB CKAOp.ckaReceive Brecv)
    (hup : OpOKT MB CKAOp.prngUp Bup) (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (heqI : OpOKT MB CKAOp.eqI BeqI) (hsk : SmpOKT MB CKASamp.k BsK)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    COK MB P (prngBucketAuthStartRecvC L Δcka qep tL t hE ctxE pE tE γE σvE tnE)
      (fun ρ y => ∃ h, Qh ρ h ∧ (∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1) ∧
        InitRPost MB Γ FsInitRPost ρ y)
      (Bh + Bctx + Bt + Bγ + Bσv + Btn + BeqT +
        pbaStartRecvBranchBudget L Brecv Bup Bprf BeqI BsK BfsInitR) := by
  dsimp only [prngBucketAuthStartRecvC]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | .ckaReceive => Brecv | .prngUp => Bup | _ => 0
  have hop : ∀ o, (o = .eqT ∨ o = .ckaReceive ∨ o = .prngUp) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl | rfl); exact heqT; exact hrecv; exact hup
  have htL1 : ∀ m, tL = some m → Fits w m := fun m hm => (htL m hm).1
  have mkAb : ∀ {Δ : List (Ty SP)} {Q0 : MEnv MB Δ → Prop} {g : MEnv MB Δ → MEnv MB Γ}
      {h0 : MEnv MB Δ → (mapTy MB.fSort pbaHs).denote} (isSN : Bool) (hX : Expr OP Δ pbaHs),
      EOK MB Q0 hX (fun ρ h => h = h0 ρ) 0 → (∀ ρ, Q0 ρ → Qh (g ρ) (h0 ρ)) →
      COK MB Q0 (.ret (.pair (if isSN then .some .none else .none :
          Expr OP Δ (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs)))))) hX))
        (fun ρ y => ∃ h, Qh (g ρ) h ∧ (∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1) ∧
          InitRPost MB Γ FsInitRPost (g ρ) y) 0 :=
    fun isSN hX hhX hQh => (ret_startRecv_abort MB isSN hX hhX).conseq (fun _ h => h)
      (fun ρ _ hQ ⟨h2, hab⟩ => ⟨_, hQh ρ hQ, fun j => by rw [h2]; exact Nat.le_succ _,
        fun _ _ _ heq => (hab _ heq).elim⟩) le_rfl
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσv htn))))
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
      · cpa_ite_u
        · apply sok_post
          · apply liftReE_and
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe, hqep1]
            · exact cpaE_validGuessE_triv MB (2 + Δcka) tL hΔ htL
                (tE := .fst (.snd (.snd .v0)))
                (sok_triv (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _)))))
          · exact fun _ _ _ _ => trivial
        · cpa_ite_u
          · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
          · exact mkAb false (.fst .v0) (liftReE_fst_eq (liftReE_v0 _)) (fun _ ⟨_, h, _⟩ => h)
          · cpa_ite_u
            · cpa_triv_expr opB _ hop
              simp [orE, postLeakBucketE, ltOptE, isSomeE, cpaExprSafe, ht0, cpaE_optNatLit_safe tL htL1]
            · cpa_caseOpt_u
              · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe, fits_one hw0]
              · exact mkAb false (.fst .v0) (liftReE_fst_eq (liftReE_v0 _)) (fun _ ⟨_, h, _⟩ => h)
              · cpa_ret; apply sok_post
                · apply ret_startRecv_some_lift
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · apply cpaE_op_ex MB CKAOp.fsInitReceiver
                      (.snd (.op (O := OP) CKAOp.prngUp (.pair .v0
                        (.snd (.op (O := OP) CKAOp.ckaReceive
                          (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))))))) hfsInitR
                    cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · exact liftReE_fst_eq (liftReE_v1 _)
                · exact fun _ _ ⟨_, hh', _⟩ ⟨h2, hrs⟩ =>
                    ⟨_, hh', fun j => by rw [h2]; exact Nat.le_succ _, fun _ _ _ heq => by
                      have := hrs _ _ _ heq; rw [get_auxVar_cons, get_auxVar_cons] at this; exact this⟩
            · cpa_ite_u
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe, ht0]
              · cpa_bind_u
                · cpa_query_triv hprf; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · cpa_caseOpt_u
                  · exact sok_triv (liftReE_v0 _)
                  · exact mkAb false (.fst .v1) (liftReE_fst_eq (liftReE_v1 _)) (fun _ ⟨⟨_, h, _⟩, _⟩ => h)
                  · cpa_ret; apply sok_post
                    · apply ret_startRecv_some_lift
                      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                      · exact liftReE_some (liftReE_fst_eq (liftReE_v0 _))
                      · exact cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
                          (liftReE_snd_eq (liftReE_v0 _))
                      · exact liftReE_fst_eq (liftReE_v2 _)
                    · exact fun _ _ ⟨⟨_, hh', _⟩, _⟩ ⟨h2, hrs⟩ =>
                        ⟨_, hh', fun j => by rw [h2]; exact Nat.le_succ _, fun _ _ _ heq => by
                          have := hrs _ _ _ heq
                          rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at this; exact this⟩
              · cpa_ite_u
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
                · cpa_bind_u
                  · exact lookupPRNGBucketAuthFC_sessOK MB L hL hL1 (hE := .fst .v0)
                      (tE := .fst (.snd (.snd .v0)))
                      (ikE := .snd (.op (O := OP) CKAOp.ckaReceive
                        (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))))
                      heqI hsk (liftReE_fst_eq (liftReE_v0 _))
                      (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _))))
                      (by cpa_triv_expr opB _ hop; simp [cpaExprSafe])
                      (fun _ _ _ ⟨hP, hh', _, ht', _⟩ hhEq htEq => by subst hhEq htEq; exact hTblFit _ _ _ hP hh' ht')
                  · cpa_ret; apply sok_post
                    · apply ret_startRecv_some_lift
                      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                      · exact liftReE_none _
                      · exact cpaE_op_ex MB CKAOp.fsInitReceiver (.fst .v0) hfsInitR
                          (liftReE_fst_eq (liftReE_v0 _))
                      · exact liftReE_snd_eq (liftReE_v0 _)
                    · exact fun _ _ ⟨⟨_, hh', _⟩, ⟨_, rfl, hlen⟩⟩ ⟨h2, hrs⟩ =>
                        ⟨_, hh', fun j => by rw [h2]; exact hlen j, fun _ _ _ heq => by
                          have := hrs _ _ _ heq; rw [get_auxVar_cons, get_auxVar_cons] at this; exact this⟩
                · exact mkAb true (.fst .v0) (liftReE_fst_eq (liftReE_v0 _)) (fun _ ⟨_, h, _⟩ => h)
        · exact mkAb true (.fst .v0) (liftReE_fst_eq (liftReE_v0 _)) (fun _ ⟨_, h, _⟩ => h)
      · cpa_ret; apply sok_post
        · apply ret_startRecv_some_lift
          · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
          · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe]
          · exact cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
              (liftReE_snd_eq (liftReE_v0 _))
          · exact liftReE_fst_eq (liftReE_v1 _)
        · exact fun _ _ ⟨_, hh', _⟩ ⟨h2, hrs⟩ => ⟨_, hh', fun j => by rw [h2]; exact Nat.le_succ _,
            fun _ _ _ heq => by
              have := hrs _ _ _ heq; rw [get_auxVar_cons, get_auxVar_cons] at this; exact this⟩
  · dsimp only [pbaStartRecvBranchBudget, orE, postLeakBucketE, ltOptE, isSomeE, resolveCorrRootE,
      cpaExprBud, opB, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CryptoGames.SM.leN,
      CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx,
      pbaHsCache, pbaHsFTbl, pbaHsCorrRoot]
    rw [cpaE_optNatLit_bud]; max_bud

/-- Parametric `SessOK` for lifted **`initPRNGBucketAuthEStateC`**. -/
theorem initPRNGBucketAuthEStateC_sessOK (MB : PB) (L : ℕ) (tL : Option ℕ) (t : ℕ)
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL)) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : MEnv MB Γ → Prop} {bE : Expr OP Γ .bool}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bb BsKC Blam BinitA BinitB BfsInitS BfsInitR Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ}
    (hb : EOKT MB P bE Bb) (hkc : SmpOKT MB CKASamp.kc BsKC) (hlam : OpOKT MB CKAOp.lamI Blam)
    (hinitA : OpOKT MB CKAOp.ckaInitA BinitA) (hinitB : OpOKT MB CKAOp.ckaInitB BinitB)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hup : OpOKT MB CKAOp.prngUp Bup) (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng) (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK) :
    COK MB P (initPRNGBucketAuthEStateC L tL t bE)
      (fun ρ es => (∀ j, (es.2.1.2.1 j).length ≤ 1) ∧ InitEsPost MB Γ FsInitSPost FsInitRPost ρ es)
      (Bb + BsKC + Blam + pbaRootBudget L Bup Bproc Bprng Bprf Bcorr BeqI BsK +
        2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  dsimp only [initPRNGBucketAuthEStateC]
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact hb
    · cpa_bind_u
      · cpa_sample_triv hkc; exact liftReE_unit _
      · cpa_bind_u
        · exact rootPRNGBucketAuthHybridC_sessOK MB L tL t ht0 htH hL hL1
            (Γ := .base .kc :: .bool :: Γ) (hE := pbaHsEmptyE)
            (tE := .nat 0) (plE := .bool false) (ikE := .op (O := OP) CKAOp.lamI .unit) (σvE := .none)
            hup hproc hprng hprf hcorr heqI hsk
            (liftReE_cpa_noOp MB (pbaHsEmptyE : Expr OP (.base .kc :: .bool :: Γ) pbaHs) rfl
              (Q := fun _ (h : (mapTy MB.fSort pbaHs).denote) => ∀ j, h.2.1 j = [])
              (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]) (fun _ _ _ _ => rfl))
            (sok_triv (liftReE_nat _ 0 fits_zero)) (sok_triv (liftReE_bool _ false))
            (liftReE_compilePureAuxExpr_op (Γ := .base .kc :: .bool :: Γ)
              (OpPre := fun _ _ => True) (OpPost := fun _ _ _ => True)
              MB CKAOp.lamI .unit (liftReE_unit _) hlam (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial))
            (sok_triv (liftReE_none _)) (fun _ h t0 _ hh0 _ => by rw [hh0 t0]; exact fits_one hw0)
        · dsimp only [CryptoGames.SM.Engine.esMk]
          apply sok_post
          · exact initPartiesBody_sessOK MB (hsT := pbaHs)
              (Γ := .prod (.opt (.prod (.opt (.base .sig)) (.base .k))) pbaHs :: .base .kc :: .bool :: Γ)
              (bE := .v2) (kcE := .v1) (stepE := .fst .v0) (hE := .snd .v0)
              (bE' := .v3) (kcE' := .v2) (hE' := .snd .v1)
              (Qh := fun _ h => ∀ j, (h.2.1 j).length ≤ 1) hinitA hinitB hfsInitS hfsInitR
              (sok_triv (liftReE_v2 _)) (sok_triv (liftReE_v1 _)) (sok_triv (liftReE_fst_eq (liftReE_v0 _)))
              ((liftReE_snd_eq (liftReE_v0 _)).conseq (fun _ h => h)
                (fun _ _ ⟨_, _, hh0, hlen⟩ hEq j => by rw [hEq]; have := hlen j; rw [hh0 j] at this; exact this) le_rfl)
              (sok_triv (liftReE_v3 _)) (sok_triv (liftReE_v2 _))
              ((liftReE_snd_eq (liftReE_v1 _)).conseq (fun _ h => h)
                (fun _ _ ⟨_, _, hh0, hlen⟩ hEq j => by rw [hEq]; have := hlen j; rw [hh0 j] at this; exact this) le_rfl)
          · rintro _ _ _ ⟨hlen, h⟩; rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at h; exact ⟨hlen, h⟩
  · omega

end PrngHooks

/-! ### §3. Definitional `liftRe*` ↔ `kitLift*` Bridges -/

/-- Definitional bridge between `LiftReC.liftReC` and `KitLiftRe.kitLiftC` on an abstract `c`. -/
theorem liftReC_eq_kitLiftC
    {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    liftReC C K Dh encPt encT decT lam I hw0 c =
      Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC C K Dh encPt encT decT lam I hw0 c :=
  rfl

/-- Definitional bridge between `LiftReC.liftReE` and `KitLiftRe.kitLiftE` on an abstract `e`. -/
theorem liftReE_eq_kitLiftE
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftReE C K Dh encPt encT decT lam I hw0 e =
      Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftE C K Dh encPt encT decT lam I hw0 e :=
  rfl

end Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK
