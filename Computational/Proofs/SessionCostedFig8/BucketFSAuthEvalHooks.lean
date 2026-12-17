/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.RedFS

/-!
# Hook Evaluation Lemmas & `HooksCAgrees` for Multi-Session Bucket FS-AEAD

Proves `Comp.eval` / `Expr.eval` equivalence between the costed `ReductionDsl` expressions in
`BucketPRNGAuthDefs` and the shallow `StateT` hooks in `BucketFSAuthShallowBase`, and packages
`HooksCAgrees` (`hooksFSMultiBucketAuthC_agrees`). -/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooks

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ops Ty Env Expr Comp)
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.FSAEAD (AdversaryComp corruptSenderQuery transmitQuery challengeQuery
  deliverQuery injectQuery)
open _root_.CryptoGames.CKA (CKASort CKASamp CKAOp ckaOps ckaSamplers ckaHdrTy ckaHdrCtTy
  ckaPsTy ckaPsEnc)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps prngSamplers FSHdrTag fsHdrRrTy fsHdrRrEnc)
open _root_.CryptoGames.SM (Record partyEnc maxN leN orE orE_eval not_eval and_eval validGuessE
  validGuessE_eval letE_eval pair_eval some_eval ite_eval lastLeakGuessAdmissible healedBy
  healedByE healedByE_eval)
open _root_.CryptoGames.SM.Engine (Ctx HM TComp VP HooksCAgrees optNatLit vpTblEnc cGsTy cGsEnc
  cSafeChE cSafeChE_eval cGsTL cGsEpoch cRecTy cRecEnc cRecMsg vpTcurNat vpVS vpVR vpΓ vpRoot
  realPartyE realPartyE_eval tset_eval_eq_update eval_ret eval_bind eval_bind_ret eval_ite
  eval_caseOpt liftP_eq_liftM)
open _root_.CryptoGames.SM.Construction (Header healEpoch FSMultiSpec FSMultiBook realParty
  sampleT fst_eval snd_eval eval_caseOpt_none eval_caseOpt_some eval_caseSum_inl eval_caseSum_inr
  sessionsMemE sessionsMemE_eval sessionsIdxOfE sessionsIdxOfE_eval sessionsLenE sessionsLenE_eval
  sessionsAppendOneE sessionsAppendOneE_eval fsTransFindE fsTransFindE_eval fsTransFilterE
  fsTransFilterE_eval rangeListC_eval foldr_update_apply)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsaeadMultiBucketIface
  fsMultiBucketCacheEntryTy pbaTableEntryTy fsMultiBucketSessBookTy fsMultiBucketHsTy
  fsMultiBucketVpTy postLeak postLeakBucketE pbaTableLookupE mbHsCache mbHsTableTbl
  mbHsSessionsTbl mbHsBook mbHsLfWin mbHsMk mbHsSetCache mbHsSetTableAt mbHsSetSessionsAt
  mbHsSetBookAt mbHsGetBookAt mbHsSetLfWin lookupMultiBucketFC sessionsMemBucketE
  sessionsIdxOfBucketE sessionsLenBucketE sessionsAppendOneBucketE regSessMultiBucketE
  regSessOptMultiBucketE validGuessBucketParAuthE rootFSMultiBucketAuthC
  fsMultiBucketAuthStartSendC isHonestHdrMultiBucketE fsMultiBucketAuthStartRecvC
  fsTransFindBucketE fsTransFilterBucketE fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC
  fsMultiBucketAuthCommitC rangeListBucketC isExtMultiBucketEntryE anyExtMultiBucketVRE
  unliftMultiBucketEntryE unliftMultiBucketVRE fsMultiBucketAuthRevealC hooksFSMultiBucketAuthC)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  liftFSMultiBucket lookupMultiBucketF regSessMultiBucket regSessOptMultiBucket
  validGuessBucketParAuth rootFSMultiBucketAuth isHonestHdrMultiBucket hooksFSMultiBucketAuth
  fsMultiBucketHsEnc FSMultiBucketHBounded FSMultiBucketHBoundedPost validGuessBucketParAuthE_eval
  postLeakBucketE_eval mem_support_run_pure mem_support_run_mod mem_support_lift_snd
  mem_support_cs_guard lookupMultiBucketF_preserve regSessMultiBucket_preserve regSessOptMultiBucket_preserve
  rootFSMultiBucketAuth_preserve hooksFSMultiBucketAuth_startSend_preserve
  hooksFSMultiBucketAuth_startRecv_preserve hooksFSMultiBucketAuth_fsRecv_preserve)

/-- Bundled agreement between `prngOps`/`fsaeadMultiBucketIface` parameters and concrete schemes. -/
public structure BucketOpsAgree
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (ckaInitA ckaInitB : KC → Γ) (ckaSend : Γ → CCoins → Γ × T × I)
    (ckaReceive : Γ → T → Γ × I) (prngInit : KR → RSt) (prngUp : RSt → I → RSt × K)
    (fsInitSender : K → SS) (fsInitReceiver : K → RS)
    (fsSend : SS → Header T → M → SS × E)
    (fsReceive : RS → Header T → E → Option (RS × ℕ × M))
    (eqT : T → T → Bool) (eqI : I → I → Bool) (eqM : M → M → Bool) (eqE : E → E → Bool)
    (defaultE : E)
    (sampKR : ProbComp KR) (sampKC : ProbComp KC) (sampCCoins : ProbComp CCoins)
    (sampI : ProbComp I) (sampK : ProbComp K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (B : ℕ) : Prop where
  hInitA : ckaInitA = cka.initA
  hInitB : ckaInitB = cka.initB
  hSend : ckaSend = cka.send
  hRecv : ckaReceive = cka.receive
  hPrngInit : prngInit = prng.init
  hPrngUp : prngUp = prng.up
  hFsInitS : fsInitSender = fs.initSender
  hFsInitR : fsInitReceiver = fs.initReceiver
  hFsSend : fsSend = fs.send
  hFsRecvB : ∀ rs hdr e,
    (fsReceive rs hdr e).map (fun (rs', i, m) => (rs', min i B, m)) = fs.receive rs hdr e
  heqT : eqT = (· == ·)
  heqI : eqI = (· == ·)
  heqM : eqM = (· == ·)
  heqE : eqE = (· == ·)
  hDefaultE : defaultE = default
  hSampKR : sampKR = ($ᵗ KR : ProbComp KR)
  hSampKC : sampKC = ($ᵗ KC : ProbComp KC)
  hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins)
  hSampI : sampI = ($ᵗ I : ProbComp I)
  hSampK : sampK = ($ᵗ K : ProbComp K)

section BucketHookEval

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "SP" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" =>
  @fsaeadMultiBucketIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK
local notation "mVpTy" => @fsMultiBucketVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => @fsMultiBucketSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsMBEnc" =>
  fsMultiBucketHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR)
    (SS := SS) (RS := RS) (M := M)
local notation "MBSt" => FSMultiBucketAuthState T RSt K I E
local notation "MBS" => FSMultiSpec SS RS T M E
local notation "MBHM" => HM (FSMultiSpec SS RS T M E) (FSMultiBucketAuthState T RSt K I E)
local notation "MBCtx" => Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E
local notation "MBVP" => VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)
local notation "vpMEnc" =>
  vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I) (KR := KR) (RSt := RSt)
    (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
    (γvT := Ty.base CKASort.γ) (svT := Ty.base CKASort.sig)
    (ssvT := Ty.sum (Ty.base CKASort.ss) Ty.nat) (rsvT := Ty.sum (Ty.base CKASort.rs) Ty.nat)

local syntax:max "cka!" ident : term
local macro_rules
  | `(cka! $fn) =>
    `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $fn) =>
    `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

public theorem sample_mbIface_eval {Γ'} (tag : CKASamp) (ρ : Env Γ')
    [SampleableType ((IIM).smp.sTy tag).denote]
    (hS : (IIM).smp.samp tag () = ($ᵗ ((IIM).smp.sTy tag).denote : ProbComp _)) :
    (@Comp.sample _ _ _ OO IIM Γ' tag .unit).eval ρ =
      (sampleT ((IIM).smp.sTy tag).denote : TComp (FSMultiSpec SS RS T M E) _) := by
  cases tag <;>
    (simp only [Comp.eval, fsaeadMultiBucketIface, prngSamplers, ckaSamplers, sampleT] at hS ⊢
     rw [hS]; exact liftP_eq_liftM IIM (fun _ => rfl) ($ᵗ _))

private theorem map_fst_run_lift {ι σ α : Type} {S : OracleSpec ι} (c : OracleComp S α) (s : σ) :
    Prod.fst <$> (StateT.lift c).run s = c := by
  simp only [StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, bind_pure]

private theorem comp_bind_hm_congr {Γ'} {α β' : Ty SP} {A B : Type}
    {c₁ : Comp OO IIM Γ' α} {c₂ : Comp OO IIM (α :: Γ') (.prod β' mbHsTy)} {ρ : Env Γ'}
    {m₁ : MBHM A} {m₂ : A → MBHM B} {h : MBSt}
    {f₁ : A × MBSt → α.denote} {f₂ : B → β'.denote}
    (h₁ : c₁.eval ρ = f₁ <$> m₁.run h)
    (h₂ : ∀ a h₁', (a, h₁') ∈ support (m₁.run h) →
      c₂.eval (.cons (f₁ (a, h₁')) ρ) = Prod.map f₂ hsMBEnc <$> (m₂ a).run h₁') :
    (Comp.bind c₁ c₂).eval ρ = Prod.map f₂ hsMBEnc <$> ((m₁ >>= m₂).run h) := by
  rw [eval_bind, h₁, bind_map_left, StateT.run_bind, map_bind]
  exact OracleComp.bind_congr_of_forall_mem_support (m₁.run h) fun ⟨a, h₁'⟩ hm => h₂ a h₁' hm

private theorem comp_bind_hm_pair_congr {Γ'} {α₀ β' : Ty SP} {B : Type}
    {c₁ : Comp OO IIM Γ' (.prod α₀ mbHsTy)}
    {c₂ : Comp OO IIM ((.prod α₀ mbHsTy) :: Γ') (.prod β' mbHsTy)} {ρ : Env Γ'}
    {m₁ : MBHM α₀.denote} {m₂ : α₀.denote → MBHM B} {h : MBSt} {f₂ : B → β'.denote}
    (h₁ : c₁.eval ρ = Prod.map id hsMBEnc <$> m₁.run h)
    (h₂ : ∀ a h₁', (a, h₁') ∈ support (m₁.run h) →
      c₂.eval (.cons (a, hsMBEnc h₁') ρ) = Prod.map f₂ hsMBEnc <$> (m₂ a).run h₁') :
    (Comp.bind c₁ c₂).eval ρ = Prod.map f₂ hsMBEnc <$> ((m₁ >>= m₂).run h) :=
  comp_bind_hm_congr (f₁ := Prod.map id hsMBEnc) h₁ h₂

private theorem mbHsGetBookAt_eval {O' : Ops SP} {Γ'}
    (hE : Expr O' Γ' mbHsTy) (sIdxE : Expr O' Γ' .nat) (ρ : Env Γ') (h : MBSt)
    (hh : hE.eval ρ = hsMBEnc h) :
    (mbHsGetBookAt hE sIdxE).eval ρ =
      let b := (h.book (sIdxE.eval ρ)).getD {}
      (b.sCorr, b.fsCount, b.fsTrans) := by
  unfold mbHsGetBookAt
  simp only [mbHsBook, fsMultiBucketHsEnc, hh, Expr.eval, Expr.v0, Env.get_cons_zero]
  rcases h.book (sIdxE.eval ρ) with _ | ⟨sc, cnt, tr⟩ <;> rfl

private theorem mbHsSetBookAt_eval {O' : Ops SP} {Γ'}
    (hE : Expr O' Γ' mbHsTy) (sIdxE : Expr O' Γ' .nat) (entryE : Expr O' Γ' mBookTy) (ρ : Env Γ')
    (h : MBSt) (hh : hE.eval ρ = hsMBEnc h)
    {sc : Bool} {cnt : ℕ} {tr : List (ℕ × Header T × E)}
    (hentry : entryE.eval ρ = (sc, cnt, tr)) :
    (mbHsSetBookAt hE sIdxE entryE).eval ρ =
      hsMBEnc { h with book := Function.update h.book (sIdxE.eval ρ) (some ⟨sc, cnt, tr⟩) } := by
  unfold mbHsSetBookAt mbHsMk
  simp only [pair_eval, tset_eval_eq_update, some_eval, hentry,
    mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin,
    fst_eval, snd_eval, hh, fsMultiBucketHsEnc, Prod.mk.injEq, true_and, and_true]
  funext i; by_cases hi : i = sIdxE.eval ρ <;> simp [Function.update, hi]

private theorem foldr_pba_lookup_eq [DecidableEq I] (ik : I) :
    ∀ l : List (I × K),
      l.foldr (fun p acc => if (ik == p.1) = true then some p.2 else acc) none = l.lookup ik
  | [] => rfl
  | (k, v) :: tl => by
    simp only [List.foldr_cons, List.lookup_cons, foldr_pba_lookup_eq ik tl]
    cases ik == k <;> rfl

private theorem lookupMultiBucketFC_eval [DecidableEq I] [SampleableType K]
    (heqI : eqI = (· == ·)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L : ℕ) {Γ'} (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i))
    (ρ : Env Γ') (h : MBSt) (hh : hE.eval ρ = hsMBEnc h) (hL : (h.fTable (tE.eval ρ)).length ≤ L) :
    (ckas! lookupMultiBucketFC L hE tE ikE).eval ρ =
      Prod.map id hsMBEnc <$>
        (lookupMultiBucketF (SS := SS) (RS := RS) (M := M) (E := E) (tE.eval ρ) (ikE.eval ρ)).run h ∧
    ∀ res ∈ support ((lookupMultiBucketF (SS := SS) (RS := RS) (M := M) (E := E)
        (tE.eval ρ) (ikE.eval ρ)).run h),
      (∀ τ, (res.2.fTable τ).length ≤ (h.fTable τ).length + 1) ∧
      res.2.sessions = h.sessions ∧ res.2.book = h.book := by
  refine ⟨?_, lookupMultiBucketF_preserve (tE.eval ρ) (ikE.eval ρ) h⟩
  unfold lookupMultiBucketFC lookupMultiBucketF; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set Ik := ikE.eval ρ
  have h0 : (Expr.pair hE (.pair tE ikE)).eval ρ = (hsMBEnc h, t0, Ik) := by
    simp [Expr.eval, hh, t0, Ik]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := .prod mbHsTy (.prod .nat (.base CKASort.i))) (hsMBEnc h, t0, Ik) ρ
  have hTbl : (cka! pbaTableLookupE L (.tget (mbHsTableTbl (.fst .v0)) (.fst (.snd .v0)))
      (.snd (.snd .v0))).eval ρ₁ = (h.fTable t0).lookup Ik := by
    have htake : (h.fTable t0).take L = h.fTable t0 := List.take_of_length_le hL
    simp only [pbaTableLookupE, prngOps, ckaOps, heqI, mbHsTableTbl, fsMultiBucketHsEnc,
      ρ₁, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, htake]
    exact foldr_pba_lookup_eq Ik (h.fTable t0)
  rw [eval_caseOpt, hTbl]
  rcases hlk : (h.fTable t0).lookup Ik with _ | kFound
  · simp only [hlk, eval_bind, StateT.run_bind, StateT.run_get,
      StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc, map_bind]
    rw [show (@Comp.sample _ _ _ OO IIM _ CKASamp.k .unit).eval ρ₁ =
        (sampleT K : TComp _ K) from ckas! sample_mbIface_eval .k ρ₁ hSampK]
    refine bind_congr fun kNew => ?_
    rw [eval_ret, pair_eval]; unfold mbHsSetTableAt mbHsMk
    simp only [pair_eval, tset_eval_eq_update, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
      mbHsLfWin, fst_eval, snd_eval]
    simp [ρ₁, Prod.map, Expr.eval, Expr.v0, Expr.v1, fsMultiBucketHsEnc]
  · simp [ρ₁, hlk, Comp.eval, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, Prod.map, Expr.eval, Expr.v0, Expr.v1]

private theorem regSessMultiBucketE_eval_pair [DecidableEq I] (heqI : eqI = (· == ·))
    (L : ℕ) (gMain : Bool) (tL : Option ℕ) {Γ'}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i))
    (ρ : Env Γ') (h : MBSt) (hh : hE.eval ρ = hsMBEnc h)
    (hL : (h.sessions (tE.eval ρ)).length ≤ L) :
    (cka! regSessMultiBucketE L gMain tL hE tE ikE).eval ρ =
      (let p := regSessMultiBucket L gMain tL (tE.eval ρ) (ikE.eval ρ) h; (p.1, hsMBEnc p.2)) ∧
    let p := regSessMultiBucket L gMain tL (tE.eval ρ) (ikE.eval ρ) h
    p.2.fTable = h.fTable ∧
    (∀ t', (p.2.sessions t').length ≤ (h.sessions t').length + 1) ∧ p.2.book = h.book := by
  refine ⟨?_, regSessMultiBucket_preserve L gMain tL (tE.eval ρ) (ikE.eval ρ) h⟩
  unfold regSessMultiBucketE; dsimp only [regSessMultiBucket]; rw [letE_eval]
  set t0 := tE.eval ρ; set Ik := ikE.eval ρ
  have h0 : (Expr.pair hE (.pair tE ikE)).eval ρ = (hsMBEnc h, t0, Ik) := by
    simp [Expr.eval, hh, t0, Ik]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := .prod mbHsTy (.prod .nat (.base CKASort.i))) (hsMBEnc h, t0, Ik) ρ
  set sesExpr : Expr OO _ (.list (.base .i)) := .tget (mbHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))
  have hSesEval : sesExpr.eval ρ₁ = h.sessions t0 := by
    simp [sesExpr, ρ₁, mbHsSessionsTbl, fsMultiBucketHsEnc, Expr.eval, Expr.v0]
  have hSesL : (sesExpr.eval ρ₁).length ≤ L := hSesEval ▸ hL
  have hMem : (cka! sessionsMemBucketE L sesExpr (.snd (.snd .v0))).eval ρ₁ =
      decide (Ik ∈ h.sessions t0) := by
    change (sessionsMemE L sesExpr (.snd (.snd .v0))).eval ρ₁ = _
    rw [sessionsMemE_eval heqI L sesExpr (.snd (.snd .v0)) ρ₁ hSesL, hSesEval]; rfl
  have hIdx : (cka! sessionsIdxOfBucketE L sesExpr (.snd (.snd .v0))).eval ρ₁ =
      (h.sessions t0).idxOf Ik := by
    change (sessionsIdxOfE L sesExpr (.snd (.snd .v0))).eval ρ₁ = _
    rw [sessionsIdxOfE_eval heqI L sesExpr (.snd (.snd .v0)) ρ₁ hSesL, hSesEval]; rfl
  have hLen : (cka! sessionsLenBucketE L sesExpr).eval ρ₁ = (h.sessions t0).length := by
    change (sessionsLenE L sesExpr).eval ρ₁ = _
    rw [sessionsLenE_eval L sesExpr ρ₁ hSesL, hSesEval]
  have hApp : (cka! sessionsAppendOneBucketE L sesExpr (.snd (.snd .v0))).eval ρ₁ =
      h.sessions t0 ++ [Ik] := by
    change (sessionsAppendOneE L sesExpr (.snd (.snd .v0))).eval ρ₁ = _
    rw [sessionsAppendOneE_eval L sesExpr (.snd (.snd .v0)) ρ₁ hSesL, hSesEval]; rfl
  change (Expr.ite (sessionsMemBucketE L sesExpr (.snd (.snd .v0))) _ _).eval ρ₁ = _
  rw [ite_eval, hMem]
  by_cases hm : Ik ∈ h.sessions t0
  · simp only [hm, decide_true, ↓reduceIte, pair_eval]
    have hFst : ((((Expr.mulK L (Expr.v0.snd.fst.sub (Expr.nat (healEpoch tL)))).add
        (sessionsIdxOfBucketE L sesExpr Expr.v0.snd.snd)).add
        (Expr.nat (if gMain = true then 0 else 1)))).eval ρ₁ =
        L * (t0 - healEpoch tL) + List.idxOf Ik (h.sessions t0) + (if gMain = true then 0 else 1) := by
      change (_ + (sessionsIdxOfBucketE L sesExpr Expr.v0.snd.snd).eval ρ₁) + _ = _
      rw [hIdx]; simp [ρ₁, Expr.eval, Expr.v0]
    rw [hFst]; simp [ρ₁, Expr.eval, Expr.v0]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, pair_eval]
    unfold mbHsSetSessionsAt mbHsMk
    simp only [pair_eval, tset_eval_eq_update, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
      mbHsLfWin, fst_eval, snd_eval, hApp]
    refine Prod.ext ?_ (by simp [ρ₁, Expr.eval, Expr.v0, fsMultiBucketHsEnc])
    change (_ + (sessionsLenBucketE L sesExpr).eval ρ₁) + _ = _
    rw [hLen]; simp [ρ₁, Expr.eval, Expr.v0]

public theorem regSessOptMultiBucketE_eval_pair [DecidableEq I] (heqI : eqI = (· == ·))
    (L : ℕ) (gMain : Bool) (tL : Option ℕ) {Γ'}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (sidE : Expr OO Γ' (.opt (.base .i)))
    (ρ : Env Γ') (h : MBSt) (hh : hE.eval ρ = hsMBEnc h)
    (hL : (h.sessions (tE.eval ρ)).length ≤ L) :
    (cka! regSessOptMultiBucketE L gMain tL hE tE sidE).eval ρ =
      (let p := regSessOptMultiBucket L gMain tL (tE.eval ρ) (sidE.eval ρ) h; (p.1, hsMBEnc p.2)) ∧
    let p := regSessOptMultiBucket L gMain tL (tE.eval ρ) (sidE.eval ρ) h
    p.2.fTable = h.fTable ∧
    (∀ t', (p.2.sessions t').length ≤ (h.sessions t').length + 1) ∧ p.2.book = h.book := by
  refine ⟨?_, regSessOptMultiBucket_preserve L gMain tL (tE.eval ρ) (sidE.eval ρ) h⟩
  unfold regSessOptMultiBucketE regSessOptMultiBucket; rw [letE_eval]
  set t0 := tE.eval ρ
  rcases hsid : sidE.eval ρ with _ | Ik
  · simp [hsid, hh, Expr.eval, Expr.v0]
  · have h0 : (Expr.pair hE (.pair tE sidE)).eval ρ = (hsMBEnc h, t0, some Ik) := by
      simp [Expr.eval, hh, t0, hsid]
    rw [h0]
    set ρ₁ := Env.cons (t := .base CKASort.i) Ik
      (Env.cons (t := .prod mbHsTy (.prod .nat (.opt (.base CKASort.i))))
        (hsMBEnc h, t0, some Ik) ρ)
    have hReg := (cka! regSessMultiBucketE_eval_pair heqI L gMain tL
      (Expr.fst (O := OO) .v1) (.fst (.snd .v1)) .v0 ρ₁ h rfl hL).1
    change (Expr.pair (.some (.fst _)) (.snd _)).eval ρ₁ = _
    rw [pair_eval, some_eval, fst_eval, snd_eval, hReg]; rfl

public theorem rootFSMultiBucketAuthC_eval
    [DecidableEq I] [SampleableType I] [SampleableType K] (prng : PRFPRNG KR RSt I K)
    (hPrngUp : prngUp = prng.up) (heqI : eqI = (· == ·))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (plE : Expr OO Γ' .bool)
    (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig))
    (ρ : Env Γ') (h : MBSt) (hh : hE.eval ρ = hsMBEnc h)
    (hL : (h.fTable (tE.eval ρ)).length ≤ L) :
    (ckas! rootFSMultiBucketAuthC L Δcka qep tL par hE tE plE ikE σE).eval ρ =
      Prod.map id hsMBEnc <$>
        (rootFSMultiBucketAuth (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
          prng Δcka qep tL par (tE.eval ρ) (plE.eval ρ) (ikE.eval ρ) (σE.eval ρ)).run h ∧
    ∀ res ∈ support ((rootFSMultiBucketAuth (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng Δcka qep tL par (tE.eval ρ) (plE.eval ρ) (ikE.eval ρ) (σE.eval ρ)).run h),
      (∀ τ, (res.2.fTable τ).length ≤ (h.fTable τ).length + 1) ∧
      res.2.sessions = h.sessions ∧ res.2.book = h.book := by
  refine ⟨?_, rootFSMultiBucketAuth_preserve prng Δcka qep tL par
    (tE.eval ρ) (plE.eval ρ) (ikE.eval ρ) (σE.eval ρ) h⟩
  unfold rootFSMultiBucketAuthC rootFSMultiBucketAuth; dsimp only; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set pl0 := plE.eval ρ; set ik0 := ikE.eval ρ; set σ0 := σE.eval ρ
  have h0 : (Expr.pair hE (.pair tE (.pair plE (.pair ikE σE)))).eval ρ =
      (hsMBEnc h, t0, pl0, ik0, σ0) := by simp [Expr.eval, hh, t0, pl0, ik0, σ0]
  rw [h0]; clear h0
  set ρ₁ := Env.cons
    (t := .prod mbHsTy (.prod .nat (.prod .bool (.prod (.base CKASort.i) (.base CKASort.sig)))))
    (hsMBEnc h, t0, pl0, ik0, σ0) ρ
  have hc1 : (orE (O' := OO) (.fst (.snd (.snd .v0)))
      (.lt (.nat (qep + 1)) (.fst (.snd .v0)))).eval ρ₁ = (pl0 || decide (qep + 1 < t0)) := by
    cases hpl : pl0 <;> simp [ρ₁, orE, Expr.eval, Expr.v0, hpl]; rfl
  rw [eval_ite, hc1]
  by_cases h1 : (pl0 || decide (qep + 1 < t0)) = true
  · simp [h1, ρ₁, hPrngUp, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, eval_ite]
    have hc2 : (validGuessBucketParAuthE (O := OO) Δcka tL par (.fst (.snd .v0))).eval ρ₁ =
        validGuessBucketParAuth Δcka tL par t0 := validGuessBucketParAuthE_eval _ _ _ _ ρ₁
    have hc3 : (Expr.and (O := OO) (.bool tL.isSome)
        (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL)))).eval ρ₁ =
        (tL.isSome && (t0 == healEpoch tL)) := by simp [ρ₁, BEq.beq, Expr.eval, Expr.v0]
    have hSampI' : ∀ {Γ''} (ρ'' : Env Γ''),
        (@Comp.sample _ _ _ OO IIM _ CKASamp.i .unit).eval ρ'' = (sampleT I : TComp _ I) :=
      fun ρ'' => ckas! sample_mbIface_eval .i ρ'' hSampI
    have hSampK' : ∀ {Γ''} (ρ'' : Env Γ''),
        (@Comp.sample _ _ _ OO IIM _ CKASamp.k .unit).eval ρ'' = (sampleT K : TComp _ K) :=
      fun ρ'' => ckas! sample_mbIface_eval .k ρ'' hSampK
    have hLk := (ckas! lookupMultiBucketFC_eval heqI hSampK L
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) ρ₁ h rfl hL).1
    rw [hc2]
    by_cases h2 : validGuessBucketParAuth Δcka tL par t0 = true <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte, hc3]
    · by_cases h3 : (tL.isSome && (t0 == healEpoch tL)) = true
      · simp only [h3, ↓reduceIte, eval_bind, hSampI', StateT.run_bind, StateT.run_lift,
          bind_assoc, pure_bind, map_bind]
        exact bind_congr fun _ => by
          simp only [hSampK']
          exact bind_congr fun _ => by
            simp [ρ₁, hPrngUp, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, eval_bind, hLk, StateT.run_bind,
          bind_map_left, map_bind]
        exact bind_congr fun ⟨_, _⟩ => by
          simp [ρ₁, hPrngUp, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · by_cases h3 : (tL.isSome && (t0 == healEpoch tL)) = true
      · simp only [h3, ↓reduceIte, eval_bind, hSampI', StateT.run_bind, StateT.run_lift,
          bind_assoc, pure_bind, map_bind]
        exact bind_congr fun _ => by
          simp only [hSampK']
          exact bind_congr fun _ => by
            simp [ρ₁, hPrngUp, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hc4 : (Expr.not (O := OO) (.lt (.fst (.snd .v0)) (.nat (healEpoch tL)))).eval ρ₁ =
            !decide (t0 < healEpoch tL) := rfl
        rw [hc4]
        by_cases h4 : (!decide (t0 < healEpoch tL)) = true
        · simp only [h4, ↓reduceIte, eval_bind, hLk, StateT.run_bind, bind_map_left, map_bind]
          exact bind_congr fun ⟨_, _⟩ => by
            simp [ρ₁, hPrngUp, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
        · simp [h4, ρ₁, hPrngUp, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]

public theorem isHonestHdrMultiBucketE_eval [DecidableEq T] (heqT : eqT = (· == ·))
    {Γ'} (hE : Expr OO Γ' mbHsTy) (hdrE : Expr OO Γ' hdrTy) (ρ : Env Γ') (h : MBSt)
    (hh : hE.eval ρ = hsMBEnc h) :
    (isHonestHdrMultiBucketE hE hdrE).eval ρ = isHonestHdrMultiBucket h (hdrE.eval ρ) := by
  unfold isHonestHdrMultiBucketE isHonestHdrMultiBucket; rw [letE_eval]
  rcases hhdr : hdrE.eval ρ with ⟨t0, _ | tn0⟩
  · simp [hhdr, hh, Expr.eval, Expr.v0]
  · rcases hca : h.cache t0 with _ | ⟨_, _, _, _⟩ <;>
      simp [hhdr, hh, hca, mbHsCache, fsMultiBucketHsEnc, heqT, BEq.beq, Expr.eval, Expr.v0, Expr.v1]

private def liftFSMultiBucketRaw (sIdx : ℕ) {α : Type} (x : AdversaryComp SS RS (Header T) M E α) :
    TComp MBS α :=
  simulateQ (fun
    | .inl n => query (spec := unifSpec + MBS) (.inl n)
    | .inr q => query (spec := unifSpec + MBS) (.inr ⟨sIdx, q⟩)) x

private theorem liftFSMultiBucket_eq (sIdx : ℕ) {α : Type}
    (x : AdversaryComp SS RS (Header T) M E α) :
    (liftFSMultiBucket sIdx x : MBHM α) = StateT.lift (liftFSMultiBucketRaw sIdx x) := by
  unfold liftFSMultiBucket liftFSMultiBucketRaw
  exact congrArg (fun f => StateT.lift (simulateQ f x)) (by funext z; cases z <;> rfl)

private theorem cs_setSCorr_eval {Γ'} (sIdx : ℕ) (h : MBSt)
    (ρ : Env Γ') (sE : Expr OO Γ' .nat) (hE1 : Expr OO (.opt (.base .ss) :: Γ') mbHsTy)
    (hE2 : Expr OO (.base .ss :: .opt (.base .ss) :: Γ') mbHsTy)
    (sE2 : Expr OO (.base .ss :: .opt (.base .ss) :: Γ') .nat)
    (restE : Expr OO (.base .ss :: .opt (.base .ss) :: Γ') (.prod .nat (.list (.prod .nat hdrCtTy))))
    (hsE : sE.eval ρ = sIdx) (hhE1 : ∀ x, hE1.eval (.cons x ρ) = hsMBEnc h)
    (hhE2 : ∀ y x, hE2.eval (.cons y (.cons x ρ)) = hsMBEnc h)
    (hsE2 : ∀ y x, sE2.eval (.cons y (.cons x ρ)) = sIdx)
    (hrest : ∀ y x, restE.eval (.cons y (.cons x ρ)) =
      (((h.book sIdx).getD {}).fsCount, ((h.book sIdx).getD {}).fsTrans)) :
    (Comp.bind (@Comp.query _ _ _ OO IIM Γ' FSHdrTag.cs (.pair sE .unit))
      (.caseOpt .v0 (.ret (.pair (.bool false) hE1))
        (.ret (.pair (.bool true) (mbHsSetBookAt hE2 sE2 (.pair (.bool true) restE)))))).eval ρ =
      Prod.map id hsMBEnc <$>
        ((do
          match ← liftFSMultiBucket sIdx (corruptSenderQuery
              (SenderState := SS) (ReceiverState := RS) (AssocData := Header T)
              (Message := M) (Ciphertext := E)) with
          | none => pure false
          | some _ =>
            modify fun s =>
              let b := (s.book sIdx).getD {}
              { s with book := Function.update s.book sIdx (some { b with sCorr := true }) }
            pure true : MBHM Bool).run h) := by
  rw [eval_bind, liftFSMultiBucket_eq]
  rw [show (@Comp.query _ _ _ OO IIM Γ' FSHdrTag.cs (.pair sE .unit)).eval ρ =
      liftFSMultiBucketRaw sIdx (corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
        (AssocData := Header T) (Message := M) (Ciphertext := E)) by
    simp only [Comp.eval, fsaeadMultiBucketIface, liftFSMultiBucketRaw, corruptSenderQuery, Expr.eval]
    rw [hsE]; rfl]
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun cs? => ?_
  rcases cs? with _ | ss'
  · rw [eval_caseOpt_none rfl, eval_ret]; simp [StateT.run_pure, Prod.map, Expr.eval, hhE1]
  · rw [eval_caseOpt_some rfl, eval_ret, pair_eval]
    set ρc := Env.cons (t := .base CKASort.ss) ss'
      (Env.cons (t := .opt (.base CKASort.ss)) (some ss') ρ)
    have hSet := mbHsSetBookAt_eval (O' := OO) hE2 sE2 (.pair (.bool true) restE) ρc h
      (hhE2 ss' (some ss')) (sc := true) (cnt := ((h.book sIdx).getD {}).fsCount)
      (tr := ((h.book sIdx).getD {}).fsTrans) (by rw [pair_eval, hrest]; rfl)
    rw [hsE2 ss' (some ss')] at hSet
    rw [hSet]; simp [StateT.run_modify, Prod.map, Expr.eval]

private theorem fsTransFind_at [DecidableEq T] [DecidableEq E]
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·)) (L sIdx : ℕ)
    (h : FSMultiBucketAuthState T RSt K I E) (hdr : Header T) (e : E)
    {Γ'} (hE : Expr OO Γ' mbHsTy) (sE : Expr OO Γ' .nat)
    (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct)) (ρ : Env Γ')
    (hh : hE.eval ρ = hsMBEnc h) (hs : sE.eval ρ = sIdx)
    (hhdr : hdrE.eval ρ = hdr) (he : eE.eval ρ = e)
    (hL : ((h.book sIdx).getD {}).fsTrans.length ≤ L) :
    (cka! fsTransFindBucketE L (.snd (.snd (mbHsGetBookAt hE sE))) (.pair hdrE eE)).eval ρ =
      ((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) := by
  have hBk := mbHsGetBookAt_eval (O' := OO) hE sE ρ h hh; rw [hs] at hBk
  have hTr : (Expr.snd (.snd (mbHsGetBookAt hE sE))).eval ρ = ((h.book sIdx).getD {}).fsTrans := by
    simp [snd_eval, hBk]
  change (fsTransFindE L _ _).eval ρ = _
  rw [fsTransFindE_eval heqT heqE L _ _ ρ (hTr ▸ hL), hTr, pair_eval, hhdr, he]

private theorem foldr_ite_true_eq_any {α : Type} (p : α → Bool) :
    ∀ l : List α, l.foldr (fun x acc => if p x then true else acc) false = l.any p
  | [] => rfl
  | a :: l => by simp only [List.foldr_cons, List.any_cons, foldr_ite_true_eq_any p l]; cases p a <;> rfl

private theorem anyExtMultiBucketVRE_eval (L : ℕ) {Γ'}
    (vRE : Expr OO Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO Γ' (.list .nat)) (ρ : Env Γ') (hRng : rngE.eval ρ = (List.range L).reverse) :
    (anyExtMultiBucketVRE L vRE rngE).eval ρ =
      (List.range L).any (fun t => match (vRE.eval ρ) t with | some (.inr _) => true | _ => false) := by
  unfold anyExtMultiBucketVRE; rw [letE_eval]; set vR := vRE.eval ρ
  rw [show (Expr.pair vRE rngE).eval ρ = (vR, (List.range L).reverse) by simp [Expr.eval, vR, hRng]]
  set ρ₁ := Env.cons (t := .prod (.tbl (.opt (.sum (.base CKASort.rs) .nat))) (.list .nat))
    (vR, (List.range L).reverse) ρ
  change List.foldr _ false (((List.range L).reverse).take L) = _; rw [List.take_of_length_le (by simp)]
  have hStep :
      (fun (x : ℕ) (acc : Bool) =>
        (Expr.ite (O := OO) (isExtMultiBucketEntryE (.tget (.fst .v2) .v0))
          (.bool true) .v1).eval (Env.cons (t := .nat) x (Env.cons (t := .bool) acc ρ₁))) =
      (fun (x : ℕ) (acc : Bool) =>
        if (match vR x with | some (.inr _) => true | _ => false) then true else acc) := by
    funext x acc; rw [ite_eval]; unfold isExtMultiBucketEntryE
    rcases h1 : vR x with _ | (_ | _) <;> simp [h1, ρ₁, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
  rw [hStep, foldr_ite_true_eq_any]; simp

private theorem unliftMultiBucketVRE_eval (L : ℕ) {Γ'}
    (vRE : Expr OO Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO Γ' (.list .nat)) (ρ : Env Γ') (hRng : rngE.eval ρ = (List.range L).reverse) :
    (unliftMultiBucketVRE L vRE rngE).eval ρ =
      fun t => if t < L then match (vRE.eval ρ) t with | some (.inl rs) => some rs | _ => none
        else none := by
  unfold unliftMultiBucketVRE; rw [letE_eval]; set vR := vRE.eval ρ
  rw [show (Expr.pair vRE rngE).eval ρ = (vR, (List.range L).reverse) by simp [Expr.eval, vR, hRng]]
  set ρ₁ := Env.cons (t := .prod (.tbl (.opt (.sum (.base CKASort.rs) .nat))) (.list .nat))
    (vR, (List.range L).reverse) ρ
  change List.foldr _ (fun _ => none) (((List.range L).reverse).take L) = _
  rw [List.take_of_length_le (by simp)]
  have hStep :
      (fun (x : ℕ) (acc : ℕ → Option RS) =>
        (Expr.tset (O := OO) .v1 .v0 (unliftMultiBucketEntryE (.tget (.fst .v2) .v0))).eval
          (Env.cons (t := .nat) x (Env.cons (t := .tbl (.opt (.base CKASort.rs))) acc ρ₁))) =
      (fun (x : ℕ) (acc : ℕ → Option RS) =>
        Function.update acc x (match vR x with | some (.inl rs) => some rs | _ => none)) := by
    funext x acc; rw [tset_eval_eq_update]; unfold unliftMultiBucketEntryE
    rcases h1 : vR x with _ | (_ | _) <;> simp [h1, ρ₁, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
  rw [hStep]; funext t; rw [foldr_update_apply]; simp [List.mem_reverse, List.mem_range]

section HookMethods

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
  (L B Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
  (hOps : BucketOpsAgree ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE defaultE
    sampKR sampKC sampCCoins sampI sampK cka prng fs B)

include hOps

local notation "mbHk" => hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la

private theorem fsMultiBucketAuthStartSendC_eval
    {Γ'} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (σE : Expr OO Γ' (.base .sig))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ')
    (h : MBSt) (ctx : MBCtx) (P : Party)
    (hHB : FSMultiBucketHBounded L h) (hh : hE.eval ρ = hsMBEnc h)
    (hctx : ctxE.eval ρ = cGsEnc vpMEnc ctx) :
    (ckas! fsMultiBucketAuthStartSendC L Δcka qep gMain tL par hE ctxE pE tE γE σE rE).eval ρ =
      Prod.map id hsMBEnc <$>
        ((mbHk).startSend ctx P (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (rE.eval ρ)).run h := by
  unfold fsMultiBucketAuthStartSendC hooksFSMultiBucketAuth; dsimp only; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set γ0 := γE.eval ρ; set σ0 := σE.eval ρ; set r0 := rE.eval ρ
  rw [show (Expr.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE rE))))).eval ρ =
      (hsMBEnc h, cGsEnc vpMEnc ctx, t0, γ0, σ0, r0) by simp [Expr.eval, hh, hctx, t0, γ0, σ0, r0]]
  set ρ₁ := Env.cons
    (t := .prod mbHsTy (.prod (cGsTy mVpTy) (.prod .nat (.prod (.base CKASort.γ)
      (.prod (.base CKASort.sig) (.opt (.base CKASort.ccoins)))))))
    (hsMBEnc h, cGsEnc vpMEnc ctx, t0, γ0, σ0, r0) ρ
  refine comp_bind_hm_congr (f₁ := Prod.fst) ?_ fun coins h₀ hCoins => ?_
  · rcases r0 with _ | c
    · rw [eval_caseOpt_none rfl, map_fst_run_lift]
      exact ckas! sample_mbIface_eval .ccoins ρ₁ hOps.hSampCCoins
    · rw [eval_caseOpt_some rfl]; simp [StateT.run_pure, Comp.eval, ρ₁, Expr.eval, Expr.v0]
  · have hh0 : h = h₀ := by
      rcases r0 with _ | c
      · exact mem_support_lift_snd hCoins
      · exact mem_support_run_pure hCoins
    obtain rfl := hh0
    set ρ₂ := Env.cons (t := .base CKASort.ccoins) coins ρ₁
    have hPl := postLeakBucketE_eval (O' := OO) vpTblEnc tL (.fst (.snd .v1)) ρ₂ ctx rfl
    have hRoot := ckas! rootFSMultiBucketAuthC_eval prng hOps.hPrngUp hOps.heqI hOps.hSampI
      hOps.hSampK L Δcka qep tL par (.fst .v1) (.fst (.snd (.snd .v1)))
      (postLeakBucketE tL (.fst (.snd .v1)))
      (.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
      (.fst (.snd (.snd (.snd (.snd .v1))))) ρ₂ h rfl (hHB.1 t0)
    rw [show (Expr.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend
        (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)))).eval ρ₂ = (cka.send γ0 coins).2.2 by
      simp [ρ₂, ρ₁, hOps.hSend, Expr.eval, Expr.v0, Expr.v1], hPl] at hRoot
    refine comp_bind_hm_pair_congr hRoot.1 fun ⟨σ', kVal, sid⟩ h₁ hmemRoot => ?_
    have hSesL₁ : (h₁.sessions t0).length ≤ L :=
      (hRoot.2 ((σ', kVal, sid), h₁) hmemRoot).2.1 ▸ hHB.2.1 t0
    set ρ₃ := Env.cons
      (t := .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) mbHsTy)
      ((σ', kVal, sid), hsMBEnc h₁) ρ₂
    set regE := cka! regSessOptMultiBucketE L gMain tL
      (.snd .v0) (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0)))
    have hReg := (cka! regSessOptMultiBucketE_eval_pair hOps.heqI L gMain tL
      (.snd .v0) (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0))) ρ₃ h₁ rfl hSesL₁).1
    set p := regSessOptMultiBucket L gMain tL t0 sid h₁
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      pure_bind, map_pure, Prod.map, id_eq]
    have hRegFst : (Expr.fst regE).eval ρ₃ = p.1 := by rw [fst_eval, hReg]; rfl
    have hRegSnd : (Expr.snd regE).eval ρ₃ = hsMBEnc p.2 := by rw [snd_eval, hReg]; rfl
    rw [eval_ret, pair_eval]; unfold mbHsSetCache mbHsMk
    simp only [pair_eval, mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin, fst_eval, snd_eval,
      hRegSnd, fsMultiBucketHsEnc]
    congr 1; congr 1
    · have hCaseOpt : ∀ {α β} (e : Expr OO _ (.opt α)) (n : Expr OO _ β) (s : Expr OO (α :: _) β),
          (Expr.caseOpt e n s).eval ρ₃ =
            match e.eval ρ₃ with | none => n.eval ρ₃ | some x => s.eval (Env.cons x ρ₃) :=
        fun e _ _ => by cases h : e.eval ρ₃ <;> simp [Expr.eval, h]
      rw [some_eval, pair_eval, pair_eval, pair_eval, hCaseOpt, hRegFst]
      rcases p.1 with _ | sIdx <;>
        simp [ρ₃, ρ₂, ρ₁, hOps.hSend, hOps.hFsInitS, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    · simp only [tset_eval_eq_update]
      refine Prod.ext ?_ rfl
      rw [show (mbHsCache (.snd regE)).eval ρ₃ = p.2.cache by unfold mbHsCache; rw [fst_eval, hRegSnd]; rfl]
      rw [show (Expr.some (.pair
          (.fst (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v2)))) .v1))))
          (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.fst .v0))) (.fst regE))))).eval ρ₃ =
          some ((cka.send γ0 coins).2.1, σ', kVal, p.1) by
        rw [some_eval, pair_eval, pair_eval, pair_eval, hRegFst]
        simp [ρ₃, ρ₂, ρ₁, hOps.hSend, Expr.eval, Expr.v0, Expr.v1, Expr.v2]]; rfl

private theorem fsMultiBucketAuthStartRecvC_eval
    {Γ'} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (σE : Expr OO Γ' (.base .sig))
    (tnE : Expr OO Γ' (.base .t)) (ρ : Env Γ') (h : MBSt) (ctx : MBCtx) (P : Party)
    (hHB : FSMultiBucketHBounded L h) (hh : hE.eval ρ = hsMBEnc h)
    (hctx : ctxE.eval ρ = cGsEnc vpMEnc ctx) :
    (ckas! fsMultiBucketAuthStartRecvC L Δcka qep gMain tL par hE ctxE pE tE γE σE tnE).eval ρ =
      Prod.map id hsMBEnc <$>
        ((mbHk).startRecv ctx P (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h := by
  unfold fsMultiBucketAuthStartRecvC hooksFSMultiBucketAuth; dsimp only; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set γ0 := γE.eval ρ; set σ0 := σE.eval ρ; set Tn := tnE.eval ρ
  rw [show (Expr.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE tnE))))).eval ρ =
      (hsMBEnc h, cGsEnc vpMEnc ctx, t0, γ0, σ0, Tn) by simp [Expr.eval, hh, hctx, t0, γ0, σ0, Tn]]
  set ρ₁ := Env.cons
    (t := .prod mbHsTy (.prod (cGsTy mVpTy) (.prod .nat (.prod (.base CKASort.γ)
      (.prod (.base CKASort.sig) (.base CKASort.t))))))
    (hsMBEnc h, cGsEnc vpMEnc ctx, t0, γ0, σ0, Tn) ρ
  have hPl1 := postLeakBucketE_eval (O' := OO) vpTblEnc tL (.fst (.snd .v0)) ρ₁ ctx rfl
  have htL1 : (optNatLit (O' := OO) tL).eval ρ₁ = tL := by cases tL <;> rfl
  have hAdmiss1 : (Expr.and (.not (.lt (.nat (qep + 1)) (.fst (.snd (.snd (Expr.v0 (O := OO)))))))
      (validGuessE (2 + Δcka) (optNatLit tL) (.fst (.snd (.snd .v0))))).eval ρ₁ =
      (Bool.not (decide (qep + 1 < t0)) && lastLeakGuessAdmissible (2 + Δcka) tL t0) := by
    rw [and_eval, validGuessE_eval, htL1]; rfl
  have hHealEq1 : (Expr.and (.bool tL.isSome)
      (.eqN (.fst (.snd (.snd (Expr.v0 (O := OO))))) (.nat (healEpoch tL)))).eval ρ₁ =
      (tL.isSome && (t0 == healEpoch tL)) := by
    by_cases htH : t0 = healEpoch tL <;> simp [ρ₁, htH, Expr.eval, Expr.v0]
  set honest : Option (RSt × K × Option ℕ) :=
    match h.cache t0 with
    | some (Tc, σc, kVal, optIdx) => if Tc = Tn then some (σc, kVal, optIdx) else none
    | none => none
  have hHonEval :
      (Expr.caseOpt (O := OO) (.tget (mbHsCache (.fst .v0)) (.fst (.snd (.snd .v0)))) .none
        (.ite (Expr.op (O := OO) CKAOp.eqT
            (.pair (.fst .v0) (.snd (.snd (.snd (.snd (.snd .v1)))))))
          (.some (.snd .v0)) .none)).eval ρ₁ = honest := by
    rcases hcache : h.cache t0 with _ | ⟨Tc, _, _, _⟩
    · simp [honest, ρ₁, hcache, mbHsCache, fsMultiBucketHsEnc, Expr.eval, Expr.v0]
    · by_cases hEq : Tc = Tn <;>
        simp [honest, hEq, ρ₁, hcache, hOps.heqT, mbHsCache, fsMultiBucketHsEnc,
          Expr.eval, Expr.v0, Expr.v1]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  change _ = Prod.map id hsMBEnc <$> StateT.run (match honest with
    | some (σc, kVal, optIdx) => _
    | none => _) h
  rcases hhon : honest with _ | ⟨σc, kVal, optIdx⟩
  · rw [eval_caseOpt_none (hHonEval.trans hhon)]; dsimp only; rw [eval_ite]
    cases gMain
    · simp only [Expr.eval, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite, hAdmiss1]
      by_cases hc1 : (Bool.not (decide (qep + 1 < t0)) &&
          lastLeakGuessAdmissible (2 + Δcka) tL t0) = true
      · simp only [hc1, ↓reduceIte]; rw [eval_ite, hHealEq1]
        by_cases hc2 : (tL.isSome && (t0 == healEpoch tL)) = true
        · simp [hc2, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite, hPl1]
          by_cases hcPl : postLeak tL ctx = true
          · simp [hcPl, ρ₁, hOps.hRecv, hOps.hPrngUp, hOps.hFsInitR, StateT.run_pure, Comp.eval,
              Prod.map, Expr.eval, Expr.v0]
          · simp only [hcPl, Bool.false_eq_true, ↓reduceIte]
            rw [eval_ite, validGuessBucketParAuthE_eval,
              show (Expr.fst (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = t0 from rfl]
            have hLk := ckas! lookupMultiBucketFC_eval hOps.heqI hOps.hSampK L
              (.fst .v0) (.fst (.snd (.snd .v0)))
              (.snd (Expr.op (O := OO) CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))))
              ρ₁ h rfl (hHB.1 t0)
            rw [show (Expr.snd (Expr.op (O := OO) CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd (.snd .v0))))
                  (.snd (.snd (.snd (.snd (.snd .v0)))))))).eval ρ₁ = (cka.receive γ0 Tn).2 by
              simp [ρ₁, hOps.hRecv, Expr.eval, Expr.v0]] at hLk
            by_cases hcPar : validGuessBucketParAuth Δcka tL par t0 = true
            · simp only [hcPar, ↓reduceIte]
              refine comp_bind_hm_pair_congr hLk.1 fun k' h₁ hmemLk => ?_
              have hSesL₁ : (h₁.sessions t0).length ≤ L :=
                (hLk.2 (k', h₁) hmemLk).2.1 ▸ hHB.2.1 t0
              set ρ₂ := Env.cons (t := .prod (.base CKASort.k) mbHsTy) (k', hsMBEnc h₁) ρ₁
              set regE := cka! regSessMultiBucketE L false tL (.snd .v0) (.fst (.snd (.snd .v1)))
                (.snd (Expr.op (O := OO) CKAOp.ckaReceive
                  (.pair (.fst (.snd (.snd (.snd .v1))))
                    (.snd (.snd (.snd (.snd (.snd .v1))))))))
              have hReg := (cka! regSessMultiBucketE_eval_pair hOps.heqI L false tL
                (.snd .v0) (.fst (.snd (.snd .v1)))
                (.snd (Expr.op (O := OO) CKAOp.ckaReceive
                  (.pair (.fst (.snd (.snd (.snd .v1))))
                    (.snd (.snd (.snd (.snd (.snd .v1)))))))) ρ₂ h₁ rfl hSesL₁).1
              rw [show (Expr.snd (Expr.op (O := OO) CKAOp.ckaReceive
                  (.pair (.fst (.snd (.snd (.snd .v1))))
                    (.snd (.snd (.snd (.snd (.snd .v1)))))))).eval ρ₂ = (cka.receive γ0 Tn).2 by
                simp [ρ₂, ρ₁, hOps.hRecv, Expr.eval, Expr.v1]] at hReg
              simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
                pure_bind, map_pure, Prod.map, id_eq]
              set p := regSessMultiBucket L false tL t0 (cka.receive γ0 Tn).2 h₁
              rw [eval_ret, pair_eval, some_eval, some_eval, pair_eval, pair_eval,
                show (Expr.inr (t := .base CKASort.rs) (.fst regE)).eval ρ₂ = Sum.inr p.1 from
                  congrArg Sum.inr (by rw [fst_eval, hReg]; rfl),
                show (Expr.snd regE).eval ρ₂ = hsMBEnc p.2 by rw [snd_eval, hReg]; rfl]
              simp [ρ₂, ρ₁, hOps.hRecv, hOps.hPrngUp, Expr.eval, Expr.v1]
            · simp only [hcPar, Bool.false_eq_true, ↓reduceIte, eval_ite]
              rw [show (Expr.not (.lt (.fst (.snd (.snd (Expr.v0 (O := OO)))))
                  (.nat (healEpoch tL)))).eval ρ₁ = Bool.not (decide (t0 < healEpoch tL)) from rfl]
              by_cases hcGeH : t0 < healEpoch tL
              · simp [hcGeH, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
              · simp only [hcGeH, decide_false, Bool.not_false, ↓reduceIte]
                exact comp_bind_hm_pair_congr hLk.1 fun _ _ _ => by
                  simp [ρ₁, hOps.hRecv, hOps.hPrngUp, hOps.hFsInitR, StateT.run_pure,
                    eval_ret, Prod.map, Expr.eval, Expr.v0, Expr.v1]
      · simp [hc1, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
    · simp only [Expr.eval, ↓reduceIte]; rw [eval_ite, and_eval, hAdmiss1, hHealEq1]
      by_cases hcMain : ((Bool.not (decide (qep + 1 < t0)) &&
          lastLeakGuessAdmissible (2 + Δcka) tL t0) &&
          (tL.isSome && (t0 == healEpoch tL))) = true <;>
        simp [hcMain, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
  · rw [eval_caseOpt_some (hHonEval.trans hhon), eval_ret]; dsimp only; simp only [StateT.run_pure]
    cases optIdx <;> simp [ρ₁, hOps.hRecv, hOps.hFsInitR, Prod.map, Expr.eval, Expr.v0, Expr.v1]

private theorem fsMultiBucketAuthFsSendC_eval
    {Γ'} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (ssvE : Expr OO Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ')
    (h : MBSt) (ctx : MBCtx) (P : Party) (hh : hE.eval ρ = hsMBEnc h)
    (hctx : ctxE.eval ρ = cGsEnc vpMEnc ctx) (hp : pE.eval ρ = partyEnc P) :
    (ckas! fsMultiBucketAuthFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).eval ρ =
      Prod.map id hsMBEnc <$>
        ((mbHk).fsSend ctx P (tE.eval ρ) (ssvE.eval ρ) (hdrE.eval ρ) (mE.eval ρ) (pairE.eval ρ)).run h := by
  unfold fsMultiBucketAuthFsSendC hooksFSMultiBucketAuth; dsimp only
  set ssv := ssvE.eval ρ; set hdr := hdrE.eval ρ; set m := mE.eval ρ; set pair := pairE.eval ρ
  rw [eval_bind_ret, show (Expr.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))).eval ρ =
      (hsMBEnc h, cGsEnc vpMEnc ctx, partyEnc P, ssv, hdr, m, pair) by
    simp [Expr.eval, hh, hctx, hp, ssv, hdr, m, pair]]
  set ρ₁ := Env.cons
    (t := .prod mbHsTy (.prod (cGsTy mVpTy) (.prod .bool (.prod (.sum (.base CKASort.ss) .nat)
      (.prod hdrTy (.prod (.base CKASort.msg)
        (.opt (.prod (.base CKASort.msg) (.base CKASort.msg)))))))))
    (hsMBEnc h, cGsEnc vpMEnc ctx, partyEnc P, ssv, hdr, m, pair) ρ
  rcases ssv with ss | sIdx
  · rw [eval_caseSum_inl rfl, eval_ret]
    simp [ρ₁, StateT.run_pure, hOps.hFsSend, Prod.map, Expr.eval, Expr.v0, Expr.v1]
  · rw [eval_caseSum_inr rfl]; rw [StateT.run_bind, StateT.run_get, pure_bind]
    set ρ₂ := Env.cons (t := .nat) sIdx ρ₁; set bk := (h.book sIdx).getD {}
    refine comp_bind_hm_pair_congr ?_ fun ok h₁ _ => ?_
    · have hSafe := cSafeChE_eval vpMEnc (O' := OO) (2 + Δcka)
        (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) ρ₂ ctx P rfl rfl
      have hBk0 := mbHsGetBookAt_eval (O' := OO) (.fst .v1) .v0 ρ₂ h rfl
      rw [eval_ite, show (Expr.and (.not (cSafeChE (2 + Δcka) (.fst (.snd (Expr.v1 (O := OO))))
          (.fst (.snd (.snd .v1))))) (.not (.fst (mbHsGetBookAt (.fst .v1) .v0)))).eval ρ₂ =
          (!(ctx.safeCh (2 + Δcka) P) && !bk.sCorr) by
        rw [and_eval, not_eval, not_eval, hSafe, fst_eval, hBk0]; rfl]
      by_cases hc : (!(ctx.safeCh (2 + Δcka) P) && !bk.sCorr) = true
      · simp only [hc, ↓reduceIte]
        refine cs_setSCorr_eval sIdx h ρ₂ .v0 (.fst .v2) (.fst .v3) .v2 _ rfl
          (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y x => ?_)
        have hB := mbHsGetBookAt_eval (O' := OO) (.fst .v3) .v2
          (Env.cons y (Env.cons x ρ₂)) h rfl
        simp only [Expr.eval, hB]; rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, eval_ret, StateT.run_pure, map_pure]; rfl
    · rcases ok with _ | _
      · rw [eval_ite]; simp [eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
      · set ρ₃ := Env.cons (t := .prod .bool mbHsTy) (true, hsMBEnc h₁) ρ₂
        rw [eval_ite]
        simp only [show (Expr.not (.fst (Expr.v0 (O := OO)))).eval ρ₃ = false from rfl,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine comp_bind_hm_congr (f₁ := Prod.fst) ?_ fun e? h₂ hQ => ?_
        · rcases pair with _ | ⟨_, _⟩
          · rw [eval_caseOpt_none rfl]; dsimp only; rw [liftFSMultiBucket_eq, map_fst_run_lift]
            simp [Comp.eval, fsaeadMultiBucketIface, liftFSMultiBucketRaw, transmitQuery,
              ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v1, Expr.v2]
          · rw [eval_caseOpt_some rfl]; dsimp only; rw [liftFSMultiBucket_eq, map_fst_run_lift]
            simp [Comp.eval, fsaeadMultiBucketIface, liftFSMultiBucketRaw, challengeQuery,
              ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v2, Expr.v3]
        · have hh2 : h₁ = h₂ := by rcases pair with _ | ⟨_, _⟩ <;> exact mem_support_lift_snd hQ
          obtain rfl := hh2
          rcases e? with _ | ct
          · rw [eval_caseOpt_none rfl, eval_ret]; simp [ρ₃, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
          · rw [eval_caseOpt_some rfl, eval_ret, pair_eval]
            set ρ₄ := Env.cons (t := .base CKASort.ct) ct
              (Env.cons (t := .opt (.base CKASort.ct)) (some ct) ρ₃)
            set bk4E := mbHsGetBookAt (O := OO) (.snd .v2) .v3
            have hBk1 := mbHsGetBookAt_eval (.snd (Expr.v2 (O := OO))) .v3 ρ₄ h₁ rfl
            have hSet := mbHsSetBookAt_eval (.snd (Expr.v2 (O := OO))) .v3
              (.pair (.fst bk4E) (.pair (.add (.fst (.snd bk4E)) (.nat 1))
                (.cons (.pair (.add (.fst (.snd bk4E)) (.nat 1))
                  (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) .v0)) (.snd (.snd bk4E))))) ρ₄ h₁ rfl
              (sc := ((h₁.book sIdx).getD {}).sCorr) (cnt := ((h₁.book sIdx).getD {}).fsCount + 1)
              (tr := (((h₁.book sIdx).getD {}).fsCount + 1, hdr, ct) :: ((h₁.book sIdx).getD {}).fsTrans)
              (by simp only [bk4E, Expr.eval, hBk1]; rfl)
            erw [hSet]
            simp [ρ₄, ρ₃, ρ₂, StateT.run_modify, Prod.map, Expr.eval, Expr.v0, Expr.v3]

private theorem fsMultiBucketAuthFsRecvC_eval
    {Γ'} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (rsvE : Expr OO Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO Γ' hdrTy)
    (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy)) (ρ : Env Γ')
    (h : MBSt) (ctx : MBCtx) (P : Party) (rec_ : Option (Record M (Header T × E)))
    (hHB : FSMultiBucketHBoundedPost L h) (hh : hE.eval ρ = hsMBEnc h)
    (hctx : ctxE.eval ρ = cGsEnc vpMEnc ctx) (hrec : recE.eval ρ = rec_.map cRecEnc) :
    (fsMultiBucketAuthFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE).eval ρ =
      Prod.map id hsMBEnc <$>
        ((mbHk).fsRecv ctx P (tE.eval ρ) (rsvE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) rec_).run h := by
  unfold fsMultiBucketAuthFsRecvC hooksFSMultiBucketAuth; dsimp only
  set t := tE.eval ρ; set rsv := rsvE.eval ρ; set hdr := hdrE.eval ρ; set e := eE.eval ρ
  rw [eval_bind_ret, show (Expr.pair hE (.pair ctxE (.pair tE (.pair rsvE (.pair hdrE (.pair eE recE)))))).eval ρ =
      (hsMBEnc h, cGsEnc vpMEnc ctx, t, rsv, hdr, e, rec_.map cRecEnc) by
    simp [Expr.eval, hh, hctx, hrec, t, rsv, hdr, e]]
  set ρ₁ := Env.cons
    (t := .prod mbHsTy (.prod (cGsTy mVpTy) (.prod .nat (.prod (.sum (.base CKASort.rs) .nat)
      (.prod hdrTy (.prod (.base CKASort.ct) (.opt cRecTy)))))))
    (hsMBEnc h, cGsEnc vpMEnc ctx, t, rsv, hdr, e, rec_.map cRecEnc) ρ
  rcases rsv with rs | sIdx
  · rw [eval_caseSum_inl rfl]; dsimp only
    have hOp : (Expr.op (O := OO) (CKAOp.fsReceive B)
        (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))).eval
        (Env.cons (t := .base CKASort.rs) rs ρ₁) = fs.receive rs hdr e := by
      simp only [ρ₁, prngOps, ckaOps, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ]; exact hOps.hFsRecvB rs hdr e
    rcases hrc : fs.receive rs hdr e with _ | ⟨rs', i, m⟩
    · rw [eval_caseOpt_none (hOp.trans hrc), eval_ret]
      simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
    · rw [eval_caseOpt_some (hOp.trans hrc), eval_ret]
      simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v2,
        Env.get_cons_zero, Env.get_cons_succ]
  · rw [eval_caseSum_inr rfl]; rw [StateT.run_bind, StateT.run_get, pure_bind]
    set ρ₂ := Env.cons (t := .nat) sIdx ρ₁; set bk := (h.book sIdx).getD {}
    have hBkL : bk.fsTrans.length ≤ L := by
      dsimp only [bk]
      rcases hbk : h.book sIdx with _ | b
      · simp
      · simpa using hHB sIdx b hbk
    have hBk2 := mbHsGetBookAt_eval (O' := OO) (.fst .v1) .v0 ρ₂ h rfl
    set matched := bk.fsTrans.find? (fun x => x.2 == (hdr, e))
    have hFind2 := cka! fsTransFind_at hOps.heqT hOps.heqE L sIdx h hdr e
      (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) ρ₂ rfl rfl rfl rfl hBkL
    refine comp_bind_hm_pair_congr ?_ fun ok h₁ hokMem => ?_
    · rcases hM : matched with _ | mrec
      · rw [eval_caseOpt_none (hFind2.trans hM), eval_ite]; simp only [Option.isNone_none, Bool.true_and]
        rw [show (Expr.and (.not (healedByE
            (cGsTL (.fst (.snd (Expr.v1 (O := OO))))) (2 + Δcka) (.fst (.snd (.snd .v1)))))
            (.not (.fst (mbHsGetBookAt (.fst .v1) .v0)))).eval ρ₂ =
            (!(healedBy ctx.tL (2 + Δcka) t) && !bk.sCorr) by
          simp only [and_eval, not_eval, healedByE_eval, fst_eval, hBk2]; rfl]
        by_cases hc : (!(healedBy ctx.tL (2 + Δcka) t) && !bk.sCorr) = true
        · simp only [hc, ↓reduceIte]
          refine cs_setSCorr_eval sIdx h ρ₂ .v0 (.fst .v2) (.fst .v3) .v2 _ rfl
            (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y x => ?_)
          rw [snd_eval, mbHsGetBookAt_eval (O' := OO) (.fst .v3) .v2
            (Env.cons y (Env.cons x ρ₂)) h rfl]; rfl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, eval_ret, StateT.run_pure, map_pure]; rfl
      · rw [eval_caseOpt_some (hFind2.trans hM), eval_ret]
        simp [ρ₂, ρ₁, Option.isNone_some, StateT.run_pure, Prod.map, Expr.eval, Expr.v2]
    · have hHB₁ : FSMultiBucketHBoundedPost L h₁ := fun idx bk' hbk' => by
        have hStep := (mem_support_cs_guard _ sIdx h hokMem).2.2 idx bk' hbk'
        rcases hStep with ⟨bk₀, hbk₀, hle⟩ | hle
        · have := hHB idx bk₀ hbk₀; omega
        · omega
      rcases ok with _ | _
      · rw [eval_ite]; simp [eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
      · set ρ₃ := Env.cons (t := .prod .bool mbHsTy) (true, hsMBEnc h₁) ρ₂
        rw [eval_ite]
        simp only [show (Expr.not (.fst (Expr.v0 (O := OO)))).eval ρ₃ = false from rfl,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hFind3 := cka! fsTransFind_at hOps.heqT hOps.heqE L sIdx h hdr e
          (.fst .v2) .v1 (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))) ρ₃ rfl rfl rfl rfl hBkL
        refine comp_bind_hm_congr (f₁ := fun p => p.1.map fsHdrRrEnc) ?_ fun res h₂ hQ => ?_
        · rcases hM : matched with _ | mrec
          · rw [eval_caseOpt_none (hFind3.trans hM)]; simp only [Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, liftFSMultiBucket_eq, Comp.eval,
              fsaeadMultiBucketIface, liftFSMultiBucketRaw, injectQuery, StateT.run_lift,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; rfl
          · rw [eval_caseOpt_some (hFind3.trans hM)]; simp only [Option.isSome_some,
              ↓reduceIte, liftFSMultiBucket_eq, Comp.eval, fsaeadMultiBucketIface,
              liftFSMultiBucketRaw, deliverQuery, StateT.run_lift,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; rfl
        · have hh2 : h₁ = h₂ := by split_ifs at hQ <;> exact mem_support_lift_snd hQ
          obtain rfl := hh2
          rcases res with _ | (_ | ⟨msgIdx, mo'⟩)
          · dsimp only [Option.map]; rw [eval_caseOpt_none rfl, eval_ret]
            simp [ρ₃, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
          · dsimp only [Option.map, fsHdrRrEnc]
            rw [eval_caseOpt_some rfl, eval_caseSum_inl rfl, eval_ret]
            simp [ρ₃, StateT.run_pure, Prod.map, Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
          · dsimp only [Option.map, fsHdrRrEnc]
            rw [eval_caseOpt_some rfl, eval_caseSum_inr rfl, eval_ite]
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            set bk₁ := (h₁.book sIdx).getD {}
            have hBkL₁ : bk₁.fsTrans.length ≤ L := by
              dsimp only [bk₁]
              rcases hbk₁ : h₁.book sIdx with _ | b
              · simp
              · simpa using hHB₁ sIdx b hbk₁
            set ρ₄ := Env.cons (t := .prod .nat (.opt (.base CKASort.msg))) (msgIdx, mo')
              (Env.cons (t := fsHdrRrTy KC Γ CCoins T I KR RSt K SS RS M E) (.inr (msgIdx, mo'))
                (Env.cons (t := .opt (fsHdrRrTy KC Γ CCoins T I KR RSt K SS RS M E))
                  (some (.inr (msgIdx, mo'))) ρ₃))
            set bk4E := mbHsGetBookAt (O := OO) (.snd .v3) .v4
            have hBk4_1 : bk4E.eval ρ₄ = (bk₁.sCorr, bk₁.fsCount, bk₁.fsTrans) :=
              mbHsGetBookAt_eval (O' := OO) (.snd .v3) .v4 ρ₄ h₁ rfl
            set find4E := cka! fsTransFindBucketE L (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
              (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))
            have hFind4 : find4E.eval ρ₄ = matched :=
              cka! fsTransFind_at hOps.heqT hOps.heqE L sIdx h hdr e (.fst .v5) .v4
                (.fst (.snd (.snd (.snd (.snd .v5)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))) ρ₄ rfl rfl rfl rfl hBkL
            rw [show (Expr.and (.bool la) (.caseOpt find4E
                (.and (.not (.fst bk4E)) (.lt (.fst (.snd bk4E)) (.fst .v0))) (.bool false))).eval ρ₄ =
                (((la && matched.isNone) && !bk₁.sCorr) && decide (bk₁.fsCount < msgIdx)) by
              rw [and_eval]; simp only [Expr.eval, hFind4, hBk4_1]
              rcases matched with _ | mrec <;> cases la <;> cases bk₁.sCorr <;> rfl]
            by_cases hLf : (((la && matched.isNone) && !bk₁.sCorr) && decide (bk₁.fsCount < msgIdx)) = true
            · simp only [hLf, ↓reduceIte, eval_ret, pair_eval, StateT.run_bind, StateT.run_modify,
                StateT.run_pure, pure_bind, map_pure, Prod.map]
              simp [mbHsSetLfWin, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
                fsMultiBucketHsEnc, ρ₄, ρ₃, Expr.eval, Expr.v3]
            · simp only [hLf, Bool.false_eq_true, ↓reduceIte, eval_ret, pair_eval,
                StateT.run_bind, StateT.run_modify, pure_bind]
              have hDrop : (Expr.caseOpt (O := OO) find4E (.fst .v0) (.fst .v0)).eval ρ₄ =
                  (matched.map (·.1)).getD msgIdx := by
                simp only [Expr.eval, hFind4]; rcases matched with _ | mrec <;> rfl
              have hTrEq : (Expr.snd (.snd bk4E)).eval ρ₄ = bk₁.fsTrans := by simp [snd_eval, hBk4_1]
              have hFlt : (cka! fsTransFilterBucketE L (.snd (.snd bk4E))
                  (.caseOpt find4E (.fst .v0) (.fst .v0))).eval ρ₄ =
                  bk₁.fsTrans.filter (·.1 != (matched.map (·.1)).getD msgIdx) := by
                change (fsTransFilterE L _ _).eval ρ₄ = _
                rw [fsTransFilterE_eval L _ _ ρ₄ (hTrEq ▸ hBkL₁), hTrEq, hDrop]
              have hH4 := mbHsSetBookAt_eval (O' := OO) (.snd .v3) .v4
                (.pair (.fst bk4E) (.pair (.fst (.snd bk4E))
                  (cka! fsTransFilterBucketE L (.snd (.snd bk4E))
                    (.caseOpt find4E (.fst .v0) (.fst .v0))))) ρ₄ h₁ rfl
                (sc := bk₁.sCorr) (cnt := bk₁.fsCount)
                (tr := bk₁.fsTrans.filter (·.1 != (matched.map (·.1)).getD msgIdx))
                (by simp [pair_eval, fst_eval, snd_eval, hBk4_1, hFlt])
              have hOut :
                  (Expr.caseOpt (O := OO) (.snd .v0)
                    (Expr.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5)))))) .none
                      (.some (.some (.pair (Expr.inr (O := OO) (t := .base CKASort.rs) .v5)
                        (.pair (.fst .v1) (cRecMsg .v0))))))
                    (.some (.some (.pair (Expr.inr (O := OO) (t := .base CKASort.rs) .v5)
                      (.pair (.fst .v1) .v0))))).eval ρ₄ =
                  (match mo', rec_ with
                    | some m, _ => some (some ((.inr sIdx : RS ⊕ ℕ), msgIdx, m))
                    | none, some r => some (some ((.inr sIdx : RS ⊕ ℕ), msgIdx, r.msg))
                    | none, none => none) := by
                rcases mo' with _ | m
                · rcases rec_ with _ | r <;>
                    simp [Expr.v5, ρ₄, ρ₃, ρ₂, ρ₁, cRecMsg, cRecEnc, Expr.eval, Expr.v0, Expr.v1,
                      Env.get_cons_zero, Env.get_cons_succ]
                · simp [Expr.v5, ρ₄, ρ₃, ρ₂, Expr.eval, Expr.v0, Expr.v1,
                    Env.get_cons_zero, Env.get_cons_succ]
              rw [hOut, hH4]
              rcases mo' with _ | m
              · rcases rec_ with _ | r <;> rfl
              · rfl

private theorem fsMultiBucketAuthRevealC_eval
    {Γ'} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' mVpTy) (ρ : Env Γ')
    (h : MBSt) (ctx : MBCtx) (P : Party) (vp : MBVP)
    (hh : hE.eval ρ = hsMBEnc h) (hctx : ctxE.eval ρ = cGsEnc vpMEnc ctx)
    (hvp : vpE.eval ρ = vpMEnc vp) :
    (ckas! fsMultiBucketAuthRevealC L gMain la tL hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) hsMBEnc <$> ((mbHk).reveal ctx P vp).run h := by
  unfold fsMultiBucketAuthRevealC hooksFSMultiBucketAuth; dsimp only; set tH := healEpoch tL
  rw [eval_bind_ret, show (Expr.pair hE (.pair ctxE vpE)).eval ρ =
      (hsMBEnc h, cGsEnc vpMEnc ctx, vpMEnc vp) by simp [Expr.eval, hh, hctx, hvp], eval_ite]
  set ρ₁ := Env.cons (t := .prod mbHsTy (.prod (cGsTy mVpTy) mVpTy))
    (hsMBEnc h, cGsEnc vpMEnc ctx, vpMEnc vp) ρ
  rw [show (Expr.and (.not (.bool gMain))
      (orE (.not (.lt (vpTcurNat (.snd (.snd (Expr.v0 (O := OO))))) (.nat tH)))
        (.not (.lt (maxN (.fst (cGsEpoch (.fst (.snd .v0)))) (.snd (cGsEpoch (.fst (.snd .v0)))))
          (.nat tH))))).eval ρ₁ =
      (!gMain && (!(decide (vp.tcur < tH)) ||
        !(decide (max (ctx.epoch Party.A) (ctx.epoch Party.B) < tH)))) by
    rw [and_eval, not_eval, orE_eval, not_eval, not_eval]
    have hMax : (maxN (.fst (cGsEpoch (.fst (.snd (Expr.v0 (O := OO))))))
        (.snd (cGsEpoch (.fst (.snd .v0))))).eval ρ₁ =
        max (ctx.epoch Party.A) (ctx.epoch Party.B) := by
      unfold maxN leN; rw [letE_eval, pair_eval, ite_eval, not_eval]
      change (if (!decide (ctx.epoch Party.B < ctx.epoch Party.A)) = true then
          ctx.epoch Party.B else ctx.epoch Party.A) = _
      by_cases hlt : ctx.epoch Party.B < ctx.epoch Party.A <;> simp [hlt] <;> omega
    simp [Expr.eval, hMax]; rfl]
  by_cases hg : (!gMain && (!(decide (vp.tcur < tH)) ||
      !(decide (max (ctx.epoch Party.A) (ctx.epoch Party.B) < tH)))) = true
  · simp only [hg, ↓reduceIte, eval_ret, StateT.run_pure, map_pure, Prod.map]; rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    refine comp_bind_hm_pair_congr ?_ fun vS? h₁ _ => ?_
    · have hvS : (vpVS (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = vp.vS := rfl
      rcases hvS' : vp.vS with _ | (ss | sIdx)
      · rw [eval_caseOpt_none (hvS.trans hvS'), eval_ret]; simp [StateT.run_pure, Prod.map, Expr.eval, Expr.v0, ρ₁]
      · rw [eval_caseOpt_some (hvS.trans hvS'), eval_caseSum_inl rfl, eval_ret]
        simp [StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v2, ρ₁]
      · rw [eval_caseOpt_some (hvS.trans hvS'), eval_caseSum_inr rfl, eval_bind]; dsimp only
        rw [liftFSMultiBucket_eq]
        rw [show (@Comp.query _ _ _ OO IIM _ FSHdrTag.cs (.pair .v0 .unit)).eval _ =
            liftFSMultiBucketRaw sIdx (corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
              (AssocData := Header T) (Message := M) (Ciphertext := E)) by
          simp [Comp.eval, fsaeadMultiBucketIface, liftFSMultiBucketRaw, corruptSenderQuery,
            Expr.eval, Expr.v0]]
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun cs? => ?_
        rcases cs? with _ | ss'
        · rw [eval_caseOpt_none rfl, eval_ret]; simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v3]
        · rw [eval_caseOpt_some rfl, eval_ret, pair_eval]
          set ρc := Env.cons (t := .base CKASort.ss) ss'
            (Env.cons (t := .opt (.base CKASort.ss)) (some ss')
              (Env.cons (t := .nat) sIdx (Env.cons (t := .sum (.base CKASort.ss) .nat) (.inr sIdx) ρ₁)))
          have hBk := mbHsGetBookAt_eval (O' := OO) (.fst .v4) .v2 ρc h rfl
          have hSet := mbHsSetBookAt_eval (O' := OO) (.fst .v4) .v2
            (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v4) .v2))) ρc h rfl
            (sc := true) (cnt := ((h.book sIdx).getD {}).fsCount)
            (tr := ((h.book sIdx).getD {}).fsTrans) (by rw [pair_eval, snd_eval, hBk]; rfl)
          rw [hSet]; simp [ρc, StateT.run_modify, Prod.map, Expr.eval, Expr.v0, Expr.v2]
    · rcases vS? with _ | ssReal
      · rw [eval_caseOpt_none rfl, eval_ret]; simp [StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
      · rw [eval_caseOpt_some rfl, eval_bind,
          show (ckas! rangeListBucketC L).eval _ = pure (List.range L).reverse from
            rangeListC_eval (O' := OO) (I' := IIM) L _, pure_bind, eval_ite]
        set ρ₂ := Env.cons (t := .opt (.base CKASort.ss)) ssReal
          (Env.cons (t := .prod (.opt (.opt (.base CKASort.ss))) mbHsTy) (some ssReal, hsMBEnc h₁) ρ₁)
        set ρ₃ := Env.cons (t := .list .nat) (List.range L).reverse ρ₂
        have hVR : (vpVR (.snd (.snd (Expr.v3 (O := OO))))).eval ρ₃ = vp.vR := rfl
        have hAny := cka! anyExtMultiBucketVRE_eval L (vpVR (.snd (.snd .v3))) .v0 ρ₃ rfl
        dsimp only; rw [hVR] at hAny; rw [hAny]
        split_ifs
        · rw [eval_ret, StateT.run_pure, map_pure]; rfl
        · rename_i h1 h2
          exact absurd (by convert h1 using 2; funext t; rcases vp.vR t with _ | (_ | _) <;> rfl) h2
        · rename_i h1 h2
          exact absurd (by convert h2 using 2; funext t; rcases vp.vR t with _ | (_ | _) <;> rfl) h1
        · rw [eval_ret, pair_eval, some_eval, StateT.run_pure, map_pure]
          have hUnlift := cka! unliftMultiBucketVRE_eval L (vpVR (.snd (.snd .v3))) .v0 ρ₃ rfl
          have hReal := realPartyE_eval (O' := OO)
            (.snd (.snd .v3)) (vpΓ (.snd (.snd .v3))) (vpRoot (.snd (.snd .v3))) .v1
            (unliftMultiBucketVRE L (vpVR (.snd (.snd .v3))) .v0) ρ₃ vp rfl
          rw [hReal, hUnlift, hVR]
          refine congrArg (fun f =>
            pure (some (ckaPsEnc (realParty vp vp.γ vp.root ssReal f)), hsMBEnc h₁)) ?_
          funext t; rcases vp.vR t with _ | (_ | _) <;> rfl

/-- Hook-level `HooksCAgrees` bundle for `hooksFSMultiBucketAuthC` against shallow
`hooksFSMultiBucketAuth`. -/
public theorem hooksFSMultiBucketAuthC_agrees :
    HooksCAgrees hsMBEnc (FSMultiBucketHBounded L) (HBoundedPost := FSMultiBucketHBoundedPost L)
      (VROk := fun _ => True)
      (ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) mbHk where
  hBounded_post _ h := h.2.2
  startSend_eval hE ctxE pE tE γE σE rE ρ h ctx P hHB hh hctx _ :=
    fsMultiBucketAuthStartSendC_eval cka prng fs L B Δcka qep gMain tL par la hOps
      hE ctxE pE tE γE σE rE ρ h ctx P hHB hh hctx
  startSend_bounded ctx P t γ σ r h hHB res hmem := by
    have hB := hooksFSMultiBucketAuth_startSend_preserve L cka prng fs Δcka qep gMain tL par la
      ctx P t γ σ r h res hmem
    unfold FSMultiBucketHBoundedPost; rw [hB.2.2]; exact hHB.2.2
  startRecv_eval hE ctxE pE tE γE σE tnE ρ h ctx P hHB hh hctx _ :=
    fsMultiBucketAuthStartRecvC_eval cka prng fs L B Δcka qep gMain tL par la hOps
      hE ctxE pE tE γE σE tnE ρ h ctx P hHB hh hctx
  startRecv_bounded ctx P t γ σ Tn h hHB res hmem := by
    have hB := hooksFSMultiBucketAuth_startRecv_preserve L cka prng fs Δcka qep gMain tL par la
      ctx P t γ σ Tn h res hmem
    unfold FSMultiBucketHBoundedPost; rw [hB.2.2]; exact hHB.2.2
  startRecv_vrOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  fsSend_eval hE ctxE pE tE ssE hdrE mE pairE ρ h ctx P _ hh hctx hp :=
    fsMultiBucketAuthFsSendC_eval cka prng fs L B Δcka qep gMain tL par la hOps
      hE ctxE pE tE ssE hdrE mE pairE ρ h ctx P hh hctx hp
  fsRecv_eval hE ctxE pE tE rsE hdrE eE recE ρ h ctx P rec_ hHB _ hh hctx _ hrec :=
    fsMultiBucketAuthFsRecvC_eval cka prng fs L B Δcka qep gMain tL par la hOps
      hE ctxE pE tE rsE hdrE eE recE ρ h ctx P rec_ hHB hh hctx hrec
  fsRecv_bounded ctx P t0 rsv hdr e rec_ h hHB res hmem := by
    have hB := hooksFSMultiBucketAuth_fsRecv_preserve L cka prng fs Δcka qep gMain tL par la
      ctx P t0 rsv hdr e rec_ h res hmem
    intro idx bk' hbk'
    rcases hB.2.2 idx bk' hbk' with ⟨bk₀, hbk₀, hle⟩ | hle
    · have := hHB idx bk₀ hbk₀; omega
    · omega
  commit_eval hE ctxE pE oldE newE ρ h ctx P old new _ hh _ _ _ hnew := by
    simp [hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC, hooksFSMultiBucketAuth,
      StateT.run_pure, Prod.map, hh, hnew, Expr.eval]
  reveal_eval hE ctxE pE vpE ρ h ctx P vp _ hh hctx _ hvp :=
    fsMultiBucketAuthRevealC_eval cka prng fs L B Δcka qep gMain tL par la hOps
      hE ctxE pE vpE ρ h ctx P vp hh hctx hvp

end HookMethods

end BucketHookEval

end Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooks
