/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds2 -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.Notation

/-!
# Stage-2 Multi-Session FS-AEAD Reductions & Bounds for Shifted `DeliverForge` (`B1` & `B2`, `[B7]`)

Defines `redFSAuthDFShiftedPaperMultiGenProg`, `redFSAuthDFShiftedPaperMultiProg`, and
`redFSAuthDFShiftedDir2PaperMultiProg` over `fsaeadMultiHeaderAdIface`, together with query bounds
and evaluation bridges.-/

public section

set_option autoImplicit false

open CryptoGames (AEADScheme CKAScheme FSAEADScheme PRFPRNG)
open CryptoGames.CKA (ckaSMQDF)
open CryptoGames.PRFPRNG (prngOps prngSMCodecDF prngSig)
open CryptoGames.SM.Construction (
  FSMultiSpec FSMultiState Header Mode PartyState finishFSMultiE fsClamp fsHdrDecWt fsMultiEsTy
  fsaeadMultiHeaderAdIface hooksFSMulti hooksFSMultiC initFSMultiEStateC initFSMultiRaw)
open CryptoGames.SM.Engine (
  EState TComp VP authOut challEC commitEC corrECShiftedPaper deliverEC deliverForgeEC
  deliverForgeECB1 deliverForgeECGen implECDFShiftedPaperGen implECShiftedPaperGen injectEC
  injectECB1 injectECGen modeCfgEC transmitEC vRecvC vRecvStep1C vSendC vSendStep1C)
open ReductionDsl (CostedReduction Expr handlerImpl)

namespace Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2Aux

open OracleSpec OracleComp
open scoped Computational.Proofs.ReductionDsl.Notation

section HooksFSMultiCDFShiftedPaper

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

section ClampEvalHelpers

set_option linter.unusedSectionVars false
variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]
open _root_.CryptoGames.SM (Config Pos Record)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiEngineInv FSMultiHBounded FSVROkMultiStep
  epMgmt_st_eq fsMultiHsEnc fsMultiVpEnc hooksFSMultiC_agrees hooksFSMultiL
  hooksFSMulti_vrInv_fromAEADPRG liftFSMulti lookupMultiF mkParties realParty regSessMulti
  regSessOptMulti rootFSMulti vRecv_fsClamp_multi_eq)
open _root_.CryptoGames.SM.Construction.DeliverForge (afterCorrShifted corrEShiftedPaper deliverForgeE
  deliverForgeEB1 implEDFShiftedPaperGen injectEB1 trivB1)
open _root_.CryptoGames.SM.Engine (HM Policy SMEngineInv SMVRInv abortE challE challE_inv coinsE commitE
  corrEShiftedPaper_inv deliverE deliverE_inv deliverForgeEB1_inv deliverForgeEGen
  deliverForgeEGen_inv deliverForgeE_inv esEnc eval_bind eval_ret
  implEDFShiftedPaper_b_eq implEDFShiftedPaper_inv implEDFShiftedPaper_vrInv injectEB1_inv
  injectE injectEGen injectEGen_inv injectE_inv liftH modeCfgEC_agrees rdecDF_implECDFShiftedPaper_eval
  run_liftH_bind transmitE transmitE_inv vRecv vRecvStep1 vRecv_eq_bind
  vSend vSendStep1 vSend_eq_bind vpTblEnc)

private theorem implEDFShiftedPaperGen_withReveal_eq
    {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ' T' Sig' SS' RS' M' CCoins' E' HS' Γv' Sv' SSv' RSv' : Type}
    [DecidableEq T'] [DecidableEq M'] [DecidableEq E'] [Inhabited E']
    (b1 : Bool) (l : ℕ)
    (hk : CryptoGames.SM.Engine.Hooks tspec HS' Γ' T' Sig' SS' RS' M' E' CCoins' Γv' Sv' SSv' RSv')
    (rev' : CryptoGames.SM.Engine.Ctx Γv' T' Sv' SSv' RSv' M' E' → CryptoGames.Party →
      VP Γv' T' Sv' SSv' RSv' → HM tspec HS' (Option (PartyState Γ' T' Sig' SS' RS')))
    (Δ qep maxSkip tStar : ℕ) (cfg : Config M') (π : Policy)
    (es : EState (VP Γv' T' Sv' SSv' RSv') M' (Header T' × E') HS')
    (q : (CryptoGames.SM.specDF (PartyState Γ' T' Sig' SS' RS') M' CCoins' (Header T' × E')).Domain)
    (hRev : ∀ P, (corrEShiftedPaper l { hk with reveal := rev' } π P).run es =
      (corrEShiftedPaper l hk π P).run es) :
    (implEDFShiftedPaperGen b1 l { hk with reveal := rev' } Δ qep maxSkip tStar cfg π (.inr q)).run es =
      (implEDFShiftedPaperGen b1 l hk Δ qep maxSkip tStar cfg π (.inr q)).run es := by
  rcases q with (((((arg | arg) | arg) | arg) | P) | arg)
  · rfl
  · rfl
  · rfl
  · cases b1 <;> rfl
  · exact hRev P
  · cases b1 <;> rfl

private theorem implEDFShiftedPaper_hooksFSMultiL_eq (b1 : Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (L l Δ qep maxSkip tStar : ℕ) (cfg : Config M) (π : Policy) (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))
    (q : (CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hVR : ∀ P t, L ≤ t → (es.g.st P).vR t = none) :
    (implEDFShiftedPaperGen b1 l (hooksFSMultiL cka prng fs L Δcka mo gMain la) Δ qep maxSkip tStar cfg π
      (.inr q)).run es =
      (implEDFShiftedPaperGen b1 l (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep maxSkip tStar cfg π
        (.inr q)).run es := by
  refine implEDFShiftedPaperGen_withReveal_eq b1 l (hooksFSMulti cka prng fs Δcka mo gMain la)
    (hooksFSMultiL cka prng fs L Δcka mo gMain la).reveal
    Δ qep maxSkip tStar cfg π es q fun P => ?_
  unfold corrEShiftedPaper
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> try rfl
  simp only [run_liftH_bind]
  congr 1
  unfold hooksFSMultiL hooksFSMulti
  dsimp only
  rcases (es.g.st P).vS with _ | (ss | sIdx)
  · simp only [pure_bind]
    split_ifs
    · rfl
    · simp only [StateT.run_pure]
      exact congrArg (fun f => pure (some (realParty (es.g.st P) (es.g.st P).γ (es.g.st P).root none f),
        es.h)) (by funext t; by_cases ht : t < L <;> simp [ht, Nat.le_of_not_lt, hVR])
  · simp only [pure_bind]
    split_ifs
    · rfl
    · simp only [StateT.run_pure]
      exact congrArg (fun f => pure (some (realParty (es.g.st P) (es.g.st P).γ (es.g.st P).root (some ss) f),
        es.h)) (by funext t; by_cases ht : t < L <;> simp [ht, Nat.le_of_not_lt, hVR])
  · by_cases hla : la = true
    · simp [hla]
    · simp only [hla, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      refine bind_congr fun ⟨ans, s₁⟩ => ?_
      rcases ans with _ | ss
      · rfl
      simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      split_ifs
      · rfl
      · simp only [StateT.run_pure]
        exact congrArg (fun f => pure (some (realParty (es.g.st P) (es.g.st P).γ (es.g.st P).root (some ss) f),
          _)) (by funext t; by_cases ht : t < L <;> simp [ht, Nat.le_of_not_lt, hVR])

private def bookTransLen {T' E' : Type} (book : ℕ → Option (FSMultiBook T' E')) (sIdx : ℕ) : ℕ :=
  match book sIdx with | some bk => bk.fsTrans.length | none => 0

private def HStep (dt ds db : ℕ) (h h' : FSMultiState T RSt K I E) : Prop :=
  h'.table.length ≤ h.table.length + dt ∧ h'.sessions.length ≤ h.sessions.length + ds ∧
  ∀ sIdx', bookTransLen h'.book sIdx' ≤ bookTransLen h.book sIdx' + db

private theorem HStep.refl {dt ds db : ℕ} {h : FSMultiState T RSt K I E} : HStep dt ds db h h :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _⟩

private theorem HStep.mono {dt₁ ds₁ db₁ dt₂ ds₂ db₂ : ℕ} {h h' : FSMultiState T RSt K I E}
    (hS : HStep dt₁ ds₁ db₁ h h') (ht : dt₁ ≤ dt₂) (hs : ds₁ ≤ ds₂) (hb : db₁ ≤ db₂) :
    HStep dt₂ ds₂ db₂ h h' :=
  ⟨by have := hS.1; omega, by have := hS.2.1; omega, fun j => by have := hS.2.2 j; omega⟩

private theorem HStep.trans {dt₁ ds₁ db₁ dt₂ ds₂ db₂ : ℕ} {h h₁ h₂ : FSMultiState T RSt K I E}
    (h1 : HStep dt₁ ds₁ db₁ h h₁) (h2 : HStep dt₂ ds₂ db₂ h₁ h₂) :
    HStep (dt₁ + dt₂) (ds₁ + ds₂) (db₁ + db₂) h h₂ :=
  ⟨by have := h1.1; have := h2.1; omega, by have := h1.2.1; have := h2.2.1; omega,
   fun j => by have := h1.2.2 j; have := h2.2.2 j; omega⟩

private theorem bookTransLen_update {T' E' : Type} (book : ℕ → Option (FSMultiBook T' E'))
    (sIdx sIdx' d : ℕ) (bk : FSMultiBook T' E') (hbk : bk.fsTrans.length ≤ bookTransLen book sIdx + d) :
    bookTransLen (Function.update book sIdx (some bk)) sIdx' ≤ bookTransLen book sIdx' + d := by
  by_cases h : sIdx' = sIdx
  · subst h
    simpa [bookTransLen] using hbk
  · simp only [bookTransLen, Function.update_of_ne h]
    omega

private theorem bookTransLen_getD {T' E' : Type} (book : ℕ → Option (FSMultiBook T' E')) (sIdx : ℕ) :
    ((book sIdx).getD {}).fsTrans.length = bookTransLen book sIdx := by
  cases hbk : book sIdx <;> simp [bookTransLen, hbk]

private theorem lookupMultiF_preserve (Ik : I) (h : FSMultiState T RSt K I E) :
    ∀ res ∈ support ((lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run h), HStep 1 0 0 h res.2 := by
  intro res hmem
  unfold lookupMultiF at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hlk : h.table.lookup Ik with
  | some _ =>
    simp only [hlk, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact HStep.refl
  | none =>
    simp only [hlk, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
      bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, rfl⟩ := hmem
    exact ⟨le_rfl, le_rfl, fun _ => le_rfl⟩

private theorem regSessMulti_preserve (Ik : I) (h : FSMultiState T RSt K I E) :
    ∀ res ∈ support ((regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run h), HStep 0 1 0 h res.2 := by
  intro res hmem
  unfold regSessMulti at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact HStep.refl
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨le_rfl, by simp, fun _ => le_rfl⟩

private theorem regSessOptMulti_preserve (sid : Option I) (h : FSMultiState T RSt K I E) :
    ∀ res ∈ support ((regSessOptMulti (SS := SS) (RS := RS) (M := M) sid).run h), HStep 0 1 0 h res.2 := by
  intro res hmem
  rcases sid with _ | Ik
  · simp only [regSessOptMulti, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact HStep.refl
  · simp only [regSessOptMulti, StateT.run_map, support_map, Set.mem_image] at hmem
    obtain ⟨⟨idx, h'⟩, hmem', rfl⟩ := hmem
    exact regSessMulti_preserve Ik h (idx, h') hmem'

private theorem rootFSMulti_preserve (prng : PRFPRNG KR RSt I K) (mo : Mode) (t : ℕ) (Ik : I)
    (σ : RSt) (h : FSMultiState T RSt K I E) :
    ∀ res ∈ support ((rootFSMulti (SS := SS) (RS := RS) (M := M) prng mo t Ik σ).run h), HStep 1 0 0 h res.2 := by
  intro res hmem
  unfold rootFSMulti at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact HStep.refl
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem; obtain ⟨_, _, _, _,
        rfl⟩ := hmem; exact HStep.refl
  · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨k, h₁⟩, hlk, hmem⟩ := hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact lookupMultiF_preserve Ik h (k, h₁) hlk
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem; obtain ⟨_, _, rfl⟩ := hmem; exact HStep.refl
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact HStep.refl

private theorem fsMultiStartSend_preserve (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (t : ℕ) (γ : Γ) (σ : RSt) (r : Option CCoins)
    (h : FSMultiState T RSt K I E) : ∀ ctx P res,
      res ∈ support (((hooksFSMulti cka prng fs Δcka mo gMain la).startSend ctx P t γ σ r).run h) →
      HStep 1 1 0 h res.2 := by
  intro ctx P res hmem
  dsimp only [hooksFSMulti] at hmem
  have hTail : ∀ coins : CCoins, res ∈ support (((do
        let (σ', k, sid) ← rootFSMulti prng mo t (cka.send γ coins).2.2 σ
        let optIdx ← regSessOptMulti sid
        modify fun s : FSMultiState T RSt K I E =>
          { s with cache := Function.update s.cache t (some ((cka.send γ coins).2.1, σ', k, optIdx)) }
        return some ((cka.send γ coins).1, (cka.send γ coins).2.1, σ', match optIdx with | none => .inl (fs.initSender k) | some sIdx => .inr sIdx)) :
        HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h) → HStep 1 1 0 h res.2 := by
    intro coins hmemC
    rw [StateT.run_bind, mem_support_bind_iff] at hmemC
    obtain ⟨⟨⟨σ', k, sid⟩, h₁⟩, hrt, hmemC⟩ := hmemC
    rw [StateT.run_bind, mem_support_bind_iff] at hmemC
    obtain ⟨⟨optIdx, h₂⟩, hreg, hmemC⟩ := hmemC
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hmemC
    subst hmemC
    exact (rootFSMulti_preserve (SS := SS) (RS := RS) (M := M) prng mo t (cka.send γ coins).2.2 σ h _ hrt).trans
      (regSessOptMulti_preserve (SS := SS) (RS := RS) (M := M) sid h₁ _ hreg)
  rcases r with _ | c
  · dsimp only at hmem
    rw [StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨coins, h₀⟩, hCoins, hmem⟩ := hmem
    simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hCoins
    obtain ⟨_, _, _, rfl⟩ := hCoins
    exact hTail coins hmem
  · dsimp only at hmem
    rw [StateT.run_bind, StateT.run_pure, pure_bind] at hmem
    exact hTail c hmem

private theorem fsMultiStartRecv_preserve (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (t : ℕ) (γ : Γ) (σ : RSt) (Tn : T)
    (h : FSMultiState T RSt K I E) : ∀ ctx P res,
      res ∈ support (((hooksFSMulti cka prng fs Δcka mo gMain la).startRecv ctx P t γ σ Tn).run h) →
      HStep 1 1 0 h res.2 := by
  intro ctx P res hmem
  dsimp only [hooksFSMulti] at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  dsimp only at hmem
  have hNone : res ∈ support (((if gMain then pure (some none)
        else if mo.auth && decide (t = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
          else do
            let kk := cka.receive γ Tn
            let _ ← lookupMultiF kk.2
            let sIdx ← regSessMulti kk.2
            pure (some (some (kk.1, (prng.up σ kk.2).1, (.inr sIdx : RS ⊕ ℕ))))
        else pure (some none) :
        HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h)) → HStep 1 1 0 h res.2 := by
    intro hmemN
    split_ifs at hmemN
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemN
      subst hmemN
      exact HStep.refl
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemN
      subst hmemN
      exact HStep.refl
    · rw [StateT.run_bind, mem_support_bind_iff] at hmemN
      obtain ⟨⟨k', h₁⟩, hlk, hmemN⟩ := hmemN
      rw [StateT.run_bind, mem_support_bind_iff] at hmemN
      obtain ⟨⟨sIdx, h₂⟩, hreg, hmemN⟩ := hmemN
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemN
      subst hmemN
      exact (lookupMultiF_preserve (SS := SS) (RS := RS) (M := M) (cka.receive γ Tn).2 h _ hlk).trans
        (regSessMulti_preserve (SS := SS) (RS := RS) (M := M) (cka.receive γ Tn).2 h₁ _ hreg)
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemN
      subst hmemN
      exact HStep.refl
  rcases hca : h.cache t with _ | ⟨Tc, σc, k, optIdx⟩
  · rw [hca] at hmem
    exact hNone hmem
  · rw [hca] at hmem
    dsimp only at hmem
    by_cases hEq : Tc = Tn
    · simp only [hEq, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      exact HStep.refl
    · simp only [hEq, ↓reduceIte] at hmem
      exact hNone hmem

private theorem fsMultiFsSend_preserve (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (t : ℕ) (ssv : SS ⊕ ℕ)
    (hdr : Header T) (m : M) (pair : Option (M × M)) (h : FSMultiState T RSt K I E) : ∀ ctx P res,
      res ∈ support (((hooksFSMulti cka prng fs Δcka mo gMain la).fsSend ctx P t ssv hdr m pair).run h) →
      HStep 0 0 1 h res.2 := by
  intro ctx P res hmem
  dsimp only [hooksFSMulti] at hmem
  rcases ssv with ss | sIdx
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact HStep.refl
  · rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    dsimp only at hmem
    have hRest : ∀ (ok : Bool) (h₁ : FSMultiState T RSt K I E), HStep 0 0 0 h h₁ →
        res ∈ support (((do
          let ok' ← pure ok
          if !ok' then return none
          let e? ← match pair with
            | some (m₀, m₁) =>
              liftFSMulti sIdx (CryptoGames.FSAEAD.challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
            | none =>
              liftFSMulti sIdx (CryptoGames.FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
          match e? with
          | none => return none
          | some e =>
            modify fun s : FSMultiState T RSt K I E =>
              let b := (s.book sIdx).getD {}
              let cnt' := b.fsCount + 1
              { s with book := Function.update s.book sIdx (some { b with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b.fsTrans }) }
            return some ((.inr sIdx : SS ⊕ ℕ), e) :
          HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h₁)) → HStep 0 0 1 h res.2 := by
      intro ok h₁ h1 hmem2
      rw [StateT.run_bind, StateT.run_pure, pure_bind] at hmem2
      dsimp only at hmem2
      cases ok
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
        subst hmem2
        exact h1.mono le_rfl le_rfl (Nat.zero_le 1)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem2
        rcases pair with _ | ⟨m₀, m₁⟩ <;>
        · simp only [liftFSMulti, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
            mem_support_bind_iff] at hmem2
          obtain ⟨e?, _, hmem2⟩ := hmem2
          rcases e? with _ | e
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
            subst hmem2
            exact h1.mono le_rfl le_rfl (Nat.zero_le 1)
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hmem2
            subst hmem2
            refine h1.trans (dt₂ := 0) (ds₂ := 0) (db₂ := 1) ⟨le_rfl, le_rfl, fun j => ?_⟩
            by_cases hj : j = sIdx
            · subst hj
              simp only [bookTransLen, Function.update_self, List.length_cons, bookTransLen_getD]
              exact le_rfl
            · simp only [bookTransLen, Function.update_of_ne hj]
              omega
    by_cases hc : (!ctx.safeCh (2 + Δcka) P && !((h.book sIdx).getD {}).sCorr) = true
    · simp only [hc, ↓reduceIte] at hmem
      by_cases hla : la = true
      · simp only [hla, ↓reduceIte] at hmem
        exact hRest false h HStep.refl hmem
      · simp only [hla, Bool.false_eq_true, ↓reduceIte, liftFSMulti, StateT.run_bind,
          StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
        obtain ⟨ans, _, hmem⟩ := hmem
        rcases ans with _ | _
        · exact hRest false h HStep.refl hmem
        · rw [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
          exact hRest true
            { h with book := Function.update h.book sIdx (some { (h.book sIdx).getD {} with sCorr := true }) } ⟨le_rfl,
            le_rfl, fun j => bookTransLen_update h.book sIdx j 0 _ (by rw [bookTransLen_getD, Nat.add_zero])⟩ hmem
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem
      exact hRest true h HStep.refl hmem

private theorem fsMultiFsRecv_preserve (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (t : ℕ) (rsv : RS ⊕ ℕ)
    (hdr : Header T) (e : E) (rec : Option (Record M (Header T × E))) (h : FSMultiState T RSt K I E) :
    ∀ ctx P res,
      res ∈ support (((hooksFSMulti cka prng fs Δcka mo gMain la).fsRecv ctx P t rsv hdr e rec).run h) →
      HStep 0 0 0 h res.2 := by
  intro ctx P res hmem
  dsimp only [hooksFSMulti] at hmem
  rcases rsv with rs | sIdx
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact HStep.refl
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    set bk : FSMultiBook T E := (h.book sIdx).getD {}
    set matched : Option (ℕ × Header T × E) := bk.fsTrans.find? (fun x => x.2 == (hdr, e))
    have hAfterOk : ∀ (la' ok : Bool) (h₁ : FSMultiState T RSt K I E), HStep 0 0 0 h h₁ →
        res ∈ support (((do
          if !ok then return none
          let qres ← if matched.isSome then
              liftFSMulti sIdx (CryptoGames.FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
            else liftFSMulti sIdx (CryptoGames.FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
          match qres with
          | none => return none
          | some .rejected => return some none
          | some (.accepted i mo') =>
            let s1 ← get
            let bk1 := (s1.book sIdx).getD {}
            if la' && matched.isNone && (!bk1.sCorr) && bk1.fsCount < i then
              modify fun s : FSMultiState T RSt K I E => { s with lfWin := true }; return none
            else
              let drop := (matched.map (·.1)).getD i
              modify fun s : FSMultiState T RSt K I E =>
                let b := (s.book sIdx).getD {}
                { s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
              match mo', rec with
              | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), i, m))
              | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg))
              | none, none => return none :
          HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h₁)) → HStep 0 0 0 h res.2 := by
      intro la' ok h₁ h1 hmem₁
      cases ok
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem₁
        subst hmem₁
        exact h1
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem₁
        have hSplit : ∃ qres : Option (CryptoGames.FSAEAD.ReceiveResult M), res ∈ support (((match qres with
              | none => pure none | some .rejected => pure (some none)
              | some (.accepted i mo') => do
                let s1 ← get
                let bk1 := (s1.book sIdx).getD {}
                if la' && matched.isNone && (!bk1.sCorr) && decide (bk1.fsCount < i) then
                  modify fun s : FSMultiState T RSt K I E => { s with lfWin := true }; return none
                else
                  let drop := (matched.map (·.1)).getD i
                  modify fun s : FSMultiState T RSt K I E =>
                    let b := (s.book sIdx).getD {}
                    { s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
                  match mo', rec with
                  | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), i, m))
                  | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg))
                  | none, none => return none :
              HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h₁)) := by
          by_cases hm : matched.isSome = true <;>
            (simp only [hm, Bool.false_eq_true, ↓reduceIte, liftFSMulti, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hmem₁;
             obtain ⟨qres, _, hmem₁⟩ := hmem₁; exact ⟨qres, hmem₁⟩)
        obtain ⟨qres, hmemQ⟩ := hSplit
        rcases qres with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemQ
          subst hmemQ
          exact h1
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemQ
          subst hmemQ
          exact h1
        · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmemQ
          split_ifs at hmemQ
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hmemQ
            subst hmemQ
            exact h1
          · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hmemQ
            have hupd : ∀ h₂, h₂ =
              { h₁ with book := Function.update h₁.book sIdx (some { (h₁.book sIdx).getD {} with fsTrans := ((h₁.book sIdx).getD {}).fsTrans.filter (·.1 != (matched.map (·.1)).getD i) }) } → HStep 0 0 0 h h₂ := by
              rintro _ rfl
              refine h1.trans (dt₂ := 0) (ds₂ := 0) (db₂ := 0) ⟨le_rfl, le_rfl, fun j => ?_⟩
              by_cases hj : j = sIdx
              · subst hj
                simp only [bookTransLen, Function.update_self, Nat.add_zero]
                cases h₁.book j <;> simp [List.length_filter_le]
              · simp [bookTransLen, Function.update_of_ne hj]
            rcases mo' with _ | m
            · rcases rec with _
                | r <;> (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemQ; subst hmemQ; exact hupd _ rfl)
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmemQ
              subst hmemQ
              exact hupd _ rfl
    by_cases hc : (matched.isNone && !(CryptoGames.SM.healedBy ctx.tL (2 + Δcka) t) && !bk.sCorr) = true
    · simp only [hc, ↓reduceIte] at hmem
      by_cases hla : la = true
      · simp only [hla, ↓reduceIte] at hmem
        exact hAfterOk _ false h HStep.refl hmem
      · simp only [hla, Bool.false_eq_true, ↓reduceIte, liftFSMulti, StateT.run_bind, StateT.run_lift,
          bind_assoc, pure_bind, mem_support_bind_iff] at hmem
        obtain ⟨ans, _, hmem⟩ := hmem
        rcases ans with _ | _
        · exact hAfterOk _ false h HStep.refl hmem
        · rw [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
          exact hAfterOk _ true
            { h with book := Function.update h.book sIdx (some { (h.book sIdx).getD {} with sCorr := true }) } ⟨le_rfl,
            le_rfl, fun j => bookTransLen_update h.book sIdx j 0 _ (by rw [bookTransLen_getD, Nat.add_zero])⟩ hmem
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem
      exact hAfterOk _ true h HStep.refl hmem

private theorem fsMultiReveal_preserve (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (h : FSMultiState T RSt K I E) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) :
    ∀ ctx P res, res ∈ support (((hooksFSMulti cka prng fs Δcka mo gMain la).reveal ctx P vp).run h) →
      HStep 0 0 0 h res.2 := by
  intro ctx P res hmem
  simp only [hooksFSMulti, pure_bind] at hmem
  have hStep2 : ∀ (vS : Option SS) (h₁ : FSMultiState T RSt K I E), HStep 0 0 0 h h₁ →
      res ∈ support (((if (match vp.vR mo.tStar with | some (.inr _) => true | _ => false) = true then pure none
        else pure (some (realParty vp vp.γ vp.root vS fun t =>
          match vp.vR t with | some (.inl rs) => some rs | _ => none)) :
        HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h₁)) → HStep 0 0 0 h res.2 := by
    intro vS h₁ h1 hmem2
    split_ifs at hmem2 <;>
      (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2; subst hmem2; exact h1)
  rcases hvS : vp.vS with _ | (ss | sIdx)
  · simp only [hvS] at hmem
    exact hStep2 none h HStep.refl hmem
  · simp only [hvS] at hmem
    exact hStep2 (some ss) h HStep.refl hmem
  · simp only [hvS] at hmem
    by_cases hla : la = true
    · simp only [hla, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      exact HStep.refl
    · simp only [hla, Bool.false_eq_true, ↓reduceIte, liftFSMulti, StateT.run_bind, StateT.run_lift, bind_assoc,
        pure_bind, mem_support_bind_iff] at hmem
      obtain ⟨ans, _, hmem⟩ := hmem
      rcases ans with _ | ss
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem
        exact HStep.refl
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
        exact hStep2 (some ss)
          { h with book := Function.update h.book sIdx (some { (h.book sIdx).getD {} with sCorr := true }) } ⟨le_rfl,
          le_rfl, fun j => bookTransLen_update h.book sIdx j 0 _ (by rw [bookTransLen_getD, Nat.add_zero])⟩ hmem

private theorem vSend_fsMulti_preserve (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (s : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (m : M) (pair : Option (M × M)) (r : Option CCoins) (h : FSMultiState T RSt K I E) : ∀ ctx P res,
      res ∈ support ((vSend (hooksFSMulti cka prng fs Δcka mo gMain la) ctx P s m pair r).run h) →
      HStep 1 1 1 h res.2 ∧ (∀ st' c, res.1 = some (st',
        c) → s.tcur ≤ st'.tcur ∧ st'.tcur ≤ s.tcur + 1 ∧ st'.vR = s.vR) := by
  intro ctx P ⟨vsRes, h'⟩ hmem
  rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
  have hStep1 : HStep 1 1 0 h h₁ ∧ (∀ s₁, s₁? = some s₁ → s.tcur ≤ s₁.tcur ∧ s₁.tcur ≤ s.tcur + 1 ∧ s₁.vR = s.vR) := by
    unfold vSendStep1 at hmem1
    split_ifs at hmem1
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem1
      obtain ⟨⟨ssRes, h₁'⟩, hss, hmem1⟩ := hmem1
      have hPres := fsMultiStartSend_preserve cka prng fs Δcka mo gMain la (s.tcur + 1) s.γ s.root r h ctx P _ hss
      rcases ssRes with _ | ⟨γ', T', σ', ss⟩ <;>
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1; rcases hmem1 with ⟨rfl, rfl⟩)
      · exact ⟨hPres, fun _ h => by cases h⟩
      · exact ⟨hPres, fun s₁ hs₁ => by cases hs₁; exact ⟨Nat.le_succ _, le_rfl, rfl⟩⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
      rcases hmem1 with ⟨rfl, rfl⟩
      exact ⟨HStep.refl, fun s₁ hs₁ => by cases hs₁; exact ⟨le_rfl, Nat.le_succ _, rfl⟩⟩
  rcases s₁? with _ | s₁
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2
    rcases hmem2 with ⟨rfl, rfl⟩
    exact ⟨hStep1.1.mono le_rfl le_rfl (Nat.zero_le 1), fun _ _ h => by cases h⟩
  · have hs₁ := hStep1.2 s₁ rfl
    rcases hvS : s₁.vS with _ | v
    · simp only [hvS, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2
      rcases hmem2 with ⟨rfl, rfl⟩
      exact ⟨hStep1.1.mono le_rfl le_rfl (Nat.zero_le 1), fun st' c hEq => by cases hEq; exact hs₁⟩
    · simp only [hvS, StateT.run_bind, mem_support_bind_iff] at hmem2
      obtain ⟨⟨fsRes, h₂⟩, hfs, hmem2⟩ := hmem2
      have hPres2 := hStep1.1.trans (fsMultiFsSend_preserve cka prng fs Δcka mo gMain la s₁.tcur v (s₁.tcur,
        s₁.curCkaMsg) m pair h₁ ctx P _ hfs)
      rcases fsRes with _ | ⟨v', e⟩ <;>
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2; rcases hmem2 with ⟨rfl, rfl⟩)
      · exact ⟨hPres2, fun _ _ h => by cases h⟩
      · exact ⟨hPres2, fun st' c hEq => by cases hEq; exact hs₁⟩

private theorem vRecv_fsMulti_preserve (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (s : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (h : FSMultiState T RSt K I E) (hvR : ∀ t, s.tcur < t → s.vR t = none) :
    ∀ ctx P res, res ∈ support ((vRecv (hooksFSMulti cka prng fs Δcka mo gMain la) ctx P s c rec).run h) →
      HStep 1 1 0 h res.2 ∧ (∀ st' t' i' m', res.1 = some (some (st', t', i', m')) →
        st'.tcur ≤ s.tcur + 1 ∧ (∀ t, st'.tcur < t → st'.vR t = none)) := by
  intro ctx P ⟨vrRes, h'⟩ hmem
  rw [vRecv_eq_bind] at hmem
  by_cases h1 : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨HStep.refl, fun _ _ _ _ h => by cases h⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    have htle : c.1.1 ≤ s.tcur + 1 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
      omega
    obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
    have hStep1 : HStep 1 1 0 h h₁ ∧ (∀ s₁, s₁? = some (some s₁) → c.1.1 ≤ s₁.tcur ∧ s₁.tcur ≤ s.tcur + 1 ∧ (∀ t,
      s₁.tcur < t → s₁.vR t = none)) := by
      unfold vRecvStep1 at hmem1
      by_cases h2 : c.1.1 = s.tcur + 1
      · simp only [h2, ↓reduceIte] at hmem1
        rcases hTn : c.1.2 with _ | Tn
        · simp only [hTn, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
          rcases hmem1 with ⟨rfl, rfl⟩
          exact ⟨HStep.refl, fun _ h => by cases h⟩
        · simp only [hTn, StateT.run_bind, mem_support_bind_iff] at hmem1
          obtain ⟨⟨srRes, h₁'⟩, hsr, hmem1⟩ := hmem1
          have hPres := fsMultiStartRecv_preserve cka prng fs Δcka mo gMain la (s.tcur + 1) s.γ s.root Tn h ctx P _ hsr
          rcases srRes with _ | _ | ⟨γ', σ', rs⟩ <;>
            (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1; rcases hmem1 with ⟨rfl, rfl⟩)
          · exact ⟨hPres, fun _ h => by cases h⟩
          · exact ⟨hPres, fun _ h => by cases h⟩
          · refine ⟨hPres, fun s₁ hs₁ => ?_⟩
            cases hs₁
            refine ⟨by omega, le_rfl, fun t ht => ?_⟩
            dsimp only at ht ⊢
            rw [Function.update_of_ne (by omega)]
            exact hvR t (by omega)
      · simp only [h2, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
        rcases hmem1 with ⟨rfl, rfl⟩
        exact ⟨HStep.refl, fun s₁ hs₁ => by cases hs₁; exact ⟨by omega, Nat.le_succ _, hvR⟩⟩
    rcases s₁? with _ | _ | s₁
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2
      rcases hmem2 with ⟨rfl, rfl⟩
      exact ⟨hStep1.1, fun _ _ _ _ h => by cases h⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2
      rcases hmem2 with ⟨rfl, rfl⟩
      exact ⟨hStep1.1, fun _ _ _ _ h => by cases h⟩
    · have hs₁ := hStep1.2 s₁ rfl
      rcases hvR1 : s₁.vR c.1.1 with _ | v
      · simp only [hvR1, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2
        rcases hmem2 with ⟨rfl, rfl⟩
        exact ⟨hStep1.1, fun _ _ _ _ h => by cases h⟩
      · simp only [hvR1, StateT.run_bind, mem_support_bind_iff] at hmem2
        obtain ⟨⟨frRes, h₂⟩, hfr, hmem2⟩ := hmem2
        have hPres2 :=
          hStep1.1.trans (fsMultiFsRecv_preserve cka prng fs Δcka mo gMain la c.1.1 v c.1 c.2 rec h₁ ctx P _ hfr)
        rcases frRes with _ | _ | ⟨v', i, m⟩ <;>
          (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2; rcases hmem2 with ⟨rfl, rfl⟩)
        · exact ⟨hPres2, fun _ _ _ _ h => by cases h⟩
        · exact ⟨hPres2, fun _ _ _ _ h => by cases h⟩
        · refine ⟨hPres2, fun st' t' i' m' hEq => ?_⟩
          cases hEq
          refine ⟨hs₁.2.1, fun t ht => ?_⟩
          dsimp only at ht ⊢
          rw [Function.update_of_ne (by omega)]
          exact hs₁.2.2 t ht

private theorem commitE_fsMulti_eq (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)) :
    ∀ s P old new pos, (commitE (hooksFSMulti cka prng fs Δcka mo gMain la) s P old new pos).run es =
        pure (some { s.accept P new pos with st := Function.update (s.accept P new pos).st P new }, es) := by
  intro s P old new pos
  unfold commitE
  simp only [pure_bind, run_liftH_bind, hooksFSMulti, StateT.run_pure]

private theorem mkFSMultiEngineInv_step {L B q : ℕ}
    {es es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)}
    (hInv : FSMultiEngineInv L B (q + 1) es) (hSm : SMEngineInv L B q es'.g) (hStep : HStep 1 1 1 es.h es'.h)
    (hst : es'.g.st = es.g.st ∨ ∃ P st', es'.g.st = Function.update es.g.st P st' ∧
      st'.tcur ≤ (es.g.st P).tcur + 1 ∧ ∀ t, st'.tcur < t → st'.vR t = none) :
    FSMultiEngineInv L B q es' := by
  have hInvQ := hInv.mono (Nat.le_succ q)
  refine ⟨hSm, by have := hInv.table_le; have := hStep.1; omega, by have := hInv.sessions_le; have := hStep.2.1; omega,
    fun sIdx bk hbk => ?_, fun Q => ?_, fun Q t ht => ?_⟩
  · have h1 := hStep.2.2 sIdx
    have h2 : bookTransLen es.h.book sIdx + (q + 1) ≤ B := by
      unfold bookTransLen
      cases h0 : es.h.book sIdx with
      | none =>
        dsimp only
        have := hInv.tcur_le .A
        omega
      | some bk0 => exact hInv.fsTrans_le sIdx bk0 h0
    unfold bookTransLen at h1 h2
    rw [hbk] at h1
    dsimp only at h1
    omega
  · rcases hst with hst | ⟨P, st', hst, htcur', _⟩
    · rw [hst]
      exact hInvQ.tcur_le Q
    · rw [hst]
      by_cases hQ : Q = P
      · subst hQ
        rw [Function.update_self]
        have := hInv.tcur_le Q
        omega
      · rw [Function.update_of_ne hQ]
        exact hInvQ.tcur_le Q
  · rcases hst with hst | ⟨P, st', hst, _, hvR'⟩
    · rw [hst] at ht ⊢
      exact hInvQ.vR_none_of_gt Q t ht
    · rw [hst] at ht ⊢
      by_cases hQ : Q = P
      · subst hQ
        rw [Function.update_self] at ht ⊢
        exact hvR' t ht
      · rw [Function.update_of_ne hQ] at ht ⊢
        exact hInv.vR_none_of_gt Q t ht

private theorem accept_update_st_eq {s : CryptoGames.SM.GameState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)}
    (P : CryptoGames.Party) (st' : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (pos : Pos) :
    Function.update (s.accept P st' pos).st P st' = Function.update s.st P st' := by
  funext Q
  cases Q <;> cases P <;> rfl

private theorem vSend_post_fsMulti_inv (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    {L B q : ℕ} (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    {es es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)}
    (hInv : FSMultiEngineInv L B (q + 1) es) (hSm : SMEngineInv L B q es'.g)
    {s₁ : CryptoGames.SM.GameState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)} (hSt₁ : s₁.st = es.g.st)
    (P : CryptoGames.Party) (m : M) (pair : Option (M × M)) (r : Option CCoins)
    {vsRes : Option (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) × (Header T × E))} {h' : FSMultiState T RSt K I E}
    (hvs : (vsRes, h') ∈ support ((vSend (hooksFSMulti cka prng fs Δcka mo gMain la) s₁ P (s₁.st P) m pair r).run es.h))
    (hh : es'.h = h') (hst : es'.g.st = es.g.st ∨ ∃ st' c, vsRes = some (st',
      c) ∧ es'.g.st = Function.update es.g.st P st') :
    FSMultiEngineInv L B q es' := by
  have hPres := vSend_fsMulti_preserve cka prng fs Δcka mo gMain la (s₁.st P) m pair r es.h s₁ P _ hvs
  rw [← hh] at hPres
  rcases hst with hst | ⟨st', c, hEq, hst⟩
  · exact mkFSMultiEngineInv_step hInv hSm hPres.1 (.inl hst)
  · have hst' := hPres.2 st' c hEq
    rw [hSt₁] at hst'
    exact mkFSMultiEngineInv_step hInv hSm hPres.1 (.inr ⟨P, st', hst, hst'.2.1,
      fun t ht => by rw [hst'.2.2]; exact hInv.vR_none_of_gt P t (by have := hst'.1; omega)⟩)

private theorem vRecv_post_fsMulti_inv (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    {L B q : ℕ} (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    {es es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)}
    (hInv : FSMultiEngineInv L B (q + 1) es) (hSm : SMEngineInv L B q es'.g)
    (P : CryptoGames.Party) (cTarget : Header T × E) (rec : Option (Record M (Header T × E)))
    {vrRes : Option (Option (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) × ℕ × ℕ × M))} {h' : FSMultiState T RSt K I E}
    (hvr : (vrRes, h') ∈ support ((vRecv (hooksFSMulti cka prng fs Δcka mo gMain la) es.g P
      (es.g.st P) cTarget rec).run es.h))
    (hh : es'.h = h') (hst : es'.g.st = es.g.st ∨ ∃ st' t' i' m',
      vrRes = some (some (st', t', i', m')) ∧ es'.g.st = Function.update es.g.st P st') :
    FSMultiEngineInv L B q es' := by
  have hPres := vRecv_fsMulti_preserve cka prng fs Δcka mo gMain la (es.g.st P) cTarget rec es.h
    (hInv.vR_none_of_gt P) es.g P _ hvr
  rw [← hh] at hPres
  have hS := hPres.1.mono le_rfl le_rfl (Nat.zero_le 1)
  rcases hst with hst | ⟨st', t', i', m', hvrEq, hst⟩
  · exact mkFSMultiEngineInv_step hInv hSm hS (.inl hst)
  · have hst' := hPres.2 st' t' i' m' hvrEq
    exact mkFSMultiEngineInv_step hInv hSm hS (.inr ⟨P, st', hst, hst'.1, hst'.2⟩)

private theorem implEDFShiftedPaper_fsMulti_inv (b1 : Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    {L B q Δ qep maxSkip tStar : ℕ} (l : ℕ) (cfg : Config M) (π : Policy) (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))
    (q_df : (CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : FSMultiEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((implEDFShiftedPaperGen b1 l (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep maxSkip tStar cfg π
      (.inr q_df)).run es),
      FSMultiEngineInv L B q res.2 := by
  rintro ⟨out, es'⟩ hmem
  have hInvQ := hInv.mono (Nat.le_succ q)
  rcases q_df with (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · have hSm := transmitE_inv (hooksFSMulti cka prng fs Δcka mo gMain la) π es (P, m, r) hInv.sm (out, es') hmem
    change (out, es') ∈ support ((transmitE (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep π (P, m,
      r)).run es) at hmem
    unfold transmitE abortE at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact hInvQ
    · rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
      · simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        exact hInvQ
      · simp only [hep] at hmem
        split_ifs at hmem
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact mkFSMultiEngineInv_step hInv hSm HStep.refl (.inl rfl)
        · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
          rcases vsRes with _ | ⟨st', c⟩ <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩)
          · exact vSend_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm
              (epMgmt_st_eq hep) P m none r hvs rfl (.inl rfl)
          · exact vSend_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm
              (epMgmt_st_eq hep) P m none r hvs rfl (.inr ⟨st', c,
              rfl, by dsimp only [CryptoGames.SM.GameState.record]; rw [epMgmt_st_eq hep]⟩)
  · have hSm := challE_inv (hooksFSMulti cka prng fs Δcka mo gMain la) cfg π es (P, m₀, m₁, r) hInv.sm (out, es') hmem
    change (out, es') ∈ support ((challE (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep cfg π (P, m₀, m₁,
      r)).run es) at hmem
    unfold challE abortE at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    by_cases hab : (es.abort || es.g.win) = true
    · simp only [hab, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact hInvQ
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
      rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
      · simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        exact hInvQ
      · simp only [hep] at hmem
        by_cases hch : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P)))
        · simp only [hch, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact hInvQ
        · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hmem
          by_cases hdoom : π.leakDoom es.g s₁
          · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            exact mkFSMultiEngineInv_step hInv hSm HStep.refl (.inl rfl)
          · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
            rcases vsRes with _ | ⟨st', c⟩ <;>
              (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩)
            · exact vSend_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm (epMgmt_st_eq hep) P _ (some (m₀,
                m₁)) r hvs rfl (.inl rfl)
            · exact vSend_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm (epMgmt_st_eq hep) P _ (some (m₀,
                m₁)) r hvs rfl (.inr ⟨st', c,
                rfl, by dsimp only [CryptoGames.SM.GameState.record]; rw [epMgmt_st_eq hep]⟩)
  · have hSm := deliverE_inv (hooksFSMulti cka prng fs Δcka mo gMain la) cfg es (P, c) hInv.sm (out, es') hmem
    change (out, es') ∈ support ((deliverE (hooksFSMulti cka prng fs Δcka mo gMain la) maxSkip cfg (P,
      c)).run es) at hmem
    unfold deliverE abortE at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact hInvQ
    · rcases htr : es.g.inTransit P.other c with _ | r
      · simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        exact hInvQ
      · simp only [htr, run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
        rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c (some r) hvr rfl (.inl rfl)
        · split_ifs at hmem <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem;
             rcases hmem with ⟨_, rfl⟩; exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c (some r) hvr rfl (.inl rfl))
        · simp only [StateT.run_bind, commitE_fsMulti_eq, pure_bind, StateT.run_modify, StateT.run_pure,
            support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c (some r) hvr rfl
            (.inr ⟨st', t', i', m', rfl, by dsimp only; split_ifs <;> exact accept_update_st_eq P st' r.pos⟩)
  · have hSm := injectEGen_inv b1 (hooksFSMulti cka prng fs Δcka mo gMain la) cfg es (P, c) hInv.sm (out, es') hmem
    change (out, es') ∈ support ((injectEGen b1 (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep tStar cfg (P,
      c)).run es) at hmem
    unfold injectEGen at hmem
    cases b1
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      first | unfold injectE abortE at hmem | unfold injectEB1 abortE at hmem
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        exact hInvQ
      · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
        rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c none hvr rfl (.inl rfl)
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c none hvr rfl (.inl rfl)
        · dsimp only at hmem
          split_ifs at hmem
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c none hvr rfl (.inl rfl)
          · simp only [StateT.run_bind, commitE_fsMulti_eq, pure_bind, StateT.run_modify, StateT.run_pure,
              support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c none hvr rfl (.inr ⟨st', t',
              i', m', rfl, accept_update_st_eq P st' _⟩)
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c none hvr rfl (.inl rfl)
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c none hvr rfl (.inl rfl)
  · have hSm := corrEShiftedPaper_inv (hooksFSMulti cka prng fs Δcka mo gMain la) l π es P hInv.sm (out, es') hmem
    change (out, es') ∈ support ((corrEShiftedPaper l (hooksFSMulti cka prng fs Δcka mo gMain la) π P).run es) at hmem
    unfold corrEShiftedPaper abortE at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact hInvQ
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact mkFSMultiEngineInv_step hInv hSm HStep.refl (.inl rfl)
    · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨revRes, h'⟩, hrev, hmem⟩ := hmem
      have hPres := (fsMultiReveal_preserve cka prng fs Δcka mo gMain la es.h (es.g.st P) es.g P _ hrev).mono
        (Nat.zero_le 1) (Nat.zero_le 1) (Nat.zero_le 1)
      rcases revRes with _ | st <;>
        (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem;
         rcases hmem with ⟨_, rfl⟩; exact mkFSMultiEngineInv_step hInv hSm hPres (.inl rfl))
  · have hSm := deliverForgeEGen_inv b1 (hooksFSMulti cka prng fs Δcka mo gMain la) cfg es (P, c, c') hInv.sm (out,
      es') hmem
    change (out, es') ∈ support ((deliverForgeEGen b1 (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep tStar cfg (P,
      c, c')).run es) at hmem
    unfold deliverForgeEGen at hmem
    cases b1
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      first | unfold deliverForgeE abortE at hmem | unfold deliverForgeEB1 abortE at hmem
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        exact hInvQ
      · rcases htr : es.g.inTransit P.other c with _ | r
        · simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact hInvQ
        · simp only [htr] at hmem
          split_ifs at hmem
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            exact hInvQ
          · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
            rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, rfl⟩
              exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c' none hvr rfl (.inl rfl)
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, rfl⟩
              exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c' none hvr rfl (.inl rfl)
            · dsimp only at hmem
              split_ifs at hmem
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
                rcases hmem with ⟨_, rfl⟩
                exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c' none hvr rfl (.inl rfl)
              · simp only [StateT.run_bind, commitE_fsMulti_eq, pure_bind, StateT.run_modify, StateT.run_pure,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
                rcases hmem with ⟨_, rfl⟩
                exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c' none hvr rfl (.inr ⟨st',
                  t', i', m', rfl, accept_update_st_eq P st' _⟩)
              · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
                  Set.mem_singleton_iff, Prod.mk.injEq] at hmem
                rcases hmem with ⟨_, rfl⟩
                exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c' none hvr rfl (.inl rfl)
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
                rcases hmem with ⟨_, rfl⟩
                exact vRecv_post_fsMulti_inv cka prng fs Δcka mo gMain la hInv hSm P c' none hvr rfl (.inl rfl)

include ckaInitA ckaInitB prngInit lam sampKR sampKC in
theorem simulateQ_implECDFShiftedPaper_fsMulti_eq (b1 : Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q l Δ Δcka qep tStar : ℕ) (mo mo' : Mode) (gMain la : Bool)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·))
    (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·)) (hDefaultE : defaultE = default)
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hFsRecvB : ∀ rs hdr e,
      (fsReceive rs hdr e).map (fun (rs', i, m) => (rs', min i B, m)) = fs.receive rs hdr e) :
    ∀ {α : Type}
      {oa : OracleComp (unifSpec + CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) α}
      {qAdv : ℕ}, oa.IsQueryBoundP
        (ReductionDsl.isGameQuery (G := CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T ×
          E))) qAdv →
      ∀ (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)),
        FSMultiEngineInv L B_q qAdv es → (simulateQ
          (handlerImpl (C := prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
            (implECDFShiftedPaperGen b1 (hooksFSMultiC (sampKR := sampKR) (sampKC := sampKC)
                (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B Δcka mo gMain la)
              L l Δ qep fs.maxSkip tStar (modeCfgEC OO mo') mo'.policy .v0 .v1)) oa).run (esEnc
            (fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E := E))
            (fsMultiHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M)) es) =
          (Prod.map id (esEnc
              (fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E := E))
              (fsMultiHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M))) <$>
            (simulateQ (implEDFShiftedPaperGen b1 l (hooksFSMulti cka prng fs Δcka mo gMain la)
              Δ qep fs.maxSkip tStar mo'.cfg mo'.policy) oa).run es) ∧ ∀ res ∈ support ((simulateQ
            (implEDFShiftedPaperGen b1 l (hooksFSMulti cka prng fs Δcka mo gMain la)
              Δ qep fs.maxSkip tStar mo'.cfg mo'.policy) oa).run es),
          FSMultiEngineInv L B_q 0 res.2 ∧ res.2.g.b = es.g.b := by
  have hHk := hooksFSMultiC_agrees (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (prngInit := prngInit) (eqM :=
    eqM) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC :=
    sampKC) cka prng fs L B Δcka mo gMain la hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend heqT heqI heqE
    hSampCCoins hSampI hSampK hFsRecvB
  let vpE := vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I) (KR := KR) (RSt := RSt) (K :=
    K) (SS := SS) (RS := RS) (M := M) (E := E) (γvT := .base .γ) (svT := .base .sig) (ssvT :=
    .sum (.base .ss) .nat) (rsvT := .sum (.base .rs) .nat)
  let hsE := fsMultiHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (T := T) (RSt := RSt) (K := K) (I :=
    I) (SS := SS) (RS := RS) (M := M) (E := E)
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro qAdv _ es hInv
    refine ⟨by simp [simulateQ_pure, Prod.map], fun res hmem => ?_⟩
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hInv.mono (Nat.zero_le qAdv), rfl⟩
  | query_bind q mx ih =>
    intro qAdv hq es hInv
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_query, StateT.run_bind, simulateQ_bind, simulateQ_query, StateT.run_bind]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    cases q with
    | inl n =>
      have hCoinL : ((handlerImpl (C :=
        prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) (implECDFShiftedPaperGen b1 (hooksFSMultiC (sampKR :=
        sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK :=
        sampK) L B Δcka mo gMain la) L l Δ qep fs.maxSkip tStar (modeCfgEC OO mo') mo'.policy .v0 .v1))
        (.inl n)).run (esEnc (fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K :=
        K) (M := M) (E := E)) hsE es) = (fun u => (u,
        esEnc (fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E :=
        E)) hsE es)) <$> query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n) := by
        simp [handlerImpl, StateT.run_lift, map_eq_bind_pure_comp]
      have hCoinR : (implEDFShiftedPaperGen b1 l
        (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep fs.maxSkip tStar mo'.cfg mo'.policy (.inl n)).run es =
        (fun u => (u, es)) <$> query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n) := by
        simp [implEDFShiftedPaperGen, coinsE, StateT.run_lift, map_eq_bind_pure_comp]
      rw [hCoinL, hCoinR, bind_map_left, bind_map_left, map_bind]
      refine ⟨bind_congr fun u => (ih u (hq.2 u) es hInv).1, fun res hmem => ?_⟩
      rw [mem_support_bind_iff] at hmem
      obtain ⟨u, _, hmem⟩ := hmem
      exact (ih u (hq.2 u) es hInv).2 res hmem
    | inr t =>
      obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 :=
        ⟨qAdv - 1, by have := hq.1.resolve_left (by simp [ReductionDsl.isGameQuery]); omega⟩
      have hqm : ∀ u, (mx u).IsQueryBoundP (ReductionDsl.isGameQuery (G :=
        CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) m := fun u => by
        simpa [ReductionDsl.isGameQuery] using hq.2 u
      have hStepL :=
        rdecDF_implECDFShiftedPaper_eval b1 hDefaultE hsE (FSMultiHBounded L) (hooksFSMultiC (sampKR :=
        sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK :=
        sampK) L B Δcka mo gMain la) (hooksFSMultiL cka prng fs L Δcka mo gMain la) hHk L l Δ qep fs.maxSkip tStar
        (modeCfgEC OO mo') mo'.cfg (modeCfgEC_agrees mo') heqT heqM heqE mo'.policy .v0 .v1
        (.cons (esEnc vpE hsE es) (.cons
        ((CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc
        t) .nil)) es t hInv.toFSMultiHBounded hInv.sm.toBoundedEngine (fun _ _ _ _ => trivial) rfl rfl
      rw [implEDFShiftedPaper_hooksFSMultiL_eq b1 cka prng fs L l Δ qep fs.maxSkip tStar mo'.cfg mo'.policy
        Δcka mo gMain la es t hInv.vR_none_of_le_L] at hStepL
      have hStep : ((handlerImpl (C :=
        prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) (implECDFShiftedPaperGen b1 (hooksFSMultiC (sampKR :=
        sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK :=
        sampK) L B Δcka mo gMain la) L l Δ qep fs.maxSkip tStar (modeCfgEC OO mo') mo'.policy .v0 .v1))
        (.inr t)).run (esEnc (fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K :=
        K) (M := M) (E := E)) hsE es) =
        Prod.map id (esEnc (fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K :=
        K) (M := M) (E :=
        E)) hsE) <$>
        (implEDFShiftedPaperGen b1 l
        (hooksFSMulti cka prng fs Δcka mo gMain la) Δ qep fs.maxSkip tStar mo'.cfg mo'.policy (.inr t)).run es := by
        dsimp only [vpE] at hStepL
        simp only [handlerImpl, StateT.run_mk, prngSMCodecDF, ← hStepL, map_eq_bind_pure_comp, Function.comp_def]
      rw [hStep, bind_map_left, map_bind]
      refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u,
        es₁⟩ hmem =>
        (ih u (hqm u) es₁
        (implEDFShiftedPaper_fsMulti_inv b1 cka prng fs l mo'.cfg mo'.policy Δcka mo gMain la es t hInv (u,
        es₁) hmem)).1, fun res hmem => ?_⟩
      rw [mem_support_bind_iff] at hmem
      obtain ⟨⟨u, es₁⟩, hmem₁, hmem₂⟩ := hmem
      obtain ⟨hInv₂,
        hb₂⟩ := (ih u (hqm u) es₁
        (implEDFShiftedPaper_fsMulti_inv b1 cka prng fs l mo'.cfg mo'.policy Δcka mo gMain la es t hInv (u,
        es₁) hmem₁)).2 res hmem₂
      exact ⟨hInv₂, hb₂.trans (implEDFShiftedPaper_b_eq b1
        (hooksFSMulti cka prng fs Δcka mo gMain la) l mo'.cfg mo'.policy es t (u, es₁) hmem₁)⟩

end ClampEvalHelpers

end HooksFSMultiCDFShiftedPaper

end Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2Aux
