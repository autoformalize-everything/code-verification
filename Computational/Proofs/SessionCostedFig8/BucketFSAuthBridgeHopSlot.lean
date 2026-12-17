/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11
import Computational.Proofs.ReductionDsl.SM.Engine

/-!
# Slot-Parameterized Local `(tL, par)`-Bucket Games (`Main` & `Forged`)

Unified slot-parameterized local games (`gMain = true` for `localAuthBucketMainSlot`,
`gMain = false` for `localAuthBucketForgedSlot`), off-range `0`-query bound,
lazy-to-eager equivalence, and halted/post-leak equivalence.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot

public section

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (PRFPRNG CKAScheme FSAEADScheme Party)
open _root_.CryptoGames.SM (GameState Record RecvResult ltOpt lastLeakGuessAdmissible
  authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Construction (Header PartyState mkParties realParty
  SchemeAdversary healEpoch sampleT)
open _root_.CryptoGames.SM.Engine (Hooks HM EState VP Ctx liftH run_liftH_bind abortE commitE
  vSend vSendStep1 vSend_eq_bind vRecv vRecvStep1 vRecv_eq_bind deliverE injectE)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl nilSpec)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift sessLiftCore
  sessLift_inl sessLift_inr lazyInit sessOffRange multiSessSpec)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak bucketAuthCfg
  LocalBucketAuthState LocalBucketAuthEState lookupLocalBucketAuthF rootLocalBucketAuth
  hooksLocalBucketAuth hooksLocalBucketAuthMain hooksLocalBucketAuthForgedHdr
  initLocalBucketAuth isHonestHdrLocalBucket implLocalBucketAuthGen
  localAuthBucketMainPar localAuthBucketForgedHdrPar)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (validGuessBucketParAuth)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (sIdxMain
  sampleVec keySlotSpec keySlotImpl keySlot_lazy_eq_eager)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (mainParOut)

/-! ### 1. Unified Slot-Game Definitions (`gMain = true` Main, `gMain = false` Forged) -/

structure LocalSlotState (T Sig K I : Type) where
  loc : LocalBucketAuthState T Sig K I := {}
  sessions : ℕ → List I := fun _ => []
  usedSlot : ℕ → Bool := fun _ => false

abbrev LocalMainSlotState := LocalSlotState
abbrev LocalForgedSlotState := LocalSlotState

abbrev SlotHM (T Sig K I : Type) (α : Type) :=
  StateT (LocalSlotState T Sig K I) (OracleComp (unifSpec + multiSessSpec (keySlotSpec K))) α

abbrev ForgedSlotHM := SlotHM

local notation "LocalSlotEState" => fun Γ T Sig SS RS M E K I =>
  EState (VP Γ T Sig SS RS) M (Header T × E) (LocalSlotState T Sig K I) × Option ℕ

section SlotDefs

variable {KC KR Γ T Sig SS RS M E CCoins K I : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

@[expose] def sampleOrSlot (M_sess : ℕ) (useSlot : Bool) (sIdx : ℕ) : SlotHM T Sig K I K := do
  let st ← get
  if useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx then
    modify fun s => { s with usedSlot := Function.update s.usedSlot sIdx true }
    StateT.lift (query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩))
  else StateT.lift (sampleT K)

private theorem sampleOrSlot_pos_run (M_sess : ℕ) (useSlot : Bool) (sIdx : ℕ)
    (st : LocalSlotState T Sig K I)
    (hc : (useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx) = true) :
    (sampleOrSlot M_sess useSlot sIdx).run st =
      ((query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) >>=
        fun (k : (unifSpec + multiSessSpec (keySlotSpec K)).Range (.inr ⟨sIdx, ()⟩)) =>
          Pure.pure ((k : K), { st with usedSlot := Function.update st.usedSlot sIdx true })) := by
  simp only [sampleOrSlot, hc, ↓reduceIte, StateT.run_bind, StateT.run_get,
    StateT.run_modify, pure_bind]
  rfl

@[expose] def lookupLocalSlotF (gMain : Bool) (sIdxFn : ℕ → ℕ → ℕ)
    (M_sess : ℕ) (useSlot : Bool) (t0 : ℕ) (ik : I) : SlotHM T Sig K I K :=
  match gMain with
  | true => do
    let tb0 := (← get).loc.fTable t0
    match tb0.lookup ik with
    | some k => return k
    | none =>
      let k ← sampleOrSlot M_sess useSlot (sIdxFn t0 0)
      modify fun s =>
        { s with loc := { s.loc with fTable := Function.update s.loc.fTable t0 ((ik, k) :: tb0) } }
      return k
  | false => do
    let st ← get
    let tb0 := st.loc.fTable t0
    match tb0.lookup ik with
    | some k =>
      if useSlot && !(st.sessions t0).contains ik then
        modify fun s =>
          { s with sessions := Function.update s.sessions t0 (s.sessions t0 ++ [ik]) }
      return k
    | none =>
      let idx := (st.sessions t0).length
      let k ← sampleOrSlot M_sess useSlot (sIdxFn t0 idx)
      modify fun s =>
        { s with
          loc := { s.loc with fTable := Function.update s.loc.fTable t0 ((ik, k) :: tb0) }
          sessions :=
            if useSlot then Function.update s.sessions t0 (s.sessions t0 ++ [ik])
            else s.sessions }
      return k

abbrev lookupLocalForgedSlotF (sIdxFn : ℕ → ℕ → ℕ) (M_sess : ℕ) (reg : Bool) (t0 : ℕ) (ik : I) :
    SlotHM T Sig K I K := lookupLocalSlotF false sIdxFn M_sess reg t0 ik

@[expose] def rootLocalSlot (gMain : Bool) (prng : PRFPRNG KR Sig I K) (sIdxFn : ℕ → ℕ → ℕ)
    (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) : SlotHM T Sig K I (Sig × K) := do
  let tH := healEpoch tL
  let pIk := prng.up σ0 ik0
  let useSlot := match gMain with
    | true => validGuessBucketParAuth Δcka tL par t0
    | false => decide (1 ≤ t0) && !pl && !(decide (qep + 1 < t0)) &&
        validGuessBucketParAuth Δcka tL par t0
  if pl || qep + 1 < t0 then return (pIk.1, pIk.2)
  else if tL.isSome && t0 = tH then
    let ir ← StateT.lift (sampleT I)
    let kSample ← sampleOrSlot M_sess useSlot (sIdxFn t0 0)
    return ((prng.up σ0 ir).1, kSample)
  else if !(t0 < tH) then
    let kLookup ← lookupLocalSlotF gMain sIdxFn M_sess useSlot t0 ik0
    return (pIk.1, kLookup)
  else return (pIk.1, pIk.2)

abbrev rootLocalMainSlot (prng : PRFPRNG KR Sig I K) (Δcka q qep M_sess : ℕ) (tL : Option ℕ)
    (par : Bool) (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) : SlotHM T Sig K I (Sig × K) :=
  rootLocalSlot true prng (fun t _ => sIdxMain q tL t) Δcka qep M_sess tL par t0 pl ik0 σ0

abbrev rootLocalForgedSlot (prng : PRFPRNG KR Sig I K) (sIdxFn : ℕ → ℕ → ℕ)
    (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) :
    SlotHM T Sig K I (Sig × K) :=
  rootLocalSlot false prng sIdxFn Δcka qep M_sess tL par t0 pl ik0 σ0

@[expose] def hooksLocalSlot (gMain : Bool) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (sIdxFn : ℕ → ℕ → ℕ) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) :
    Hooks (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS where
  startSend ctx _ t0 γ0 σ0 r0 := do
    let pl := postLeak tL ctx
    let coins ← match r0 with | some c => pure c | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ0 coins
    let (σ', kVal) ← rootLocalSlot gMain prng sIdxFn Δcka qep M_sess tL par t0 pl c.2.2 σ0
    modify fun s =>
      { s with loc := { s.loc with cache := Function.update s.loc.cache t0 (some (c.2.1, σ', kVal)) } }
    return some (c.1, c.2.1, σ', fs.initSender kVal)
  startRecv := match gMain with
    | true => fun _ _ t0 γ0 _ tn0 => do
      let tH := healEpoch tL
      let honest := match (← get).loc.cache t0 with
        | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
        | none => none
      match honest with
      | some (σc, kVal) => return some (some ((cka.receive γ0 tn0).1, σc, fs.initReceiver kVal))
      | none =>
        if !(qep + 1 < t0) && lastLeakGuessAdmissible (2 + Δcka) tL t0 &&
            (tL.isSome && decide (t0 = tH)) then return none
        else return some none
    | false => fun ctx _ t0 γ0 σ0 tn0 => do
      let tH := healEpoch tL
      let pl := postLeak tL ctx
      let reg := decide (1 ≤ t0) && !pl && !(decide (qep + 1 < t0)) &&
        validGuessBucketParAuth Δcka tL par t0
      let honest := match (← get).loc.cache t0 with
        | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
        | none => none
      match honest with
      | some (σc, kVal) => return some (some ((cka.receive γ0 tn0).1, σc, fs.initReceiver kVal))
      | none =>
        if !(qep + 1 < t0) && lastLeakGuessAdmissible (2 + Δcka) tL t0 then
          if tL.isSome && t0 = tH then return none
          else if pl then
            let kk := cka.receive γ0 tn0
            let p := prng.up σ0 kk.2
            return some (some (kk.1, p.1, fs.initReceiver p.2))
          else if !(t0 < tH) then
            let kk := cka.receive γ0 tn0
            let kOut ← lookupLocalSlotF false sIdxFn M_sess reg t0 kk.2
            return some (some (kk.1, (prng.up σ0 kk.2).1, fs.initReceiver kOut))
          else return some none
        else return some none
  fsSend _ _ _ ss h m _ := pure (some (fs.send ss h m))
  fsRecv _ _ _ rs h e _ := pure (some (fs.receive rs h e))
  commit _ _ _ new := pure (some new)
  reveal := match gMain with
    | true => fun _ _ vp => pure (some (realParty vp vp.γ vp.root vp.vS vp.vR))
    | false => fun ctx _ vp =>
      if !(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL) then
        pure none
      else pure (some (realParty vp vp.γ vp.root vp.vS vp.vR))

abbrev hooksLocalMainSlot (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka q qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) :=
  hooksLocalSlot true cka prng fs (fun t _ => sIdxMain q tL t) Δcka qep M_sess tL par

abbrev hooksLocalForgedSlot (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (sIdxFn : ℕ → ℕ → ℕ)
    (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) :=
  hooksLocalSlot false cka prng fs sIdxFn Δcka qep M_sess tL par

@[expose] def initLocalSlot (gMain : Bool) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (sIdxFn : ℕ → ℕ → ℕ) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) :
    SlotHM T Sig K I (Option (VP Γ T Sig SS RS × VP Γ T Sig SS RS)) := do
  let kr ← StateT.lift (sampleT KR)
  let kc ← StateT.lift (sampleT KC)
  let (σ0, k0) ← rootLocalSlot gMain prng sIdxFn Δcka qep M_sess tL par 0 false lam (prng.init kr)
  return some (mkParties (cka.initA kc) (cka.initB kc) σ0 (fs.initSender k0) (fs.initReceiver k0))

abbrev initLocalForgedSlot (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (sIdxFn : ℕ → ℕ → ℕ)
    (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) :=
  initLocalSlot false cka prng fs lam sIdxFn Δcka qep M_sess tL par

@[expose] def implLocalSlot (gMain : Bool)
    (hk : Hooks (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (Δcka qep maxSkip : ℕ) (tL : Option ℕ) :
    QueryImpl (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (StateT (LocalSlotEState Γ T Sig SS RS M E K I)
        (OracleComp (unifSpec + multiSessSpec (keySlotSpec K)))) :=
  let cfg := bucketAuthCfg (M := M) Δcka tL
  let M' := StateT (LocalSlotEState Γ T Sig SS RS M E K I)
    (OracleComp (unifSpec + multiSessSpec (keySlotSpec K)))
  let i₀ : QueryImpl unifSpec M' :=
    fun n => StateT.lift (query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inl n))
  let i₁ : QueryImpl ((Party × M × Option CCoins) →ₒ Option (Header T × E)) M' :=
    fun ⟨P, m, r⟩ => do
      let (es0, winEp0) ← get
      if es0.abort || es0.g.win then return none
      match es0.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => return none
      | some s₁ =>
        let (res, h') ← StateT.lift ((vSend hk s₁ P (s₁.st P) m none r).run es0.h)
        match res with
        | none => set ({ es0 with h := h', abort := true }, winEp0); return none
        | some (st', ct) =>
          let recE : Record M (Header T × E) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
          set ({ es0 with g := s₁.record (2 + Δcka) P st' recE false, h := h' }, winEp0)
          return some ct
  let i₂ : QueryImpl ((Party × M × M × Option CCoins) →ₒ Option (Header T × E)) M' := fun _ => pure none
  let i₃ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M)) M' := fun x => do
    let (es0, winEp0) ← get
    let (out, es') ← StateT.lift ((deliverE hk maxSkip cfg x).run es0)
    set (es', winEp0); return out
  let i₄ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M)) M' := fun x => do
    let (es0, winEp0) ← get
    let wasWin := es0.g.win
    let (out, es') ← StateT.lift ((injectE hk (2 + Δcka) qep cfg x).run es0)
    let winEp' := match gMain with
      | true => if !wasWin && es'.g.win then some x.2.1.1 else winEp0
      | false =>
        let isNewForged :=
          decide (x.2.1.1 = (es0.g.st x.1).tcur + 1) && !isHonestHdrLocalBucket es0.h.loc x.2.1
        if !wasWin && es'.g.win && isNewForged then some x.2.1.1 else winEp0
    set (es', winEp'); return out
  let i₅ : QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS)) M' := fun P => do
    let (es0, winEp0) ← get
    if es0.abort || es0.g.win || !(es0.g.corrAllowed P) then return none
    let s₁ := es0.g.afterCorr P
    let (res, h') ← StateT.lift ((hk.reveal es0.g P (es0.g.st P)).run es0.h)
    match res with
    | none => set ({ es0 with h := h', abort := true }, winEp0); return none
    | some stOut => set ({ es0 with g := s₁, h := h' }, winEp0); return some stOut
  HAdd.hAdd i₀ (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂) i₃) i₄) i₅)

abbrev implLocalMainSlot (hk : Hooks (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS) (Δcka qep maxSkip : ℕ) (tL : Option ℕ) :=
  implLocalSlot true hk Δcka qep maxSkip tL

abbrev implLocalForgedSlot (hk : Hooks (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS) (Δcka qep maxSkip : ℕ) (tL : Option ℕ) :=
  implLocalSlot false hk Δcka qep maxSkip tL

@[expose] def localAuthBucketSlot (gMain : Bool) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (sIdxFn : ℕ → ℕ → ℕ) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) Bool := do
  let (vs, h) ← (initLocalSlot gMain cka prng fs lam sIdxFn Δcka qep M_sess tL par).run {}
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig SS RS M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    let (_, es, winEp) ←
      (simulateQ (implLocalSlot gMain
        (hooksLocalSlot gMain cka prng fs sIdxFn Δcka qep M_sess tL par)
        Δcka qep fs.maxSkip tL) A).run ({ g, h }, none)
    return mainParOut (2 + Δcka) tL par es winEp

abbrev localAuthBucketMainSlot (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka q qep M_sess : ℕ)
    (tL : Option ℕ) (par : Bool) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :=
  localAuthBucketSlot true cka prng fs lam (fun t _ => sIdxMain q tL t) Δcka qep M_sess tL par A

abbrev localAuthBucketForgedSlot (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (sIdxFn : ℕ → ℕ → ℕ)
    (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :=
  localAuthBucketSlot false cka prng fs lam sIdxFn Δcka qep M_sess tL par A

end SlotDefs

@[expose] def keySlotFixedImpl {K : Type} (ks : ℕ → K) :
    QueryImpl (unifSpec + multiSessSpec (keySlotSpec K)) ProbComp :=
  let i₀ : QueryImpl unifSpec ProbComp := QueryImpl.ofLift unifSpec ProbComp
  let i₁ : QueryImpl (multiSessSpec (keySlotSpec K)) ProbComp := fun ⟨sIdx, _⟩ => pure (ks sIdx)
  i₀ + i₁

private theorem simulateQ_sessLift_keySlotImpl_fst {K α : Type} (ks : ℕ → K)
    (m : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) :
    Prod.fst <$> (simulateQ (sessLift (keySlotImpl K)) m).run ks =
      simulateQ (keySlotFixedImpl ks) m := by
  suffices h : (simulateQ (sessLift (keySlotImpl K)) m).run ks =
      (fun a => (a, ks)) <$> simulateQ (keySlotFixedImpl ks) m by
    rw [h, Functor.map_map]; simp
  induction m using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t _ ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    rw [StateT.run_bind, map_bind]
    rcases t with n | ⟨sIdx, u⟩
    · simp only [sessLift_inl, keySlotFixedImpl, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind]
      exact bind_congr ih
    · cases u
      have hstep : (sessLift (keySlotImpl K) (.inr ⟨sIdx, ()⟩)).run ks =
          Pure.pure (ks sIdx, ks) := by
        simp only [sessLift_inr, sessLiftCore, keySlotImpl]
        change (fun r : K × K => (r.1, Function.update ks sIdx r.2)) <$>
          (Pure.pure (ks sIdx, ks sIdx) : ProbComp (K × K)) = _
        simp
      simp only [monadLift_self, hstep, keySlotFixedImpl, QueryImpl.add_apply_inr]
      exact ih (ks sIdx)

/-! ### 2. `sampleT` Simulation & Post-Leak Helpers -/

private theorem sim_sampleT_of_inl {ι : Type} {tspec : OracleSpec.{0, 0} ι} {α : Type}
    [SampleableType α] (impl : QueryImpl (unifSpec + tspec) ProbComp)
    (hinl : ∀ n, impl (.inl n) = liftM (OracleSpec.query (spec := unifSpec) n)) :
    simulateQ impl (sampleT (tspec := tspec) α) = ($ᵗ α : ProbComp α) := by
  suffices h : ∀ oa : ProbComp α,
      simulateQ impl (liftM oa : OracleComp (unifSpec + tspec) α) = oa from h ($ᵗ α)
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t k ih =>
    change simulateQ impl
      ((liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) :
        OracleComp (unifSpec + tspec) _) >>=
          fun u => (liftM (k u) : OracleComp (unifSpec + tspec) α)) = _
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [hinl]; exact bind_congr ih

theorem sim_sampleT_inl {ι σ α : Type} {tspec : OracleSpec.{0, 0} ι} [SampleableType α]
    (impl : QueryImpl (unifSpec + tspec) (StateT σ ProbComp))
    (hinl : ∀ (n : ℕ) (s : σ), (impl (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, s)))
    (s : σ) :
    (simulateQ impl (sampleT (tspec := tspec) α)).run s =
      (($ᵗ α : ProbComp α) >>= fun a => pure (a, s)) := by
  suffices h : ∀ oa : ProbComp α,
      (simulateQ impl (liftM oa : OracleComp (unifSpec + tspec) α)).run s =
        (oa >>= fun a => pure (a, s)) from h ($ᵗ α)
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t k ih =>
    change (simulateQ impl
      ((liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) :
        OracleComp (unifSpec + tspec) _) >>=
          fun u => (liftM (k u) : OracleComp (unifSpec + tspec) α))).run s = _
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, hinl]; simp only [bind_assoc, pure_bind]; exact bind_congr ih

private theorem sim_sampleT_lImpl {α : Type} [SampleableType α] :
    simulateQ lImpl (sampleT (tspec := nilSpec) α) = ($ᵗ α : ProbComp α) :=
  sim_sampleT_of_inl lImpl fun _ => rfl

theorem sim_sampleT_fixed {K α : Type} [SampleableType α] (ks : ℕ → K) :
    simulateQ (keySlotFixedImpl ks) (sampleT (tspec := multiSessSpec (keySlotSpec K)) α) =
      ($ᵗ α : ProbComp α) :=
  sim_sampleT_of_inl (keySlotFixedImpl ks) fun _ => rfl

private abbrev lazySlotImpl (K : Type) [SampleableType K] :=
  sessLift (lazyInit ($ᵗ K : ProbComp K) (keySlotImpl K))

private theorem sim_sampleT_lazy_run {K α : Type} [SampleableType K] [SampleableType α]
    (tbl : ℕ → Option K) :
    (simulateQ (lazySlotImpl K) (sampleT (tspec := multiSessSpec (keySlotSpec K)) α)).run tbl =
      (($ᵗ α : ProbComp α) >>= fun a => Pure.pure (a, tbl)) :=
  sim_sampleT_inl (lazySlotImpl K) (fun _ _ => by
    simp [lazySlotImpl, sessLift_inl, StateT.run_monadLift, monadLift_self]) tbl

theorem ltOpt_mono_right (o : Option ℕ) {x y : ℕ} (h : ltOpt o x = true) (hle : x ≤ y) :
    ltOpt o y = true := by
  cases o with | none => rfl | some _ => simp [ltOpt] at h ⊢; omega

private theorem postLeak_epMgmt {St Msg C : Type} (tL : Option ℕ) (s s₁ : GameState St Msg C)
    (Δ qep : ℕ) (P : Party) (bad : Bool) (hpost : postLeak tL s = true)
    (h : s.epMgmt Δ qep P bad = some s₁) : postLeak tL s₁ = true := by
  unfold GameState.epMgmt GameState.leak at h
  split at h <;> split at h <;> cases h
  · split
    · cases hs : s.tL with
      | none => simp [postLeak, hs] at hpost
      | some _ => simp only [postLeak, hs] at hpost; exact ltOpt_mono_right tL hpost (Nat.le_max_left _ _)
    · exact hpost
  · exact hpost

theorem postLeak_afterCorr {St Msg C : Type} (tL : Option ℕ) (s : GameState St Msg C)
    (P : Party) (hpost : postLeak tL s = true) : postLeak tL (s.afterCorr P) = true := by
  unfold GameState.afterCorr
  cases hs : s.tL with
  | none => simp [postLeak, hs] at hpost
  | some _ => simp only [postLeak, hs] at hpost; exact ltOpt_mono_right tL hpost (Nat.le_max_left _ _)

/-! ### 3. Off-Range `0`-Query Bound, Lazy-to-Eager & Post-Leak/Halted Equivalence -/

section SlotProofs

variable {KC KR Γ T Sig SS RS M E CCoins K I : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]
  (gMain : Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
  (sIdxFn : ℕ → ℕ → ℕ) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool)

private def hooksLocalBucketBy :
    Hooks nilSpec (LocalBucketAuthState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS :=
  match gMain with
  | true => hooksLocalBucketAuthMain cka prng fs Δcka qep tL
  | false => hooksLocalBucketAuthForgedHdr cka prng fs Δcka qep tL

private abbrev SlotSpec (K : Type) := unifSpec + multiSessSpec (keySlotSpec K)
private abbrev LSt (T Sig K I : Type) := LocalBucketAuthState T Sig K I
private abbrev SSt (T Sig K I : Type) := LocalSlotState T Sig K I

local notation "hkL" => hooksLocalBucketBy gMain cka prng fs Δcka qep tL
local notation "hkS" => hooksLocalSlot gMain cka prng fs sIdxFn Δcka qep M_sess tL par
local notation "iL" => implLocalBucketAuthGen hkL Δcka qep (FSAEADScheme.maxSkip fs) tL (!gMain)
local notation "iS" => implLocalSlot gMain hkS Δcka qep (FSAEADScheme.maxSkip fs) tL

local macro "unfold_hk" : tactic =>
  `(tactic| dsimp only [hooksLocalBucketBy, hooksLocalBucketAuthMain,
    hooksLocalBucketAuthForgedHdr, hooksLocalBucketAuth, hooksLocalSlot])

private def localAuthBucketBy (lam : I) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    ProbComp Bool :=
  simulateQ lImpl do
    let (vs, h) ← (initLocalBucketAuth cka prng fs lam qep tL).run {}
    match vs with
    | none => return false
    | some (vA, vB) =>
      let g : Ctx Γ T Sig SS RS M E :=
        { st := fun P => match P with | .A => vA | .B => vB, b := false }
      let (_, es, winEp) ← (simulateQ iL A).run ({ g, h }, none)
      match winEp with
      | none => return false
      | some tWin =>
        return (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g &&
          (decide (Party.senderOf tWin == .A) == par))

private inductive ZeroOff {K α : Type} (M_sess : ℕ) : OracleComp (SlotSpec K) α → Prop where
  | pure (a : α) : ZeroOff M_sess (Pure.pure a)
  | query_bind {t : (SlotSpec K).Domain} {k : (SlotSpec K).Range t → OracleComp (SlotSpec K) α}
      (ht : sessOffRange M_sess t = false) (hk : ∀ y, ZeroOff M_sess (k y)) :
      ZeroOff M_sess (liftM (OracleSpec.query t) >>= k)

private theorem ZeroOff.bind {K α β : Type} {M_sess : ℕ}
    {mx : OracleComp (SlotSpec K) α} {f : α → OracleComp (SlotSpec K) β}
    (h : ZeroOff M_sess mx) (hf : ∀ a, ZeroOff M_sess (f a)) : ZeroOff M_sess (mx >>= f) := by
  induction h with
  | pure a => rw [pure_bind]; exact hf a
  | query_bind ht _ ih => rw [bind_assoc]; exact .query_bind ht ih

private theorem ZeroOff.query_false {K : Type} {M_sess : ℕ} (t : (SlotSpec K).Domain)
    (ht : sessOffRange M_sess t = false) :
    ZeroOff M_sess (liftM (OracleSpec.query t) : OracleComp (SlotSpec K) _) := by
  rw [← bind_pure (liftM (OracleSpec.query t) : OracleComp (SlotSpec K) _)]
  exact .query_bind ht .pure

private theorem ZeroOff.to_isQueryBoundP {K α : Type} {M_sess : ℕ}
    {oa : OracleComp (SlotSpec K) α} (h : ZeroOff M_sess oa) :
    oa.IsQueryBoundP (fun t => sessOffRange M_sess t = true) 0 := by
  induction h with
  | pure _ => exact isQueryBoundP_pure _ _ 0
  | query_bind ht _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [ht]), fun y => by simpa [ht] using ih y⟩

private theorem ZeroOff.sampleT_run {K HS α : Type} (M_sess : ℕ) [SampleableType α] (h : HS) :
    ZeroOff M_sess
      ((StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec K)) α)).run h) := by
  rw [StateT.run_lift]
  suffices hs : ∀ oa : ProbComp α, ZeroOff M_sess (liftM oa : OracleComp (SlotSpec K) α) from
    (hs ($ᵗ α)).bind fun a => .pure (a, h)
  intro oa; induction oa using OracleComp.inductionOn with
  | pure a => exact .pure a
  | query_bind t _ ih => exact (ZeroOff.query_false (.inl t) rfl).bind ih

private theorem ZeroOff.sampleOrSlot_run (useSlot : Bool) (sIdx : ℕ) (st : SSt T Sig K I) :
    ZeroOff M_sess ((sampleOrSlot M_sess useSlot sIdx).run st) := by
  by_cases hc : (useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx) = true
  · rw [sampleOrSlot_pos_run M_sess useSlot sIdx st hc]
    have hoff : sessOffRange M_sess (.inr ⟨sIdx, ()⟩ : (SlotSpec K).Domain) = false := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp [sessOffRange, Nat.not_le.mpr hc.1.2]
    exact (ZeroOff.query_false _ hoff).bind fun _ => .pure _
  · dsimp only [sampleOrSlot]; rw [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ZeroOff.sampleT_run M_sess st

private theorem ZeroOff.lookup_run (useSlot : Bool) (t0 : ℕ) (ik : I) (st : SSt T Sig K I) :
    ZeroOff M_sess ((lookupLocalSlotF gMain sIdxFn M_sess useSlot t0 ik).run st) := by
  cases gMain <;> dsimp only [lookupLocalSlotF] <;>
    rw [StateT.run_bind, StateT.run_get, pure_bind] <;>
    cases (st.loc.fTable t0).lookup ik with
    | some _ =>
      try split_ifs
      all_goals try simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      all_goals exact .pure _
    | none =>
      rw [StateT.run_bind]
      exact (ZeroOff.sampleOrSlot_run M_sess _ _ st).bind fun _ => by
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact .pure _

private theorem ZeroOff.root_run (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) (st : SSt T Sig K I) :
    ZeroOff M_sess
      ((rootLocalSlot gMain prng sIdxFn Δcka qep M_sess tL par t0 pl ik0 σ0).run st) := by
  dsimp only [rootLocalSlot]; split
  · exact .pure _
  · split
    · rw [StateT.run_bind]
      refine (ZeroOff.sampleT_run M_sess st).bind fun p1 => ?_
      rw [StateT.run_bind]
      exact (ZeroOff.sampleOrSlot_run M_sess _ _ p1.2).bind fun _ => .pure _
    · split
      · rw [StateT.run_bind]
        exact (ZeroOff.lookup_run gMain sIdxFn M_sess _ _ _ st).bind fun _ => .pure _
      · exact .pure _

private theorem ZeroOff.vRecv_run (ctx : Ctx Γ T Sig SS RS M E) (P : Party)
    (vp : VP Γ T Sig SS RS) (c : Header T × E) (rec : Option (Record M (Header T × E)))
    (st : SSt T Sig K I) :
    ZeroOff M_sess ((vRecv hkS ctx P vp c rec).run st) := by
  rw [vRecv_eq_bind]; split
  · exact .pure _
  · rw [StateT.run_bind]
    refine (?_ : ZeroOff M_sess ((vRecvStep1 hkS ctx P vp c).run st)).bind fun p => ?_
    · unfold vRecvStep1; by_cases hnew : c.1.1 = vp.tcur + 1
      · simp only [hnew, ↓reduceIte]
        cases c.1.2 with
        | none => exact .pure _
        | some Tn =>
          rw [StateT.run_bind]
          refine (?_ : ZeroOff M_sess _).bind fun p0 => by
            rcases p0.1 with _ | (_ | ⟨_, _, _⟩) <;> exact .pure _
          cases gMain <;> dsimp only [hooksLocalSlot] <;>
            simp only [StateT.run_bind, StateT.run_get, pure_bind] <;> split
          · exact .pure _
          · split_ifs
            all_goals first
              | exact .pure _
              | (rw [StateT.run_bind]
                 exact (ZeroOff.lookup_run false sIdxFn M_sess _ _ _ st).bind fun _ => .pure _)
          · exact .pure _
          · split <;> exact .pure _
      · simp only [hnew, ↓reduceIte]; exact .pure _
    · rcases p.1 with _ | (_ | s1)
      · exact .pure _
      · exact .pure _
      · dsimp only; cases s1.vR c.1.1 with
        | none => exact .pure _
        | some rs =>
          dsimp only [hooksLocalSlot]; simp only [pure_bind]
          rcases fs.receive rs c.1 c.2 with _ | ⟨_, _, _⟩ <;> exact .pure _

private theorem localAuthBucketSlot_offRange (lam : I)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    (localAuthBucketSlot gMain cka prng fs lam sIdxFn Δcka qep M_sess tL par A).IsQueryBoundP
      (fun t => sessOffRange M_sess t = true) 0 := by
  apply ZeroOff.to_isQueryBoundP; dsimp only [localAuthBucketSlot]
  have hinit : ZeroOff M_sess
      ((initLocalSlot gMain cka prng fs lam sIdxFn Δcka qep M_sess tL par).run {}) := by
    dsimp only [initLocalSlot]; rw [StateT.run_bind]
    refine (ZeroOff.sampleT_run (K := K) (α := KR) M_sess _).bind fun p1 => ?_
    rw [StateT.run_bind]
    refine (ZeroOff.sampleT_run (K := K) (α := KC) M_sess p1.2).bind fun p2 => ?_
    rw [StateT.run_bind]
    exact (ZeroOff.root_run gMain prng sIdxFn Δcka qep M_sess tL par 0 false lam
      (prng.init p1.1) p2.2).bind fun ⟨⟨_, _⟩, _⟩ => .pure _
  have hvSend : ∀ ctx P vp m pair r0 st, ZeroOff M_sess ((vSend hkS ctx P vp m pair r0).run st) := by
    intro ctx P vp m pair r0 st; rw [vSend_eq_bind, StateT.run_bind]
    refine (?_ : ZeroOff M_sess ((vSendStep1 hkS ctx P vp r0).run st)).bind fun p => by
      rcases p.1 with _ | s1
      · exact .pure _
      · dsimp only; cases s1.vS <;> simp [hooksLocalSlot] <;> exact .pure _
    unfold vSendStep1; split
    · rw [StateT.run_bind]
      refine ZeroOff.bind ?_ fun p => by rcases p.1 with _ | ⟨_, _, _, _⟩ <;> exact .pure _
      dsimp only [hooksLocalSlot]; cases r0 with
      | none =>
        rw [StateT.run_bind]
        refine (ZeroOff.sampleT_run M_sess st).bind fun ⟨_, st'⟩ => ?_
        rw [StateT.run_bind]
        exact (ZeroOff.root_run gMain prng sIdxFn Δcka qep M_sess tL par _ _ _ _ st').bind
          fun ⟨⟨_, _⟩, _⟩ => by simp; exact .pure _
      | some _ =>
        simp only [StateT.run_bind, StateT.run_pure, pure_bind]
        exact (ZeroOff.root_run gMain prng sIdxFn Δcka qep M_sess tL par _ _ _ _ st).bind
          fun ⟨⟨_, _⟩, _⟩ => by simp; exact .pure _
    · exact .pure _
  have hsim : ∀ (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
      (s : LocalSlotEState Γ T Sig SS RS M E K I), ZeroOff M_sess ((simulateQ iS oa).run s) := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure a => intro s; exact .pure (a, s)
    | query_bind t _ ih =>
      intro ⟨es0, we0⟩; rw [simulateQ_query_bind]
      dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      rw [StateT.run_bind]; refine ZeroOff.bind ?_ fun p => ih p.1 p.2
      rcases t with n | ((((⟨P, m, r⟩ | ⟨_, _, _, _⟩) | x) | x) | P)
      · dsimp only [implLocalSlot, QueryImpl.add_apply_inl]; rw [StateT.run_lift]
        exact (ZeroOff.query_false (.inl n) rfl).bind fun _ => .pure _
      · dsimp only [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
        rw [StateT.run_bind, StateT.run_get, pure_bind]; split
        · exact .pure _
        · split
          · exact .pure _
          · rw [StateT.run_bind, StateT.run_lift]
            exact ((hvSend _ P _ m none r es0.h).bind fun _ => .pure _).bind
              fun ⟨⟨res, _⟩, _⟩ => by cases res <;> simp <;> exact .pure _
      · dsimp only [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; exact .pure _
      · dsimp only [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
        rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, bind_assoc]
        refine (?_ : ZeroOff M_sess ((deliverE hkS fs.maxSkip (bucketAuthCfg Δcka tL) x).run es0)).bind
          fun _ => by simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure]; exact .pure _
        dsimp only [deliverE]; rw [StateT.run_bind, StateT.run_get, pure_bind]; split
        · exact .pure _
        · cases es0.g.inTransit x.1.other x.2 with
          | none => exact .pure _
          | some _ =>
            rw [run_liftH_bind]
            refine (ZeroOff.vRecv_run gMain cka prng fs sIdxFn Δcka qep M_sess tL par
              _ _ _ _ _ es0.h).bind fun p => ?_
            rcases p.1 with _ | (_ | ⟨_, _, _, _⟩)
            · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
              exact .pure _
            · dsimp only
              split <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
                exact .pure _
            · dsimp only [commitE, hooksLocalSlot]; split <;> exact .pure _
      · dsimp only [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
        rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, bind_assoc]
        refine (?_ : ZeroOff M_sess ((injectE hkS (2 + Δcka) qep (bucketAuthCfg Δcka tL) x).run es0)).bind
          fun _ => by simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure]; exact .pure _
        dsimp only [injectE]; rw [StateT.run_bind, StateT.run_get, pure_bind]; split
        · exact .pure _
        · rw [run_liftH_bind]
          refine (ZeroOff.vRecv_run gMain cka prng fs sIdxFn Δcka qep M_sess tL par
            _ _ _ _ _ es0.h).bind fun p => ?_
          rcases p.1 with _ | (_ | ⟨_, _, _, _⟩)
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact .pure _
          · exact .pure _
          · dsimp only; split_ifs <;>
              simp only [commitE, hooksLocalSlot, StateT.run_bind, StateT.run_modify,
                StateT.run_pure, pure_bind] <;> exact .pure _
      · dsimp only [implLocalSlot, QueryImpl.add_apply_inr]
        rw [StateT.run_bind, StateT.run_get, pure_bind]; split
        · exact .pure _
        · cases gMain <;> dsimp only [hooksLocalSlot]
          · split <;> simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
              pure_bind] <;> exact .pure _
          · simp; exact .pure _
  exact hinit.bind fun ⟨vs, _⟩ => by
    rcases vs with _ | ⟨_, _⟩
    · exact .pure _
    · exact (hsim A _).bind fun _ => .pure _

private def EqDistRel {α β : Type} (R : α → β → Prop) (mL : ProbComp α) (mR : ProbComp β) : Prop :=
  ∀ (fL : α → ProbComp Bool) (fR : β → ProbComp Bool),
    (∀ a b, R a b → 𝒟[fL a] = 𝒟[fR b]) → 𝒟[mL >>= fL] = 𝒟[mR >>= fR]

private theorem EqDistRel.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    EqDistRel R (Pure.pure a) (Pure.pure b) := fun _ _ hf => by simp only [pure_bind]; exact hf a b h

private theorem EqDistRel.bind {α₁ β₁ α₂ β₂ : Type} {R₁ : α₁ → β₁ → Prop} {R₂ : α₂ → β₂ → Prop}
    {mL : ProbComp α₁} {mR : ProbComp β₁} {kL : α₁ → ProbComp α₂} {kR : β₁ → ProbComp β₂}
    (hm : EqDistRel R₁ mL mR) (hk : ∀ a b, R₁ a b → EqDistRel R₂ (kL a) (kR b)) :
    EqDistRel R₂ (mL >>= kL) (mR >>= kR) := fun fL fR hf => by
  simp only [bind_assoc]
  exact hm (fun a => kL a >>= fL) (fun b => kR b >>= fR) fun a b hab => hk a b hab fL fR hf

private def LazySlotSync (tbl : ℕ → Option K) (st : SSt T Sig K I) (hLoc : LSt T Sig K I) : Prop :=
  st.loc = hLoc ∧ ∀ i, st.usedSlot i = false → tbl i = none

private def HMRel {α : Type} : (α × LSt T Sig K I) → ((α × SSt T Sig K I) × (ℕ → Option K)) → Prop :=
  fun ⟨aL, hLoc⟩ ⟨⟨aR, st⟩, tbl⟩ => aL = aR ∧ LazySlotSync tbl st hLoc

private def EStateRel {α : Type} :
    (α × EState (VP Γ T Sig SS RS) M (Header T × E) (LSt T Sig K I)) →
    ((α × EState (VP Γ T Sig SS RS) M (Header T × E) (SSt T Sig K I)) × (ℕ → Option K)) → Prop :=
  fun ⟨aL, esL⟩ ⟨⟨aR, esR⟩, tbl⟩ =>
    aL = aR ∧ esL.g = esR.g ∧ esL.abort = esR.abort ∧ LazySlotSync tbl esR.h esL.h

private theorem eqDist_hm_pure {α : Type} {a : α}
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel HMRel (simulateQ lImpl ((Pure.pure a : HM nilSpec (LSt T Sig K I) α).run hLoc))
      ((simulateQ (lazySlotImpl K) ((Pure.pure a : SlotHM T Sig K I α).run st)).run tbl) := by
  simp only [StateT.run_pure, simulateQ_pure]; exact .pure ⟨rfl, hsync⟩

private theorem eqDist_es_pure {α : Type} {a : α} {g : Ctx Γ T Sig SS RS M E} {abort : Bool}
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel EStateRel
      (simulateQ lImpl ((Pure.pure a :
        StateT (EState (VP Γ T Sig SS RS) M (Header T × E) (LSt T Sig K I))
          (OracleComp (unifSpec + nilSpec)) α).run { g, h := hLoc, abort }))
      ((simulateQ (lazySlotImpl K) ((Pure.pure a :
        StateT (EState (VP Γ T Sig SS RS) M (Header T × E) (SSt T Sig K I))
          (OracleComp (SlotSpec K)) α).run { g, h := st, abort })).run tbl) := by
  simp only [StateT.run_pure, simulateQ_pure]; exact .pure ⟨rfl, rfl, rfl, hsync⟩

private theorem eqDist_sampleT_hm {α : Type} [SampleableType α]
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel HMRel (simulateQ lImpl ((StateT.lift (sampleT (tspec := nilSpec) α)).run hLoc))
      ((simulateQ (lazySlotImpl K)
        ((StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec K)) α)).run st)).run tbl) :=
  fun _ _ hf => by
    simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl, StateT.run_bind,
      sim_sampleT_lazy_run, bind_assoc, pure_bind]
    exact evalDist_bind_congr _ _ _ fun a => hf (a, hLoc) ((a, st), tbl) ⟨rfl, hsync⟩

private theorem eqDist_sampleOrSlot (useSlot : Bool) (sIdx : ℕ)
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel HMRel (simulateQ lImpl ((StateT.lift (sampleT (tspec := nilSpec) K)).run hLoc))
      ((simulateQ (lazySlotImpl K) ((sampleOrSlot M_sess useSlot sIdx).run st)).run tbl) := by
  by_cases hc : (useSlot && decide (sIdx < M_sess) && !st.usedSlot sIdx) = true
  · have htbl : tbl sIdx = none := hsync.2 sIdx (by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2)
    rw [sampleOrSlot_pos_run M_sess useSlot sIdx st hc]; intro fL fR hf
    have hL : (simulateQ lImpl ((StateT.lift (sampleT (tspec := nilSpec) K)).run hLoc) >>= fL) =
        (($ᵗ K : ProbComp K) >>= fun k => fL (k, hLoc)) := by
      simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl,
        bind_assoc, pure_bind]
    have hq : (lazySlotImpl K (.inr ⟨sIdx, ()⟩)).run tbl =
        (($ᵗ K : ProbComp K) >>= fun (k : (SlotSpec K).Range (.inr ⟨sIdx, ()⟩)) =>
          Pure.pure (k, Function.update tbl sIdx (some (k : K)))) := by
      simp [-bind_pure_comp, lazySlotImpl, sessLift_inr, sessLiftCore, lazyInit, keySlotImpl,
        htbl, map_eq_bind_pure_comp]
      refine bind_congr fun k => ?_
      change (Pure.pure (k, k) : ProbComp ((keySlotSpec K).Range () × K)) >>= _ = _; rw [pure_bind]
    have hR : (((simulateQ (lazySlotImpl K) ((query (spec := SlotSpec K) (.inr ⟨sIdx, ()⟩)) >>=
          fun (k : (SlotSpec K).Range (.inr ⟨sIdx, ()⟩)) =>
            Pure.pure ((k : K), { st with usedSlot := Function.update st.usedSlot sIdx true }))).run tbl) >>= fR) =
        (($ᵗ K : ProbComp K) >>= fun k =>
          fR ((k, { st with usedSlot := Function.update st.usedSlot sIdx true }),
            Function.update tbl sIdx (some k))) := by
      erw [simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      erw [StateT.run_bind, hq]; simp only [simulateQ_pure, StateT.run_pure]; erw [bind_assoc, bind_assoc]
      exact bind_congr fun k => by erw [pure_bind, pure_bind]; rfl
    erw [hL, hR]
    refine evalDist_bind_congr _ _ _ fun k =>
      hf (k, hLoc) ((k, { st with usedSlot := Function.update st.usedSlot sIdx true }),
        Function.update tbl sIdx (some k)) ⟨rfl, hsync.1, fun i hi => ?_⟩
    by_cases his : i = sIdx
    · subst his; simp at hi
    · simp only [Function.update_of_ne his] at hi ⊢; exact hsync.2 i hi
  · dsimp only [sampleOrSlot]; rw [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact eqDist_sampleT_hm hsync

private theorem eqDist_hm_bind {α β : Type}
    {mL : HM nilSpec (LSt T Sig K I) α} {mR : SlotHM T Sig K I α}
    {kL : α → HM nilSpec (LSt T Sig K I) β} {kR : α → SlotHM T Sig K I β}
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hm : EqDistRel HMRel (simulateQ lImpl (mL.run hLoc))
      ((simulateQ (lazySlotImpl K) (mR.run st)).run tbl))
    (hk : ∀ x tbl' st' hLoc', LazySlotSync tbl' st' hLoc' →
      EqDistRel HMRel (simulateQ lImpl ((kL x).run hLoc'))
        ((simulateQ (lazySlotImpl K) ((kR x).run st')).run tbl')) :
    EqDistRel HMRel (simulateQ lImpl ((mL >>= kL).run hLoc))
      ((simulateQ (lazySlotImpl K) ((mR >>= kR).run st)).run tbl) := by
  simp only [StateT.run_bind, simulateQ_bind]
  exact hm.bind fun ⟨xL, hLoc'⟩ ⟨⟨xR, st'⟩, tbl'⟩ ⟨hx, hsync'⟩ => by
    subst hx; exact hk xL tbl' st' hLoc' hsync'

private theorem eqDist_lookup (useSlot : Bool) (t0 : ℕ) (ik : I)
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel HMRel (simulateQ lImpl ((lookupLocalBucketAuthF t0 ik).run hLoc))
      ((simulateQ (lazySlotImpl K) ((lookupLocalSlotF gMain sIdxFn M_sess useSlot t0 ik).run st)).run tbl) := by
  cases gMain <;> dsimp only [lookupLocalBucketAuthF, lookupLocalSlotF] <;>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.1] <;>
    cases (hLoc.fTable t0).lookup ik with
    | some _ =>
      try (by_cases hc : (useSlot && !(st.sessions t0).contains ik) = true <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind])
      all_goals exact eqDist_hm_pure ⟨hsync.1, hsync.2⟩
    | none =>
      exact eqDist_hm_bind (eqDist_sampleOrSlot M_sess _ _ hsync) fun _ _ _ _ h1 => by
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
        exact .pure ⟨rfl, by rw [h1.1], h1.2⟩

private theorem eqDist_root (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig)
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel HMRel (simulateQ lImpl ((rootLocalBucketAuth prng qep tL t0 pl ik0 σ0).run hLoc))
      ((simulateQ (lazySlotImpl K)
        ((rootLocalSlot gMain prng sIdxFn Δcka qep M_sess tL par t0 pl ik0 σ0).run st)).run tbl) := by
  dsimp only [rootLocalBucketAuth, rootLocalSlot]; split
  · exact eqDist_hm_pure hsync
  · split
    · exact eqDist_hm_bind (eqDist_sampleT_hm hsync) fun _ _ _ _ h1 =>
        eqDist_hm_bind (eqDist_sampleOrSlot M_sess _ _ h1) fun _ _ _ _ h2 => eqDist_hm_pure h2
    · split
      · exact eqDist_hm_bind (eqDist_lookup gMain sIdxFn M_sess _ t0 ik0 hsync)
          fun _ _ _ _ h1 => eqDist_hm_pure h1
      · exact eqDist_hm_pure hsync

private theorem eqDist_vRecv (ctx : Ctx Γ T Sig SS RS M E) (P : Party)
    (vp : VP Γ T Sig SS RS) (c : Header T × E) (rec : Option (Record M (Header T × E)))
    {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel HMRel (simulateQ lImpl ((vRecv hkL ctx P vp c rec).run hLoc))
      ((simulateQ (lazySlotImpl K) ((vRecv hkS ctx P vp c rec).run st)).run tbl) := by
  rw [vRecv_eq_bind, vRecv_eq_bind]
  by_cases hbad : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp only [hbad, ↓reduceIte]; exact eqDist_hm_pure hsync
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    refine eqDist_hm_bind (K := K) ?_ fun s1? _ _ _ h1 => ?_
    · unfold vRecvStep1; by_cases hnew : c.1.1 = vp.tcur + 1
      · simp only [hnew, ↓reduceIte]; cases c.1.2 with
        | none => exact eqDist_hm_pure hsync
        | some Tn =>
          refine eqDist_hm_bind (K := K) ?_ fun sr _ _ _ h1 => by
            rcases sr with _ | (_ | ⟨_, _, _⟩) <;> exact eqDist_hm_pure h1
          cases gMain
          · unfold_hk; simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.1]
            cases hLoc.cache (vp.tcur + 1) with
            | some entry =>
              rcases entry with ⟨tC, _, _⟩
              by_cases htc : tC = Tn <;> simp only [htc, ↓reduceIte]
              · exact eqDist_hm_pure hsync
              · split_ifs
                all_goals first
                  | exact eqDist_hm_pure hsync
                  | exact eqDist_hm_bind (eqDist_lookup false sIdxFn M_sess _ _ _ hsync)
                      fun _ _ _ _ h1 => eqDist_hm_pure h1
            | none =>
              dsimp only; split_ifs
              all_goals first
                | exact eqDist_hm_pure hsync
                | exact eqDist_hm_bind (eqDist_lookup false sIdxFn M_sess _ _ _ hsync)
                    fun _ _ _ _ h1 => eqDist_hm_pure h1
          · unfold_hk; simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.1]
            cases hLoc.cache (vp.tcur + 1) with
            | none => dsimp only; split <;> exact eqDist_hm_pure hsync
            | some entry =>
              rcases entry with ⟨tC, _, _⟩
              by_cases htc : tC = Tn <;> simp only [htc, ↓reduceIte]
              · exact eqDist_hm_pure hsync
              · split <;> exact eqDist_hm_pure hsync
      · simp only [hnew, ↓reduceIte]; exact eqDist_hm_pure hsync
    · rcases s1? with _ | (_ | s1)
      · exact eqDist_hm_pure h1
      · exact eqDist_hm_pure h1
      · dsimp only; cases s1.vR c.1.1 with
        | none => exact eqDist_hm_pure h1
        | some rs =>
          cases gMain <;> unfold_hk <;> simp only [pure_bind] <;>
            (rcases fs.receive rs c.1 c.2 with _ | ⟨_, _, _⟩ <;> exact eqDist_hm_pure h1)

private theorem eqDist_deliverE (x : Party × (Header T × E)) (g : Ctx Γ T Sig SS RS M E)
    (abort : Bool) {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel EStateRel
      (simulateQ lImpl ((deliverE hkL fs.maxSkip (bucketAuthCfg Δcka tL) x).run { g, h := hLoc, abort }))
      ((simulateQ (lazySlotImpl K)
        ((deliverE hkS fs.maxSkip (bucketAuthCfg Δcka tL) x).run { g, h := st, abort })).run tbl) := by
  dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
  · exact eqDist_es_pure hsync
  · cases g.inTransit x.1.other x.2 with
    | none => exact eqDist_es_pure hsync
    | some r =>
      rw [run_liftH_bind, run_liftH_bind]; simp only [simulateQ_bind, StateT.run_bind]
      refine (eqDist_vRecv gMain cka prng fs sIdxFn Δcka qep M_sess tL par g x.1 (g.st x.1)
        x.2 (some r) hsync).bind fun ⟨vL, _⟩ ⟨⟨vR, _⟩, _⟩ ⟨hv, h1⟩ => ?_
      subst hv; rcases vL with _ | (_ | ⟨_, _, _, _⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, simulateQ_pure]
        exact .pure ⟨rfl, rfl, rfl, h1⟩
      · dsimp only
        split <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, simulateQ_pure] <;> exact .pure ⟨rfl, rfl, rfl, h1⟩
      · cases gMain <;> unfold_hk <;> dsimp only [commitE, liftH] <;>
          (split <;> simp <;> exact .pure ⟨rfl, rfl, rfl, h1⟩)

private theorem eqDist_injectE (x : Party × (Header T × E)) (g : Ctx Γ T Sig SS RS M E)
    (abort : Bool) {tbl : ℕ → Option K} {st : SSt T Sig K I} {hLoc : LSt T Sig K I}
    (hsync : LazySlotSync tbl st hLoc) :
    EqDistRel EStateRel
      (simulateQ lImpl ((injectE hkL (2 + Δcka) qep (bucketAuthCfg Δcka tL) x).run { g, h := hLoc, abort }))
      ((simulateQ (lazySlotImpl K)
        ((injectE hkS (2 + Δcka) qep (bucketAuthCfg Δcka tL) x).run { g, h := st, abort })).run tbl) := by
  dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
  · exact eqDist_es_pure hsync
  · rw [run_liftH_bind, run_liftH_bind]; simp only [simulateQ_bind, StateT.run_bind]
    refine (eqDist_vRecv gMain cka prng fs sIdxFn Δcka qep M_sess tL par g x.1 (g.st x.1)
      x.2 none hsync).bind fun ⟨vL, _⟩ ⟨⟨vR, _⟩, _⟩ ⟨hv, h1⟩ => ?_
    subst hv; rcases vL with _ | (_ | ⟨_, _, _, _⟩)
    · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
        pure_bind, simulateQ_pure]
      exact .pure ⟨rfl, rfl, rfl, h1⟩
    · exact eqDist_es_pure h1
    · dsimp only; split_ifs
      all_goals first
        | (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
           exact .pure ⟨rfl, rfl, rfl, h1⟩)
        | (cases gMain <;> unfold_hk <;> dsimp only [commitE, liftH] <;>
            (simp; exact .pure ⟨rfl, rfl, rfl, h1⟩))

private theorem localAuthBucketSlot_lazy_eq (lam : I)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthBucketBy gMain cka prng fs Δcka qep tL par lam A] =
      𝒟[Prod.fst <$> (simulateQ (sessLift (lazyInit ($ᵗ K : ProbComp K) (keySlotImpl K)))
        (localAuthBucketSlot gMain cka prng fs lam sIdxFn Δcka qep M_sess tL par A)).run
        (fun _ => none)] := by
  have hinit : EqDistRel HMRel
      (simulateQ lImpl ((initLocalBucketAuth cka prng fs lam qep tL).run {}))
      ((simulateQ (lazySlotImpl K)
        ((initLocalSlot gMain cka prng fs lam sIdxFn Δcka qep M_sess tL par).run {})).run
        (fun _ => none)) := by
    dsimp only [initLocalBucketAuth, initLocalSlot]
    have hsync0 : LazySlotSync (K := K) (fun _ => none) ({} : SSt T Sig K I) {} :=
      ⟨rfl, fun _ _ => rfl⟩
    exact eqDist_hm_bind (eqDist_sampleT_hm hsync0) fun kr _ _ _ h1 =>
      eqDist_hm_bind (eqDist_sampleT_hm h1) fun _ _ _ _ h2 =>
      eqDist_hm_bind (eqDist_root gMain prng sIdxFn Δcka qep M_sess tL par
        0 false lam (prng.init kr) h2) fun ⟨_, _⟩ _ _ _ h3 => eqDist_hm_pure h3
  have hvSend : ∀ ctx P vp m pair r0 {tbl st hLoc}, LazySlotSync tbl st hLoc →
      EqDistRel HMRel (simulateQ lImpl ((vSend hkL ctx P vp m pair r0).run hLoc))
        ((simulateQ (lazySlotImpl K) ((vSend hkS ctx P vp m pair r0).run st)).run tbl) := by
    intro ctx P vp m pair r0 tbl st hLoc hsync; rw [vSend_eq_bind, vSend_eq_bind]
    refine eqDist_hm_bind ?_ fun s1? _ _ _ h1 => by
      rcases s1? with _ | s1
      · exact eqDist_hm_pure h1
      · dsimp only
        cases s1.vS <;> cases gMain <;> unfold_hk <;> simp <;> exact EqDistRel.pure ⟨rfl, h1⟩
    unfold vSendStep1; split
    · refine eqDist_hm_bind ?_ fun res _ _ _ h1 => by
        rcases res with _ | ⟨_, _, _, _⟩ <;> exact eqDist_hm_pure h1
      cases r0 <;> cases gMain <;> unfold_hk <;>
        (first
          | exact eqDist_hm_bind (eqDist_sampleT_hm hsync) fun _ _ _ _ h1 =>
              eqDist_hm_bind (eqDist_root _ prng sIdxFn Δcka qep M_sess tL par _ _ _ _ h1)
                fun ⟨_, _⟩ _ _ _ h2 => by
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
                  exact EqDistRel.pure ⟨rfl, by rw [h2.1], h2.2⟩
          | (simp only [pure_bind]
             exact eqDist_hm_bind (eqDist_root _ prng sIdxFn Δcka qep M_sess tL par _ _ _ _ hsync)
               fun ⟨_, _⟩ _ _ _ h2 => by
                 simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
                 exact EqDistRel.pure ⟨rfl, by rw [h2.1], h2.2⟩))
    · exact eqDist_hm_pure hsync
  let StepRel {α : Type} (pL : α × LocalBucketAuthEState Γ T Sig SS RS M E K I)
      (pR : (α × LocalSlotEState Γ T Sig SS RS M E K I) × (ℕ → Option K)) : Prop :=
    pL.1 = pR.1.1 ∧ pL.2.2 = pR.1.2.2 ∧ pL.2.1.g = pR.1.2.1.g ∧
    pL.2.1.abort = pR.1.2.1.abort ∧ LazySlotSync pR.2 pR.1.2.1.h pL.2.1.h
  have hsim : ∀ (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
      g abort winEp tbl st hLoc, LazySlotSync tbl st hLoc →
      EqDistRel StepRel
        (simulateQ lImpl ((simulateQ iL oa).run ({ g, h := hLoc, abort }, winEp)))
        ((simulateQ (lazySlotImpl K) ((simulateQ iS oa).run ({ g, h := st, abort }, winEp))).run tbl) := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _ _ _ _ _ _ hsync
      simp only [simulateQ_pure, StateT.run_pure]; exact .pure ⟨rfl, rfl, rfl, rfl, hsync⟩
    | query_bind t _ ih =>
      intro g abort winEp tbl st hLoc hsync
      rw [simulateQ_query_bind, simulateQ_query_bind]
      dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      rw [StateT.run_bind, StateT.run_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind]
      refine EqDistRel.bind (R₁ := StepRel) ?_ fun ⟨uL, ⟨esL, weL⟩⟩ ⟨⟨uR, ⟨esR, weR⟩⟩, tbl'⟩ h => by
        rcases h with ⟨rfl, rfl, hg, hab, hsync'⟩; cases esL; cases esR
        dsimp only at hg hab hsync'; subst hg hab; exact ih uL _ _ weL tbl' _ _ hsync'
      rcases t with n | ((((⟨P, m, r⟩ | ⟨_, _, _, _⟩) | x) | x) | P)
      · dsimp only [implLocalBucketAuthGen, implLocalSlot, QueryImpl.add_apply_inl]; intro fL fR hf
        simp [-bind_pure_comp, lImpl, lazySlotImpl, sessLift_inl, map_eq_bind_pure_comp]
        exact evalDist_bind_congr _ _ _ fun u =>
          hf (u, ({ g, h := hLoc, abort }, winEp))
            ((u, ({ g, h := st, abort }, winEp)), tbl) ⟨rfl, rfl, rfl, rfl, hsync⟩
      · dsimp only [implLocalBucketAuthGen, implLocalSlot, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hh : (abort || g.win) = true
        · simp only [hh, ↓reduceIte, StateT.run_pure, simulateQ_pure]
          exact .pure ⟨rfl, rfl, rfl, rfl, hsync⟩
        · simp only [hh, Bool.false_eq_true, ↓reduceIte]
          cases g.epMgmt (2 + Δcka) qep P r.isSome with
          | none =>
            simp only [StateT.run_pure, simulateQ_pure]; exact .pure ⟨rfl, rfl, rfl, rfl, hsync⟩
          | some s1 =>
            simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind]
            exact (hvSend s1 P (s1.st P) m none r hsync).bind
              fun ⟨resL, _⟩ ⟨⟨resR, _⟩, _⟩ ⟨hres, hsync'⟩ => by
                subst hres; rcases resL with _ | ⟨_, _⟩ <;> simp <;>
                  exact .pure ⟨rfl, rfl, rfl, rfl, hsync'⟩
      · dsimp only [implLocalBucketAuthGen, implLocalSlot, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl]
        simp only [StateT.run_pure, simulateQ_pure]; exact .pure ⟨rfl, rfl, rfl, rfl, hsync⟩
      · dsimp only [implLocalBucketAuthGen, implLocalSlot, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind,
          simulateQ_bind]
        exact (eqDist_deliverE gMain cka prng fs sIdxFn Δcka qep M_sess tL par x g abort
          hsync).bind fun ⟨outL, _⟩ ⟨⟨outR, _⟩, _⟩ ⟨hout, hg', hab', hsync'⟩ => by
          subst hout; simp only [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]
          exact .pure ⟨rfl, rfl, hg', hab', hsync'⟩
      · dsimp only [implLocalBucketAuthGen, implLocalSlot, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind,
          simulateQ_bind]
        exact (eqDist_injectE gMain cka prng fs sIdxFn Δcka qep M_sess tL par x g abort
          hsync).bind fun ⟨outL, _⟩ ⟨⟨outR, _⟩, _⟩ ⟨hout, hg', hab', hsync'⟩ => by
          subst hout
          cases gMain <;>
            simp only [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure, hsync.1, hg',
              Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_true] <;>
            exact .pure ⟨rfl, rfl, hg', hab', hsync'⟩
      · dsimp only [implLocalBucketAuthGen, implLocalSlot, QueryImpl.add_apply_inr]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hskip : (abort || g.win || !(g.corrAllowed P)) = true
        · simp only [hskip, ↓reduceIte, StateT.run_pure, simulateQ_pure]
          exact .pure ⟨rfl, rfl, rfl, rfl, hsync⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          cases gMain <;> unfold_hk
          · split <;> simp only [StateT.run_lift, StateT.run_bind, StateT.run_set, StateT.run_pure,
              pure_bind, simulateQ_pure] <;> exact .pure ⟨rfl, rfl, rfl, rfl, hsync⟩
          · simp; exact .pure ⟨rfl, rfl, rfl, rfl, hsync⟩
  dsimp only [localAuthBucketBy, localAuthBucketSlot]
  rw [map_eq_bind_pure_comp]; simp only [Function.comp_def, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine hinit _ _ fun ⟨vsL, hLoc0⟩ ⟨⟨vsR, st0⟩, tbl0⟩ ⟨hvs, hsync0⟩ => ?_; subst hvs
  rcases vsL with _ | ⟨_, _⟩
  · simp
  · simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    convert hsim A _ false none tbl0 st0 hLoc0 hsync0 _ _ ?_
    intro ⟨_, ⟨esL, weL⟩⟩ ⟨⟨_, ⟨esR, weR⟩⟩, _⟩ ⟨_, hwe, hg, hab, _⟩
    subst hwe; dsimp only at hg hab; cases weL <;> simp [mainParOut, hg, hab]

private theorem localAuthBucketSlot_eq_eager_ks (lam : I) (k0 : K)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthBucketBy gMain cka prng fs Δcka qep tL par lam A] =
      𝒟[sampleVec ($ᵗ K : ProbComp K) k0 M_sess >>= fun ks =>
          simulateQ (keySlotFixedImpl ks)
            (localAuthBucketSlot gMain cka prng fs lam sIdxFn Δcka qep M_sess tL par A)] := by
  rw [localAuthBucketSlot_lazy_eq gMain cka prng fs sIdxFn Δcka qep M_sess tL par lam A,
    keySlot_lazy_eq_eager k0 M_sess
      (localAuthBucketSlot gMain cka prng fs lam sIdxFn Δcka qep M_sess tL par A)
      (localAuthBucketSlot_offRange gMain cka prng fs sIdxFn Δcka qep M_sess tL par lam A)]
  exact evalDist_bind_congr _ _ _ fun ks => by rw [simulateQ_sessLift_keySlotImpl_fst]

private theorem vRecv_postLeak_pure (ctx : Ctx Γ T Sig SS RS M E) (P : Party)
    (vp : VP Γ T Sig SS RS) (c : Header T × E) (recOpt : Option (Record M (Header T × E)))
    (st : SSt T Sig K I) (hpl : postLeak tL ctx = true) :
    ∃ vout, (vRecv hkL ctx P vp c recOpt).run st.loc = pure (vout, st.loc) ∧
      (vRecv hkS ctx P vp c recOpt).run st = pure (vout, st) := by
  rw [vRecv_eq_bind, vRecv_eq_bind]
  by_cases hbad : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp [hbad]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    have hs1 : ∃ s1?, (vRecvStep1 hkL ctx P vp c).run st.loc = pure (s1?, st.loc) ∧
        (vRecvStep1 hkS ctx P vp c).run st = pure (s1?, st) := by
      unfold vRecvStep1; by_cases hnew : c.1.1 = vp.tcur + 1
      · simp only [hnew, ↓reduceIte]; cases c.1.2 with
        | none => exact ⟨some none, rfl, rfl⟩
        | some Tn =>
          cases gMain
          · unfold_hk; simp only [StateT.run_bind, StateT.run_get, pure_bind, hpl, ↓reduceIte]
            cases st.loc.cache (vp.tcur + 1) with
            | none => dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩
            | some entry =>
              rcases entry with ⟨tC, _, _⟩
              by_cases ht : tC = Tn <;> simp only [ht, ↓reduceIte]
              · exact ⟨_, rfl, rfl⟩
              · split_ifs <;> exact ⟨_, rfl, rfl⟩
          · unfold_hk; simp only [StateT.run_bind, StateT.run_get, pure_bind]
            cases st.loc.cache (vp.tcur + 1) with
            | none => dsimp only; split <;> simp
            | some entry =>
              rcases entry with ⟨tC, _, _⟩
              by_cases ht : tC = Tn <;> simp only [ht, ↓reduceIte]
              · exact ⟨_, rfl, rfl⟩
              · split <;> simp
      · simp [hnew]
    rcases hs1 with ⟨s1?, hs1L, hs1R⟩; rw [hs1L, hs1R]; simp only [pure_bind]
    rcases s1? with _ | (_ | s1)
    · exact ⟨none, rfl, rfl⟩
    · exact ⟨some none, rfl, rfl⟩
    · dsimp only; cases s1.vR c.1.1 with
      | none => simp
      | some v =>
        cases gMain <;> unfold_hk <;>
          (cases fs.receive v c.1 c.2 with | none => simp | some r => rcases r with ⟨_, _, _⟩; simp)

private theorem deliverE_postLeak_pure (x : Party × (Header T × E))
    (esSlot : EState (VP Γ T Sig SS RS) M (Header T × E) (SSt T Sig K I))
    (hpl : postLeak tL esSlot.g = true) :
    ∃ out g' abort', g'.tL = esSlot.g.tL ∧
      (deliverE hkL fs.maxSkip (bucketAuthCfg (M := M) Δcka tL) x).run
        { g := esSlot.g, h := esSlot.h.loc, abort := esSlot.abort } =
        pure (out, { g := g', h := esSlot.h.loc, abort := abort' }) ∧
      (deliverE hkS fs.maxSkip (bucketAuthCfg (M := M) Δcka tL) x).run esSlot =
        pure (out, { g := g', h := esSlot.h, abort := abort' }) := by
  rcases x with ⟨P, c⟩; dsimp only [deliverE]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hhalt : (esSlot.abort || esSlot.g.win) = true
  · simp [hhalt]
  · simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
    cases esSlot.g.inTransit P.other c with
    | none => exact ⟨none, esSlot.g, esSlot.abort, rfl, rfl, rfl⟩
    | some r =>
      rcases vRecv_postLeak_pure gMain cka prng fs sIdxFn Δcka qep M_sess tL par esSlot.g P
        (esSlot.g.st P) c (some r) esSlot.h hpl with ⟨vout, hvL, hvR⟩
      simp only [run_liftH_bind, hvL, hvR, pure_bind]
      rcases vout with _ | (_ | ⟨_, _, _, _⟩)
      · simp [abortE]
      · dsimp only; split <;> simp
      · cases gMain <;> unfold_hk <;> simp [commitE] <;> (split <;> rfl)

private theorem injectE_postLeak_pure (x : Party × (Header T × E))
    (esSlot : EState (VP Γ T Sig SS RS) M (Header T × E) (SSt T Sig K I))
    (hpl : postLeak tL esSlot.g = true) :
    ∃ out g' abort', g'.tL = esSlot.g.tL ∧
      (injectE hkL (2 + Δcka) qep (bucketAuthCfg (M := M) Δcka tL) x).run
        { g := esSlot.g, h := esSlot.h.loc, abort := esSlot.abort } =
        pure (out, { g := g', h := esSlot.h.loc, abort := abort' }) ∧
      (injectE hkS (2 + Δcka) qep (bucketAuthCfg (M := M) Δcka tL) x).run esSlot =
        pure (out, { g := g', h := esSlot.h, abort := abort' }) := by
  rcases x with ⟨P, c⟩; dsimp only [injectE]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hskip : (esSlot.abort || esSlot.g.win || (esSlot.g.inTransit P.other c).isSome ||
      !(esSlot.g.safeInj (2 + Δcka))) = true
  · simp [hskip]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    rcases vRecv_postLeak_pure gMain cka prng fs sIdxFn Δcka qep M_sess tL par esSlot.g P
      (esSlot.g.st P) c none esSlot.h hpl with ⟨rv, hvL, hvR⟩
    simp only [run_liftH_bind, hvL, hvR, pure_bind]
    rcases rv with _ | (_ | ⟨_, t', i', _⟩)
    · simp [abortE]
    · exact ⟨some .rejected, esSlot.g, esSlot.abort, rfl, rfl, rfl⟩
    · by_cases hq : qep + 1 < t'
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        by_cases htriv : esSlot.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩
        · cases gMain <;> unfold_hk <;> simp [htriv, commitE] <;> rfl
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]; split <;> simp

private theorem vSend_postLeak_sim (ks : ℕ → K) (s₁ : Ctx Γ T Sig SS RS M E) (P : Party) (m : M)
    (r : Option CCoins) (st0 : SSt T Sig K I) (hpl1 : postLeak tL s₁ = true) :
    simulateQ (keySlotFixedImpl ks) ((vSend hkS s₁ P (s₁.st P) m none r).run st0) =
      (fun z : Option _ × LSt T Sig K I => (z.1, { st0 with loc := z.2 })) <$>
        simulateQ lImpl ((vSend hkL s₁ P (s₁.st P) m none r).run st0.loc) := by
  rw [vSend_eq_bind, vSend_eq_bind]
  simp only [StateT.run_bind, simulateQ_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
  have hs1 : simulateQ (keySlotFixedImpl ks) ((vSendStep1 hkS s₁ P (s₁.st P) r).run st0) =
      (fun z : Option _ × LSt T Sig K I => (z.1, { st0 with loc := z.2 })) <$>
        simulateQ lImpl ((vSendStep1 hkL s₁ P (s₁.st P) r).run st0.loc) := by
    unfold vSendStep1; cases (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1)
    · simp
    · cases gMain <;> unfold_hk <;>
        simp only [↓reduceIte, rootLocalSlot, rootLocalBucketAuth, hpl1, Bool.true_or] <;>
        (cases r with
        | none =>
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
            bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_fixed,
            sim_sampleT_lImpl, map_eq_bind_pure_comp, Function.comp_def]
        | some _ => simp [StateT.run_modify, pure_bind])
  rw [hs1, map_eq_bind_pure_comp]; simp only [Function.comp_def, bind_assoc, pure_bind]
  exact bind_congr fun ⟨s1?, _⟩ => by
    rcases s1? with _ | s1
    · simp
    · cases hvS : s1.vS <;> (cases gMain <;> unfold_hk <;> simp [hvS])

private theorem corr_postLeak_step (g0 : Ctx Γ T Sig SS RS M E) (st0 : SSt T Sig K I)
    (abort0 : Bool) (we0 : Option ℕ) (P : Party)
    (hh : (abort0 || g0.win) = false) (hcorr : g0.corrAllowed P = true) :
    if (!gMain && (!decide ((g0.st P).tcur < healEpoch tL) ||
        !decide (max (g0.epoch .A) (g0.epoch .B) < healEpoch tL))) = true then
      (iS (.inr (.inr P))).run ({ g := g0, h := st0, abort := abort0 }, we0) =
        pure (none, ({ g := g0, h := st0, abort := true }, we0)) ∧
      (iL (.inr (.inr P))).run ({ g := g0, h := st0.loc, abort := abort0 }, we0) =
        pure (none, ({ g := g0, h := st0.loc, abort := true }, we0))
    else
      (iS (.inr (.inr P))).run ({ g := g0, h := st0, abort := abort0 }, we0) =
        pure (some (realParty (g0.st P) (g0.st P).γ (g0.st P).root (g0.st P).vS (g0.st P).vR),
          ({ g := g0.afterCorr P, h := st0, abort := abort0 }, we0)) ∧
      (iL (.inr (.inr P))).run ({ g := g0, h := st0.loc, abort := abort0 }, we0) =
        pure (some (realParty (g0.st P) (g0.st P).γ (g0.st P).root (g0.st P).vS (g0.st P).vR),
          ({ g := g0.afterCorr P, h := st0.loc, abort := abort0 }, we0)) := by
  split_ifs with hab <;> cases gMain
  · constructor <;>
      (dsimp only [implLocalSlot, implLocalBucketAuthGen, QueryImpl.add_apply_inr]; unfold_hk
       rw [StateT.run_bind, StateT.run_get, pure_bind]; simp_all)
  · simp at hab
  · constructor <;>
      (dsimp only [implLocalSlot, implLocalBucketAuthGen, QueryImpl.add_apply_inr]; unfold_hk
       rw [StateT.run_bind, StateT.run_get, pure_bind]; simp_all)
  · constructor <;>
      (dsimp only [implLocalSlot, implLocalBucketAuthGen, QueryImpl.add_apply_inr]; unfold_hk
       rw [StateT.run_bind, StateT.run_get, pure_bind]; simp [hh, hcorr])

private theorem slot_eq_loc_of_postLeak_or_halted_gen (ks : ℕ → K)
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (g0 : Ctx Γ T Sig SS RS M E) (st0 : SSt T Sig K I) (abort0 : Bool)
    (we0 : Option ℕ) (hPost : (abort0 || g0.win) = true ∨ postLeak tL g0 = true) :
    simulateQ (keySlotFixedImpl ks) (do
      let (_, es, we) ← (simulateQ iS oa).run ({ g := g0, h := st0, abort := abort0 }, we0)
      return mainParOut (2 + Δcka) tL par es we) =
    simulateQ lImpl (do
      let (_, es, we) ← (simulateQ iL oa).run ({ g := g0, h := st0.loc, abort := abort0 }, we0)
      return mainParOut (2 + Δcka) tL par es we) := by
  induction oa using OracleComp.inductionOn generalizing g0 st0 abort0 we0 with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, mainParOut]
  | query_bind qy k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
    have hPure : ∀ u g' ab' we',
        (iS qy).run ({ g := g0, h := st0, abort := abort0 }, we0) =
          pure (u, ({ g := g', h := st0, abort := ab' }, we')) →
        (iL qy).run ({ g := g0, h := st0.loc, abort := abort0 }, we0) =
          pure (u, ({ g := g', h := st0.loc, abort := ab' }, we')) →
        ((ab' || g'.win) = true ∨ postLeak tL g' = true) →
        simulateQ (keySlotFixedImpl ks) ((iS qy).run ({ g := g0, h := st0, abort := abort0 }, we0)) >>=
          (fun x => simulateQ (keySlotFixedImpl ks)
            ((simulateQ iS (k x.1)).run x.2 >>= fun x => pure (mainParOut (2 + Δcka) tL par x.2.1 x.2.2))) =
        simulateQ lImpl ((iL qy).run ({ g := g0, h := st0.loc, abort := abort0 }, we0)) >>=
          (fun x => simulateQ lImpl
            ((simulateQ iL (k x.1)).run x.2 >>= fun x => pure (mainParOut (2 + Δcka) tL par x.2.1 x.2.2))) :=
      fun u g' ab' we' hS hL hP' => by
        rw [hS, hL]; simp only [pure_bind, simulateQ_pure]; exact ih u g' st0 ab' we' hP'
    rcases qy with n | t_sm
    · rw [show (iS (.inl n)).run ({ g := g0, h := st0, abort := abort0 }, we0) =
            (liftM (OracleSpec.query (spec := SlotSpec K) (.inl n)) >>=
              fun u => pure (u, ({ g := g0, h := st0, abort := abort0 }, we0))) from by
            simp [implLocalSlot, QueryImpl.add_apply_inl],
          show (iL (.inl n)).run ({ g := g0, h := st0.loc, abort := abort0 }, we0) =
            (liftM (OracleSpec.query (spec := unifSpec + nilSpec) (.inl n)) >>=
              fun u => pure (u, ({ g := g0, h := st0.loc, abort := abort0 }, we0))) from by
            simp [implLocalBucketAuthGen, QueryImpl.add_apply_inl],
          simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        keySlotFixedImpl, lImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
        simulateQ_pure, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u g0 st0 abort0 we0 hPost
    · by_cases hh : (abort0 || g0.win) = true
      · have hh' := (Bool.or_eq_true _ _).mp hh
        rcases t_sm with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
          exact hPure none g0 abort0 we0
            (by cases gMain <;> simp [implLocalSlot, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, deliverE, injectE, hh'])
            (by simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, deliverE, injectE, hh']) hPost
      · simp only [Bool.not_eq_true] at hh
        have hpl0 : postLeak tL g0 = true := hPost.resolve_left (by simp [hh])
        rcases t_sm with (((⟨P, m, r⟩ | ⟨_, _, _, _⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
        · cases hep : g0.epMgmt (2 + Δcka) qep P r.isSome with
          | none =>
            exact hPure none g0 abort0 we0
              (by simp [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hep])
              (by simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, hep])
              hPost
          | some s₁ =>
            have hpl1 := postLeak_epMgmt tL g0 s₁ (2 + Δcka) qep P r.isSome hpl0 hep
            let kPost {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS : Type}
                (p : Option (VP Γ T Sig SS RS × (Header T × E)) × HS) :
                OracleComp (unifSpec + tspec)
                  (Option (Header T × E) × (EState (VP Γ T Sig SS RS) M (Header T × E) HS × Option ℕ)) :=
              match p.1 with
              | none => pure (none, ({ g := g0, h := p.2, abort := true }, we0))
              | some (st', ct) => pure (some ct,
                  ({ g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false,
                     h := p.2, abort := abort0 }, we0))
            have hS : (iS (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run
                ({ g := g0, h := st0, abort := abort0 }, we0) =
                ((vSend hkS s₁ P (s₁.st P) m none r).run st0 >>= kPost) := by
              dsimp only [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hh, Bool.false_eq_true,
                ↓reduceIte, hep, StateT.run_lift, bind_assoc]
              exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | ⟨_, _⟩ <;> simp [kPost, StateT.run_set]
            have hL : (iL (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run
                ({ g := g0, h := st0.loc, abort := abort0 }, we0) =
                ((vSend hkL s₁ P (s₁.st P) m none r).run st0.loc >>= kPost) := by
              dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hh, Bool.false_eq_true,
                ↓reduceIte, hep, StateT.run_lift, bind_assoc]
              exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | ⟨_, _⟩ <;> simp [kPost, StateT.run_set]
            rw [hS, hL, simulateQ_bind, simulateQ_bind,
              vSend_postLeak_sim gMain cka prng fs sIdxFn Δcka qep M_sess tL par ks s₁ P m r st0 hpl1,
              bind_map_left, bind_assoc, bind_assoc]
            refine bind_congr fun ⟨res, loc'⟩ => ?_
            rcases res with _ | ⟨st', ct⟩
            · dsimp only [kPost]; rw [simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
              exact ih none g0 { st0 with loc := loc' } true we0 (Or.inl rfl)
            · dsimp only [kPost]; rw [simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
              exact ih (some ct)
                (s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false)
                { st0 with loc := loc' } abort0 we0
                (Or.inr (by simpa [postLeak, GameState.record] using hpl1))
        · exact hPure none g0 abort0 we0
            (by simp [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl])
            (by simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]) hPost
        · rcases deliverE_postLeak_pure gMain cka prng fs sIdxFn Δcka qep M_sess tL par (P, c)
            { g := g0, h := st0, abort := abort0 } hpl0 with ⟨out, g', abort', htL, hdL, hdR⟩
          exact hPure out g' abort' we0
            (by dsimp only [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
                rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hdR]; simp)
            (by dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
                rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hdL]; simp)
            (Or.inr (by unfold postLeak at hpl0 ⊢; rw [htL]; exact hpl0))
        · rcases injectE_postLeak_pure gMain cka prng fs sIdxFn Δcka qep M_sess tL par (P, c)
            { g := g0, h := st0, abort := abort0 } hpl0 with ⟨out, g', abort', htL, hiL, hiR⟩
          let isNF := decide (c.1.1 = (g0.st P).tcur + 1) && !isHonestHdrLocalBucket st0.loc c.1
          let we' := if !g0.win && g'.win && (gMain || isNF) then some c.1.1 else we0
          exact hPure out g' abort' we'
            (by dsimp only [implLocalSlot, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
                rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hiR]
                cases gMain <;> simp [we', isNF])
            (by dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
                rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_lift, hiL]
                cases gMain <;> simp [we', isNF])
            (Or.inr (by unfold postLeak at hpl0 ⊢; rw [htL]; exact hpl0))
        · cases hcorr : g0.corrAllowed P with
          | false =>
            exact hPure none g0 abort0 we0
              (by simp [implLocalSlot, QueryImpl.add_apply_inr, hcorr])
              (by simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr, hcorr]) hPost
          | true =>
            have hc := corr_postLeak_step gMain cka prng fs sIdxFn Δcka qep M_sess tL par
              g0 st0 abort0 we0 P hh hcorr
            split_ifs at hc
            · exact hPure none g0 true we0 hc.1 hc.2 (Or.inl rfl)
            · exact hPure _ (g0.afterCorr P) abort0 we0 hc.1 hc.2
                (Or.inr (postLeak_afterCorr tL g0 P hpl0))

end SlotProofs

section PublicWrappers

variable {KC KR Γ T Sig SS RS M E CCoins K I : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

theorem localAuthBucketMainPar_eq_eager_ks (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka q qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) (lam : I) (k0 : K)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthBucketMainPar cka prng fs lam Δcka qep tL par A] =
      𝒟[sampleVec ($ᵗ K : ProbComp K) k0 M_sess >>= fun ks =>
          simulateQ (keySlotFixedImpl ks)
            (localAuthBucketMainSlot cka prng fs lam Δcka q qep M_sess tL par A)] :=
  localAuthBucketSlot_eq_eager_ks true cka prng fs (fun t _ => sIdxMain q tL t)
    Δcka qep M_sess tL par lam k0 A

theorem localAuthBucketForgedHdrPar_eq_eager_ks (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (k0 : K) (sIdxFn : ℕ → ℕ → ℕ) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthBucketForgedHdrPar cka prng fs lam Δcka qep tL par A] =
      𝒟[sampleVec ($ᵗ K : ProbComp K) k0 M_sess >>= fun ks =>
          simulateQ (keySlotFixedImpl ks)
            (localAuthBucketForgedSlot cka prng fs lam sIdxFn Δcka qep M_sess tL par A)] :=
  localAuthBucketSlot_eq_eager_ks false cka prng fs sIdxFn Δcka qep M_sess tL par lam k0 A

theorem slot_eq_loc_of_postLeak_or_halted (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka q qep M_sess : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → K)
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (g0 : Ctx Γ T Sig SS RS M E) (st0 : LocalSlotState T Sig K I) (abort0 : Bool)
    (we0 : Option ℕ) (hPost : (abort0 || g0.win) = true ∨ postLeak tL g0 = true) :
    simulateQ (keySlotFixedImpl ks) (do
      let (_, es, we) ← (simulateQ (implLocalMainSlot
        (hooksLocalMainSlot cka prng fs Δcka q qep M_sess tL par) Δcka qep fs.maxSkip tL) oa).run
        ({ g := g0, h := st0, abort := abort0 }, we0)
      return mainParOut (2 + Δcka) tL par es we) =
    simulateQ lImpl (do
      let (_, es, we) ← (simulateQ (implLocalBucketAuthGen
        (hooksLocalBucketAuthMain cka prng fs Δcka qep tL) Δcka qep fs.maxSkip tL false) oa).run
        ({ g := g0, h := st0.loc, abort := abort0 }, we0)
      return mainParOut (2 + Δcka) tL par es we) :=
  slot_eq_loc_of_postLeak_or_halted_gen true cka prng fs (fun t _ => sIdxMain q tL t)
    Δcka qep M_sess tL par ks oa g0 st0 abort0 we0 hPost

theorem forgedSlot_fixed_eq_localGen_of_halted_or_postLeak (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (sIdxFn : ℕ → ℕ → ℕ) (ks : ℕ → K) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (par : Bool)
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (esSlot : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalSlotState T Sig K I))
    (we : Option ℕ)
    (hexit : (esSlot.abort || esSlot.g.win) = true ∨ postLeak tL esSlot.g = true) :
    𝒟[simulateQ (keySlotFixedImpl ks) do
        let (_, es', we') ← (simulateQ (implLocalForgedSlot
          (hooksLocalForgedSlot cka prng fs sIdxFn Δcka qep M_sess tL par)
          Δcka qep fs.maxSkip tL) oa).run (esSlot, we)
        return mainParOut (2 + Δcka) tL par es' we'] =
      𝒟[simulateQ lImpl do
        let (_, es', we') ← (simulateQ (implLocalBucketAuthGen
          (hooksLocalBucketAuthForgedHdr cka prng fs Δcka qep tL)
          Δcka qep fs.maxSkip tL true) oa).run
          ({ g := esSlot.g, h := esSlot.h.loc, abort := esSlot.abort }, we)
        return mainParOut (2 + Δcka) tL par es' we'] := by
  cases esSlot
  exact congrArg evalDist (slot_eq_loc_of_postLeak_or_halted_gen false cka prng fs sIdxFn
    Δcka qep M_sess tL par ks oa _ _ _ we hexit)

end PublicWrappers

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot
