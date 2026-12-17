/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.DeliverForgeShifted
public import Computational.Proofs.CryptoGames.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.ReductionsQueries -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import

/-!
# Receiver-Table, FS-Hook, and Unified Handler Lemmas for `B1(tStar)`

Proves `SMVRInv`, `FSEngineInv`, `fsClamp`, and query-bound lemmas for `injectEB1` and
`deliverForgeEB1`, and defines the `b1`-parameterized unified handlers `injectEGen`,
`deliverForgeEGen`, `injectECGen`, and `deliverForgeECGen`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ReductionDsl OracleSpec OracleComp
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Engine.RedPRNG CryptoGames.SM.Construction
open CryptoGames.SM.Construction.DeliverForge

namespace CryptoGames.SM.Engine

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E
local macro "vpT'" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)

private theorem b1_vrInv_commit [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type} {VROkStep : ℕ → rsV → Prop}
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV) (hVRHk : HooksVRInv VROkStep hk)
    {L B q : ℕ} (es : EState (VP γV T σV ssV rsV) M (Header T × E) HS) (P : Party) (c : Header T × E)
    (hInv : SMEngineInv L B (q + 1) es.g) (hVR : SMVRInv VROkStep B (q + 1) es.g)
    {st' t' i' m' h' cmRes es''}
    (hvr : (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h))
    (hcm : (cmRes, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' })) :
    match cmRes with | none => SMVRInv VROkStep B q es''.g | some s₁ => SMVRInv VROkStep B q s₁ := by
  have hVRQ := SMVRInv.mono (VROkStep := VROkStep) hVRHk.mono (Nat.le_succ q) hVR
  have hBq : B - (q + 1) + 1 = B - q := by have := hInv.trans_le; omega
  have hSt'VR : ∀ t₀ v₀, st'.vR t₀ = some v₀ → VROkStep (B - q) v₀ := by
    rw [← hBq]; exact vRecv_vrInv hk hVRHk es.g P (es.g.st P) c none es.h (hVR P) _ hvr st' t' i' m' rfl
  have ⟨hEs'', hAcc⟩ := commitE_vrInv hk hVRHk { es with h := h' } es.g P (es.g.st P)
    st' ⟨P.other, t', i'⟩ hVRQ hVRQ hSt'VR (cmRes, es'') hcm
  cases cmRes with | none => exact hEs'' | some s₁ => exact hAcc s₁ rfl

/-- Unified `b1 : Bool` shallow `inject` handler (`b1 = true` uses `trivB1 tStar` with `Δ = 2`,
`b1 = false` uses `s.trivial Δ pos`). -/
@[expose] def injectEGen {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M CCoins E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (b1 : Bool) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  if b1 then DeliverForge.injectEB1 hk qep tStar cfg else injectE hk Δ qep cfg

@[expose] def deliverForgeEGen {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M CCoins E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (b1 : Bool) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  if b1 then DeliverForge.deliverForgeEB1 hk qep tStar cfg
  else DeliverForge.deliverForgeE hk Δ qep cfg

section UnifiedCostedHandlers

variable
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local macro "ET'" a:term:max b:term:max c:term:max d:term:max h:term:max : term =>
  `(esTy (vpT' $a $b $c $d) $h)

@[expose] def injectECGen
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S} (b1 : Bool) (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L Δ qep tStar : ℕ) (cfg : ConfigEC OO)
    {Γ'} (es : Ex Γ' (ET' γvT svT ssvT rsvT hsT)) (arg : Ex Γ' (.prod .bool hdrCtTy)) :
    Comp OO I' Γ' (.prod (.opt rrTy) (ET' γvT svT ssvT rsvT hsT)) :=
  if b1 then injectECB1 hk L qep tStar cfg es arg else injectEC hk L Δ qep cfg es arg

@[expose] def deliverForgeECGen
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S} (b1 : Bool) (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L Δ qep tStar : ℕ) (cfg : ConfigEC OO)
    {Γ'} (es : Ex Γ' (ET' γvT svT ssvT rsvT hsT)) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    Comp OO I' Γ' (.prod (.opt rrTy) (ET' γvT svT ssvT rsvT hsT)) :=
  if b1 then deliverForgeECB1 hk L qep tStar cfg es arg else deliverForgeEC hk L Δ qep cfg es arg

section GenEval

variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)} {HS : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  (b1 : Bool) (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
  {VROk : rsvT.denote → Prop}
  (hkC : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT)
  (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
  (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
  (L Δ qep tStar : ℕ)
  (cfgC : ConfigEC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE))
  (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
  (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·))
local notation "ET" => ET' γvT svT ssvT rsvT hsT
local notation "ESv" => EState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) HS

include hHk hCfg heqT heqE

theorem injectECGen_eval {Γ'} (esE : Ex Γ' ET) (argE : Ex Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ')
    (es : ESv) (P : Party) (c : Header T × E) (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (harg : argE.eval ρ = (partyEnc P, c)) :
    (injectECGen b1 hkC L Δ qep tStar cfgC esE argE).eval ρ =
      Prod.map (Option.map smRrEnc) (esEnc vpTblEnc hsEncFn) <$>
        (injectEGen b1 hk Δ qep tStar cfg (P, c)).run es := by
  cases b1
  · exact injectEC_eval hsEncFn HBounded hkC hk hHk L Δ qep cfgC cfg hCfg heqT heqE esE argE ρ es P c hHB hBound hVR hes harg
  · exact injectECB1_eval hsEncFn HBounded hkC hk hHk L qep tStar cfgC cfg hCfg heqT heqE esE argE ρ es P c hHB hBound hVR hes harg

theorem deliverForgeECGen_eval {Γ'} (esE : Ex Γ' ET) (argE : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy)))
    (ρ : Env Γ') (es : ESv) (P : Party) (c c' : Header T × E)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (harg : argE.eval ρ = (partyEnc P, c, c')) :
    (deliverForgeECGen b1 hkC L Δ qep tStar cfgC esE argE).eval ρ =
      Prod.map (Option.map smRrEnc) (esEnc vpTblEnc hsEncFn) <$>
        (deliverForgeEGen b1 hk Δ qep tStar cfg (P, c, c')).run es := by
  cases b1
  · exact deliverForgeEC_eval hsEncFn HBounded hkC hk hHk L Δ qep cfgC cfg hCfg heqT heqE esE argE ρ es P c c' hHB hBound hVR hes harg
  · exact deliverForgeECB1_eval hsEncFn HBounded hkC hk hHk L qep tStar cfgC cfg hCfg heqT heqE esE argE ρ es P c c' hHB hBound hVR hes harg

end GenEval

end UnifiedCostedHandlers

section GenSupport

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}

local notation "ES'" => EState (VP γV T σV ssV rsV) M (Header T × E) HS

section GenB1

variable (b1 : Bool) (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)

theorem injectEGen_inv {L B q Δ qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E)) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((injectEGen b1 hk Δ qep tStar cfg arg).run es),
      SMEngineInv L B q res.2.g := by
  cases b1
  · exact injectE_inv hk cfg es arg hInv
  · exact injectEB1_inv hk cfg es arg hInv

theorem deliverForgeEGen_inv {L B q Δ qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E) × (Header T × E)) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((deliverForgeEGen b1 hk Δ qep tStar cfg arg).run es),
      SMEngineInv L B q res.2.g := by
  cases b1
  · exact deliverForgeE_inv hk cfg es arg hInv
  · exact deliverForgeEB1_inv hk cfg es arg hInv

theorem injectEGen_b_eq {Δ qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E)) :
    ∀ res ∈ support ((injectEGen b1 hk Δ qep tStar cfg arg).run es), res.2.g.b = es.g.b := by
  cases b1
  · exact injectE_b_eq hk cfg es arg
  · rcases arg with ⟨P, c⟩
    exact injectEB1_support hk cfg es P c (fun e => e.g.b = es.g.b) rfl
      (fun _ _ w => by cases w <;> rfl)
      fun {st' t' i' _ h' cmRes es''} _ hcm => by
        have ⟨h1, h2⟩ := commitE_b_eq hk _ es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ (cmRes, es'') hcm
        cases cmRes with | none => exact h1 | some s₁ => exact h2 s₁ rfl

theorem deliverForgeEGen_b_eq {Δ qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E) × (Header T × E)) :
    ∀ res ∈ support ((deliverForgeEGen b1 hk Δ qep tStar cfg arg).run es),
      res.2.g.b = es.g.b := by
  cases b1
  · exact deliverForgeE_b_eq hk cfg es arg
  · rcases arg with ⟨P, c, c'⟩
    exact deliverForgeEB1_support hk cfg es P c c' (fun e => e.g.b = es.g.b) rfl
      (fun _ _ w => by cases w <;> rfl)
      fun {st' t' i' _ h' cmRes es''} _ hcm => by
        have ⟨h1, h2⟩ := commitE_b_eq hk _ es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ (cmRes, es'') hcm
        cases cmRes with | none => exact h1 | some s₁ => exact h2 s₁ rfl

end GenB1

section GenVR

variable {VROkStep : ℕ → rsV → Prop}
  (b1 : Bool) (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
  (hVRHk : HooksVRInv VROkStep hk)

include hVRHk

theorem injectEGen_vrInv {L B q Δ qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E))
    (hInv : SMEngineInv L B (q + 1) es.g) (hVR : SMVRInv VROkStep B (q + 1) es.g) :
    ∀ res ∈ support ((injectEGen b1 hk Δ qep tStar cfg arg).run es),
      SMVRInv VROkStep B q res.2.g := by
  cases b1
  · exact implEDFShifted_vrInv (maxSkip := 0) (Δ := Δ) (qep := qep) hk hVRHk 0 cfg
      (⟨true, none, 0⟩ : Mode).policy es (.inl (.inl (.inr arg))) hInv hVR
  · rcases arg with ⟨P, c⟩
    have hVRQ := SMVRInv.mono (VROkStep := VROkStep) hVRHk.mono (Nat.le_succ q) hVR
    exact injectEB1_support hk cfg es P c (fun e => SMVRInv VROkStep B q e.g) hVRQ
      (fun _ _ w => by cases w <;> exact hVRQ)
      (fun {_ _ _ _ _ cmRes _} hvr hcm => by
        have h := b1_vrInv_commit hk hVRHk es P c hInv hVR hvr hcm
        cases cmRes <;> exact h)

theorem deliverForgeEGen_vrInv {L B q Δ qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E) × (Header T × E))
    (hInv : SMEngineInv L B (q + 1) es.g) (hVR : SMVRInv VROkStep B (q + 1) es.g) :
    ∀ res ∈ support ((deliverForgeEGen b1 hk Δ qep tStar cfg arg).run es),
      SMVRInv VROkStep B q res.2.g := by
  cases b1
  · exact deliverForgeE_vrInv hk hVRHk cfg es arg hInv hVR
  · rcases arg with ⟨P, c, c'⟩
    have hVRQ := SMVRInv.mono (VROkStep := VROkStep) hVRHk.mono (Nat.le_succ q) hVR
    exact deliverForgeEB1_support hk cfg es P c c' (fun e => SMVRInv VROkStep B q e.g) hVRQ
      (fun _ _ w => by cases w <;> exact hVRQ)
      (fun {_ _ _ _ _ cmRes _} hvr hcm => by
        have h := b1_vrInv_commit hk hVRHk es P c' hInv hVR hvr hcm
        cases cmRes <;> exact h)

end GenVR

end GenSupport

end CryptoGames.SM.Engine

namespace CryptoGames.SM.Construction

open Engine Engine.RedPRNG CKA PRFPRNG

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "FSES" =>
  EState (VP Γ T RSt (Option SS) (Option RS)) M (Header T × E) (FSState T RSt K I SS RS E)

section FSHooksB1

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]

@[simp] theorem injectEB1_hooksFSL_eq (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (L qep tStar : ℕ) (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    DeliverForge.injectEB1 (hooksFSL cka prng fs L Δcka mo j) qep tStar cfg =
      DeliverForge.injectEB1 (hooksFS cka prng fs Δcka mo j) qep tStar cfg := by
  funext q; unfold DeliverForge.injectEB1; rw [vRecv_hooksFSL_eq, commitE_hooksFSL_eq]

@[simp] theorem deliverForgeEB1_hooksFSL_eq (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (L qep tStar : ℕ) (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    DeliverForge.deliverForgeEB1 (hooksFSL cka prng fs L Δcka mo j) qep tStar cfg =
      DeliverForge.deliverForgeEB1 (hooksFS cka prng fs Δcka mo j) qep tStar cfg := by
  funext q; unfold DeliverForge.deliverForgeEB1; rw [vRecv_hooksFSL_eq, commitE_hooksFSL_eq]

section GenFSHooksB1
variable (b1 : Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
local notation "hkFS" => hooksFS cka prng fs

@[simp] theorem injectEGen_hooksFSL_eq (L Δ qep tStar : ℕ) (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    injectEGen b1 (hooksFSL cka prng fs L Δcka mo j) Δ qep tStar cfg =
      injectEGen b1 (hkFS Δcka mo j) Δ qep tStar cfg := by
  cases b1 <;> simp [injectEGen]

@[simp] theorem deliverForgeEGen_hooksFSL_eq (L Δ qep tStar : ℕ) (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    deliverForgeEGen b1 (hooksFSL cka prng fs L Δcka mo j) Δ qep tStar cfg =
      deliverForgeEGen b1 (hkFS Δcka mo j) Δ qep tStar cfg := by
  cases b1 <;> simp [deliverForgeEGen, deliverForgeE_hooksFSL_eq]

theorem injectEGen_fs_inv {L B q Δ qep tStar : ℕ} (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : FSES) (arg : Party × (Header T × E)) (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((injectEGen b1 (hkFS Δcka mo j) Δ qep tStar cfg arg).run es), FSEngineInv L B q res.2 := by
  cases b1
  · exact injectE_fs_inv cka prng fs cfg Δcka mo j es arg hInv
  · rcases arg with ⟨P, c⟩; have ⟨h1, h2⟩ := fs_inv_of_vRecv_commit cka prng fs Δcka mo j es P c hInv
    intro res hmem
    exact injectEB1_support (hkFS Δcka mo j) cfg es P c
      (fun e => SMEngineInv L B q e.g → FSEngineInv L B q e) (fun _ => hInv.mono (Nat.le_succ q))
      (fun hvr ab w => h1 hvr ab w) (fun {_ _ _ _ _ cmRes _} hvr hcm => by cases cmRes <;> exact h2 hvr hcm) res hmem
      (injectEB1_inv (hkFS Δcka mo j) cfg es (P, c) hInv.sm res hmem)

theorem deliverForgeEGen_fs_inv {L B q Δ qep tStar : ℕ} (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : FSES) (arg : Party × (Header T × E) × (Header T × E)) (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((deliverForgeEGen b1 (hkFS Δcka mo j) Δ qep tStar cfg arg).run es), FSEngineInv L B q res.2 := by
  cases b1
  · exact deliverForgeE_fs_inv cka prng fs cfg Δcka mo j es arg hInv
  · rcases arg with ⟨P, c, c'⟩; have ⟨h1, h2⟩ := fs_inv_of_vRecv_commit cka prng fs Δcka mo j es P c' hInv
    intro res hmem
    exact deliverForgeEB1_support (hkFS Δcka mo j) cfg es P c c'
      (fun e => SMEngineInv L B q e.g → FSEngineInv L B q e) (fun _ => hInv.mono (Nat.le_succ q))
      (fun hvr ab w => h1 hvr ab w) (fun {_ _ _ _ _ cmRes _} hvr hcm => by cases cmRes <;> exact h2 hvr hcm) res hmem
      (deliverForgeEB1_inv (hkFS Δcka mo j) cfg es (P, c, c') hInv.sm res hmem)

end GenFSHooksB1

end FSHooksB1

section FromAEADPRGB1

variable {MK C : Type}

local notation "AEADFSES" =>
  EState (VP Γ T RSt (Option (FSAEAD.RatchetSenderState K))
    (Option (FSAEAD.RatchetReceiverState K MK))) M (Header T × (ℕ × C))
    (FSState T RSt K I (FSAEAD.RatchetSenderState K)
      (FSAEAD.RatchetReceiverState K MK) (ℕ × C))

section AEADClampExt

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C] [Inhabited C]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (ae : AEADScheme MK (ℕ × Header T) M C) (G : ℕ → PRGScheme K (K × MK))

theorem injectEB1_fsClamp_eq (maxSkip B B_q q Δcka qep tStar : ℕ)
    (cfg : Config M) (mo : Mode) (j : ℕ) (hB : (B_q + 1) * (maxSkip + 1) ≤ B)
    (es : AEADFSES) (arg : Party × (Header T × (ℕ × C)))
    (hVR : SMVRInv (FSVROkStep maxSkip) B_q (q + 1) es.g)
    (hExt : FSVROkStep maxSkip (B_q - (q + 1)) (es.h.ext.map Prod.snd)) :
    (DeliverForge.injectEB1
        (hooksFS cka prng (fsClamp B (FSAEAD.fromAEADPRG ae G maxSkip)) Δcka mo j)
        qep tStar cfg arg).run es =
      (DeliverForge.injectEB1
        (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j)
        qep tStar cfg arg).run es := by
  have hkB : (B_q - (q + 1) + 1) * (maxSkip + 1) ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB
  rcases arg with ⟨P, c⟩; unfold DeliverForge.injectEB1
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 2))
  · simp [href]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, run_liftH_bind]
    rw [vRecv_fsClamp_eq cka prng ae G maxSkip B (B_q - (q + 1)) Δcka mo j hkB
      es.g P (es.g.st P) c none es.h (hVR P) hExt]; rfl

theorem deliverForgeEB1_fsClamp_eq (maxSkip B B_q q Δcka qep tStar : ℕ)
    (cfg : Config M) (mo : Mode) (j : ℕ) (hB : (B_q + 1) * (maxSkip + 1) ≤ B)
    (es : AEADFSES) (arg : Party × (Header T × (ℕ × C)) × (Header T × (ℕ × C)))
    (hVR : SMVRInv (FSVROkStep maxSkip) B_q (q + 1) es.g)
    (hExt : FSVROkStep maxSkip (B_q - (q + 1)) (es.h.ext.map Prod.snd)) :
    (DeliverForge.deliverForgeEB1
        (hooksFS cka prng (fsClamp B (FSAEAD.fromAEADPRG ae G maxSkip)) Δcka mo j)
        qep tStar cfg arg).run es =
      (DeliverForge.deliverForgeEB1
        (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j)
        qep tStar cfg arg).run es := by
  have hkB : (B_q - (q + 1) + 1) * (maxSkip + 1) ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB
  rcases arg with ⟨P, c, c'⟩; unfold DeliverForge.deliverForgeEB1
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win)
  · simp only [hab, ↓reduceIte]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases htr : es.g.inTransit P.other c with _ | r
    · rfl
    · dsimp only
      by_cases hbad : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1)
      · simp only [hbad, ↓reduceIte]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, run_liftH_bind]
        rw [vRecv_fsClamp_eq cka prng ae G maxSkip B (B_q - (q + 1)) Δcka mo j hkB
          es.g P (es.g.st P) c' none es.h (hVR P) hExt]; rfl

private theorem b1_ext_snd_commit (maxSkip k Δcka : ℕ) (mo : Mode) (j : ℕ) (es : AEADFSES)
    (P : Party) (c : Header T × (ℕ × C))
    (hVR : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (es.h.ext.map Prod.snd)) {st' t' i' m' h' cmRes es''}
    (hvr : (some (some (st', t', i', m')), h') ∈ support
      ((vRecv (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j) es.g P (es.g.st P) c none).run es.h))
    (hcm : (cmRes, es'') ∈ support
      ((commitE (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j) es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' })) :
    FSVROkStep maxSkip (k + 1) (es''.h.ext.map Prod.snd) := by
  have hExt' := vRecv_ext_snd cka prng ae G maxSkip k Δcka mo j es.g P (es.g.st P) c none es.h (hVR P) hExt _ hvr
  rw [commitE_fs_eq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcm
  rcases hcm with ⟨rfl, rfl⟩; exact hExt'

theorem injectEB1_ext_snd (maxSkip k Δcka qep tStar : ℕ) (cfg : Config M) (mo : Mode) (j : ℕ)
    (es : AEADFSES) (arg : Party × (Header T × (ℕ × C)))
    (hVR : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (es.h.ext.map Prod.snd)) :
    ∀ res ∈ support
      ((DeliverForge.injectEB1
        (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j)
        qep tStar cfg arg).run es),
      FSVROkStep maxSkip (k + 1) (res.2.h.ext.map Prod.snd) := by
  rcases arg with ⟨P, c⟩
  exact injectEB1_support _ cfg es P c (fun e => FSVROkStep maxSkip (k + 1) (e.h.ext.map Prod.snd))
    (hExt.mono (Nat.le_succ k))
    (fun hvr _ w => by
      cases w <;> exact vRecv_ext_snd cka prng ae G maxSkip k Δcka mo j es.g P (es.g.st P) c none es.h (hVR P) hExt _ hvr)
    (fun {_ _ _ _ _ cmRes _} hvr hcm => by
      cases cmRes <;> (dsimp only; exact b1_ext_snd_commit cka prng ae G maxSkip k Δcka mo j es P c hVR hExt hvr hcm))

theorem deliverForgeEB1_ext_snd (maxSkip k Δcka qep tStar : ℕ) (cfg : Config M) (mo : Mode) (j : ℕ)
    (es : AEADFSES) (arg : Party × (Header T × (ℕ × C)) × (Header T × (ℕ × C)))
    (hVR : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (es.h.ext.map Prod.snd)) :
    ∀ res ∈ support
      ((DeliverForge.deliverForgeEB1
        (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j)
        qep tStar cfg arg).run es),
      FSVROkStep maxSkip (k + 1) (res.2.h.ext.map Prod.snd) := by
  rcases arg with ⟨P, c, c'⟩
  exact deliverForgeEB1_support _ cfg es P c c' (fun e => FSVROkStep maxSkip (k + 1) (e.h.ext.map Prod.snd))
    (hExt.mono (Nat.le_succ k))
    (fun hvr _ w => by
      cases w <;> exact vRecv_ext_snd cka prng ae G maxSkip k Δcka mo j es.g P (es.g.st P) c' none es.h (hVR P) hExt _ hvr)
    (fun {_ _ _ _ _ cmRes _} hvr hcm => by
      cases cmRes <;> (dsimp only; exact b1_ext_snd_commit cka prng ae G maxSkip k Δcka mo j es P c' hVR hExt hvr hcm))

end AEADClampExt

section QBB1

open ReductionsQueries

variable {Q : (RSpec SS RS T M E).Domain → Prop} [DecidablePred Q] (hQu : ∀ u, ¬ Q (.inl u))
  [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)

include hQu

theorem qb_injectEB1_one (Δcka qep tStar : ℕ) (cfg : Config M) (mo : Mode) (j : ℕ)
    (q : Party × (Header T × E)) :
    QB Q (DeliverForge.injectEB1 (hooksFS cka prng fs Δcka mo j) qep tStar cfg q) 1 := by
  rcases q with ⟨P, c⟩; unfold DeliverForge.injectEB1
  refine qb_bind0 qb_get fun es => ?_
  dsimp only; split_ifs
  · exact qb_pure none 1
  · have hq := qb_vRecv_tail_one hQu cka prng fs Δcka cfg mo j es P c (fun t' => qep + 1 < t')
      (DeliverForge.trivB1 tStar es.g)
    dsimp only at hq; convert hq using 1; congr 1; funext x; rcases x with _ | _ | ⟨_, _, _, _⟩ <;> rfl

theorem qb_deliverForgeEB1_one (Δcka qep tStar : ℕ) (cfg : Config M) (mo : Mode) (j : ℕ)
    (q : Party × (Header T × E) × (Header T × E)) :
    QB Q (DeliverForge.deliverForgeEB1 (hooksFS cka prng fs Δcka mo j) qep tStar cfg q) 1 := by
  rcases q with ⟨P, c, c'⟩; unfold DeliverForge.deliverForgeEB1
  refine qb_bind0 qb_get fun es => ?_
  dsimp only; split_ifs
  · exact qb_pure none 1
  · cases htr : es.g.inTransit P.other c with
    | none => exact qb_pure none 1
    | some r =>
      dsimp only; split_ifs
      · exact qb_pure none 1
      · have hq := qb_vRecv_tail_one hQu cka prng fs Δcka cfg mo j es P c'
          (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) (DeliverForge.trivB1 tStar es.g)
        dsimp only at hq; convert hq using 1; congr 1; funext x; rcases x with _ | _ | ⟨_, _, _, _⟩ <;> rfl

end QBB1

end FromAEADPRGB1

end CryptoGames.SM.Construction
