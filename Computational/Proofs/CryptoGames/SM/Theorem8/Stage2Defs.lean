/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Reductions

/-!
# Shared Stage-2 Authenticity Reduction Definitions for Theorem 8 (`SM/Theorem8.lean`)

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Shared definitions for the Stage-2 `canon`-bucket CKA authenticity reduction (`hooksCKABucket`,
`bucketAuthCfg`, `CKABucketEState`, `implCKABucket`, `runCKAAuthBucket`, `redCKAAuthBucket`).-/

set_option autoImplicit false

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.SM.Construction

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

section Stage2Auth

/-- Hooks of Stage-2 `canon`-bucket `redCKAAuthBucket`: accepts forged CKA headers in any epoch
`t0` admissible for bucket `tL` (`lastLeakGuessAdmissible (2 + Δcka) tL t0`) when `γ` is local,
aborting if `γ` is still external. -/
@[expose] def hooksCKABucket (tL : Option ℕ) :
    Engine.Hooks (CKA.spec Γ CCoins T I) (CKAState T I) Γ T Sig SS RS M E CCoins
      (Option Γ) Sig SS RS :=
  { hooksCKA cka prng fs Δcka ⟨true, tL, 0⟩ with
    startRecv := fun _ _ t γv σ Tn => do
      let honest := match (← get).cache t with
        | some (Tc, Ik) => if Tc = Tn then some Ik else none
        | none => none
      match honest with
      | some Ik =>
        let p := prng.up σ Ik
        return some (some (γv.map fun γ => (cka.receive γ Tn).1, p.1, fs.initReceiver p.2))
      | none =>
        if lastLeakGuessAdmissible (2 + Δcka) tL t then
          match γv with
          | some γ =>
            let k := cka.receive γ Tn
            let p := prng.up σ k.2
            return some (some (some k.1, p.1, fs.initReceiver p.2))
          | none => return none
        else return some none }

/-- Authenticity `Config` for Stage-2 `canon`-bucket `redCKAAuthBucket` at `tL`. -/
@[expose] def bucketAuthCfg (tL : Option ℕ) : Config M where
  deliverWin := false
  injectFull := fun t' => lastLeakGuessAdmissible (2 + Δcka) tL t'
  challAllowedIn := fun _ => false
  challMsg := fun _ => none

/-- State of `runCKAAuthBucket`: engine state paired with the recorded winning epoch `winEp`. -/
abbrev CKABucketEState (Γ T Sig SS RS M E I : Type) :=
  Engine.EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I) × Option ℕ

/-- Oracle dispatcher of `redCKAAuthBucket` (matching `redCKAAuthBucketProg.handle`): runs
`hooksCKABucket` without `tStar`-specific `leakDoom`/`corrDoom` checks and records the first
winning `inject` epoch in `winEp`. -/
@[expose] def implCKABucket (tL : Option ℕ) :
    QueryImpl (unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (StateT (CKABucketEState Γ T Sig SS RS M E I) (CKA.AdversaryComp Γ CCoins T I)) :=
  let hk := hooksCKABucket cka prng fs Δcka tL
  let cfg := bucketAuthCfg (M := M) Δcka tL
  let BM := StateT (CKABucketEState Γ T Sig SS RS M E I) (CKA.AdversaryComp Γ CCoins T I)
  let i₀ : QueryImpl unifSpec BM :=
    fun n => StateT.lift (query (spec := unifSpec + CKA.spec Γ CCoins T I) (.inl n))
  let i₁ : QueryImpl ((Party × M × Option CCoins) →ₒ Option (Header T × E)) BM :=
    fun ⟨P, m, r⟩ => do
      let (es0, winEp0) ← get
      if es0.abort || es0.g.win then return none
      match es0.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => return none
      | some s₁ =>
        let (res, h') ← StateT.lift ((Engine.vSend hk s₁ P (s₁.st P) m none r).run es0.h)
        match res with
        | none => set ({ es0 with h := h', abort := true }, winEp0); return none
        | some (st', ct) =>
          let recE : Record M (Header T × E) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
          set ({ es0 with g := s₁.record (2 + Δcka) P st' recE false, h := h' }, winEp0)
          return some ct
  let i₂ : QueryImpl ((Party × M × M × Option CCoins) →ₒ Option (Header T × E)) BM :=
    fun _ => pure none
  let i₃ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M)) BM :=
    fun x => do
      let (es0, winEp0) ← get
      let (out, es') ← StateT.lift ((Engine.deliverE hk fs.maxSkip cfg x).run es0)
      set (es', winEp0); return out
  let i₄ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M)) BM :=
    fun x => do
      let (es0, winEp0) ← get
      let (out, es') ← StateT.lift ((Engine.injectE hk (2 + Δcka) qep cfg x).run es0)
      set (es', if !es0.g.win && es'.g.win then some x.2.1.1 else winEp0); return out
  let i₅ : QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS)) BM :=
    fun P => do
      let (es0, winEp0) ← get
      if es0.abort || es0.g.win || !(es0.g.corrAllowed P) then return none
      let (res, h') ← StateT.lift ((hk.reveal es0.g P (es0.g.st P)).run es0.h)
      match res with
      | none => set ({ es0 with h := h', abort := true }, winEp0); return none
      | some stOut => set ({ es0 with g := es0.g.afterCorr P, h := h' }, winEp0); return some stOut
  HAdd.hAdd i₀ (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂) i₃) i₄) i₅)

/-- Engine run of Stage-2 `canon`-bucket `redCKAAuthBucket`. -/
@[expose] def runCKAAuthBucket (tL : Option ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    CKA.AdversaryComp Γ CCoins T I
      (Option (Bool × CKABucketEState Γ T Sig SS RS M E I)) := do
  let (vs, h) ← (initCKA cka prng fs lam ⟨true, tL, 0⟩).run {}
  match vs with
  | none => return none
  | some (vA, vB) =>
    let g : Engine.Ctx (Option Γ) T Sig SS RS M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    let res ← (simulateQ (implCKABucket cka prng fs Δcka qep tL) A).run ({ g, h }, none)
    return some res

/-- Stage-2 `canon`-bucket CKA authenticity reduction `redCKAAuthBucket` (`tL : Option ℕ`),
matching `redCKAAuthBucketProg`. -/
@[expose] def redCKAAuthBucket (tL : Option ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from do
  match ← runCKAAuthBucket cka prng fs lam Δcka qep tL A with
  | none => return false
  | some (_, es, winEp) =>
    match winEp with
    | none => return false
    | some tWin =>
      return (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g)

end Stage2Auth

end CryptoGames.SM.Construction
