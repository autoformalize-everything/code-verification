/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.HndlInSec
public import Computational.Proofs.Hndl.CompCli.Defs  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import VCVio.EvalDist.Monad.Basic

/-!
# Active Creation-Order HNDL Game Modes, `M = 0` Case, Hybrid Definitions, & Hop 0 (`ActiveHops0`)

Untrusted, proof-side only (`std3` axioms only). Establishes the entry point of the active
creation-order post-quantum HNDL security proof:

1. **Unified 3-mode real handshake game (`hndlModeImpl`, `hndlModeExp`, §1):**
   Parameterizes the real-HKDF one-key handshake game by `(roMode, allowRevealDh, hybridCheck)` and
   proves exact `ProbComp` equality with:
   - `(false, true, false)` = `SignalPqxdh.Hndl.pqxdhKeyInd1KeyHndlExp` (`KeyInd1KeyHndl`),
   - `(true, false, true)` = `SignalPqxdh.Security.Abstract.pqxdhKeyInd1KeyHybridExp` (`KeyInd1KeyHybrid`),
   - `(true, true, false)` = `Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp` (`CompCli`).
2. **Degenerate `M = 0` zero-advantage theorem (§2):**
   Proves `hndlMode_boolBias_eq_zero_of_M_eq_zero` whenever `activeMSpk S b * activeMSend S b = 0`.
3. **Creation-order hybrid definitions (`H_k` and `F_k`, §3):**
   Defines `activeKemHybridExp` (`0 ≤ k ≤ M`) and `activePrfHybridExp` (`0 ≤ k ≤ M`) directly over
   `ActiveEval.ActiveCoreState S` and `ActiveEval.activeDispatch`.
4. **Hop 0 (`hndlModeExp =ᵈ H_0`, §4):**
   Proves exact lazy-to-eager KEM slot pre-sampling equivalence (`evalDist_hndlModeExp_eq_activeKemHybrid0`)
   under `CryptoWellFormedPrimitivesδ P` (zero error).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.SignalPqxdh (AcceptKeysInput BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey
  HandshakeHdr KeyIndAdversary KeyIndInitiatorEntry KeyIndQuery KeyIndRespEntry KeyIndResponse
  KeyIndState OpkEntry PreKeyBundleInput Primitives PrincipalEntry QueryBudget SessionId Setup
  SpkBundleEntry buildSecrets checkAndMarkKyberBaseKeySeen checkBundleProvenance dhOptNonZero
  encodeEC encodeKEM evalHkdfOrRo findHonestPrincipal isAdvRegistered isGameIdKey isGameOpk
  isGameQuery isGameSpk isHonestUncorruptedPeer isKeyIndInitStillFresh isKeyIndOnlineQuery
  isKeyIndRecvQuery isKeyIndRespStillFresh isKeyIndSendQuery isKeyIndSessionTestable isSpkRevealed
  keyIndPartner keyIndPartnerRandKey? keyIndSpec koskBundleOk koskSenderOk kyberCtLen kyberPkLen
  pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal recordKeyIndResp registerAdvKey resolveSigPk
  runKeyIndInitiate sampleBytes32 sampleCoins32 sampleDRKey96 sampleKemKeyGen sampleRandom64
  sampleScalar32)
open _root_.SignalPqxdh.Hndl (KeyInd1KeyHndl pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  pqxdhKeyIndImpl1KeyHndl)
open _root_.SignalPqxdh.Security.Abstract (KeyInd1KeyHybrid pqxdhKeyInd1KeyHybridExp
  pqxdhKeyInd1KeyHybridExpForHandshake)
open Computational.Proofs.GameHop.Advantage (boolBias_eq_zero_of_apply_true_eq_half boolBias_uniformBool)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support evalDistEq_uniformBool_beq)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_bind_swap evalDistEq_bind_const)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (length_of_mem_support_sampleBytes32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMSend activeMSpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (ActiveCoreState ActiveInitSess
  ActiveKemSlot ActiveOpk ActivePKeys ActivePrfEntry ActivePrin ActiveRespSess ActiveSpk DhTuple
  activeAcceptCore activeAllTestedClean activeAllTestedCleanMode activeCheckBundleProv
  activeDispatch activeFindHonestPrin activeFindPrfCache activeFirstSlot activeFirstSlotBelow
  activeInitiateCore activeIsAdvReg activeIsHonestUncorrupted activeIsSpkRevealed
  activeKoskBundleOk activeKoskSenderOk activeResolveSigPk genNormalSlotsLean
  genNormalSlotsLean_support)

/-! ## §1. Unified 3-Mode Real Handshake Game -/

/-- Unified 1-key real-HKDF handshake oracle parameterized by `(roMode, allowRevealDh)`:
- `roMode = false`: `.roQuery` returns `.noneResp`; `roMode = true`: `.roQuery` returns `P.hkdfDerive96`.
- `allowRevealDh = true`: `.revealDhSecrets` exposes all X25519 scalars; `false`: returns `.noneResp`. -/
@[expose] def hndlModeImpl (S : Setup) (P : Primitives) (roMode allowRevealDh : Bool) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q =>
  match q with
  | .revealDhSecrets =>
      if allowRevealDh then pqxdhKeyIndImpl false S P .revealDhSecrets else pure .noneResp
  | .roQuery secrets =>
      if roMode then pqxdhKeyIndImpl1KeyReal S P (.roQuery secrets) else pure .noneResp
  | q => pqxdhKeyIndImpl1KeyReal S P q

/-- Post-game freshness check on `KeyIndState S` for `useRo : Bool`. -/
@[expose] def modeCleanSingle {S : Setup} (P : Primitives) (useRo : Bool)
    (st : KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
      !s.tested || isKeyIndInitStillFresh P useRo st.principals st.spkBundles st.respSessions s) &&
  st.respSessions.all (fun r =>
      !r.tested || isKeyIndRespStillFresh P useRo st.principals st.spkBundles st.sessions r)

/-- Post-game freshness check on `KeyIndState S` for `hybridCheck : Bool`. -/
@[expose] def modeAllTestedClean {S : Setup} (P : Primitives) (hybridCheck : Bool)
    (st : KeyIndState S) : Bool :=
  if hybridCheck then modeCleanSingle P true st && modeCleanSingle P false st
  else modeCleanSingle P false st

/-- Unified 3-mode real-HKDF 1-key handshake experiment. -/
@[expose] def hndlModeExp (S : Setup) (P : Primitives) (roMode allowRevealDh hybridCheck : Bool)
    (A : KeyIndAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
    hndlModeImpl S P roMode allowRevealDh
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  if !modeAllTestedClean P hybridCheck finalSt then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

theorem hndlModeImpl_eq_keyInd1KeyHndl (S : Setup) (P : Primitives) :
    hndlModeImpl S P false true = pqxdhKeyIndImpl1KeyHndl S P := by
  funext q; cases q <;> rfl

theorem hndlModeExp_eq_keyInd1KeyHndl (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hndlModeExp S P false true false A = pqxdhKeyInd1KeyHndlExp S P A := by
  unfold hndlModeExp pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  rw [hndlModeImpl_eq_keyInd1KeyHndl]; rfl

theorem hndlModeImpl_eq_keyInd1KeyReal (S : Setup) (P : Primitives) :
    hndlModeImpl S P true false = pqxdhKeyIndImpl1KeyReal S P := by
  funext q; cases q <;> rfl

theorem hndlModeExp_eq_keyInd1KeyHybrid (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hndlModeExp S P true false true A = pqxdhKeyInd1KeyHybridExp S P A := by
  unfold hndlModeExp pqxdhKeyInd1KeyHybridExp pqxdhKeyInd1KeyHybridExpForHandshake
  rw [hndlModeImpl_eq_keyInd1KeyReal]; rfl

theorem hndlModeImpl_eq_compCliHndl (S : Setup) (P : Primitives) :
    hndlModeImpl S P true true =
      Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P := by
  funext q; cases q <;> rfl

theorem hndlModeExp_eq_compCliHndl (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hndlModeExp S P true true false A =
      Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp S P A := by
  unfold hndlModeExp Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp
    Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExpForHandshake
  rw [hndlModeImpl_eq_compCliHndl]; rfl

/-! ## §2. Degenerate `M = 0` (`activeMSpk S b * activeMSend S b = 0`) Zero-Advantage Proof -/

private def anyTestedState {S : Setup} (st : KeyIndState S) : Bool :=
  st.sessions.any (·.tested) || st.respSessions.any (·.tested)

private def noPqHonestInv {S : Setup} (st : KeyIndState S) : Prop :=
  st.spkBundles = [] ∧ ∀ s ∈ st.sessions, s.pqspkHonest = false

private def degInv {S : Setup} (noSpk noSend : Bool) (st : KeyIndState S) : Prop :=
  (noSpk = true → noPqHonestInv st) ∧ (noSend = true → st.sessions = [])

private def isKeyIndSpkQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.genSPK _ _) => True
  | _ => False

private instance {S : Setup} : DecidablePred (@isKeyIndSpkQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndSpkQuery]; infer_instance
  · cases q <;> simp only [isKeyIndSpkQuery] <;> infer_instance

private theorem modeAllTestedClean_eq_false_of_anyTested {S : Setup} (P : Primitives)
    (hybridCheck noSpk noSend : Bool) (hOne : noSpk = true ∨ noSend = true)
    {st : KeyIndState S} (hInv : degInv noSpk noSend st) (hT : anyTestedState st = true) :
    modeAllTestedClean P hybridCheck st = false := by
  have hFalse : modeCleanSingle P false st = false := by
    unfold anyTestedState at hT
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hT
    unfold modeCleanSingle
    rcases hOne with rfl | rfl
    · obtain ⟨_, hNoPq⟩ := hInv.1 rfl
      rcases hT with ⟨s, hs, hst⟩ | ⟨r, hr, hrt⟩
      · have hNA : st.sessions.all (fun s =>
            !s.tested || isKeyIndInitStillFresh P false st.principals st.spkBundles
              st.respSessions s) = false :=
          List.all_eq_false.mpr ⟨s, hs, by
            simp [hst, isKeyIndInitStillFresh, SignalPqxdh.keyIndInitCorruptionClause, hNoPq s hs]⟩
        simp [hNA]
      · have hNA : st.respSessions.all (fun r =>
            !r.tested || isKeyIndRespStillFresh P false st.principals st.spkBundles
              st.sessions r) = false := by
          refine List.all_eq_false.mpr ⟨r, hr, ?_⟩
          simp only [hrt, Bool.not_true, Bool.false_or, isKeyIndRespStillFresh]
          cases hAny : st.sessions.any fun s => keyIndPartner P s r with
          | false => simp
          | true =>
              rcases List.any_eq_true.mp hAny with ⟨s, hs, hPart⟩
              have hS : st.sessions.all (fun s =>
                  !keyIndPartner P s r || (!s.revealed &&
                    SignalPqxdh.keyIndInitCorruptionClause P false st.principals st.spkBundles s)) = false :=
                List.all_eq_false.mpr ⟨s, hs, by
                  simp [hPart, SignalPqxdh.keyIndInitCorruptionClause, hNoPq s hs]⟩
              simp [hS]
        simp [hNA]
    · have hNil := hInv.2 rfl
      rcases hT with ⟨s, hs, _⟩ | ⟨r, hr, hrt⟩
      · simp [hNil] at hs
      · have hNA : st.respSessions.all (fun r =>
            !r.tested || isKeyIndRespStillFresh P false st.principals st.spkBundles
              st.sessions r) = false :=
          List.all_eq_false.mpr ⟨r, hr, by simp [hrt, isKeyIndRespStillFresh, hNil]⟩
        simp [hNA]
  unfold modeAllTestedClean; cases hybridCheck <;> simp [hFalse]

private theorem recordKeyIndResp_preserves {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S) (p : Unit × KeyIndState S)
    (hp : p ∈ support ((recordKeyIndResp S P r).run st)) :
    p.2.principals = st.principals ∧ p.2.spkBundles = st.spkBundles ∧
    p.2.opkEntries = st.opkEntries ∧ p.2.advKeys = st.advKeys ∧ p.2.sessions = st.sessions ∧
    (anyTestedState st = true → anyTestedState p.2 = true) := by
  have hCons : ∀ (st' : KeyIndState S), st'.sessions = st.sessions →
      (∃ r0, st'.respSessions = r0 :: st.respSessions) →
      anyTestedState st = true → anyTestedState st' = true := by
    rintro st' hS ⟨r0, hR⟩ hT
    simp only [anyTestedState, hS, hR, List.any_cons, Bool.or_eq_true] at hT ⊢
    rcases hT with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
  simp only [recordKeyIndResp, StateT.run_bind, StateT.run_get, pure_bind] at hp
  split at hp
  · simp only [StateT.run_set, mem_support_pure_iff] at hp; subst hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, hCons _ rfl ⟨_, rfl⟩⟩
  · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc,
      pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hCons _ rfl ⟨_, rfl⟩⟩

private theorem recordKeyIndResp_secb_indep {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S) (sb : Bool) :
    (recordKeyIndResp S P r).run { st with secb := sb } =
      ((recordKeyIndResp S P r).run st >>= fun p => pure (p.1, { p.2 with secb := sb })) := by
  simp only [recordKeyIndResp, StateT.run_bind, StateT.run_get, pure_bind]
  cases st.sessions.find? (fun s => keyIndPartner P s r) with
  | some _ => simp [StateT.run_set]
  | none =>
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        bind_assoc, pure_bind]

private theorem recordKeyIndResp_secb_indep_mk {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (sb sb0 : Bool) (pr spk opk ses rsp uO uN sn ro adv) :
    (recordKeyIndResp S P r).run ⟨sb, pr, spk, opk, ses, rsp, uO, uN, sn, ro, adv⟩ =
      ((recordKeyIndResp S P r).run ⟨sb0, pr, spk, opk, ses, rsp, uO, uN, sn, ro, adv⟩ >>=
        fun p => pure (p.1, { p.2 with secb := sb })) :=
  recordKeyIndResp_secb_indep P r ⟨sb0, pr, spk, opk, ses, rsp, uO, uN, sn, ro, adv⟩ sb

private theorem runKeyIndInitiate_preserves {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (st : KeyIndState S)
    (p : KeyIndResponse × KeyIndState S)
    (hp : p ∈ support ((runKeyIndInitiate false S P sid u bu).run st)) :
    (anyTestedState st = true → anyTestedState p.2 = true) ∧
    (noPqHonestInv st → noPqHonestInv p.2) := by
  have hCons : ∀ (s0 : KeyIndInitiatorEntry S),
      s0.pqspkHonest = (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.2 →
      (anyTestedState st = true → anyTestedState { st with sessions := s0 :: st.sessions } = true) ∧
      (noPqHonestInv st → noPqHonestInv { st with sessions := s0 :: st.sessions }) := fun s0 hPq =>
    ⟨fun hT => by
      simp only [anyTestedState, List.any_cons, Bool.or_eq_true] at hT ⊢
      rcases hT with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr h],
     fun ⟨h1, h2⟩ => ⟨h1, fun s hs => by
       rcases List.mem_cons.mp hs with rfl | hs'
       · rw [hPq]; unfold checkBundleProvenance; rw [h1]
         cases findHonestPrincipal P st.principals bu.ikB <;> rfl
       · exact h2 s hs'⟩⟩
  simp only [runKeyIndInitiate, StateT.run_bind, StateT.run_get, pure_bind] at hp
  split at hp
  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
  · split at hp
    · split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          mem_support_bind_iff] at hp
        rcases hp with ⟨_, _, _, _, hp⟩
        split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
        · split at hp
          · simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
              StateT.run_monadLift, monadLift_self, pure_bind] at hp
            split at hp
            · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hp
              split at hp <;>
                (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hCons _ rfl)
            · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                bind_assoc, pure_bind, mem_support_bind_iff] at hp
              rcases hp with ⟨_, _, hp⟩
              split at hp <;>
                (simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact hCons _ rfl)
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨id, id⟩

private theorem any_map_preserve {α : Type} {p : α → Bool} {f : α → α}
    (hf : ∀ x, p x = true → p (f x) = true) {xs : List α} (hx : xs.any p = true) :
    (xs.map f).any p = true := by
  rcases List.any_eq_true.mp hx with ⟨x, hMem, hpx⟩
  exact List.any_eq_true.mpr ⟨f x, List.mem_map.mpr ⟨x, hMem, rfl⟩, hf x hpx⟩

private theorem hndlModeImpl_step_preserves {S : Setup} (P : Primitives)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (st : KeyIndState S)
    (p : KeyIndResponse × KeyIndState S)
    (hp : p ∈ support ((hndlModeImpl S P roMode allowRevealDh q).run st)) :
    (anyTestedState st = true → anyTestedState p.2 = true) ∧
    (noPqHonestInv st → (∀ u j, q ≠ .genSPK u j) → noPqHonestInv p.2) ∧
    (st.sessions = [] → (∀ u i bu, q ≠ .initiateOPK u i bu) →
      (∀ u i bu, q ≠ .initiateNoOPK u i bu) → p.2.sessions = []) := by
  cases q with
  | initPrin u | genOPK u j o =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨_, _, rfl⟩
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
  | corruptIK u | registerKey sk =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp <;>
        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp; exact ⟨id, fun h _ => h, fun h _ _ => h⟩)
  | genSPK u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      have hSame : p.2.sessions = st.sessions ∧ p.2.respSessions = st.respSessions := by
        split at hp
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
        · split at hp
          · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff,
              mem_support_pure_iff] at hp
            rcases hp with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      exact ⟨fun hT => by simpa [anyTestedState, hSame.1, hSame.2] using hT,
        fun _ hNe => absurd rfl (hNe u j), fun hNil _ _ => hSame.1.trans hNil⟩
  | initiateOPK u i bu | initiateNoOPK u i bu =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun _ h1 h2 => by first | exact absurd rfl (h1 u i bu) | exact absurd rfl (h2 u i bu)⟩
      · obtain ⟨h1, h2⟩ := runKeyIndInitiate_preserves P _ u bu st p hp
        exact ⟨h1, fun h _ => h2 h, fun _ ha hb => by first | exact absurd rfl (ha u i bu) | exact absurd rfl (hb u i bu)⟩
  | acceptOPK k j o hdr | acceptNoOPK k j o hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      repeat (
        split at hp
        all_goals try (
          simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
          exact ⟨id, fun h _ => h, fun h _ _ => h⟩))
      all_goals
        simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, pure_bind, mem_support_bind_iff] at hp
        rcases hp with ⟨qRec, hRec, hp⟩
        obtain ⟨_, hSpk, _, _, hSess, hT⟩ := recordKeyIndResp_preserves P _ _ qRec hRec
        simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨hT, fun ⟨h1, h2⟩ _ => ⟨hSpk ▸ h1, hSess ▸ h2⟩, fun h _ _ => hSess ▸ h⟩
  | revealSessionKey sid | testSession sid =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      all_goals (split at hp; swap; split at hp)
      all_goals try split at hp
      all_goals try (
        simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩)
      all_goals
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp
        refine ⟨fun hT => ?_, fun ⟨h1, h2⟩ _ => ⟨h1, ?_⟩, fun hNil _ _ => by simp [hNil]⟩
        · simp only [anyTestedState, Bool.or_eq_true] at hT ⊢
          first
          | exact hT.imp (any_map_preserve fun s ht => by split_ifs <;> simp [ht]) id
          | exact hT.imp id (any_map_preserve fun r ht => by split_ifs <;> simp [ht])
        · first
          | exact h2
          | exact fun s hs => by
              rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split_ifs <;> exact h2 s0 hs0
  | revealSpkSk u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at hp
      split at hp
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun h _ => h, fun h _ _ => h⟩
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; subst hp
        exact ⟨id, fun ⟨h1, h2⟩ _ => ⟨by simp [h1], h2⟩, fun h _ _ => h⟩
  | roQuery _ =>
      cases roMode <;>
        (simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, evalHkdfOrRo, Bool.false_eq_true,
          Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
         subst hp; exact ⟨id, fun h _ => h, fun h _ _ => h⟩)
  | revealDhSecrets =>
      cases allowRevealDh <;>
        (simp only [hndlModeImpl, pqxdhKeyIndImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
         subst hp; exact ⟨id, fun h _ => h, fun h _ _ => h⟩)

private theorem runKeyIndInitiate_secb_indep {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (st : KeyIndState S) (sb : Bool) :
    (runKeyIndInitiate false S P sid u bu).run { st with secb := sb } =
      ((runKeyIndInitiate false S P sid u bu).run st >>= fun p => pure (p.1, { p.2 with secb := sb })) := by
  simp only [runKeyIndInitiate, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · simp [StateT.run_pure]
  · cases st.principals.find? fun x => x.1 == u.val with
    | none => simp [StateT.run_pure]
    | some _ =>
        dsimp only
        split
        · simp [StateT.run_pure]
        · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
          congr 1; funext ekASk; congr 1; funext kemCoins
          split
          · simp [StateT.run_pure]
          · cases P.kemEncaps bu.pqspkB kemCoins with
            | none => simp [StateT.run_pure]
            | some _ =>
                dsimp only
                simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
                  StateT.run_monadLift, monadLift_self, pure_bind]
                cases keyIndPartnerRandKey? P st.respSessions _ with
                | none =>
                    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                      StateT.run_set, bind_assoc, pure_bind]
                    congr 1; funext dk
                    cases findHonestPrincipal P st.principals bu.ikB <;>
                      simp only [StateT.run_pure, pure_bind]
                | some _ =>
                    simp only [StateT.run_bind, StateT.run_set, pure_bind]
                    cases findHonestPrincipal P st.principals bu.ikB <;>
                      simp only [StateT.run_pure, pure_bind]

private theorem hndlModeImpl_secb_indep {S : Setup} (P : Primitives)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (hNe : ∀ sid, q ≠ .testSession sid)
    (st : KeyIndState S) (sb : Bool) :
    (hndlModeImpl S P roMode allowRevealDh q).run { st with secb := sb } =
      ((hndlModeImpl S P roMode allowRevealDh q).run st >>= fun p => pure (p.1, { p.2 with secb := sb })) := by
  cases q with
  | initPrin u | genOPK u j o =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split <;>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
  | corruptIK u | revealSpkSk u _ | registerKey _ =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind] at *
      split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  | genSPK u j =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · cases st.principals.find? fun x => x.1 == u.val <;>
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind]
  | initiateOPK u i bu | initiateNoOPK u i bu =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure, pure_bind]
      · exact runKeyIndInitiate_secb_indep P _ u bu st sb
  | acceptOPK k j o hdr | acceptNoOPK k j o hdr =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      repeat (split; all_goals try simp only [StateT.run_pure, pure_bind])
      all_goals
        simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, bind_assoc, pure_bind]
        rw [recordKeyIndResp_secb_indep_mk P _ sb st.secb]
        simp only [StateT.run_pure, bind_assoc, pure_bind]
  | testSession sid => exact absurd rfl (hNe sid)
  | revealSessionKey sid =>
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind]
      cases st.sessions.find? fun s => s.sid == sid with
      | some e =>
          cases he : e.tested <;>
            simp only [he, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
      | none =>
          cases st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [StateT.run_pure, pure_bind]
          | some r =>
              cases hr : r.tested <;>
                simp only [hr, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                  StateT.run_pure, pure_bind]
  | roQuery _ =>
      cases roMode <;>
        simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, evalHkdfOrRo, Bool.false_eq_true,
          Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind]
  | revealDhSecrets =>
      cases allowRevealDh <;>
        simp only [hndlModeImpl, pqxdhKeyIndImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, StateT.run_pure, pure_bind]

private def modeOutcome (S : Setup) (P : Primitives) (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : KeyIndState S) : ProbComp (Option Bool) :=
  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      hndlModeImpl S P roMode allowRevealDh) oa).run st >>= fun (b', finalSt) =>
    if modeAllTestedClean P hybridCheck finalSt then pure (some b') else pure none

private theorem isQueryBoundP_zero_step {ι : Type} {G : OracleSpec ι} {α : Type}
    {Q : ι → Prop} [DecidablePred Q] {q : ι} {k : G.Range q → OracleComp G α}
    (hB : (liftM (OracleSpec.query (spec := G) q) >>= k).IsQueryBoundP Q 0) :
    ¬ Q q ∧ ∀ r, (k r).IsQueryBoundP Q 0 := by
  rw [isQueryBoundP_query_bind_iff] at hB
  have hNot : ¬ Q q := fun h => absurd (hB.1.resolve_left (not_not.mpr h)) (Nat.lt_irrefl 0)
  exact ⟨hNot, fun r => by simpa [hNot] using hB.2 r⟩

private theorem degInv_of_step {S : Setup} {P : Primitives} {roMode allowRevealDh noSpk noSend : Bool}
    {kq : KeyIndQuery S} {k : (unifSpec + keyIndSpec S).Range (.inr kq) → OracleComp (unifSpec + keyIndSpec S) Bool}
    {st : KeyIndState S} {p : KeyIndResponse × KeyIndState S}
    (hInv : degInv noSpk noSend st)
    (hp : p ∈ support ((hndlModeImpl S P roMode allowRevealDh kq).run st))
    (hSpkB : noSpk = true → (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k).IsQueryBoundP isKeyIndSpkQuery 0)
    (hSendB : noSend = true → (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k).IsQueryBoundP isKeyIndSendQuery 0) :
    degInv noSpk noSend p.2 ∧ (anyTestedState st = true → anyTestedState p.2 = true) := by
  obtain ⟨hT, hSpk, hSend⟩ := hndlModeImpl_step_preserves P roMode allowRevealDh kq st p hp
  refine ⟨⟨fun hNS => hSpk (hInv.1 hNS) (fun u j hEq => by
      subst hEq; exact (isQueryBoundP_zero_step (hSpkB hNS)).1 trivial),
    fun hNS => hSend (hInv.2 hNS)
      (fun u i bu hEq => by subst hEq; exact (isQueryBoundP_zero_step (hSendB hNS)).1 trivial)
      (fun u i bu hEq => by subst hEq; exact (isQueryBoundP_zero_step (hSendB hNS)).1 trivial)⟩, hT⟩

private theorem modeOutcome_eq_pure_none_of_anyTested {S : Setup} (P : Primitives)
    (roMode allowRevealDh hybridCheck noSpk noSend : Bool) (hOne : noSpk = true ∨ noSend = true)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st : KeyIndState S), degInv noSpk noSend st → anyTestedState st = true →
      (noSpk = true → oa.IsQueryBoundP isKeyIndSpkQuery 0) →
      (noSend = true → oa.IsQueryBoundP isKeyIndSendQuery 0) →
      modeOutcome S P roMode allowRevealDh hybridCheck oa st =ᵈ (pure none : ProbComp (Option Bool)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st hInv hT _ _
      simp only [modeOutcome, simulateQ_pure, StateT.run_pure, pure_bind,
        modeAllTestedClean_eq_false_of_anyTested P hybridCheck noSpk noSend hOne hInv hT,
        Bool.false_eq_true, ↓reduceIte]; rfl
  | query_bind q k ih =>
      intro st hInv hT hSpkB hSendB
      unfold modeOutcome; rw [simulateQ_bind, simulateQ_query]
      cases q with
      | inl u =>
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, QueryImpl.add_apply_inl,
            QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind]
          refine (EvalDistEq.bind_right _ fun v =>
            ih v st hInv hT (fun h => (isQueryBoundP_zero_step (hSpkB h)).2 v)
              (fun h => (isQueryBoundP_zero_step (hSendB h)).2 v)).trans (evalDistEq_bind_const _ _)
      | inr kq =>
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, QueryImpl.add_apply_inr,
            StateT.run_bind, bind_assoc]
          refine (evalDistEq_bind_right_of_mem_support _ fun p hp => ?_).trans (evalDistEq_bind_const _ _)
          obtain ⟨hInv', hPresT⟩ := degInv_of_step hInv hp hSpkB hSendB
          exact ih p.1 p.2 hInv' (hPresT hT)
            (fun h => (isQueryBoundP_zero_step (hSpkB h)).2 p.1)
            (fun h => (isQueryBoundP_zero_step (hSendB h)).2 p.1)

private theorem modeOutcome_secb_indep {S : Setup} (P : Primitives)
    (roMode allowRevealDh hybridCheck noSpk noSend : Bool) (hOne : noSpk = true ∨ noSend = true)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st : KeyIndState S) (sb : Bool), degInv noSpk noSend st →
      (noSpk = true → oa.IsQueryBoundP isKeyIndSpkQuery 0) →
      (noSend = true → oa.IsQueryBoundP isKeyIndSendQuery 0) →
      modeOutcome S P roMode allowRevealDh hybridCheck oa { st with secb := sb } =ᵈ
        modeOutcome S P roMode allowRevealDh hybridCheck oa st := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st sb _ _ _
      simp only [modeOutcome, simulateQ_pure, StateT.run_pure, pure_bind, modeAllTestedClean,
        modeCleanSingle]; rfl
  | query_bind q k ih =>
      intro st sb hInv hSpkB hSendB
      have hSpk' : ∀ r, noSpk = true → (k r).IsQueryBoundP isKeyIndSpkQuery 0 :=
        fun r h => (isQueryBoundP_zero_step (hSpkB h)).2 r
      have hSend' : ∀ r, noSend = true → (k r).IsQueryBoundP isKeyIndSendQuery 0 :=
        fun r h => (isQueryBoundP_zero_step (hSendB h)).2 r
      unfold modeOutcome; rw [simulateQ_bind, simulateQ_query]
      cases q with
      | inl u =>
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, QueryImpl.add_apply_inl,
            QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind]
          exact EvalDistEq.bind_right _ fun v => ih v st sb hInv (hSpk' v) (hSend' v)
      | inr kq =>
          by_cases hTest : ∃ sid, kq = .testSession sid
          · rcases hTest with ⟨sid, rfl⟩
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              QueryImpl.add_apply_inr, StateT.run_bind, hndlModeImpl, pqxdhKeyIndImpl1KeyReal,
              pqxdhKeyIndImpl, StateT.run_get, pure_bind]
            have hTestEq : isKeyIndSessionTestable { st with secb := sb } sid =
                isKeyIndSessionTestable st sid := rfl
            rw [hTestEq]
            cases isKeyIndSessionTestable st sid with
            | false =>
                simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
                exact ih .noneResp st sb hInv (hSpk' .noneResp) (hSend' .noneResp)
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hKill : ∀ (r1 r2 : KeyIndResponse) (st' : KeyIndState S),
                    degInv noSpk noSend st' → anyTestedState st' = true →
                    modeOutcome S P roMode allowRevealDh hybridCheck (k r1) { st' with secb := sb } =ᵈ
                      modeOutcome S P roMode allowRevealDh hybridCheck (k r2) st' :=
                  fun r1 r2 st' hI hA =>
                    (modeOutcome_eq_pure_none_of_anyTested P roMode allowRevealDh hybridCheck
                      noSpk noSend hOne (k r1) { st' with secb := sb } hI hA (hSpk' r1) (hSend' r1)).trans
                    (modeOutcome_eq_pure_none_of_anyTested P roMode allowRevealDh hybridCheck
                      noSpk noSend hOne (k r2) st' hI hA (hSpk' r2) (hSend' r2)).symm
                cases hFS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    have hSidE : (e.sid == sid) = true :=
                      List.find?_some (p := fun (s : KeyIndInitiatorEntry S) => s.sid == sid) hFS
                    let st' : KeyIndState S := { st with sessions := st.sessions.map fun s =>
                      if s.sid == sid then { s with tested := true } else s }
                    exact hKill _ _ st'
                      ⟨fun hNS => ⟨(hInv.1 hNS).1, fun s hs => by
                        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                        split_ifs <;> exact (hInv.1 hNS).2 s0 hs0⟩,
                       fun hNS => by simp [st', hInv.2 hNS]⟩
                      (by simp only [anyTestedState, st', Bool.or_eq_true]
                          exact Or.inl (List.any_eq_true.mpr ⟨{ e with tested := true },
                            List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hFS, by simp [hSidE]⟩, rfl⟩))
                | none =>
                    cases hFR : st.respSessions.find? fun r => r.sid == sid with
                    | none =>
                        simp only [StateT.run_pure, pure_bind]
                        exact ih .noneResp st sb hInv (hSpk' .noneResp) (hSend' .noneResp)
                    | some r =>
                        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                        have hSidR : (r.sid == sid) = true :=
                          List.find?_some (p := fun (r : KeyIndRespEntry S) => r.sid == sid) hFR
                        let st' : KeyIndState S := { st with respSessions := st.respSessions.map fun x =>
                          if x.sid == sid then { x with tested := true } else x }
                        exact hKill _ _ st' hInv (by
                          simp only [anyTestedState, st', Bool.or_eq_true]
                          exact Or.inr (List.any_eq_true.mpr ⟨{ r with tested := true },
                            List.mem_map.mpr ⟨r, List.mem_of_find?_eq_some hFR, by simp [hSidR]⟩, rfl⟩))
          · have hNe : ∀ sid, kq ≠ .testSession sid := fun sid h => hTest ⟨sid, h⟩
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              QueryImpl.add_apply_inr, StateT.run_bind]
            rw [hndlModeImpl_secb_indep P roMode allowRevealDh kq hNe st sb]
            simp only [bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
            exact ih p.1 p.2 sb (degInv_of_step hInv hp hSpkB hSendB).1 (hSpk' p.1) (hSend' p.1)

private theorem isQueryBoundP_zero_of_imp {ι : Type} {G : OracleSpec ι} {α : Type}
    {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (hImp : ∀ q, P q → Q q) (oa : OracleComp G α) (hQ : oa.IsQueryBoundP Q 0) :
    oa.IsQueryBoundP P 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
      obtain ⟨hNotQ, hRest⟩ := isQueryBoundP_zero_step hQ
      have hNotP : ¬ P q := fun h => hNotQ (hImp q h)
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl hNotP, fun r => by simp only [hNotP, ↓reduceIte]; exact ih r (hRest r)⟩

private theorem isQueryBoundP_zero_of_false {ι : Type} {G : OracleSpec ι} {α : Type}
    {P : ι → Prop} [DecidablePred P] (hFalse : ∀ q, ¬ P q) (oa : OracleComp G α) :
    oa.IsQueryBoundP P 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hFalse q), fun r => by simp only [hFalse q, ↓reduceIte]; exact ih r⟩

/-- **Degenerate `M = 0` zero-advantage theorem:**
whenever `activeMSpk S b * activeMSend S b = 0`, the real 3-mode experiment has bias `0`. -/
theorem hndlMode_boolBias_eq_zero_of_M_eq_zero {S : Setup} {P : Primitives} {b : QueryBudget}
    (roMode allowRevealDh hybridCheck : Bool)
    (hM : activeMSpk S b * activeMSend S b = 0)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias = 0 := by
  have hCase : A.1.run.IsQueryBoundP isKeyIndSpkQuery 0 ∨ A.1.run.IsQueryBoundP isKeyIndSendQuery 0 := by
    rcases Nat.mul_eq_zero.mp hM with hSpk0 | hSend0
    · left; unfold activeMSpk at hSpk0
      rcases Nat.min_eq_zero_iff.mp hSpk0 with hMin | hProd
      · rcases Nat.min_eq_zero_iff.mp hMin with hOn | hTot
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq <;> [simp [isKeyIndSpkQuery] at hq;
              cases kq <;> simp [isKeyIndSpkQuery, isKeyIndOnlineQuery] at hq ⊢])
            A.1.run (hOn ▸ A.2.2.2.2.2)
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq <;> [simp [isKeyIndSpkQuery] at hq; simp [isGameQuery]])
            A.1.run (hTot ▸ A.2.2.2.2.1)
      · rcases Nat.mul_eq_zero.mp hProd with hId | hRecv
        · exact isQueryBoundP_zero_of_false (fun q hq => by
            rcases q with _ | kq <;> [simp [isKeyIndSpkQuery] at hq; cases kq with
              | genSPK u _ => exact absurd (Nat.lt_of_lt_of_eq u.isLt hId) (Nat.not_lt_zero _)
              | _ => simp [isKeyIndSpkQuery] at hq]) A.1.run
        · exact isQueryBoundP_zero_of_false (fun q hq => by
            rcases q with _ | kq <;> [simp [isKeyIndSpkQuery] at hq; cases kq with
              | genSPK _ j => exact absurd (Nat.lt_of_lt_of_eq j.isLt hRecv) (Nat.not_lt_zero _)
              | _ => simp [isKeyIndSpkQuery] at hq]) A.1.run
    · right; unfold activeMSend at hSend0
      rcases Nat.min_eq_zero_iff.mp hSend0 with hMin | hNSend
      · rcases Nat.min_eq_zero_iff.mp hMin with hOn | hTot
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq <;> [simp [isKeyIndSendQuery] at hq;
              cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hq ⊢])
            A.1.run (hOn ▸ A.2.2.2.2.2)
        · exact isQueryBoundP_zero_of_imp (fun q hq => by
            rcases q with _ | kq <;> [simp [isKeyIndSendQuery] at hq; simp [isGameQuery]])
            A.1.run (hTot ▸ A.2.2.2.2.1)
      · exact hNSend ▸ A.2.2.1
  have hEqUnif : hndlModeExp S P roMode allowRevealDh hybridCheck A.1 =ᵈ ($ᵗ Bool : ProbComp Bool) := by
    have hExp : hndlModeExp S P roMode allowRevealDh hybridCheck A.1 =
        (($ᵗ Bool : ProbComp Bool) >>= fun secb =>
          modeOutcome S P roMode allowRevealDh hybridCheck A.1.run (KeyIndState.empty S secb) >>= fun r =>
            match r with | none => $ᵗ Bool | some b' => pure (b' == secb)) := by
      unfold hndlModeExp modeOutcome; simp only [bind_assoc]
      congr 1; funext secb; congr 1; funext ⟨b', finalSt⟩
      cases modeAllTestedClean P hybridCheck finalSt <;> simp
    rw [hExp]
    have hIndep : ∀ secb : Bool,
        modeOutcome S P roMode allowRevealDh hybridCheck A.1.run (KeyIndState.empty S secb) =ᵈ
          modeOutcome S P roMode allowRevealDh hybridCheck A.1.run (KeyIndState.empty S false) := fun secb => by
      rcases hCase with hSpk0 | hSend0
      · exact modeOutcome_secb_indep P roMode allowRevealDh hybridCheck true false (Or.inl rfl)
          A.1.run (KeyIndState.empty S false) secb
          ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun h => nomatch h⟩
          (fun _ => hSpk0) (fun h => nomatch h)
      · exact modeOutcome_secb_indep P roMode allowRevealDh hybridCheck false true (Or.inr rfl)
          A.1.run (KeyIndState.empty S false) secb
          ⟨(fun h => by cases h), fun _ => rfl⟩ (fun h => by cases h) (fun _ => hSend0)
    refine (EvalDistEq.bind_right ($ᵗ Bool) fun secb => EvalDistEq.bind_left (hIndep secb) _).trans ?_
    refine (evalDistEq_bind_bind_swap ($ᵗ Bool) _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun r => ?_).trans (evalDistEq_bind_const _ _)
    cases r with
    | none => exact evalDistEq_bind_const ($ᵗ Bool) ($ᵗ Bool)
    | some b' =>
        have hComm : (($ᵗ Bool : ProbComp Bool) >>= fun a => pure (b' == a)) =
            (fun a => a == b') <$> ($ᵗ Bool : ProbComp Bool) := by
          rw [map_eq_bind_pure_comp]; congr 1; funext a; simp [Bool.beq_comm]
        simpa only [hComm] using evalDistEq_uniformBool_beq b'
  rw [hEqUnif.evalDist_eq]; exact boolBias_uniformBool

/-! ## §3. Creation-Order Hybrid Definitions (`H_k` and `F_k`) -/

/-- Single step of the creation-order KEM hybrid `H_k` (`0 ≤ k ≤ activeMSpk S b * activeMSend S b`):
- `genSPK` pre-samples `M_send` normal KEM slots `(ct, ss0, randSs)` per bundle.
- `initiate` on an honest PQSPK bundle uses slot `sIdx = st.sendCnt`, replacing `ss0` with
  `hit.randSs` whenever the earliest slot matching `slot.ct` has linear index `< kCutoff`.
- `accept` replaces `kemDecaps` with `hit.randSs` whenever the earliest slot matching `hdr.kemCt`
  has linear index `< kCutoff`. -/
@[expose] def activeKemHybridStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat)
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let genKem : ActiveCoreState S → StateT Unit ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun _ => do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) =>
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              let ss := match activeFirstSlotBelow M_send bE.revSlots bE.bIdx kCutoff slot.ct with
                | none => slot.ss0
                | some hit => hit.randSs
              return some (slot.ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT Unit ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlotBelow M_send bEntry.revSlots bEntry.bIdx kCutoff hdr.kemCt with
      | some hit =>
          return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? hit.randSs)), st'.prfCache)
      | none =>
          match P.kemDecaps bEntry.pqSk hdr.kemCt with
          | none => return (none, st'.prfCache)
          | some ss =>
              return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
  (activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st).run () >>= fun p => pure p.1

/-- `QueryImpl` for creation-order KEM hybrid `H_k`. -/
@[expose] def activeKemHybridImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) +
    (fun q => StateT.mk fun st => activeKemHybridStep P M_send roMode allowRevealDh kCutoff q st :
      QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))

/-- Creation-order KEM hybrid experiment `H_k` (`kCutoff ∈ [0, M]`). -/
@[expose] def activeKemHybridExp (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) (kCutoff : Nat) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let (b', finalSt) ←
    (simulateQ (activeKemHybridImpl P (activeMSend S b) roMode allowRevealDh kCutoff) A.run).run
      (ActiveCoreState.empty S secb)
  if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

/-- Single step of the creation-order HKDF-PRF hybrid `F_k` (`0 ≤ k ≤ activeMSpk S b * activeMSend S b`):
all honest-bundle slots use their earliest-slot `randSs`, and every earliest slot with linear index
`< kCutoff` replaces `P.hkdfDerive96 (buildSecrets dhTuple randSs)` by a lazy uniform `DRKey`
keyed by `(bIdx, sMin, dhTuple)` stored in `st.prfCache`. -/
@[expose] def activePrfHybridStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat)
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let genKem : ActiveCoreState S → StateT Unit ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun _ => do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots)
  let evalSlot : ActiveCoreState S → Nat → Nat → Bytes → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (DRKey × List ActivePrfEntry) :=
    fun st' bIdx sMin randSs dh1 dh2 dh3 dh4? => do
      if bIdx * M_send + sMin < kCutoff then
        match activeFindPrfCache st'.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
        | some dk => pure (dk, st'.prfCache)
        | none =>
            let dk ← StateT.lift sampleDRKey96
            pure (dk, ((bIdx, sMin), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
      else
        pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSs), st'.prfCache)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) =>
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              match activeFirstSlot bE.revSlots slot.ct with
              | none => return none
              | some slotMin =>
                  let (dk, cache') ← evalSlot st' bE.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
                  return some (slot.ct, dk, cache')
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT Unit ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlot bEntry.revSlots hdr.kemCt with
      | none =>
          match P.kemDecaps bEntry.pqSk hdr.kemCt with
          | none => return (none, st'.prfCache)
          | some ss =>
              return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
      | some slotMin =>
          let (dk, cache') ← evalSlot st' bEntry.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
          return (some dk, cache')
  (activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st).run () >>= fun p => pure p.1

/-- `QueryImpl` for creation-order HKDF-PRF hybrid `F_k`. -/
@[expose] def activePrfHybridImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) +
    (fun q => StateT.mk fun st => activePrfHybridStep P M_send roMode allowRevealDh kCutoff q st :
      QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))

/-- Creation-order HKDF-PRF hybrid experiment `F_k` (`kCutoff ∈ [0, M]`). -/
@[expose] def activePrfHybridExp (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) (kCutoff : Nat) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let (b', finalSt) ←
    (simulateQ (activePrfHybridImpl P (activeMSend S b) roMode allowRevealDh kCutoff) A.run).run
      (ActiveCoreState.empty S secb)
  if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

/-! ## §4. Hop 0: Exact Equivalence `hndlModeExp =ᵈ activeKemHybridExp ... 0` -/

private theorem activeFirstSlotBelow_zero (M_send : Nat) (revSlots : List ActiveKemSlot)
    (bIdx : Nat) (ct : Bytes) : activeFirstSlotBelow M_send revSlots bIdx 0 ct = none := by
  unfold activeFirstSlotBelow; rw [List.find?_eq_none]; intro sl _; simp

private abbrev kemInitPlug0 {S : Setup} (P : Primitives) (M_send : Nat) :
    ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
    StateT Unit ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
  fun st' bu dh1 dh2 dh3 dh4? => do
    match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
    | none =>
        let coins ← StateT.lift sampleBytes32
        match P.kemEncaps bu.pqspkB coins with
        | none => return none
        | some (ss0, ct) => return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss0), st'.prfCache)
    | some (_, bE) =>
        match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
        | none => return none
        | some slot =>
            let ss0 := match activeFirstSlotBelow M_send bE.revSlots bE.bIdx 0 slot.ct with
              | none => slot.ss0 | some hit => hit.randSs
            return some (slot.ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss0), st'.prfCache)

private abbrev kemDecPlug0 {S : Setup} (P : Primitives) (M_send : Nat) :
    ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes → Option Bytes →
    StateT Unit ProbComp (Option DRKey × List ActivePrfEntry) :=
  fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
    match activeFirstSlotBelow M_send bEntry.revSlots bEntry.bIdx 0 hdr.kemCt with
    | some hit => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? hit.randSs)), st'.prfCache)
    | none =>
        match P.kemDecaps bEntry.pqSk hdr.kemCt with
        | none => return (none, st'.prfCache)
        | some ss => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)

private def RealStateWf {S : Setup} (P : Primitives) (st : KeyIndState S) : Prop :=
  (∀ p ∈ st.principals, p.2.secIKA0.length = 32 ∧ p.2.ikAPk = P.x25519Base p.2.secIKA0 ∧
    p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk) ∧
  (∀ p ∈ st.spkBundles, p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk ∧
    p.2.pqspkPk.length = kyberPkLen ∧ p.2.pqspkSk.length = 3168) ∧
  (∀ p ∈ st.opkEntries, p.2.opkSk.length = 32 ∧ p.2.opkPk = P.x25519Base p.2.opkSk) ∧
  (∀ p ∈ st.advKeys, p.1.length = 32 ∧ p.2 = P.x25519Base p.1)

private def zipSpks (P : Primitives) :
    List ((Nat × Nat) × SpkBundleEntry) → List (List ActiveKemSlot) → List ((Nat × Nat) × ActiveSpk)
  | [], _ => []
  | (k, b) :: bs, slots :: ss =>
      (k, { bIdx := bs.length, spkSk := b.spkSk, spkPk := b.spkPk, spkPkP8 := P.pow8 b.spkPk,
            pqSk := b.pqspkSk, pqPk := b.pqspkPk, revealed := b.revealed, revSlots := slots }) ::
        zipSpks P bs ss
  | (k, b) :: bs, [] =>
      (k, { bIdx := bs.length, spkSk := b.spkSk, spkPk := b.spkPk, spkPkP8 := P.pow8 b.spkPk,
            pqSk := b.pqspkSk, pqPk := b.pqspkPk, revealed := b.revealed, revSlots := [] }) ::
        zipSpks P bs []

private def liftInitSess {S : Setup} (P : Primitives) (s : KeyIndInitiatorEntry S) : ActiveInitSess S :=
  { sid := s.sid, fresh := s.fresh, spkHon := s.spkHonest, opkHon := s.opkHonest,
    pqspkHon := s.pqspkHonest, tested := s.tested, revealed := s.revealed,
    pKeys := ⟨P.pow8 s.hdr.ikAPk, P.pow8 s.peerIkPk, P.pow8 s.peerSpkPk,
      s.peerOpkPk?.map P.pow8, s.hdr.ekAPk, s.peerPqspkPk, s.hdr.kemCt⟩,
    ekASk := s.ekASk, drKeyReal := s.drKeyReal, drKeyRand := s.drKeyRand }

private def liftRespSess {S : Setup} (P : Primitives) (r : KeyIndRespEntry S) : ActiveRespSess S :=
  { sid := r.sid, senderHon := r.senderHonest, tested := r.tested, revealed := r.revealed,
    pKeys := ⟨P.pow8 r.hdr.ikAPk, P.pow8 r.respIkPk, P.pow8 r.spkPk,
      r.opkPk?.map P.pow8, r.hdr.ekAPk, r.pqspkPk, r.hdr.kemCt⟩,
    drKeyReal := r.drKeyReal, drKeyRand := r.drKeyRand }

private def liftActiveState {S : Setup} (P : Primitives) (st : KeyIndState S)
    (slotLists : List (List ActiveKemSlot)) : ActiveCoreState S :=
  { principals := st.principals.map fun (u, e) => (u, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩),
    spkBundles := zipSpks P st.spkBundles slotLists,
    opkEntries := st.opkEntries.map fun (k, o) => (k, ⟨o.opkSk, o.opkPk, P.pow8 o.opkPk, o.consumed⟩),
    advKeysP8 := st.advKeys.map fun (_, pk) => P.pow8 pk,
    sessions := st.sessions.map (liftInitSess P),
    respSessions := st.respSessions.map (liftRespSess P),
    usedRecvOPK := st.usedRecvOPK, usedRecvNoOPK := st.usedRecvNoOPK,
    seenTriples := st.seenKyberBaseKeys, secb := st.secb,
    spkCnt := st.spkBundles.length, sendCnt := st.sessions.length,
    recvCnt := st.respSessions.length, prfCache := [] }

private theorem list_any_map_eq {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).any p = l.any fun x => p (f x) := by induction l <;> simp [*]

private theorem list_all_map_eq {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).all p = l.all fun x => p (f x) := by induction l <;> simp [*]

private theorem list_find?_map_eq {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).find? p = (l.find? fun x => p (f x)).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.find?_cons]; cases p (f x) <;> simp [ih]

private theorem zipSpks_any_key (P : Primitives) (bs : List ((Nat × Nat) × SpkBundleEntry))
    (ss : List (List ActiveKemSlot)) (p : Nat × Nat → Bool) :
    (zipSpks P bs ss).any (fun x => p x.1) = bs.any (fun x => p x.1) := by
  induction bs generalizing ss with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, b⟩; cases ss <;> simp [zipSpks, ih]

private theorem zipSpks_any_spk (P : Primitives) (bs : List ((Nat × Nat) × SpkBundleEntry))
    (ss : List (List ActiveKemSlot)) (p : (Nat × Nat) → Bytes → Bytes → Bytes → Bool → Bool) :
    (zipSpks P bs ss).any (fun x => p x.1 x.2.spkPk x.2.spkPkP8 x.2.pqPk x.2.revealed) =
      bs.any (fun x => p x.1 x.2.spkPk (P.pow8 x.2.spkPk) x.2.pqspkPk x.2.revealed) := by
  induction bs generalizing ss with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, b⟩; cases ss <;> simp [zipSpks, ih]

private theorem zipSpks_find?_key (P : Primitives) (bs : List ((Nat × Nat) × SpkBundleEntry))
    (ss : List (List ActiveKemSlot)) (p : Nat × Nat → Bool) :
    (zipSpks P bs ss).find? (fun x => p x.1) = none ↔ bs.find? (fun x => p x.1) = none := by
  induction bs generalizing ss with
  | nil => simp [zipSpks]
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases ss <;> (simp only [zipSpks, List.find?_cons]; cases p k <;> simp [ih])

private theorem zipSpks_find?_key_some (P : Primitives) (bs : List ((Nat × Nat) × SpkBundleEntry))
    (ss : List (List ActiveKemSlot)) (k0 : Nat × Nat) (bE : SpkBundleEntry)
    (hFind : bs.find? (fun x => x.1 == k0) = some (k0, bE)) :
    ∃ (bIdx : Nat) (sl : List ActiveKemSlot),
      (zipSpks P bs ss).find? (fun x => x.1 == k0) =
        some (k0, { bIdx, spkSk := bE.spkSk, spkPk := bE.spkPk, spkPkP8 := P.pow8 bE.spkPk,
                    pqSk := bE.pqspkSk, pqPk := bE.pqspkPk, revealed := bE.revealed, revSlots := sl }) := by
  induction bs generalizing ss with
  | nil => simp at hFind
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩; simp only [List.find?_cons] at hFind
      cases hEq : (k == k0) with
      | true =>
          simp only [hEq] at hFind; have hK : k = k0 := beq_iff_eq.mp hEq
          injection hFind with hPair; have hB : b = bE := congrArg Prod.snd hPair; subst hK hB
          cases ss with
          | nil => exact ⟨tl.length, [], by simp [zipSpks]⟩
          | cons s0 _ => exact ⟨tl.length, s0, by simp [zipSpks]⟩
      | false =>
          simp only [hEq] at hFind
          cases ss <;> simpa [zipSpks, hEq] using ih _ hFind

private theorem zipSpks_map_reveal (P : Primitives) (bs : List ((Nat × Nat) × SpkBundleEntry))
    (ss : List (List ActiveKemSlot)) (k0 : Nat × Nat) :
    (zipSpks P bs ss).map (fun (idx, b) => if idx == k0 then (idx, { b with revealed := true }) else (idx, b)) =
      zipSpks P (bs.map fun (idx, b) => if idx == k0 then (idx, { b with revealed := true }) else (idx, b)) ss := by
  induction bs generalizing ss with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases ss <;> (
        simp only [zipSpks, List.map_cons, List.length_map]
        cases (k == k0) <;> simp only [Bool.false_eq_true, ↓reduceIte, ih])

private theorem bytes_beq_comm (a b : Bytes) : (a == b) = (b == a) := by
  by_cases h : a = b <;> simp [h, eq_comm]

private theorem not_any_eq_all_not {α : Type} (l : List α) (f : α → Bool) :
    (!l.any f) = l.all (fun x => !f x) := by induction l <;> simp [*]

private theorem lift_findHonestPrin {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (pk : Bytes) :
    activeFindHonestPrin (liftActiveState P st ss).principals (P.pow8 pk) =
      (findHonestPrincipal P st.principals pk).map fun (u, e) =>
        (u, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) := by
  unfold activeFindHonestPrin findHonestPrincipal liftActiveState; rw [list_find?_map_eq]

private theorem lift_isAdvReg {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (pk : Bytes) :
    activeIsAdvReg (liftActiveState P st ss).advKeysP8 (P.pow8 pk) =
      isAdvRegistered P st.advKeys pk := by
  unfold activeIsAdvReg isAdvRegistered liftActiveState; rw [list_any_map_eq]

private theorem lift_koskBundleOk {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (bu : PreKeyBundleInput) :
    activeKoskBundleOk (liftActiveState P st ss).principals (liftActiveState P st ss).spkBundles
      (liftActiveState P st ss).opkEntries (liftActiveState P st ss).advKeysP8
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) =
    koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bu := by
  have hId : (activeFindHonestPrin (liftActiveState P st ss).principals (P.pow8 bu.ikB)).isSome =
      isGameIdKey P st.principals bu.ikB := by rw [lift_findHonestPrin]; simp [isGameIdKey]
  have hSpk : (liftActiveState P st ss).spkBundles.any (fun (_, b) => P.pow8 bu.spkB == b.spkPkP8) =
      isGameSpk P st.spkBundles bu.spkB :=
    (zipSpks_any_spk P st.spkBundles ss (fun _ _ p8 _ _ => P.pow8 bu.spkB == p8)).trans
      (by congr 1; funext ⟨_, b⟩; exact bytes_beq_comm _ _)
  have hOpk : ∀ opk, (liftActiveState P st ss).opkEntries.any (fun (_, o) => P.pow8 opk == o.opkPkP8) =
      isGameOpk P st.opkEntries opk := fun opk => by
    unfold liftActiveState isGameOpk; rw [list_any_map_eq]; congr 1; funext ⟨_, o⟩; exact bytes_beq_comm _ _
  unfold activeKoskBundleOk koskBundleOk
  rw [hId, hSpk, lift_isAdvReg P st ss bu.ikB, lift_isAdvReg P st ss bu.spkB]
  cases bu.opkB? with
  | none => rfl
  | some p => simp only [Option.map_some, hOpk, lift_isAdvReg P st ss p.2]

private theorem lift_koskSenderOk {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (ikAPk : Bytes) :
    activeKoskSenderOk (liftActiveState P st ss).principals (liftActiveState P st ss).advKeysP8
      (P.pow8 ikAPk) = koskSenderOk P st.principals st.advKeys ikAPk := by
  unfold activeKoskSenderOk koskSenderOk isGameIdKey
  rw [lift_findHonestPrin P st ss ikAPk, Option.isSome_map, lift_isAdvReg P st ss ikAPk]

private theorem lift_resolveSigPk {S : Setup} (P : Primitives) (st : KeyIndState S)
    (hWf : RealStateWf P st) (ss : List (List ActiveKemSlot)) (ikB : Bytes) :
    activeResolveSigPk (liftActiveState P st ss).principals ikB (P.pow8 ikB) =
      resolveSigPk P st.principals ikB := by
  unfold activeResolveSigPk resolveSigPk; rw [lift_findHonestPrin P st ss ikB]
  cases hF : findHonestPrincipal P st.principals ikB with
  | none => rfl
  | some hit => exact (hWf.1 hit (List.mem_of_find?_eq_some hF)).2.2.2.symm

private theorem lift_isHonestUncorrupted {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (ikB : Bytes) :
    activeIsHonestUncorrupted (liftActiveState P st ss).principals (P.pow8 ikB) =
      (isHonestUncorruptedPeer P st.principals ikB).isSome := by
  unfold activeIsHonestUncorrupted isHonestUncorruptedPeer; rw [lift_findHonestPrin P st ss ikB]
  cases findHonestPrincipal P st.principals ikB with
  | none => rfl
  | some hit => cases hc : hit.2.corrupted <;> simp [hc]

private theorem lift_checkBundleProv {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (bu : PreKeyBundleInput) :
    activeCheckBundleProv (liftActiveState P st ss).principals
      (liftActiveState P st ss).spkBundles (liftActiveState P st ss).opkEntries
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB =
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu := by
  unfold activeCheckBundleProv checkBundleProvenance; rw [lift_findHonestPrin P st ss bu.ikB]
  cases findHonestPrincipal P st.principals bu.ikB with
  | none => rfl
  | some hit =>
      rcases hit with ⟨peerId, _⟩
      have hSpk : (liftActiveState P st ss).spkBundles.any (fun p =>
          p.1.1 == peerId && P.pow8 bu.spkB == p.2.spkPkP8) =
          st.spkBundles.any (fun ((u, _), b) => u == peerId && P.pow8 b.spkPk == P.pow8 bu.spkB) :=
        (zipSpks_any_spk P st.spkBundles ss (fun idx _ p8 _ _ => idx.1 == peerId && P.pow8 bu.spkB == p8)).trans
          (by congr 1; funext ⟨⟨u, _⟩, b⟩; simp only [bytes_beq_comm])
      have hPq : (liftActiveState P st ss).spkBundles.any (fun p =>
          p.1.1 == peerId && bu.pqspkB == p.2.pqPk) =
          st.spkBundles.any (fun ((u, _), b) => u == peerId && b.pqspkPk == bu.pqspkB) :=
        (zipSpks_any_spk P st.spkBundles ss (fun idx _ _ pq _ => idx.1 == peerId && bu.pqspkB == pq)).trans
          (by congr 1; funext ⟨⟨u, _⟩, b⟩; simp only [bytes_beq_comm])
      have hOpk : (match bu.opkB?.map fun (_, opk) => P.pow8 opk with
          | none => false
          | some opkP8 => (liftActiveState P st ss).opkEntries.any fun p =>
              p.1.1 == peerId && opkP8 == p.2.opkPkP8) =
          (match bu.opkB? with
          | none => false
          | some (_, opkPk) => st.opkEntries.any fun ((u, _, _), e) =>
              u == peerId && P.pow8 e.opkPk == P.pow8 opkPk) := by
        cases bu.opkB? with
        | none => rfl
        | some p =>
            unfold liftActiveState; simp only [Option.map_some, list_any_map_eq]
            congr 1; funext ⟨⟨u, _, _⟩, e⟩; simp only [bytes_beq_comm]
      simp only [Option.map_some]; exact Prod.ext hSpk (Prod.ext hOpk hPq)

private theorem lift_pKeys_eq {S : Setup} (P : Primitives)
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    ((liftInitSess P s).pKeys == (liftRespSess P r).pKeys) = keyIndPartner P s r := by
  rw [Bool.eq_iff_iff]
  simp only [liftInitSess, liftRespSess, keyIndPartner, beq_iff_eq, Bool.and_eq_true,
    ActivePKeys.mk.injEq, and_assoc]

private theorem lift_isSpkRevealed {S : Setup} (P : Primitives) (st : KeyIndState S)
    (ss : List (List ActiveKemSlot)) (pk : Bytes) :
    activeIsSpkRevealed (liftActiveState P st ss).spkBundles (P.pow8 pk) =
      isSpkRevealed P st.spkBundles pk :=
  (zipSpks_any_spk P st.spkBundles ss (fun _ _ p8 _ rev => rev && (P.pow8 pk == p8))).trans
    (by congr 1; funext ⟨_, b⟩; simp only [bytes_beq_comm])

private theorem lift_allTestedClean {S : Setup} (P : Primitives) (hybridCheck : Bool)
    (st : KeyIndState S) (ss : List (List ActiveKemSlot)) :
    activeAllTestedClean hybridCheck (liftActiveState P st ss) =
      modeAllTestedClean P hybridCheck st := by
  have hNotAndNot : ∀ a b : Bool, (!(a && !b)) = (!a || b) := fun a b => by cases a <;> cases b <;> rfl
  have hSingle : ∀ useRo : Bool,
      activeAllTestedCleanMode useRo (liftActiveState P st ss) = modeCleanSingle P useRo st := fun useRo => by
    unfold activeAllTestedCleanMode modeCleanSingle; dsimp only; congr 1
    · rw [not_any_eq_all_not]; change (st.sessions.map (liftInitSess P)).all _ = _
      rw [list_all_map_eq]; congr 1; funext s
      simp only [liftInitSess, isKeyIndInitStillFresh, SignalPqxdh.keyIndInitCorruptionClause, hNotAndNot]
      have hResp : ((liftActiveState P st ss).respSessions.any fun r =>
          (liftInitSess P s).pKeys == r.pKeys && (!r.senderHon || r.revealed)) =
          !st.respSessions.all (fun r => !keyIndPartner P s r || (r.senderHonest && !r.revealed)) := by
        rw [← Bool.not_not (List.any _ _)]; congr 1
        rw [not_any_eq_all_not]; change (st.respSessions.map (liftRespSess P)).all _ = _
        rw [list_all_map_eq]; congr 1; funext r
        rw [lift_pKeys_eq P s r]; simp only [liftRespSess]
        cases keyIndPartner P s r <;> cases r.senderHonest <;> cases r.revealed <;> rfl
      have hU := lift_isHonestUncorrupted P st ss s.peerIkPk
      have hSR := lift_isSpkRevealed P st ss s.peerSpkPk
      have hP8 : ∀ r : ActiveRespSess S, ((liftInitSess P s).pKeys == r.pKeys) =
          (ActivePKeys.mk (P.pow8 s.hdr.ikAPk) (P.pow8 s.peerIkPk) (P.pow8 s.peerSpkPk)
            (s.peerOpkPk?.map P.pow8) s.hdr.ekAPk s.peerPqspkPk s.hdr.kemCt == r.pKeys) := fun _ => rfl
      simp only [← hP8, hResp, hU, hSR]
      cases useRo <;> cases s.tested <;> cases s.fresh <;> cases s.revealed <;>
        cases (isHonestUncorruptedPeer P st.principals s.peerIkPk).isSome <;>
        cases s.spkHonest <;> cases isSpkRevealed P st.spkBundles s.peerSpkPk <;>
        cases s.opkHonest <;> cases s.pqspkHonest <;>
        cases (st.respSessions.all fun r => !keyIndPartner P s r || r.senderHonest && !r.revealed) <;> rfl
    · rw [not_any_eq_all_not]; change (st.respSessions.map (liftRespSess P)).all _ = _
      rw [list_all_map_eq]; congr 1; funext r
      simp only [liftRespSess, isKeyIndRespStillFresh, hNotAndNot]
      have hAny : (liftActiveState P st ss).sessions.any (fun s => s.pKeys == (liftRespSess P r).pKeys) =
          st.sessions.any (fun s => keyIndPartner P s r) := by
        change (st.sessions.map (liftInitSess P)).any _ = _
        rw [list_any_map_eq]; congr 1; funext s; exact lift_pKeys_eq P s r
      have hAll : (!(liftActiveState P st ss).sessions.any (fun s =>
          (s.pKeys == (liftRespSess P r).pKeys) && !(!s.revealed &&
            (if useRo then s.fresh && (activeIsHonestUncorrupted (liftActiveState P st ss).principals s.pKeys.peerIkP8 ||
                (s.spkHon && !activeIsSpkRevealed (liftActiveState P st ss).spkBundles s.pKeys.peerSpkP8) ||
                s.opkHon) else s.fresh && s.pqspkHon)))) =
          st.sessions.all (fun s => !keyIndPartner P s r ||
            (!s.revealed && SignalPqxdh.keyIndInitCorruptionClause P useRo st.principals st.spkBundles s)) := by
        change (!(st.sessions.map (liftInitSess P)).any _) = _
        rw [not_any_eq_all_not, list_all_map_eq]; congr 1; funext s
        rw [hNotAndNot, lift_pKeys_eq P s r]
        simp only [liftInitSess, SignalPqxdh.keyIndInitCorruptionClause,
          lift_isHonestUncorrupted P st ss s.peerIkPk, lift_isSpkRevealed P st ss s.peerSpkPk]
        cases useRo <;> rfl
      have hP8 : ∀ s : ActiveInitSess S, (s.pKeys == (liftRespSess P r).pKeys) =
          (s.pKeys == ActivePKeys.mk (P.pow8 r.hdr.ikAPk) (P.pow8 r.respIkPk) (P.pow8 r.spkPk)
            (r.opkPk?.map P.pow8) r.hdr.ekAPk r.pqspkPk r.hdr.kemCt) := fun _ => rfl
      simp only [← hP8, hAny, hAll, lift_isHonestUncorrupted P st ss r.hdr.ikAPk,
        lift_isSpkRevealed P st ss r.spkPk]
      cases useRo <;> simp
  unfold activeAllTestedClean modeAllTestedClean; cases hybridCheck <;> simp [hSingle]

private theorem koskBundleOk_lens {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {st : KeyIndState S} (hWf : RealStateWf P st) (bu : PreKeyBundleInput)
    (hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bu = true) :
    bu.ikB.length = 32 ∧ bu.spkB.length = 32 ∧
    (match bu.opkB? with | none => True | some (_, opk) => opk.length = 32) := by
  have hAdvLen : ∀ pk, isAdvRegistered P st.advKeys pk = true → pk.length = 32 := fun pk hA => by
    rcases List.any_eq_true.mp hA with ⟨⟨sk, pk'⟩, hMem, hEq⟩
    exact hP.pow8_base_len pk sk (by rw [← (hWf.2.2.2 (sk, pk') hMem).2]; exact beq_iff_eq.mp hEq)
  unfold koskBundleOk at hKosk; simp only [Bool.and_eq_true, Bool.or_eq_true] at hKosk
  obtain ⟨⟨hIk, hSpk⟩, hOpk⟩ := hKosk
  refine ⟨?_, ?_, ?_⟩
  · rcases hIk with hG | hA
    · unfold isGameIdKey at hG
      cases hF : findHonestPrincipal P st.principals bu.ikB with
      | none => simp [hF] at hG
      | some hit =>
          have hEq : P.pow8 bu.ikB = P.pow8 hit.2.ikAPk :=
            beq_iff_eq.mp (List.find?_some (p := fun (x : ℕ × PrincipalEntry) => P.pow8 bu.ikB == P.pow8 x.2.ikAPk) hF)
          exact hP.pow8_base_len bu.ikB hit.2.secIKA0 (by rw [hEq, (hWf.1 hit (List.mem_of_find?_eq_some hF)).2.1])
    · exact hAdvLen bu.ikB hA
  · rcases hSpk with hG | hA
    · rcases List.any_eq_true.mp hG with ⟨⟨k, b⟩, hMem, hEq⟩
      exact hP.pow8_base_len bu.spkB b.spkSk (by rw [← beq_iff_eq.mp hEq, (hWf.2.1 (k, b) hMem).2.1])
    · exact hAdvLen bu.spkB hA
  · cases hO : bu.opkB? with
    | none => trivial
    | some p =>
        rcases p with ⟨_, opk⟩; rw [hO] at hOpk; simp only [Bool.or_eq_true] at hOpk
        rcases hOpk with hG | hA
        · rcases List.any_eq_true.mp hG with ⟨⟨k, o⟩, hMem, hEq⟩
          exact hP.pow8_base_len opk o.opkSk (by rw [← beq_iff_eq.mp hEq, (hWf.2.2.1 (k, o) hMem).2])
        · exact hAdvLen opk hA

/-! ### Future-slot irrelevance for `H_0` (`kCutoff = 0`) -/

private def SlotsAgreeFrom (sendCnt : Nat) (s₁ s₂ : List ActiveKemSlot) : Prop :=
  ∀ i, sendCnt ≤ i → s₁.find? (fun sl => sl.sIdx == i) = s₂.find? (fun sl => sl.sIdx == i)

private structure SpkEntryAgree (sendCnt : Nat) (p₁ p₂ : (Nat × Nat) × ActiveSpk) : Prop where
  key : p₁.1 = p₂.1
  bIdx : p₁.2.bIdx = p₂.2.bIdx
  spkSk : p₁.2.spkSk = p₂.2.spkSk
  spkPk : p₁.2.spkPk = p₂.2.spkPk
  spkPkP8 : p₁.2.spkPkP8 = p₂.2.spkPkP8
  pqSk : p₁.2.pqSk = p₂.2.pqSk
  pqPk : p₁.2.pqPk = p₂.2.pqPk
  revealed : p₁.2.revealed = p₂.2.revealed
  slots : SlotsAgreeFrom sendCnt p₁.2.revSlots p₂.2.revSlots

private theorem SpkEntryAgree.refl (c : Nat) (p : (Nat × Nat) × ActiveSpk) :
    SpkEntryAgree c p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private def SpksAgreeFrom (sendCnt : Nat) (l₁ l₂ : List ((Nat × Nat) × ActiveSpk)) : Prop :=
  List.Forall₂ (SpkEntryAgree sendCnt) l₁ l₂

private theorem spksAgreeFrom_refl (c : Nat) (l : List ((Nat × Nat) × ActiveSpk)) :
    SpksAgreeFrom c l l :=
  List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => SpkEntryAgree.refl c _⟩

private structure StateAgreeH0 {S : Setup} (st₁ st₂ : ActiveCoreState S) : Prop where
  principals : st₁.principals = st₂.principals
  spkBundles : SpksAgreeFrom st₁.sendCnt st₁.spkBundles st₂.spkBundles
  opkEntries : st₁.opkEntries = st₂.opkEntries
  advKeysP8 : st₁.advKeysP8 = st₂.advKeysP8
  sessions : st₁.sessions = st₂.sessions
  respSessions : st₁.respSessions = st₂.respSessions
  usedRecvOPK : st₁.usedRecvOPK = st₂.usedRecvOPK
  usedRecvNoOPK : st₁.usedRecvNoOPK = st₂.usedRecvNoOPK
  seenTriples : st₁.seenTriples = st₂.seenTriples
  secb : st₁.secb = st₂.secb
  spkCnt : st₁.spkCnt = st₂.spkCnt
  sendCnt : st₁.sendCnt = st₂.sendCnt
  recvCnt : st₁.recvCnt = st₂.recvCnt
  prfCache : st₁.prfCache = st₂.prfCache

local macro "agree_h0 " h:ident : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try first
      | rfl | exact ($h).principals | exact ($h).spkBundles | exact ($h).opkEntries
      | exact ($h).advKeysP8 | exact ($h).sessions | exact ($h).respSessions
      | exact ($h).usedRecvOPK | exact ($h).usedRecvNoOPK | exact ($h).seenTriples
      | exact ($h).secb | exact ($h).spkCnt | exact ($h).sendCnt | exact ($h).recvCnt
      | exact ($h).prfCache))

private theorem spksAgreeFrom_mono {c₁ c₂ : Nat} (hLe : c₁ ≤ c₂)
    {l₁ l₂ : List ((Nat × Nat) × ActiveSpk)} (h : SpksAgreeFrom c₁ l₁ l₂) :
    SpksAgreeFrom c₂ l₁ l₂ :=
  h.imp fun _ _ e => { e with slots := fun i hi => e.slots i (le_trans hLe hi) }

private theorem spksAgreeFrom_any {c : Nat} {l₁ l₂ : List ((Nat × Nat) × ActiveSpk)}
    (h : SpksAgreeFrom c l₁ l₂) (f : (Nat × Nat) × ActiveSpk → Bool)
    (hf : ∀ p₁ p₂, SpkEntryAgree c p₁ p₂ → f p₁ = f p₂) : l₁.any f = l₂.any f := by
  induction h with
  | nil => rfl
  | cons hHd _ ih => simp only [List.any_cons, hf _ _ hHd, ih]

private theorem spksAgreeFrom_find? {c : Nat} {l₁ l₂ : List ((Nat × Nat) × ActiveSpk)}
    (h : SpksAgreeFrom c l₁ l₂) (f : (Nat × Nat) × ActiveSpk → Bool)
    (hf : ∀ p₁ p₂, SpkEntryAgree c p₁ p₂ → f p₁ = f p₂) :
    (l₁.find? f = none ∧ l₂.find? f = none) ∨
    ∃ p₁ p₂, l₁.find? f = some p₁ ∧ l₂.find? f = some p₂ ∧ SpkEntryAgree c p₁ p₂ := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hHd _ ih =>
      simp only [List.find?_cons, hf _ _ hHd]
      cases f _ with
      | true => exact Or.inr ⟨_, _, rfl, rfl, hHd⟩
      | false => exact ih

private theorem stateAgreeH0_allTestedClean {S : Setup} (hybridCheck : Bool)
    {st₁ st₂ : ActiveCoreState S} (h : StateAgreeH0 st₁ st₂) :
    activeAllTestedClean hybridCheck st₁ = activeAllTestedClean hybridCheck st₂ := by
  have hRev : ∀ pk, activeIsSpkRevealed st₁.spkBundles pk = activeIsSpkRevealed st₂.spkBundles pk :=
    fun pk => spksAgreeFrom_any h.spkBundles _ fun _ _ e => by simp [e.spkPkP8, e.revealed]
  have hM : ∀ u, activeAllTestedCleanMode u st₁ = activeAllTestedCleanMode u st₂ := fun u => by
    unfold activeAllTestedCleanMode; rw [h.principals, h.sessions, h.respSessions]; simp only [hRev]
  unfold activeAllTestedClean; cases hybridCheck <;> simp [hM]

private theorem stateT_run_ite {σ α : Type} {m : Type → Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by split_ifs <;> rfl

private theorem stateT_run_lift_unit {α : Type} (m : ProbComp α) :
    (StateT.lift m : StateT Unit ProbComp α).run () = m >>= fun a => pure (a, ()) := rfl

private theorem simulateQ_activeKemHybridImpl_inr {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat) (kq : KeyIndQuery S)
    (cont : (unifSpec + keyIndSpec S).Range (.inr kq) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (st : ActiveCoreState S) :
    (simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh kCutoff)
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= cont)).run st =
    (activeKemHybridStep P M_send roMode allowRevealDh kCutoff kq st >>= fun p =>
      (simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh kCutoff) (cont p.1)).run p.2) := by
  rw [simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, activeKemHybridImpl,
    QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_mk]; rfl

private theorem irrel_init_step {S : Setup} (P : Primitives) (M_send : Nat)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (k : KeyIndResponse → ActiveCoreState S → ProbComp Bool)
    (hk : ∀ r s₁ s₂, StateAgreeH0 s₁ s₂ → k r s₁ = k r s₂)
    {st₁ st₂ : ActiveCoreState S} (hA : StateAgreeH0 st₁ st₂) :
    ((activeInitiateCore P isOpk sid u bu (kemInitPlug0 P M_send) st₁).run () >>= fun p => k p.1.1 p.1.2) =
    ((activeInitiateCore P isOpk sid u bu (kemInitPlug0 P M_send) st₂).run () >>= fun p => k p.1.1 p.1.2) := by
  have hKosk : activeKoskBundleOk st₁.principals st₁.spkBundles st₁.opkEntries st₁.advKeysP8
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) =
      activeKoskBundleOk st₂.principals st₂.spkBundles st₂.opkEntries st₂.advKeysP8
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) := by
    unfold activeKoskBundleOk
    rw [hA.principals, hA.opkEntries, hA.advKeysP8,
      spksAgreeFrom_any hA.spkBundles _ fun _ _ e => by simp [e.spkPkP8]]
  have hProv : activeCheckBundleProv st₁.principals st₁.spkBundles st₁.opkEntries
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB =
      activeCheckBundleProv st₂.principals st₂.spkBundles st₂.opkEntries
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB := by
    unfold activeCheckBundleProv; rw [hA.principals, hA.opkEntries]
    cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) with
    | none => rfl
    | some hit =>
        rcases hit with ⟨peerId, _⟩; dsimp only
        rw [spksAgreeFrom_any hA.spkBundles _ (fun _ _ e => by simp [e.key, e.spkPkP8]),
          spksAgreeFrom_any hA.spkBundles _ (fun _ _ e => by simp [e.key, e.pqPk])]
  cases isOpk <;> (
    simp only [activeInitiateCore, kemInitPlug0]; rw [hKosk, hProv]
    simp only [hA.sessions, hA.principals, hA.respSessions, hA.sendCnt, hA.prfCache,
      Bool.false_eq_true, ↓reduceIte, stateT_run_ite]
    have hSpk' : SpksAgreeFrom (st₂.sendCnt + 1) st₁.spkBundles st₂.spkBundles :=
      spksAgreeFrom_mono (Nat.le_succ _) (hA.sendCnt ▸ hA.spkBundles)
    split_ifs
    all_goals try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA)
    all_goals
      cases st₂.principals.find? fun p => p.1 == u.val with
      | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA
      | some uPair =>
          dsimp only
          all_goals try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA)
          all_goals
            simp only [stateT_run_lift_unit, StateT.run_bind, bind_assoc, pure_bind]
            congr 1; funext ekASk
            rcases spksAgreeFrom_find? hA.spkBundles (fun p => bu.pqspkB == p.2.pqPk)
              (fun _ _ e => by simp [e.pqPk]) with ⟨hN1, hN2⟩ | ⟨p1, p2, hF1, hF2, hE⟩
            · rw [hN1, hN2]; simp only [stateT_run_lift_unit, StateT.run_bind, bind_assoc, pure_bind]
              congr 1; funext coins
              cases P.kemEncaps bu.pqspkB coins with
              | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA
              | some pair =>
                  simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                  cases st₂.respSessions.find? _ with
                  | none =>
                      congr 1; funext dkR
                      cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                        (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (by agree_h0 hA; exact hSpk'))
                  | some _ =>
                      cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                        (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (by agree_h0 hA; exact hSpk'))
            · rw [hF1, hF2]; dsimp only; rw [hE.slots st₂.sendCnt (le_of_eq hA.sendCnt)]
              cases p2.2.revSlots.find? fun sl => sl.sIdx == st₂.sendCnt with
              | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA
              | some slot =>
                  simp only [activeFirstSlotBelow_zero, stateT_run_lift_unit, StateT.run_bind,
                    StateT.run_pure, bind_assoc, pure_bind]
                  cases st₂.respSessions.find? _ with
                  | none =>
                      congr 1; funext dkR
                      cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                        (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (by agree_h0 hA; exact hSpk'))
                  | some _ =>
                      cases activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
                        (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (by agree_h0 hA; exact hSpk')))

private theorem irrel_accept_step {S : Setup} (P : Primitives) (M_send : Nat)
    (isOpk : Bool) (sid : SessionId S) (kB : Fin S.N_id) (jB : Fin S.N_recv) (ol : Nat)
    (hdr : HandshakeHdr) (k : KeyIndResponse → ActiveCoreState S → ProbComp Bool)
    (hk : ∀ r s₁ s₂, StateAgreeH0 s₁ s₂ → k r s₁ = k r s₂)
    {st₁ st₂ : ActiveCoreState S} (hA : StateAgreeH0 st₁ st₂) :
    ((activeAcceptCore P isOpk sid kB jB ol hdr (kemDecPlug0 P M_send) st₁).run () >>= fun p => k p.1.1 p.1.2) =
    ((activeAcceptCore P isOpk sid kB jB ol hdr (kemDecPlug0 P M_send) st₂).run () >>= fun p => k p.1.1 p.1.2) := by
  cases isOpk <;> (
    simp only [activeAcceptCore, kemDecPlug0, hA.usedRecvOPK, hA.usedRecvNoOPK, hA.principals, hA.advKeysP8,
      hA.opkEntries, hA.seenTriples, hA.sessions, hA.respSessions, hA.recvCnt, hA.prfCache,
      Bool.false_eq_true, ↓reduceIte, activeFirstSlotBelow_zero]
    rcases spksAgreeFrom_find? hA.spkBundles (fun p => p.1 == (kB.val, jB.val))
      (fun _ _ e => by simp [e.key]) with ⟨hN1, hN2⟩ | ⟨p1, p2, hF1, hF2, hE⟩
    · rw [hN1, hN2]; simp only [stateT_run_ite]
      split_ifs
      all_goals try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA)
      all_goals
        cases st₂.principals.find? fun p => p.1 == kB.val <;>
          (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA)
    · rw [hF1, hF2]; dsimp only; rw [hE.spkSk, hE.spkPkP8, hE.pqSk, hE.pqPk]
      simp only [stateT_run_ite]
      split_ifs
      all_goals try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA)
      all_goals
        cases st₂.principals.find? fun p => p.1 == kB.val with
        | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA
        | some _ =>
            dsimp only
            all_goals try (split <;> try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA))
            all_goals try (simp only [stateT_run_ite]; split_ifs)
            all_goals try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ hA)
            all_goals
              simp only [StateT.run_bind, bind_assoc]
              cases P.kemDecaps p2.2.pqSk hdr.kemCt with
              | none =>
                  simp only [StateT.run_pure, pure_bind]
                  exact hk _ _ _ (by agree_h0 hA)
              | some _ =>
                  simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure,
                    bind_assoc, pure_bind]
                  cases st₂.sessions.find? _ with
                  | none =>
                      congr 1; funext dkR
                      exact hk _ _ _ (by agree_h0 hA)
                  | some _ =>
                      simp only [pure_bind]
                      exact hk _ _ _ (by agree_h0 hA))

private theorem activeKemHybrid0_irrel_slots {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (st₁ st₂ : ActiveCoreState S), StateAgreeH0 st₁ st₂ →
      ((simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh 0) oa).run st₁ >>=
        fun (b', st') => if activeAllTestedClean hybridCheck st' then pure (b' == st'.secb) else $ᵗ Bool) =
      ((simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh 0) oa).run st₂ >>=
        fun (b', st') => if activeAllTestedClean hybridCheck st' then pure (b' == st'.secb) else $ᵗ Bool) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st₁ st₂ hA
      simp only [simulateQ_pure, StateT.run_pure, pure_bind,
        stateAgreeH0_allTestedClean hybridCheck hA, hA.secb]
  | query_bind q cont ih =>
      intro st₁ st₂ hA
      cases q with
      | inl u =>
          rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, activeKemHybridImpl,
            QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
            StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
          congr 1; funext v; exact ih v st₁ st₂ hA
      | inr kq =>
          rw [simulateQ_activeKemHybridImpl_inr, simulateQ_activeKemHybridImpl_inr]
          simp only [bind_assoc]
          let kCont (r : KeyIndResponse) (st : ActiveCoreState S) : ProbComp Bool :=
            (simulateQ (activeKemHybridImpl P M_send roMode allowRevealDh 0) (cont r)).run st >>=
              fun (b', st') => if activeAllTestedClean hybridCheck st' then pure (b' == st'.secb) else $ᵗ Bool
          cases kq with
          | initPrin u =>
              simp only [activeKemHybridStep, activeDispatch, hA.principals, stateT_run_ite]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                congr 1; funext sk; exact ih _ _ _ (by agree_h0 hA)
          | corruptIK u =>
              simp only [activeKemHybridStep, activeDispatch, hA.principals]
              cases st₂.principals.find? fun p => p.1 == u.val with
              | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              | some _ => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ (by agree_h0 hA)
          | genSPK u j =>
              have hAny : st₁.spkBundles.any (fun p => p.1 == (u.val, j.val)) =
                  st₂.spkBundles.any (fun p => p.1 == (u.val, j.val)) :=
                spksAgreeFrom_any hA.spkBundles _ fun _ _ e => by simp [e.key]
              simp only [activeKemHybridStep, activeDispatch, hAny, hA.principals, hA.spkCnt, stateT_run_ite]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · cases st₂.principals.find? fun p => p.1 == u.val with
                | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                | some _ =>
                    simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                    congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
                    exact ih _ _ _ (by agree_h0 hA; exact List.Forall₂.cons (SpkEntryAgree.refl _ _) hA.spkBundles)
          | genOPK u j o =>
              simp only [activeKemHybridStep, activeDispatch, hA.opkEntries, stateT_run_ite]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · simp only [stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                congr 1; funext sk; exact ih _ _ _ (by agree_h0 hA)
          | initiateOPK u i bu =>
              simpa only [activeKemHybridStep, activeDispatch, bind_assoc, pure_bind] using
                irrel_init_step P M_send true (.sendOPK u i) u bu kCont (fun r => ih r) hA
          | initiateNoOPK u i bu =>
              simpa only [activeKemHybridStep, activeDispatch, bind_assoc, pure_bind] using
                irrel_init_step P M_send false (.sendNoOPK u i) u bu kCont (fun r => ih r) hA
          | acceptOPK k j o hdr =>
              simpa only [activeKemHybridStep, activeDispatch, bind_assoc, pure_bind] using
                irrel_accept_step P M_send true (.recvOPK k j o) k j o.val hdr kCont (fun r => ih r) hA
          | acceptNoOPK k j o hdr =>
              simpa only [activeKemHybridStep, activeDispatch, bind_assoc, pure_bind] using
                irrel_accept_step P M_send false (.recvNoOPK k j o) k j o.val hdr kCont (fun r => ih r) hA
          | testSession sid | revealSessionKey sid =>
              simp only [activeKemHybridStep, activeDispatch, hA.sessions, hA.respSessions, hA.secb]
              cases st₂.sessions.find? fun s => s.sid == sid with
              | some _ =>
                  simp only [stateT_run_ite]
                  split_ifs <;> (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ (by agree_h0 hA))
              | none =>
                  cases st₂.respSessions.find? fun r => r.sid == sid with
                  | none => simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
                  | some _ =>
                      simp only [stateT_run_ite]
                      split_ifs <;> (simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ (by agree_h0 hA))
          | roQuery _ =>
              cases roMode <;>
                (simp only [activeKemHybridStep, activeDispatch, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_pure, pure_bind]; exact ih _ _ _ hA)
          | revealDhSecrets =>
              have hSks : st₁.spkBundles.map (fun p => p.2.spkSk) = st₂.spkBundles.map (fun p => p.2.spkSk) := by
                have hS := hA.spkBundles; clear *- hS
                generalize st₁.sendCnt = sc, st₁.spkBundles = l1, st₂.spkBundles = l2 at hS ⊢
                induction hS with | nil => rfl | cons hHd _ ihL => simp [hHd.spkSk, ihL]
              cases allowRevealDh <;>
                (simp only [activeKemHybridStep, activeDispatch, Bool.false_eq_true, ↓reduceIte,
                  hA.principals, hSks, hA.opkEntries, hA.sessions, StateT.run_pure, pure_bind]
                 exact ih _ _ _ hA)
          | registerKey sk =>
              simp only [activeKemHybridStep, activeDispatch, stateT_run_ite]
              split_ifs <;> simp only [StateT.run_pure, pure_bind]
              · exact ih _ _ _ (by agree_h0 hA; exact congrArg (P.pow8 (P.x25519Base sk) :: ·) hA.advKeysP8)
              · exact ih _ _ _ hA
          | revealSpkSk u j =>
              simp only [activeKemHybridStep, activeDispatch]
              rcases spksAgreeFrom_find? hA.spkBundles (fun p => p.1 == (u.val, j.val))
                (fun _ _ e => by simp [e.key]) with ⟨hN1, hN2⟩ | ⟨p1, p2, hF1, hF2, hE⟩
              · rw [hN1, hN2]; simp only [StateT.run_pure, pure_bind]; exact ih _ _ _ hA
              · rw [hF1, hF2]; dsimp only; rw [hE.spkSk]; simp only [StateT.run_pure, pure_bind]
                have hSpkMap : SpksAgreeFrom st₁.sendCnt
                    (st₁.spkBundles.map fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))
                    (st₂.spkBundles.map fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) := by
                  rw [SpksAgreeFrom, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
                  exact hA.spkBundles.imp fun _ _ e => by
                    dsimp only; rw [e.key]; split_ifs
                    · exact ⟨rfl, e.bIdx, e.spkSk, e.spkPk, e.spkPkP8, e.pqSk, e.pqPk, rfl, e.slots⟩
                    · exact ⟨rfl, e.bIdx, e.spkSk, e.spkPk, e.spkPkP8, e.pqSk, e.pqPk, e.revealed, e.slots⟩
                exact ih _ _ _ (by agree_h0 hA; exact hSpkMap)

/-! ### Algebraic splitting of `genNormalSlotsLean.go` and `sampleAllFutureSlots` -/

private theorem genNormalSlotsLean_go_add (P : Primitives) (pqPk : Bytes)
    (a b idx : Nat) (acc : List ActiveKemSlot) :
    genNormalSlotsLean.go P pqPk (a + b) idx acc =
      (genNormalSlotsLean.go P pqPk a idx acc >>= fun acc' =>
        genNormalSlotsLean.go P pqPk b (idx + a) acc') := by
  induction a generalizing idx acc with
  | zero => simp [genNormalSlotsLean.go]
  | succ a ih =>
      rw [Nat.succ_add]; simp only [genNormalSlotsLean.go, bind_assoc]
      congr 1; funext coins; congr 1; funext randSs
      cases P.kemEncaps pqPk coins <;>
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (idx + 1) _

private theorem genNormalSlotsLean_go_append (P : Primitives) (pqPk : Bytes)
    (k idx : Nat) (acc₁ acc₂ : List ActiveKemSlot) :
    genNormalSlotsLean.go P pqPk k idx (acc₁ ++ acc₂) =
      (genNormalSlotsLean.go P pqPk k idx acc₁ >>= fun out => pure (out ++ acc₂)) := by
  induction k generalizing idx acc₁ with
  | zero => simp [genNormalSlotsLean.go]
  | succ k ih =>
      simp only [genNormalSlotsLean.go, bind_assoc]
      congr 1; funext coins; congr 1; funext randSs
      cases P.kemEncaps pqPk coins with
      | none => exact ih (idx + 1) acc₁
      | some p => exact ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc₁)

private theorem genNormalSlotsLean_go_sIdx_bounds (P : Primitives) (pqPk : Bytes)
    (idx_lo k idx : Nat) (acc out : List ActiveKemSlot)
    (hAcc : ∀ sl ∈ acc, idx_lo ≤ sl.sIdx ∧ sl.sIdx < idx) (hLo : idx_lo ≤ idx)
    (hOut : out ∈ support (genNormalSlotsLean.go P pqPk k idx acc)) :
    ∀ sl ∈ out, idx_lo ≤ sl.sIdx ∧ sl.sIdx < idx + k := by
  induction k generalizing idx acc with
  | zero => simp only [genNormalSlotsLean.go, mem_support_pure_iff] at hOut; subst hOut; simpa using hAcc
  | succ k ih =>
      simp only [genNormalSlotsLean.go, mem_support_bind_iff] at hOut
      rcases hOut with ⟨coins, _, randSs, _, hRest⟩
      cases hE : P.kemEncaps pqPk coins with
      | none =>
          rw [hE] at hRest
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih (idx + 1) acc (fun sl hsl => ⟨(hAcc sl hsl).1, Nat.lt_succ_of_lt (hAcc sl hsl).2⟩)
              (Nat.le_succ_of_le hLo) hRest
      | some p =>
          rw [hE] at hRest
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc)
              (fun sl hsl => (List.mem_cons.mp hsl).elim
                (fun h => h ▸ ⟨hLo, Nat.lt_succ_self _⟩)
                (fun h => ⟨(hAcc sl h).1, Nat.lt_succ_of_lt (hAcc sl h).2⟩))
              (Nat.le_succ_of_le hLo) hRest

private theorem find?_append_left_of_lt {l₁ l₂ : List ActiveKemSlot} {c : Nat}
    (hL₂ : ∀ sl ∈ l₂, sl.sIdx < c) : SlotsAgreeFrom c (l₁ ++ l₂) l₁ := fun i hi => by
  induction l₁ with
  | nil =>
      simp only [List.nil_append, List.find?_nil]
      rw [List.find?_eq_none]; intro sl hsl; have := hL₂ sl hsl; simp [beq_iff_eq]; omega
  | cons x xs ih => simp only [List.cons_append, List.find?_cons]; cases x.sIdx == i <;> simp [ih]

private theorem find?_append_singleton_of_gt {l : List ActiveKemSlot} {sl : ActiveKemSlot}
    (hL : ∀ x ∈ l, sl.sIdx < x.sIdx) : (l ++ [sl]).find? (fun x => x.sIdx == sl.sIdx) = some sl := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hNe : (x.sIdx == sl.sIdx) = false := by have := hL x List.mem_cons_self; simp; omega
      simp [hNe, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]

private def sampleAllFutureSlots (P : Primitives) (M_send sendCnt : Nat) :
    List ((Nat × Nat) × SpkBundleEntry) → ProbComp (List (List ActiveKemSlot))
  | [] => pure []
  | (_, b) :: bs => do
      let slots ← genNormalSlotsLean.go P b.pqspkPk (M_send - sendCnt) sendCnt []
      let rest ← sampleAllFutureSlots P M_send sendCnt bs
      pure (slots :: rest)

private def peelStep (P : Primitives) (sendCnt : Nat) (b : SpkBundleEntry) :
    ProbComp (List ActiveKemSlot) := do
  let coins ← sampleBytes32
  let randSs ← sampleBytes32
  match P.kemEncaps b.pqspkPk coins with
  | none => pure []
  | some (ss0, ct) => pure [⟨sendCnt, ct, ss0, randSs⟩]

private def samplePeelSteps (P : Primitives) (sendCnt : Nat) :
    List ((Nat × Nat) × SpkBundleEntry) → ProbComp (List (List ActiveKemSlot))
  | [] => pure []
  | (_, b) :: bs => do
      let h ← peelStep P sendCnt b
      let t ← samplePeelSteps P sendCnt bs
      pure (h :: t)

private theorem sampleAllFutureSlots_support (P : Primitives) (M_send sendCnt : Nat)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (ss : List (List ActiveKemSlot))
    (h : ss ∈ support (sampleAllFutureSlots P M_send sendCnt bs)) :
    ss.length = bs.length ∧ ∀ slots ∈ ss, ∀ sl ∈ slots, sendCnt ≤ sl.sIdx := by
  induction bs generalizing ss with
  | nil => simp only [sampleAllFutureSlots, mem_support_pure_iff] at h; subst h; exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons hd tl ih =>
      simp only [sampleAllFutureSlots, mem_support_bind_iff, mem_support_pure_iff] at h
      rcases h with ⟨slots, hSlots, rest, hRest, rfl⟩
      obtain ⟨hLen, hAll⟩ := ih rest hRest
      refine ⟨by simp [hLen], fun s hs sl hsl => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact (genNormalSlotsLean_go_sIdx_bounds P hd.2.pqspkPk sendCnt (M_send - sendCnt)
          sendCnt [] s (fun _ hm => nomatch hm) le_rfl hSlots sl hsl).1
      · exact hAll s hs' sl hsl

private theorem samplePeelSteps_support (P : Primitives) (sendCnt : Nat)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (hs : List (List ActiveKemSlot))
    (h : hs ∈ support (samplePeelSteps P sendCnt bs)) :
    hs.length = bs.length ∧ ∀ slots ∈ hs, ∀ sl ∈ slots, sl.sIdx = sendCnt := by
  induction bs generalizing hs with
  | nil => simp only [samplePeelSteps, mem_support_pure_iff] at h; subst h; exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons hd tl ih =>
      simp only [samplePeelSteps, mem_support_bind_iff, mem_support_pure_iff] at h
      rcases h with ⟨hdS, hHd, tlS, hTl, rfl⟩
      obtain ⟨hLen, hAll⟩ := ih tlS hTl
      refine ⟨by simp [hLen], fun s hs' sl hsl => ?_⟩
      rcases List.mem_cons.mp hs' with rfl | hMem
      · simp only [peelStep, mem_support_bind_iff] at hHd
        rcases hHd with ⟨c, _, r, _, hE⟩
        split at hE <;> (simp only [mem_support_pure_iff] at hE; subst hE)
        · cases hsl
        · rcases List.mem_singleton.mp hsl with rfl; rfl
      · exact hAll s hMem sl hsl

private theorem sampleAllFutureSlots_peel (P : Primitives) (M_send sendCnt : Nat)
    (hLt : sendCnt < M_send) (bs : List ((Nat × Nat) × SpkBundleEntry)) :
    sampleAllFutureSlots P M_send sendCnt bs =ᵈ
      (samplePeelSteps P sendCnt bs >>= fun heads =>
        sampleAllFutureSlots P M_send (sendCnt + 1) bs >>= fun tails =>
          pure (List.zipWith (· ++ ·) tails heads)) := by
  induction bs with
  | nil => simp [sampleAllFutureSlots, samplePeelSteps]
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      have hSub : M_send - sendCnt = 1 + (M_send - (sendCnt + 1)) := by omega
      have hOne : genNormalSlotsLean.go P b.pqspkPk (M_send - sendCnt) sendCnt [] =
          (peelStep P sendCnt b >>= fun hdS =>
            genNormalSlotsLean.go P b.pqspkPk (M_send - (sendCnt + 1)) (sendCnt + 1) [] >>= fun tlS =>
              pure (tlS ++ hdS)) := by
        rw [hSub, genNormalSlotsLean_go_add]; simp only [genNormalSlotsLean.go, peelStep, bind_assoc]
        congr 1; funext coins; congr 1; funext randSs
        cases P.kemEncaps b.pqspkPk coins with
        | none => simp
        | some p =>
            simpa [Nat.add_comm] using genNormalSlotsLean_go_append P b.pqspkPk
              (M_send - (sendCnt + 1)) (sendCnt + 1) [] [⟨sendCnt, p.2, p.1, randSs⟩]
      simp only [sampleAllFutureSlots, samplePeelSteps, hOne, bind_assoc]
      refine EvalDistEq.bind_right (peelStep P sendCnt b) fun hdS => ?_
      refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_left ih _).trans ?_
      simp only [bind_assoc, pure_bind]
      refine (evalDistEq_bind_bind_swap _ (samplePeelSteps P sendCnt tl) _).trans ?_
      refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
        EvalDistEq.bind_right _ fun _ => by simp only [List.zipWith_cons_cons]; rfl

private theorem zipSpks_zipWith_agreeFrom (P : Primitives) (sendCnt : Nat)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (tails heads : List (List ActiveKemSlot))
    (hLenT : tails.length = bs.length) (hLenH : heads.length = bs.length)
    (hHeads : ∀ s ∈ heads, ∀ sl ∈ s, sl.sIdx = sendCnt) :
    SpksAgreeFrom (sendCnt + 1) (zipSpks P bs (List.zipWith (· ++ ·) tails heads)) (zipSpks P bs tails) := by
  induction bs generalizing tails heads with
  | nil => exact List.Forall₂.nil
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      cases tails with | nil => simp at hLenT | cons t0 ts =>
      cases heads with | nil => simp at hLenH | cons h0 hs =>
      simp only [List.zipWith_cons_cons, zipSpks]
      refine List.Forall₂.cons
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, find?_append_left_of_lt fun sl hsl => by
          rw [hHeads h0 List.mem_cons_self sl hsl]; exact Nat.lt_succ_self _⟩
        (ih ts hs (by simpa using hLenT) (by simpa using hLenH)
          (fun s hMem => hHeads s (List.mem_cons_of_mem _ hMem)))

private theorem zipSpks_peel_find_some {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sendCnt : Nat) (pqPk : Bytes) (bs : List ((Nat × Nat) × SpkBundleEntry))
    (hWfSpk : ∀ p ∈ bs, p.2.pqspkPk.length = kyberPkLen)
    {tails heads : List (List ActiveKemSlot)}
    (hTLen : tails.length = bs.length) (hHLen : heads.length = bs.length)
    (hTAll : ∀ s ∈ tails, ∀ sl ∈ s, sendCnt + 1 ≤ sl.sIdx)
    (hHeads : heads ∈ support (samplePeelSteps P sendCnt bs))
    (hMatchB : (bs.find? fun p => pqPk == p.2.pqspkPk).isSome = true) :
    ∃ kB bE, (zipSpks P bs (List.zipWith (· ++ ·) tails heads)).find? (fun p => pqPk == p.2.pqPk) = some (kB, bE) ∧
      (bE.revSlots.find? fun sl => sl.sIdx == sendCnt).isSome = true := by
  induction bs generalizing tails heads with
  | nil => simp at hMatchB
  | cons hd tl ihL =>
      rcases hd with ⟨kB, b⟩
      cases tails with | nil => simp at hTLen | cons t0 ts =>
      cases heads with | nil => simp at hHLen | cons h0 hs =>
      simp only [samplePeelSteps, mem_support_bind_iff, mem_support_pure_iff] at hHeads
      rcases hHeads with ⟨h0', h0S, hs', hsS, hEqH⟩
      injection hEqH with hEq0 hEqTl; subst hEq0 hEqTl
      simp only [List.find?_cons] at hMatchB
      cases hEq : (pqPk == b.pqspkPk) with
      | true =>
          simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq]
          refine ⟨kB, _, rfl, ?_⟩
          simp only [peelStep, mem_support_bind_iff] at h0S
          rcases h0S with ⟨c, hC, r, _, hE⟩
          have hSome := hP.kemEncaps_isSome b.pqspkPk c
            (hWfSpk (kB, b) List.mem_cons_self) (length_of_mem_support_sampleBytes32 hC)
          cases hEnc : P.kemEncaps b.pqspkPk c with
          | none => simp [hEnc] at hSome
          | some pair =>
              rw [hEnc, mem_support_pure_iff] at hE; subst hE; dsimp only
              have hF0 := find?_append_singleton_of_gt (l := t0)
                (sl := ⟨sendCnt, pair.2, pair.1, r⟩)
                (fun x hx => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hTAll t0 List.mem_cons_self x hx))
              rw [hF0]; rfl
      | false =>
          simp only [hEq] at hMatchB
          simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq]
          exact ihL (fun p hp => hWfSpk p (List.mem_cons_of_mem _ hp))
            (by simpa using hTLen) (by simpa using hHLen)
            (fun s hs => hTAll s (List.mem_cons_of_mem _ hs)) hsS hMatchB

private theorem evalDist_peel_find_matched {α : Type} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (sendCnt : Nat) (pqPk : Bytes)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) (hWfB : ∀ p ∈ bs, p.2.pqspkPk.length = kyberPkLen)
    (tails : List (List ActiveKemSlot)) (hLenT : tails.length = bs.length)
    (hTails : ∀ s ∈ tails, ∀ sl ∈ s, sendCnt + 1 ≤ sl.sIdx)
    (k : Option ActiveKemSlot → ProbComp α)
    (hKIndep : ∀ s₁ s₂, (∀ sl₁, s₁ = some sl₁ → ∃ sl₂, s₂ = some sl₂ ∧ sl₁.ct = sl₂.ct ∧ sl₁.ss0 = sl₂.ss0) →
      (s₁ = none ↔ s₂ = none) → k s₁ = k s₂)
    (hHit : (bs.find? fun p => pqPk == p.2.pqspkPk).isSome = true) :
    (samplePeelSteps P sendCnt bs >>= fun heads =>
      k (match (zipSpks P bs (List.zipWith (· ++ ·) tails heads)).find? fun p => pqPk == p.2.pqPk with
         | none => none | some (_, bE) => bE.revSlots.find? fun sl => sl.sIdx == sendCnt)) =ᵈ
    (sampleBytes32 >>= fun coins =>
      k (match P.kemEncaps pqPk coins with
         | none => none | some (ss0, ct) => some ⟨sendCnt, ct, ss0, []⟩)) := by
  induction bs generalizing tails with
  | nil => simp at hHit
  | cons hd tl ih =>
      rcases hd with ⟨kIdx, b⟩
      cases tails with | nil => simp at hLenT | cons t0 ts =>
      simp only [List.find?_cons] at hHit; simp only [samplePeelSteps, bind_assoc]
      cases hEq : (pqPk == b.pqspkPk) with
      | true =>
          have hPqEq : pqPk = b.pqspkPk := beq_iff_eq.mp hEq
          simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq, pure_bind]
          refine (EvalDistEq.bind_right (peelStep P sendCnt b) fun _ =>
            evalDistEq_bind_const (samplePeelSteps P sendCnt tl) _).trans ?_
          unfold peelStep; simp only [bind_assoc]
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
          have hIsSome := hP.kemEncaps_isSome b.pqspkPk coins
            (hWfB (kIdx, b) List.mem_cons_self) (length_of_mem_support_sampleBytes32 hCoins)
          rw [hPqEq]
          cases hEnc : P.kemEncaps b.pqspkPk coins with
          | none => simp [hEnc] at hIsSome
          | some p =>
              rcases p with ⟨ss0, ct⟩
              refine (EvalDistEq.bind_right sampleBytes32 fun randSs => ?_).trans
                (evalDistEq_bind_const sampleBytes32 _)
              have hF : (t0 ++ [(⟨sendCnt, ct, ss0, randSs⟩ : ActiveKemSlot)]).find? (fun sl => sl.sIdx == sendCnt) =
                  some ⟨sendCnt, ct, ss0, randSs⟩ :=
                find?_append_singleton_of_gt (sl := ⟨sendCnt, ct, ss0, randSs⟩) fun x hx =>
                  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hTails t0 List.mem_cons_self x hx)
              simp only [pure_bind, hF]
              rw [hKIndep (some ⟨sendCnt, ct, ss0, randSs⟩) (some ⟨sendCnt, ct, ss0, []⟩)
                (fun _ h => by cases h; exact ⟨_, rfl, rfl, rfl⟩) (by simp)]
      | false =>
          simp only [hEq] at hHit
          simp only [List.zipWith_cons_cons, zipSpks, List.find?_cons, hEq, pure_bind]
          refine (evalDistEq_bind_const (peelStep P sendCnt b) _).trans ?_
          exact ih (fun p hp => hWfB p (List.mem_cons_of_mem _ hp)) ts
            (by simpa using hLenT) (fun s hs => hTails s (List.mem_cons_of_mem _ hs)) hHit

private theorem accept_guards_equiv {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isOpk : Bool) (_k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (hHdrPre : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) = true)
    (replayOk : Bool) :
    let accInp : AcceptKeysInput := {
      ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
      opkBSk? := if isOpk then some oEntry.opkSk else none,
      pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
      trustedPeer := true, replayOk := replayOk, hdr := hdr }
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk; let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
    let z32 := List.replicate 32 (0 : UInt8)
    let dhOk := (dh1 != z32) && (dh2 != z32) && (dh3 != z32) &&
      match dh4? with | none => true | some d4 => d4 != z32
    ((SignalPqxdh.Model.acceptKeys P accInp).isSome && (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) =
      ((hdr.kemCt.length == kyberCtLen) && replayOk && P.isCanonical hdr.ekAPk && dhOk &&
        (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) := by
  simp only [Bool.and_eq_true] at hHdrPre
  obtain ⟨⟨⟨⟨_, _⟩, hOpkId⟩, hIkL⟩, hEkL⟩ := hHdrPre
  dsimp only; unfold SignalPqxdh.Model.acceptKeys
  simp only [hIkL, hEkL, guard, ↓reduceIte, Option.pure_def]
  cases replayOk with | false => simp | true =>
  cases hCan : P.isCanonical hdr.ekAPk with | false => simp | true =>
  cases h1 : (P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) with | false => simp | true =>
  cases h2 : (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) with | false => simp | true =>
  cases h3 : (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) with | false => simp | true =>
  simp only [↓reduceIte, Bool.true_and, Bool.and_true]
  cases isOpk with
  | false =>
      have hOpkNone : hdr.opkId? = none := by simpa using hOpkId
      simp only [hOpkNone, Bool.false_eq_true, ↓reduceIte, dhOptNonZero, Bool.and_true]
      cases hCtL : (hdr.kemCt.length == kyberCtLen) with
      | false =>
          have hN := hP.kemDecaps_len_reject bEntry.pqspkSk hdr.kemCt (by simpa [beq_iff_eq] using hCtL)
          simp [hN]
      | true => cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> simp
  | true =>
      have hOpkSome : hdr.opkId? = some (UInt32.ofNat ol) := by simpa using hOpkId
      simp only [hOpkSome, ↓reduceIte, Bind.bind, Option.bind_some, dhOptNonZero]
      by_cases h4 : (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0) = true
      · simp only [h4, ↓reduceIte, Bool.and_true, Option.bind_some]
        cases hCtL : (hdr.kemCt.length == kyberCtLen) with
        | false =>
            have hN := hP.kemDecaps_len_reject bEntry.pqspkSk hdr.kemCt (by simpa [beq_iff_eq] using hCtL)
            simp [hN]
        | true => cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> simp
      · have h4f : (P.x25519 oEntry.opkSk hdr.ekAPk != List.replicate 32 0) = false := Bool.eq_false_iff.mpr h4
        simp only [h4f, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and,
          failure, Option.bind_none, Option.isSome_none]

private theorem simulateQ_stateT_preserves {S : Setup} {σ : Type} {f : σ → Bool}
    (impl : QueryImpl (keyIndSpec S) (StateT σ ProbComp))
    (hStep : ∀ q st r st1, (r, st1) ∈ support ((impl q).run st) → f st1 = f st)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ st b' st', (b', st') ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa).run st) →
      f st' = f st := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro st b' st' h
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
      exact h.2.symm ▸ rfl
  | query_bind q cont ih =>
      intro st b' st' h
      rw [simulateQ_bind, simulateQ_query] at h
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind,
        mem_support_bind_iff] at h
      rcases h with ⟨⟨r, st1⟩, hSt, hCont⟩
      have hEq1 : f st1 = f st := by
        cases q with
        | inl u =>
            simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
              StateT.run_monadLift, monadLift_self, mem_support_bind_iff, mem_support_pure_iff,
              Prod.mk.injEq] at hSt
            rcases hSt with ⟨_, _, _, rfl⟩; rfl
        | inr kq => exact hStep kq st r st1 hSt
      exact (ih r st1 b' st' hCont).trans hEq1

private theorem hndlModeImpl_preserves_secb {S : Setup} (P : Primitives)
    (roMode allowRevealDh : Bool) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ st b' st', (b', st') ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        hndlModeImpl S P roMode allowRevealDh) oa).run st) → st'.secb = st.secb :=
  simulateQ_stateT_preserves (f := KeyIndState.secb) (hndlModeImpl S P roMode allowRevealDh) (fun kq st r st1 hStep => by
    by_cases hT : ∀ sid, kq ≠ .testSession sid
    · have hInd := hndlModeImpl_secb_indep P roMode allowRevealDh kq hT st st.secb
      change (hndlModeImpl S P roMode allowRevealDh kq).run st = _ at hInd
      rw [hInd, mem_support_bind_iff] at hStep
      rcases hStep with ⟨⟨_, _⟩, _, hP⟩; rw [mem_support_pure_iff] at hP
      injection hP with _ hSt1; cases hSt1; rfl
    · push Not at hT; rcases hT with ⟨sid, rfl⟩
      simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, stateT_run_ite,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind] at hStep
      split_ifs at hStep
      · rw [mem_support_pure_iff] at hStep; injection hStep with _ hS; exact hS ▸ rfl
      all_goals
        cases hFS : st.sessions.find? (fun e => e.sid == sid) with
        | some _ =>
            simp only [hFS, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff, Prod.mk.injEq] at hStep; cases hStep.2; rfl
        | none =>
            simp only [hFS] at hStep
            cases hFR : st.respSessions.find? (fun r => r.sid == sid) <;>
              (simp only [hFR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                mem_support_pure_iff, Prod.mk.injEq] at hStep; cases hStep.2; rfl)) oa

private theorem activeKemHybridImpl_preserves_secb {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (kCutoff : Nat) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ st b' st', (b', st') ∈ support ((simulateQ
      (activeKemHybridImpl P M_send roMode allowRevealDh kCutoff) oa).run st) → st'.secb = st.secb :=
  simulateQ_stateT_preserves (f := ActiveCoreState.secb)
    (fun q => StateT.mk fun st => activeKemHybridStep P M_send roMode allowRevealDh kCutoff q st)
    (fun kq st r st1 hStep => by
      simp only [StateT.run_mk, activeKemHybridStep, mem_support_bind_iff, mem_support_pure_iff] at hStep
      rcases hStep with ⟨⟨⟨_, _⟩, _⟩, hD, hEq⟩; injection hEq with _ hSt1; cases hSt1
      exact ActiveEval.activeDispatch_preserves_secb hD) oa

/-! ### Modular Single-Step Hop 0 Lemmas (`genSPK`, `init`, `accept`) -/

private theorem hop0_step_genSPK {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (u : Fin S.N_id) (j : Fin S.N_recv) (st : KeyIndState S) (hWf : RealStateWf P st)
    (hLenLe : st.sessions.length ≤ M_send)
    (kR : KeyIndResponse → KeyIndState S → ProbComp Bool)
    (kH : KeyIndResponse → ActiveCoreState S → ProbComp Bool)
    (hIrrel : ∀ r s₁ s₂, StateAgreeH0 s₁ s₂ → kH r s₁ = kH r s₂)
    (hIH : ∀ r st', RealStateWf P st' → st'.sessions.length = st.sessions.length →
      kR r st' =ᵈ (sampleAllFutureSlots P M_send st'.sessions.length st'.spkBundles >>= fun ss =>
        kH r (liftActiveState P st' ss))) :
    ((hndlModeImpl S P roMode allowRevealDh (.genSPK u j)).run st >>= fun (r, st') => kR r st') =ᵈ
    (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
      activeKemHybridStep P M_send roMode allowRevealDh 0 (.genSPK u j) (liftActiveState P st ss) >>=
        fun (r, st') => kH r st') := by
  simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
    stateT_run_ite, activeDispatch, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
  have hAnyEq : ∀ ss, (liftActiveState P st ss).spkBundles.any (fun p => p.1 == (u.val, j.val)) =
      st.spkBundles.any (fun p => p.1 == (u.val, j.val)) :=
    fun ss => zipSpks_any_key P st.spkBundles ss (· == (u.val, j.val))
  have hFindEq : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == u.val) =
      (st.principals.find? fun p => p.1 == u.val).map fun (idx, e) =>
        (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) := fun _ => list_find?_map_eq _ _ _
  simp only [hAnyEq, hFindEq]
  split_ifs
  · simp only [StateT.run_pure, pure_bind]; exact hIH .noneResp st hWf rfl
  · cases hF : st.principals.find? fun p => p.1 == u.val with
    | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hIH .noneResp st hWf rfl
    | some hit =>
        rcases hit with ⟨uIdx, uEntry⟩
        have hEqS := (hWf.1 (uIdx, uEntry) (List.mem_of_find?_eq_some hF)).2.2.1
        simp only [Option.map_some, stateT_run_lift_unit, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
        refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun spkSk hSpkSk => ?_
        refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ sampleRandom64 _).symm
        refine EvalDistEq.bind_right sampleRandom64 fun rSpk => ?_
        refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ (sampleKemKeyGen P) _).symm
        refine evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun kp hKp => ?_
        have hKpV : kp.1.length = kyberPkLen ∧ kp.2.length = 3168 := by
          simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hKp
          rcases hKp with ⟨seed, _, rfl⟩; exact hP.kemKeyGen_valid seed
        have hSplit : genNormalSlotsLean P M_send kp.1 =
            (genNormalSlotsLean.go P kp.1 st.sessions.length 0 [] >>= fun past =>
              genNormalSlotsLean.go P kp.1 (M_send - st.sessions.length) st.sessions.length [] >>= fun fut =>
                pure (fut ++ past)) := by
          unfold genNormalSlotsLean
          have hAdd : M_send = st.sessions.length + (M_send - st.sessions.length) := by omega
          conv_lhs => rw [hAdd, genNormalSlotsLean_go_add]
          simp only [Nat.zero_add]; congr 1; funext past
          simpa using genNormalSlotsLean_go_append P kp.1 (M_send - st.sessions.length) st.sessions.length [] past
        let mkResp (rPq : Bytes) : KeyIndResponse :=
          .bundleResp ⟨uEntry.ikAPk, UInt32.ofNat j.val, P.x25519Base spkSk,
            P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk, none,
            UInt32.ofNat j.val, kp.1, P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq⟩
        let mkStR (rPq : Bytes) : KeyIndState S :=
          { st with spkBundles := ((u.val, j.val), ⟨spkSk, P.x25519Base spkSk,
            P.sigSign uEntry.secIKA0 (encodeEC (P.x25519Base spkSk)) rSpk, kp.2, kp.1,
            P.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq, false⟩) :: st.spkBundles }
        let mkStH (ss : List (List ActiveKemSlot)) (slots : List ActiveKemSlot) : ActiveCoreState S :=
          { liftActiveState P st ss with
            spkBundles := ((u.val, j.val), ⟨st.spkBundles.length, spkSk, P.x25519Base spkSk,
              P.pow8 (P.x25519Base spkSk), kp.2, kp.1, false, slots⟩) :: (liftActiveState P st ss).spkBundles,
            spkCnt := st.spkBundles.length + 1 }
        have hDropPast : ∀ rPq,
            (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
              genNormalSlotsLean P M_send kp.1 >>= fun slots => kH (mkResp rPq) (mkStH ss slots)) =ᵈ
            (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
              genNormalSlotsLean.go P kp.1 (M_send - st.sessions.length) st.sessions.length [] >>= fun fut =>
                kH (mkResp rPq) (liftActiveState P (mkStR rPq) (fut :: ss))) := fun rPq => by
          refine EvalDistEq.bind_right _ fun ss => ?_
          rw [hSplit]; simp only [bind_assoc, pure_bind]
          refine (evalDistEq_bind_right_of_mem_support _ fun past hPast =>
            EvalDistEq.bind_right _ fun fut => by
              have hEqA : StateAgreeH0 (mkStH ss (fut ++ past)) (liftActiveState P (mkStR rPq) (fut :: ss)) := by
                simp only [mkStH, mkStR, liftActiveState, List.length_cons, zipSpks]
                exact ⟨rfl, List.Forall₂.cons
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, find?_append_left_of_lt fun sl hsl => by
                    simpa using (genNormalSlotsLean_go_sIdx_bounds P kp.1 0 st.sessions.length 0 [] past
                      (fun _ hm => nomatch hm) le_rfl hPast sl hsl).2⟩
                  (spksAgreeFrom_refl _ _), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rw [hIrrel _ _ _ hEqA]).trans (evalDistEq_bind_const _ _)
        have hSwapR :
            (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
              genNormalSlotsLean P M_send kp.1 >>= fun slots => sampleRandom64 >>= fun rPq =>
                kH (mkResp rPq) (mkStH ss slots)) =ᵈ
            (sampleRandom64 >>= fun rPq =>
              genNormalSlotsLean.go P kp.1 (M_send - st.sessions.length) st.sessions.length [] >>= fun fut =>
              sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
                kH (mkResp rPq) (liftActiveState P (mkStR rPq) (fut :: ss))) :=
          (EvalDistEq.bind_right _ fun _ => evalDistEq_bind_bind_swap _ sampleRandom64 _).trans
            ((evalDistEq_bind_bind_swap _ sampleRandom64 _).trans
              (EvalDistEq.bind_right sampleRandom64 fun rPq => (hDropPast rPq).trans (evalDistEq_bind_bind_swap _ _ _)))
        refine EvalDistEq.trans ?_ hSwapR.symm
        refine EvalDistEq.bind_right sampleRandom64 fun rPq => ?_
        have hWf' : RealStateWf P (mkStR rPq) :=
          ⟨hWf.1, fun x hx => (List.mem_cons.mp hx).elim
            (fun h => h ▸ ⟨length_of_mem_support_sampleBytes32 hSpkSk, rfl, hKpV.1, hKpV.2⟩)
            (hWf.2.1 x), hWf.2.2.1, hWf.2.2.2⟩
        rw [hEqS]; simpa only [sampleAllFutureSlots, mkResp, mkStR, bind_assoc, pure_bind] using hIH _ _ hWf' rfl

private theorem hop0_step_init {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (isOpk : Bool) (sid : SessionId S)
    (u : Fin S.N_id) (bu : PreKeyBundleInput) (st : KeyIndState S) (hWf : RealStateWf P st)
    (hLtM : st.sessions.length < M_send)
    (kR : KeyIndResponse → KeyIndState S → ProbComp Bool)
    (kH : KeyIndResponse → ActiveCoreState S → ProbComp Bool)
    (hIrrel : ∀ r s₁ s₂, StateAgreeH0 s₁ s₂ → kH r s₁ = kH r s₂)
    (hIHSame : ∀ r, kR r st =ᵈ (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
      kH r (liftActiveState P st ss)))
    (hIHInc : ∀ r s0, kR r { st with sessions := s0 :: st.sessions } =ᵈ
      (sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun ss =>
        kH r (liftActiveState P { st with sessions := s0 :: st.sessions } ss))) :
    (((if (if isOpk then bu.opkB?.isNone else bu.opkB?.isSome) then pure .noneResp
        else runKeyIndInitiate false S P sid u bu).run st) >>= fun (r, st') => kR r st') =ᵈ
    (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
      (activeInitiateCore P isOpk sid u bu (kemInitPlug0 P M_send) (liftActiveState P st ss)).run () >>=
        fun p => kH p.1.1 p.1.2) := by
  simp only [runKeyIndInitiate, stateT_run_ite, activeInitiateCore, kemInitPlug0, StateT.run_bind,
    StateT.run_get, pure_bind]
  have hSessAny : ∀ ss, (liftActiveState P st ss).sessions.any (fun s => s.sid == sid) =
      st.sessions.any (fun s => s.sid == sid) := fun _ => by unfold liftActiveState; rw [list_any_map_eq]; rfl
  have hPrinF : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == u.val) =
      (st.principals.find? fun p => p.1 == u.val).map fun (idx, e) =>
        (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) := fun _ => list_find?_map_eq _ _ _
  simp only [hSessAny, hPrinF, lift_koskBundleOk, lift_resolveSigPk P st hWf,
    lift_isHonestUncorrupted, lift_checkBundleProv]
  have hOpkNeg : (if isOpk then bu.opkB?.isNone else bu.opkB?.isSome) =
      !(if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) := by cases isOpk <;> cases bu.opkB? <;> rfl
  rw [hOpkNeg]
  cases hOpkOk : (if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) with
  | false =>
      simp only [Bool.false_and, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hIHSame .noneResp
  | true =>
      simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases hDup : st.sessions.any (fun s => s.sid == sid) with
      | true => simp only [Bool.not_true, Bool.and_false, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact hIHSame .noneResp
      | false =>
          simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          cases hFindU : st.principals.find? fun p => p.1 == u.val with
          | none =>
              simp only [Option.map_none, StateT.run_pure, pure_bind, ite_self]
              exact hIHSame .noneResp
          | some uPair =>
              rcases uPair with ⟨uIdx, uEntry⟩
              cases hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bu with
              | false =>
                  simp only [Option.map_some, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, ite_self]
                  exact hIHSame .noneResp
              | true =>
                  obtain ⟨hIk32, hSpk32, hOpk32⟩ := koskBundleOk_lens hP hWf bu hKosk
                  have hCondOpk : ∀ {α : Type} (c : Bool) (t e : α), c = false → (if c then t else e) = e :=
                    fun _ _ _ h => by simp [h]
                  cases hPqLen : (bu.pqspkB.length == kyberPkLen) with
                  | false =>
                      have hEncNone : ∀ c, P.kemEncaps bu.pqspkB c = none := fun c =>
                        hP.kemEncaps_len_reject bu.pqspkB c (by simpa [beq_iff_eq] using hPqLen)
                      simp only [Bool.and_false, Bool.false_and, Bool.not_false,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEncNone, StateT.run_bind,
                        StateT.run_monadLift, monadLift_self, StateT.run_pure, bind_assoc, pure_bind]
                      refine (EvalDistEq.bind_right sampleScalar32 fun _ =>
                        EvalDistEq.bind_right sampleCoins32 fun _ => by
                          cases (P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeEC bu.spkB) bu.spkSig &&
                            P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeKEM bu.pqspkB) bu.pqspkSig) <;>
                            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind] <;> rfl).trans ?_
                      refine (EvalDistEq.bind_right sampleScalar32 fun _ => evalDistEq_bind_const sampleCoins32 _).trans ?_
                      exact (evalDistEq_bind_const sampleScalar32 _).trans (hIHSame .noneResp)
                  | true =>
                      simp only [Option.map_some, hIk32, hSpk32, beq_self_eq_true, Bool.and_true, Bool.true_and,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte, stateT_run_ite]
                      conv =>
                        rhs
                        arg 2
                        intro ss
                        arg 1
                        rw [hCondOpk _ _ _ (by
                          cases hO : bu.opkB? with
                          | none => rfl
                          | some p => rw [hO] at hOpk32; simp [hOpk32])]
                      cases (P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeEC bu.spkB) bu.spkSig &&
                          P.sigVerify (resolveSigPk P st.principals bu.ikB) (encodeKEM bu.pqspkB) bu.pqspkSig) with
                      | false =>
                          simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
                            monadLift_self, StateT.run_pure, bind_assoc, pure_bind]
                          refine (EvalDistEq.bind_right sampleScalar32 fun _ => evalDistEq_bind_const sampleCoins32 _).trans ?_
                          exact (evalDistEq_bind_const sampleScalar32 _).trans (hIHSame .noneResp)
                      | true =>
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stateT_run_lift_unit,
                            StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
                          refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
                          refine EvalDistEq.bind_right sampleBytes32 fun ekASk => ?_
                          let mkDr (ss : Bytes) : DRKey :=
                            P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bu.spkB)
                              (P.x25519 ekASk bu.ikB) (P.x25519 ekASk bu.spkB)
                              (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk) ss)
                          let mkHdr (kemCt : Bytes) : HandshakeHdr :=
                            ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩
                          let mkS0 (ss kemCt : Bytes) : KeyIndInitiatorEntry S :=
                            ⟨sid, isHonestUncorruptedPeer P st.principals bu.ikB, bu.ikB, bu.spkB,
                              bu.opkB?.map Prod.snd, bu.pqspkB,
                              (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).1,
                              (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.1,
                              (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bu).2.2,
                              ekASk, (isHonestUncorruptedPeer P st.principals bu.ikB).isSome,
                              mkDr ss, mkDr ss, mkHdr kemCt, false, false⟩
                          let mkResp (ss kemCt : Bytes) : KeyIndResponse :=
                            match findHonestPrincipal P st.principals bu.ikB with
                            | none => .initUnfreshResp (mkDr ss) (mkHdr kemCt) | some _ => .hdrResp (mkHdr kemCt)
                          have hFinishTail : ∀ (ss kemCt : Bytes),
                              (((match keyIndPartnerRandKey? P st.respSessions (mkS0 ss kemCt) with
                                  | some drk => pure drk | none => sampleDRKey96) >>= fun drk =>
                                kR (mkResp ss kemCt) { st with sessions := { mkS0 ss kemCt with drKeyRand := drk } :: st.sessions }) =ᵈ
                                (sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun tails =>
                                  (match (liftActiveState P st tails).respSessions.find? fun r =>
                                      ActivePKeys.mk (P.pow8 uEntry.ikAPk) (P.pow8 bu.ikB) (P.pow8 bu.spkB)
                                        (bu.opkB?.map fun (_, opk) => P.pow8 opk) (P.x25519Base ekASk) bu.pqspkB kemCt == r.pKeys with
                                    | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                                    kH (mkResp ss kemCt) { liftActiveState P st tails with
                                      sessions := liftInitSess P { mkS0 ss kemCt with drKeyRand := drk } :: (liftActiveState P st tails).sessions,
                                      sendCnt := st.sessions.length + 1 })) := fun ss kemCt => by
                            have hPartRw : ∀ tails, ((liftActiveState P st tails).respSessions.find? fun r =>
                                  ActivePKeys.mk (P.pow8 uEntry.ikAPk) (P.pow8 bu.ikB) (P.pow8 bu.spkB)
                                    (bu.opkB?.map fun (_, opk) => P.pow8 opk) (P.x25519Base ekASk) bu.pqspkB kemCt == r.pKeys) =
                                (st.respSessions.find? fun r => keyIndPartner P (mkS0 ss kemCt) r).map (liftRespSess P) := fun tails => by
                              have hEq : (liftActiveState P st tails).respSessions.find? (fun r => (liftInitSess P (mkS0 ss kemCt)).pKeys == r.pKeys) =
                                  (st.respSessions.find? fun r => keyIndPartner P (mkS0 ss kemCt) r).map (liftRespSess P) := by
                                unfold liftActiveState; rw [list_find?_map_eq]; congr 2; funext r; exact lift_pKeys_eq P _ r
                              simpa only [mkS0, mkHdr, liftInitSess, Option.map_map, Function.comp_def] using hEq
                            simp only [hPartRw, keyIndPartnerRandKey?]
                            cases st.respSessions.find? fun r => keyIndPartner P (mkS0 ss kemCt) r with
                            | none =>
                                simp only [Option.map_none]
                                exact (EvalDistEq.bind_right sampleDRKey96 fun dkR =>
                                  hIHInc _ { mkS0 ss kemCt with drKeyRand := dkR }).trans
                                  (evalDistEq_bind_bind_swap sampleDRKey96 _ _)
                            | some rHit =>
                                simp only [Option.map_some, liftRespSess, pure_bind]
                                exact hIHInc _ { mkS0 ss kemCt with drKeyRand := rHit.drKeyRand }
                          have hZipAg : ∀ (tails heads : List (List ActiveKemSlot)) (s0 : ActiveInitSess S),
                              tails.length = st.spkBundles.length → heads.length = st.spkBundles.length →
                              (∀ h ∈ heads, ∀ sl ∈ h, sl.sIdx = st.sessions.length) →
                              StateAgreeH0
                                { liftActiveState P st (List.zipWith (· ++ ·) tails heads) with
                                  sessions := s0 :: (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).sessions,
                                  sendCnt := st.sessions.length + 1 }
                                { liftActiveState P st tails with
                                  sessions := s0 :: (liftActiveState P st tails).sessions,
                                  sendCnt := st.sessions.length + 1 } := fun tails heads _ hTL hHL hHA =>
                            ⟨rfl, zipSpks_zipWith_agreeFrom P st.sessions.length st.spkBundles tails heads hTL hHL hHA,
                              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                          have hPeelDrop : ∀ (resp : KeyIndResponse) (s0 : ActiveInitSess S),
                              (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
                                kH resp { liftActiveState P st ss with
                                  sessions := s0 :: (liftActiveState P st ss).sessions, sendCnt := st.sessions.length + 1 }) =ᵈ
                              (sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun tails =>
                                kH resp { liftActiveState P st tails with
                                  sessions := s0 :: (liftActiveState P st tails).sessions, sendCnt := st.sessions.length + 1 }) := fun resp s0 => by
                            refine (EvalDistEq.bind_left (sampleAllFutureSlots_peel P M_send st.sessions.length hLtM st.spkBundles) _).trans ?_
                            simp only [bind_assoc, pure_bind]
                            refine (evalDistEq_bind_right_of_mem_support _ fun heads hHeads =>
                              evalDistEq_bind_right_of_mem_support _ fun tails hTails => by
                                obtain ⟨hHLen, hHAll⟩ := samplePeelSteps_support P st.sessions.length st.spkBundles heads hHeads
                                obtain ⟨hTLen, _⟩ := sampleAllFutureSlots_support P M_send (st.sessions.length + 1) st.spkBundles tails hTails
                                rw [hIrrel _ _ _ (hZipAg tails heads s0 hTLen hHLen hHAll)]).trans
                              (evalDistEq_bind_const _ _)
                          cases hMatchB : st.spkBundles.find? fun p => bu.pqspkB == p.2.pqspkPk with
                          | none =>
                              have hNoHit : ∀ ss, (liftActiveState P st ss).spkBundles.find? (fun p => bu.pqspkB == p.2.pqPk) = none := fun ss => by
                                unfold liftActiveState; rw [List.find?_eq_none]
                                have hN := List.find?_eq_none.mp hMatchB; clear *- hN; revert hN
                                induction st.spkBundles generalizing ss with
                                | nil => intro _ _ hm; cases hm
                                | cons hd tl ihL =>
                                    intro hN
                                    cases ss <;> (
                                      intro x hx
                                      exact (List.mem_cons.mp hx).elim (fun h => h ▸ hN hd List.mem_cons_self)
                                        (fun hx' => ihL _ (fun y hy => hN y (List.mem_cons_of_mem _ hy)) _ hx'))
                              simp only [hNoHit, stateT_run_lift_unit, StateT.run_bind, bind_assoc, pure_bind]
                              refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
                              refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
                              have hEncSome := hP.kemEncaps_isSome bu.pqspkB coins (beq_iff_eq.mp hPqLen) (length_of_mem_support_sampleBytes32 hCoins)
                              cases hEnc : P.kemEncaps bu.pqspkB coins with
                              | none => simp [hEnc] at hEncSome
                              | some pair =>
                                  rcases pair with ⟨ss, kemCt⟩
                                  have hFinH : ∀ ss', activeFindHonestPrin (liftActiveState P st ss').principals (P.pow8 bu.ikB) =
                                      (findHonestPrincipal P st.principals bu.ikB).map fun (idx, e) =>
                                        (idx, ⟨e.secIKA0, e.ikAPk, P.pow8 e.ikAPk, e.corrupted⟩) :=
                                    fun ss' => lift_findHonestPrin P st ss' bu.ikB
                                  simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, stateT_run_lift_unit,
                                    StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                    StateT.run_pure, pure_bind, bind_assoc, hFinH]
                                  refine Eq.mp (congrArg (· =ᵈ _) (?_ : _ = _).symm) ((hFinishTail ss kemCt).trans ?_)
                                  · dsimp only [mkResp, mkS0, mkHdr, mkDr]
                                    cases keyIndPartnerRandKey? P st.respSessions _ <;>
                                      (cases findHonestPrincipal P st.principals bu.ikB <;>
                                        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind])
                                  · have hMapResp : ∀ ss', (liftActiveState P st ss').respSessions =
                                        st.respSessions.map (liftRespSess P) := fun _ => rfl
                                    have hSendCnt : ∀ ss', (liftActiveState P st ss').sendCnt = st.sessions.length := fun _ => rfl
                                    simp only [hMapResp, hSendCnt]
                                    refine (evalDistEq_bind_bind_swap _ _ _).trans ?_
                                    refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ _ _).symm
                                    refine EvalDistEq.bind_right _ fun dkR => ?_
                                    cases hFH : findHonestPrincipal P st.principals bu.ikB <;>
                                      simpa only [hFH, mkResp, mkS0, mkHdr, mkDr, Option.map_none, Option.map_some, liftInitSess,
                                        Option.map_map, Function.comp_def, StateT.run_pure, pure_bind, hMapResp] using (hPeelDrop _ _).symm
                          | some _ =>
                              have hHitSome : (st.spkBundles.find? fun p => bu.pqspkB == p.2.pqspkPk).isSome = true := by simp [hMatchB]
                              refine EvalDistEq.trans ?_ (EvalDistEq.bind_left
                                (sampleAllFutureSlots_peel P M_send st.sessions.length hLtM st.spkBundles) _).symm
                              simp only [bind_assoc, pure_bind]
                              refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap (samplePeelSteps P st.sessions.length st.spkBundles)
                                (sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles) _).symm
                              let kSlot : List (List ActiveKemSlot) → Option ActiveKemSlot → ProbComp Bool := fun tails sl? =>
                                match sl? with
                                | none => pure false
                                | some slot =>
                                    (match (liftActiveState P st tails).respSessions.find? fun r =>
                                        ActivePKeys.mk (P.pow8 uEntry.ikAPk) (P.pow8 bu.ikB) (P.pow8 bu.spkB)
                                          (bu.opkB?.map fun (_, opk) => P.pow8 opk) (P.x25519Base ekASk) bu.pqspkB slot.ct == r.pKeys with
                                      | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun dkR =>
                                      kH (mkResp slot.ss0 slot.ct) { liftActiveState P st tails with
                                        sessions := liftInitSess P { mkS0 slot.ss0 slot.ct with drKeyRand := dkR } :: (liftActiveState P st tails).sessions,
                                        sendCnt := st.sessions.length + 1 }
                              refine EvalDistEq.trans (my := sampleBytes32 >>= fun coins =>
                                sampleAllFutureSlots P M_send (st.sessions.length + 1) st.spkBundles >>= fun tails =>
                                  kSlot tails (match P.kemEncaps bu.pqspkB coins with
                                    | none => none | some (ss0, ct) => some ⟨st.sessions.length, ct, ss0, []⟩)) ?_ ?_
                              · refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
                                have hEncSome := hP.kemEncaps_isSome bu.pqspkB coins (beq_iff_eq.mp hPqLen) (length_of_mem_support_sampleBytes32 hCoins)
                                cases hEnc : P.kemEncaps bu.pqspkB coins with
                                | none => simp [hEnc] at hEncSome
                                | some pair =>
                                    rcases pair with ⟨ss, kemCt⟩
                                    have hT := hFinishTail ss kemCt
                                    simp only [kSlot, mkResp, mkS0, mkHdr, mkDr, evalHkdfOrRo, Bool.not_false,
                                      ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                                      liftInitSess, Option.map_map, Function.comp_def, pure_bind] at hT ⊢
                                    cases hPart : keyIndPartnerRandKey? P st.respSessions _ <;>
                                      (cases hFH : findHonestPrincipal P st.principals bu.ikB <;>
                                        simpa only [hPart, hFH, StateT.run_bind, StateT.run_monadLift,
                                          monadLift_self, StateT.run_set, StateT.run_pure,
                                          bind_assoc, pure_bind] using hT)
                              · refine EvalDistEq.symm ((EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap _ sampleBytes32 _)))
                                refine evalDistEq_bind_right_of_mem_support _ fun tails hTails => ?_
                                obtain ⟨hTLen, hTAll⟩ := sampleAllFutureSlots_support P M_send (st.sessions.length + 1) st.spkBundles tails hTails
                                refine EvalDistEq.trans ?_ (evalDist_peel_find_matched hP st.sessions.length bu.pqspkB
                                  st.spkBundles (fun p hp => (hWf.2.1 p hp).2.2.1) tails hTLen hTAll (kSlot tails)
                                  (fun s₁ s₂ hS hN => by
                                    cases s₁ with
                                    | none => rw [hN.mp rfl]
                                    | some sl1 => obtain ⟨sl2, rfl, h1, h2⟩ := hS sl1 rfl; simp only [kSlot, h1, h2])
                                  hHitSome)
                                refine evalDistEq_bind_right_of_mem_support _ fun heads hHeads => ?_
                                obtain ⟨hHLen, hHAll⟩ := samplePeelSteps_support P st.sessions.length st.spkBundles heads hHeads
                                obtain ⟨kB, bE, hFE, hSlSome⟩ := zipSpks_peel_find_some hP st.sessions.length bu.pqspkB
                                  st.spkBundles (fun p hp => (hWf.2.1 p hp).2.2.1) hTLen hHLen hTAll hHeads hHitSome
                                have hFE' : (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).spkBundles.find?
                                    (fun p => bu.pqspkB == p.2.pqPk) = some (kB, bE) := hFE
                                have hSendEq : (liftActiveState P st (List.zipWith (· ++ ·) tails heads)).sendCnt = st.sessions.length := rfl
                                rw [hFE, hFE', hSendEq]
                                cases hSl : bE.revSlots.find? fun sl => sl.sIdx == st.sessions.length with
                                | none => simp [hSl] at hSlSome
                                | some slot =>
                                    dsimp only [kSlot, mkResp, mkS0, mkHdr, mkDr, liftInitSess]
                                    simp only [hSl, activeFirstSlotBelow_zero, stateT_run_lift_unit,
                                      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
                                      Option.map_map, Function.comp_def,
                                      lift_findHonestPrin P st (List.zipWith (· ++ ·) tails heads) bu.ikB]
                                    refine EvalDistEq.bind_right _ fun dkR => ?_
                                    cases findHonestPrincipal P st.principals bu.ikB <;>
                                      (simp only [Option.map_none, Option.map_some, StateT.run_pure, pure_bind]
                                       rw [hIrrel _ _ _ (hZipAg tails heads _ hTLen hHLen hHAll)])

private theorem seen_contains_eq_any (seen : List (Nat × UInt32 × UInt32 × Bytes))
    (k : Nat) (pqId spkId : UInt32) (ek : Bytes) :
    seen.contains (k, pqId, spkId, ek) =
      seen.any (fun t => t.1 == k && t.2.1 == pqId && t.2.2.1 == spkId && ek == t.2.2.2) := by
  rw [Bool.eq_iff_iff, List.contains_iff_exists_mem_beq, List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hEq⟩; rw [beq_iff_eq] at hEq; subst hEq; exact ⟨_, ht, by simp⟩
  · rintro ⟨⟨a, b, c, d⟩, ht, hEq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hEq; exact ⟨_, ht, by simp⟩

private theorem list_contains_eq_any {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    l.contains x = l.any (fun t => t == x) := by
  rw [Bool.eq_iff_iff, List.contains_iff_exists_mem_beq, List.any_eq_true]
  simp only [beq_iff_eq]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

private theorem hop0_accept_body {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (isOpk : Bool) (sid : SessionId S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (st : KeyIndState S) (kIdx : Nat) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (hHdr1 : ((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32)) = true)
    (hAnyU : (if isOpk then st.usedRecvOPK else st.usedRecvNoOPK).any (fun t => t == (k.val, j.val, ol)) = false)
    (hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk = true)
    (hFindK : st.principals.find? (fun p => p.1 == k.val) = some (kIdx, kEntry))
    (hFindB : st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = some ((k.val, j.val), bEntry))
    (hOpkCond : isOpk = true → ∃ oKey,
      st.opkEntries.find? (fun p => p.1 == (k.val, j.val, ol)) = some (oKey, oEntry) ∧
      oEntry.consumed = false)
    (opks' : List ((Nat × Nat × Nat) × OpkEntry))
    (hOpkMap : ∀ ss', (if isOpk then (liftActiveState P st ss').opkEntries.map (fun (idx, oe) =>
        if idx == (k.val, j.val, ol) then (idx, { oe with consumed := true }) else (idx, oe))
      else (liftActiveState P st ss').opkEntries) =
      (opks'.map fun (idx, oe) => (idx, ActiveOpk.mk oe.opkSk oe.opkPk (P.pow8 oe.opkPk) oe.consumed)))
    (hWfOpk : ∀ x ∈ opks', x.2.opkSk.length = 32 ∧ x.2.opkPk = P.x25519Base x.2.opkSk)
    (hWf : RealStateWf P st)
    (kR : KeyIndResponse → KeyIndState S → ProbComp Bool)
    (kH : KeyIndResponse → ActiveCoreState S → ProbComp Bool)
    (hIH : ∀ r st', RealStateWf P st' → st'.sessions.length = st.sessions.length →
      st'.spkBundles = st.spkBundles →
      kR r st' =ᵈ (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
        kH r (liftActiveState P st' ss))) :
    let uOpk' := if isOpk then (k.val, j.val, ol) :: st.usedRecvOPK else st.usedRecvOPK
    let uNoOpk' := if isOpk then st.usedRecvNoOPK else (k.val, j.val, ol) :: st.usedRecvNoOPK
    let opkSk? := if isOpk then some oEntry.opkSk else none
    let opkPk? := if isOpk then some oEntry.opkPk else none
    let seenRes := checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := ⟨kEntry.secIKA0, kEntry.ikAPk, bEntry.spkSk, bEntry.spkPk,
      opkSk?, bEntry.pqspkSk, bEntry.pqspkPk, true, seenRes.1, hdr⟩
    let realStep : StateT (KeyIndState S) ProbComp KeyIndResponse :=
      match SignalPqxdh.Model.acceptKeys P accInp with
      | none => pure .noneResp
      | some _ =>
          match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
          | none => pure .noneResp
          | some ss => do
              let (dk, roCache') ← liftM (evalHkdfOrRo false P st.roCache
                (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk)
                  (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk)
                  (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none) ss))
              set { st with
                opkEntries := opks', usedRecvOPK := uOpk',
                usedRecvNoOPK := uNoOpk', seenKyberBaseKeys := seenRes.2, roCache := roCache' }
              let ent : KeyIndRespEntry S := ⟨sid, kEntry.ikAPk, bEntry.spkPk, opkPk?, bEntry.pqspkPk,
                hdr, (findHonestPrincipal P st.principals hdr.ikAPk).isSome, dk, dk, false, false⟩
              recordKeyIndResp S P ent
              match findHonestPrincipal P st.principals hdr.ikAPk with
              | some _ => pure .acceptFreshResp
              | none => pure (.drKeyResp dk)
    (realStep.run st >>= fun (r, st') => kR r st') =ᵈ
    (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss' =>
      ((activeAcceptCore P isOpk sid k j ol hdr (kemDecPlug0 P M_send)
        (liftActiveState P st ss')).run () >>= fun p => kH p.1.1 p.1.2)) := by
  intro uOpk' uNoOpk' opkSk? opkPk? seenRes accInp realStep
  have hContEq := seen_contains_eq_any st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
  have hRepEq : seenRes.1 =
      (!st.seenKyberBaseKeys.any fun t =>
        t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) := by
    dsimp only [seenRes]; unfold checkAndMarkKyberBaseKeySeen; dsimp only; rw [hContEq]
    cases st.seenKyberBaseKeys.any _ <;> rfl
  have hGuards := accept_guards_equiv hP isOpk k j ol hdr kEntry bEntry oEntry hHdr1
    (!st.seenKyberBaseKeys.any fun t =>
      t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2)
  have hPrinF : ∀ ss', (liftActiveState P st ss').principals.find? (fun p => p.1 == k.val) =
      some (kIdx, ⟨kEntry.secIKA0, kEntry.ikAPk, P.pow8 kEntry.ikAPk, kEntry.corrupted⟩) := fun _ => by
    unfold liftActiveState; rw [list_find?_map_eq, hFindK]; rfl
  have hOpkF : ∀ ss', (liftActiveState P st ss').opkEntries.find? (fun p => p.1 == (k.val, j.val, ol)) =
      (st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol)).map fun (idx, oe) =>
        (idx, ⟨oe.opkSk, oe.opkPk, P.pow8 oe.opkPk, oe.consumed⟩) := fun _ => list_find?_map_eq _ _ _
  have hLiftU1 : ∀ ss', (liftActiveState P st ss').usedRecvOPK = st.usedRecvOPK := fun _ => rfl
  have hLiftU2 : ∀ ss', (liftActiveState P st ss').usedRecvNoOPK = st.usedRecvNoOPK := fun _ => rfl
  have hLiftSn : ∀ ss', (liftActiveState P st ss').seenTriples = st.seenKyberBaseKeys := fun _ => rfl
  let dhOkB := (P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 0) &&
    (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 0) &&
    (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 0) &&
    (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none).elim true (fun d4 => d4 != List.replicate 32 0)
  have hDhElim : (match (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none) with
      | none => true | some d4 => d4 != List.replicate 32 0) =
      (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none).elim true (fun d4 => d4 != List.replicate 32 0) := by
    cases isOpk <;> rfl
  by_cases hPass : ((hdr.kemCt.length == kyberCtLen) &&
      (!st.seenKyberBaseKeys.any fun t =>
        t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) &&
      P.isCanonical hdr.ekAPk && dhOkB && (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) = true
  · simp only [Bool.and_eq_true] at hPass
    obtain ⟨⟨⟨⟨hCtL, hRep⟩, hCan⟩, hDhOk⟩, hDecS⟩ := hPass
    have hAccSome : (SignalPqxdh.Model.acceptKeys P accInp).isSome = true := by
      have hG := hGuards; simp only [accInp, opkSk?, hRepEq, hDhElim, hCtL, hRep, hCan, dhOkB, hDhOk,
        hDecS, Bool.and_true] at hG ⊢; exact hG
    cases hAcc : SignalPqxdh.Model.acceptKeys P accInp with
    | none => simp [hAcc] at hAccSome
    | some _ =>
        cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | none => simp [hDec] at hDecS
        | some ss =>
            have hTriples : seenRes.2 = (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenKyberBaseKeys := by
              dsimp only [seenRes]; unfold checkAndMarkKyberBaseKeySeen; dsimp only; rw [hContEq]
              have hAnyF : st.seenKyberBaseKeys.any (fun t =>
                  t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) = false := by
                simpa using hRep
              simp [hAnyF]
            let dk := P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk)
              (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk)
              (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none) ss)
            let ent0 : KeyIndRespEntry S := ⟨sid, kEntry.ikAPk, bEntry.spkPk, opkPk?, bEntry.pqspkPk,
              hdr, (findHonestPrincipal P st.principals hdr.ikAPk).isSome, dk, dk, false, false⟩
            have hWf' : ∀ drk, RealStateWf P { st with
                opkEntries := opks', respSessions := { ent0 with drKeyRand := drk } :: st.respSessions,
                usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenKyberBaseKeys } :=
              fun _ => ⟨hWf.1, hWf.2.1, hWfOpk, hWf.2.2.2⟩
            have hPartS : ∀ ss', (liftActiveState P st ss').sessions.find? (fun s =>
                s.pKeys == ⟨P.pow8 hdr.ikAPk, P.pow8 kEntry.ikAPk, P.pow8 bEntry.spkPk,
                  if isOpk then some (P.pow8 oEntry.opkPk) else none, hdr.ekAPk, bEntry.pqspkPk, hdr.kemCt⟩) =
                (st.sessions.find? fun s => keyIndPartner P s ent0).map (liftInitSess P) := fun ss' => by
              have hEq : (liftActiveState P st ss').sessions.find? (fun s => s.pKeys == (liftRespSess P ent0).pKeys) =
                  (st.sessions.find? fun s => keyIndPartner P s ent0).map (liftInitSess P) := by
                unfold liftActiveState; rw [list_find?_map_eq]; congr 2; funext s; exact lift_pKeys_eq P s ent0
              cases isOpk <;> simpa only [ent0, opkPk?, liftRespSess, Option.map_none, Option.map_some,
                Bool.false_eq_true, ↓reduceIte] using hEq
            have hHybRw : ∀ ss', ((activeAcceptCore P isOpk sid k j ol hdr (kemDecPlug0 P M_send)
                (liftActiveState P st ss')).run () >>= fun p => kH p.1.1 p.1.2) =
                ((match (st.sessions.find? fun s => keyIndPartner P s ent0).map (liftInitSess P) with
                  | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                  kH (match findHonestPrincipal P st.principals hdr.ikAPk with
                    | none => .drKeyResp dk | some _ => .acceptFreshResp)
                    (liftActiveState P { st with
                      opkEntries := opks',
                      respSessions := { ent0 with drKeyRand := drk } :: st.respSessions,
                      usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk',
                      seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenKyberBaseKeys } ss')) := fun ss' => by
              rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
              have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
              have hHdrS := hHdr1; have hAnyS := hAnyU; have hPart' := hPartS ss'; have hOpkM' := hOpkMap ss'
              have hDhS := hDhOk; dsimp only [dhOkB] at hDhS
              cases isOpk with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hHdrS hAnyS hPart' hOpkM' hDhS dk ent0 opkPk? uOpk' uNoOpk'
                  simp only [activeAcceptCore, kemDecPlug0, activeFirstSlotBelow_zero, lift_koskSenderOk, hLiftU2, hLiftSn,
                    hPrinF, hFB', hHdrS, hAnyS, hKosk, hCtL, hRep, hCan, hDhS, hDec, hPart',
                    lift_findHonestPrin P st ss' hdr.ikAPk, Option.isSome_map,
                    Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte,
                    stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                  congr 1; funext drk
                  cases hFH : findHonestPrincipal P st.principals hdr.ikAPk <;>
                    (rw [hOpkM']
                     simp only [hFH, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
                       liftActiveState, liftRespSess, ent0, opkPk?, uOpk', uNoOpk', Option.map_none,
                       List.map_cons, List.length_cons]; rfl)
              | true =>
                  obtain ⟨oKey, hFindO, hCons⟩ := hOpkCond rfl
                  simp only [↓reduceIte] at hHdrS hAnyS hPart' hOpkM' hDhS dk ent0 opkPk? uOpk' uNoOpk'
                  simp only [activeAcceptCore, kemDecPlug0, activeFirstSlotBelow_zero, lift_koskSenderOk, hLiftU1, hLiftSn,
                    hPrinF, hOpkF, hFB', hFindO, hCons, hHdrS, hAnyS, hKosk, hCtL, hRep, hCan, hDhS,
                    hDec, hPart', lift_findHonestPrin P st ss' hdr.ikAPk, Option.isSome_map, Option.map_some,
                    Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte,
                    stateT_run_lift_unit, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                  congr 1; funext drk
                  cases hFH : findHonestPrincipal P st.principals hdr.ikAPk <;>
                    (rw [hOpkM']
                     simp only [hFH, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
                       liftActiveState, liftRespSess, ent0, opkPk?, uOpk', uNoOpk', Option.map_some,
                       List.map_cons, List.length_cons]; rfl)
            simp only [realStep, hAcc, hDec, evalHkdfOrRo, Bool.not_false, ↓reduceIte, recordKeyIndResp,
              StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
              bind_assoc, pure_bind, hTriples, hHybRw]
            cases hFindS : st.sessions.find? fun s => keyIndPartner P s ent0 with
            | some sHit =>
                cases hFH : findHonestPrincipal P st.principals hdr.ikAPk <;>
                  (simp only [Option.map_some, liftInitSess, StateT.run_set, StateT.run_pure, pure_bind]
                   simpa only [ent0, dk, hFH] using hIH _ _ (hWf' sHit.drKeyRand) rfl rfl)
            | none =>
                cases hFH : findHonestPrincipal P st.principals hdr.ikAPk <;>
                  (simp only [Option.map_none, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                    StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                   simpa only [ent0, dk, hFH] using (EvalDistEq.bind_right sampleDRKey96 fun dkR =>
                     hIH _ _ (hWf' dkR) rfl rfl).trans (evalDistEq_bind_bind_swap sampleDRKey96 _ _))
  · have hPassF : _ = false := Bool.eq_false_iff.mpr hPass
    have hRealNone : SignalPqxdh.Model.acceptKeys P accInp = none ∨ P.kemDecaps bEntry.pqspkSk hdr.kemCt = none := by
      have hG := hGuards
      simp only [hDhElim, dhOkB, hPassF, Bool.and_eq_false_iff] at hG
      simp only [accInp, opkSk?, hRepEq]
      exact hG.imp (fun h => Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h))
        (fun h => Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h))
    have hHybNone : ∀ ss', ((activeAcceptCore P isOpk sid k j ol hdr (kemDecPlug0 P M_send)
        (liftActiveState P st ss')).run () >>= fun p => kH p.1.1 p.1.2) =
        kH .noneResp (liftActiveState P st ss') := fun ss' => by
      rcases zipSpks_find?_key_some P st.spkBundles ss' (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
      have hFB' : (liftActiveState P st ss').spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
      have hHdrS := hHdr1; have hAnyS := hAnyU
      have hBodyF : ∀ {cR cC cD : Bool}
          {kNext : Option DRKey × List ActivePrfEntry → StateT Unit ProbComp (KeyIndResponse × ActiveCoreState S)},
          (hdr.kemCt.length == kyberCtLen) = true →
          cR = (!st.seenKyberBaseKeys.any fun t =>
            t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) →
          cC = P.isCanonical hdr.ekAPk → cD = dhOkB →
          kNext (none, (liftActiveState P st ss').prfCache) = pure (.noneResp, liftActiveState P st ss') →
          (((if !cR then pure (.noneResp, liftActiveState P st ss')
            else if !cC then pure (.noneResp, liftActiveState P st ss')
            else if !cD then pure (.noneResp, liftActiveState P st ss')
            else (match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                  | none => pure (none, (liftActiveState P st ss').prfCache)
                  | some ss => pure (some (P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk)
                      (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk)
                      (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none) ss)),
                      (liftActiveState P st ss').prfCache) : StateT Unit ProbComp _) >>= kNext).run () >>=
            fun p => kH p.1.1 p.1.2) = kH .noneResp (liftActiveState P st ss')) := by
        intro cR cC cD kNext hCtL hR hC hD hKN
        cases cR
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
        · cases cC
          · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          · cases cD
            · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
            · cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
              | some _ => simp only [hCtL, ← hR, ← hC, ← hD, hDec, Option.isSome_some, Bool.and_true] at hPassF; cases hPassF
              | none => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, hKN]
      cases hCtL : (hdr.kemCt.length == kyberCtLen) with
      | false =>
          cases isOpk <;>
            simp only [activeAcceptCore, hLiftU1, hLiftU2, hCtL, Bool.and_false, Bool.false_and,
              Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      | true =>
          cases isOpk with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hHdrS hAnyS
              simp only [activeAcceptCore, kemDecPlug0, activeFirstSlotBelow_zero, lift_koskSenderOk,
                hLiftU2, hLiftSn, hPrinF, hFB', hHdrS, hAnyS, hKosk, hCtL,
                Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte]
              exact hBodyF hCtL rfl rfl (by simp [dhOkB]) rfl
          | true =>
              obtain ⟨oKey, hFindO, hCons⟩ := hOpkCond rfl
              simp only [↓reduceIte] at hHdrS hAnyS
              simp only [activeAcceptCore, kemDecPlug0, activeFirstSlotBelow_zero, lift_koskSenderOk,
                hLiftU1, hLiftSn, hPrinF, hOpkF, hFB', hFindO, hCons, hHdrS, hAnyS, hKosk, hCtL,
                Option.map_some, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte]
              exact hBodyF hCtL rfl rfl (by simp [dhOkB]) rfl
    have hRealStepNone : realStep.run st = pure (.noneResp, st) := by
      dsimp only [realStep]
      rcases hRealNone with hA | hD
      · rw [hA]; rfl
      · rw [hD]; cases SignalPqxdh.Model.acceptKeys P accInp <;> rfl
    simp only [hRealStepNone, hHybNone, pure_bind]
    exact hIH .noneResp st hWf rfl rfl

private theorem hop0_accept_guards {S : Setup} {P : Primitives} {M_send : Nat}
    (isOpk : Bool) (sid : SessionId S) (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (st : KeyIndState S) (hWf : RealStateWf P st)
    (opkHdrOk : Bool) (usedList : List (Nat × Nat × Nat))
    (hOpkHdr : opkHdrOk = if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none)
    (hUsed : usedList = if isOpk then st.usedRecvOPK else st.usedRecvNoOPK)
    (bodyR : PrincipalEntry → SpkBundleEntry → StateT (KeyIndState S) ProbComp KeyIndResponse)
    (kR : KeyIndResponse → KeyIndState S → ProbComp Bool)
    (kH : KeyIndResponse → ActiveCoreState S → ProbComp Bool)
    (hIH : ∀ r st', RealStateWf P st' → st'.sessions.length = st.sessions.length →
      st'.spkBundles = st.spkBundles →
      kR r st' =ᵈ (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
        kH r (liftActiveState P st' ss)))
    (hBody : ∀ kIdx kEntry bEntry,
      ((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
        (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
        (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32)) = true →
      (if isOpk then st.usedRecvOPK else st.usedRecvNoOPK).any (fun t => t == (k.val, j.val, ol)) = false →
      koskSenderOk P st.principals st.advKeys hdr.ikAPk = true →
      st.principals.find? (fun p => p.1 == k.val) = some (kIdx, kEntry) →
      st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = some ((k.val, j.val), bEntry) →
      ((bodyR kEntry bEntry).run st >>= fun (r, st') => kR r st') =ᵈ
      (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
        (activeAcceptCore P isOpk sid k j ol hdr (kemDecPlug0 P M_send) (liftActiveState P st ss)).run () >>=
          fun p => kH p.1.1 p.1.2)) :
    (((if !((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
          opkHdrOk && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32)) then pure .noneResp
      else if usedList.contains (k.val, j.val, ol) then pure .noneResp
      else if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then pure .noneResp
      else match st.principals.find? (fun (idx, _) => idx == k.val) with
        | some (_, kEntry) =>
            match st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
            | some (_, bEntry) => bodyR kEntry bEntry
            | _ => pure .noneResp
        | _ => pure .noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run st) >>=
      fun (r, st') => kR r st') =ᵈ
    (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
      (activeAcceptCore P isOpk sid k j ol hdr (kemDecPlug0 P M_send) (liftActiveState P st ss)).run () >>=
        fun p => kH p.1.1 p.1.2) := by
  subst hOpkHdr hUsed
  simp only [list_contains_eq_any]
  cases hHdr1 : ((hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32)) with
  | false =>
      simp only [activeAcceptCore, hHdr1, Bool.false_and, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hIH .noneResp st hWf rfl rfl
  | true =>
      cases hAnyU : (if isOpk then st.usedRecvOPK else st.usedRecvNoOPK).any (fun t => t == (k.val, j.val, ol)) with
      | true =>
          cases isOpk <;> (
            simp only [Bool.false_eq_true, ↓reduceIte] at hAnyU
            simp only [activeAcceptCore, liftActiveState, hAnyU, Bool.not_true, Bool.and_false,
              Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
            exact hIH .noneResp st hWf rfl rfl)
      | false =>
          cases hKosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk with
          | false =>
              simp only [activeAcceptCore, lift_koskSenderOk, hKosk, Bool.not_false, ↓reduceIte,
                StateT.run_pure, pure_bind, ite_self]
              exact hIH .noneResp st hWf rfl rfl
          | true =>
              cases hFindK : st.principals.find? fun p => p.1 == k.val with
              | none =>
                  have hPK : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == k.val) = none := fun _ => by
                    unfold liftActiveState; rw [list_find?_map_eq, hFindK]; rfl
                  simp only [activeAcceptCore, hPK, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    StateT.run_pure, pure_bind, ite_self]
                  exact hIH .noneResp st hWf rfl rfl
              | some kPair =>
                  rcases kPair with ⟨kIdx, kEntry⟩
                  cases hFindB : st.spkBundles.find? fun p => p.1 == (k.val, j.val) with
                  | none =>
                      have hNoB : ∀ ss, (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (k.val, j.val)) = none :=
                        fun ss => (zipSpks_find?_key P st.spkBundles ss (· == (k.val, j.val))).mpr hFindB
                      have hPK : ∀ ss, (liftActiveState P st ss).principals.find? (fun p => p.1 == k.val) =
                          some (kIdx, ⟨kEntry.secIKA0, kEntry.ikAPk, P.pow8 kEntry.ikAPk, kEntry.corrupted⟩) := fun _ => by
                        unfold liftActiveState; rw [list_find?_map_eq, hFindK]; rfl
                      simp only [activeAcceptCore, hPK, hNoB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        StateT.run_pure, pure_bind, ite_self]
                      exact hIH .noneResp st hWf rfl rfl
                  | some bPair =>
                      rcases bPair with ⟨bKey, bEntry⟩
                      have hBKey : bKey = (k.val, j.val) :=
                        beq_iff_eq.mp (List.find?_some (p := fun (p : (ℕ × ℕ) × SpkBundleEntry) => p.1 == (k.val, j.val)) hFindB)
                      subst hBKey
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact hBody kIdx kEntry bEntry hHdr1 hAnyU hKosk hFindK hFindB

private theorem hop0_step_acceptOPK {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    (st : KeyIndState S) (hWf : RealStateWf P st)
    (kR : KeyIndResponse → KeyIndState S → ProbComp Bool)
    (kH : KeyIndResponse → ActiveCoreState S → ProbComp Bool)
    (hIH : ∀ r st', RealStateWf P st' → st'.sessions.length = st.sessions.length →
      st'.spkBundles = st.spkBundles →
      kR r st' =ᵈ (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
        kH r (liftActiveState P st' ss))) :
    ((hndlModeImpl S P roMode allowRevealDh (.acceptOPK k j o hdr)).run st >>= fun (r, st') => kR r st') =ᵈ
    (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
      activeKemHybridStep P M_send roMode allowRevealDh 0 (.acceptOPK k j o hdr) (liftActiveState P st ss) >>=
        fun (r, st') => kH r st') := by
  simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
    activeDispatch, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
  refine hop0_accept_guards true (.recvOPK k j o) k j o.val hdr st hWf
    (hdr.opkId? == some (UInt32.ofNat o.val)) st.usedRecvOPK rfl rfl _
    kR kH hIH fun kIdx kEntry bEntry hHdr1 hAnyU hKosk hFindK hFindB => ?_
  have hNoneTail : ∀ (hO : ∀ ss, (liftActiveState P st ss).opkEntries.find? (fun p => p.1 == (k.val, j.val, o.val)) = none ∨
        ∃ oKey oEntry, (liftActiveState P st ss).opkEntries.find? (fun p => p.1 == (k.val, j.val, o.val)) = some (oKey, oEntry) ∧ oEntry.consumed = true),
      kR .noneResp st =ᵈ (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
        (activeAcceptCore P true (.recvOPK k j o) k j o.val hdr (kemDecPlug0 P M_send) (liftActiveState P st ss)).run () >>=
          fun p => kH p.1.1 p.1.2) := fun hO =>
    (hIH .noneResp st hWf rfl rfl).trans (EvalDistEq.bind_right _ fun ss => by
      rcases zipSpks_find?_key_some P st.spkBundles ss (k.val, j.val) bEntry hFindB with ⟨_, _, hFB⟩
      have hFB' : (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (k.val, j.val)) = _ := hFB
      have hPK : (liftActiveState P st ss).principals.find? (fun p => p.1 == k.val) =
          some (kIdx, ⟨kEntry.secIKA0, kEntry.ikAPk, P.pow8 kEntry.ikAPk, kEntry.corrupted⟩) := by
        unfold liftActiveState; rw [list_find?_map_eq, hFindK]; rfl
      rcases hO ss with hNo | ⟨_, _, hFo, hC⟩
      · simp only [activeAcceptCore, hPK, hFB', hNo, ↓reduceIte, ite_self, StateT.run_pure, pure_bind]; rfl
      · simp only [activeAcceptCore, hPK, hFB', hFo, hC, ↓reduceIte, ite_self, StateT.run_pure, pure_bind]; rfl)
  cases hFindO : st.opkEntries.find? fun p => p.1 == (k.val, j.val, o.val) with
  | none =>
      simp only [StateT.run_pure, pure_bind]
      exact hNoneTail fun _ => Or.inl (by unfold liftActiveState; rw [list_find?_map_eq, hFindO]; rfl)
  | some oPair =>
      rcases oPair with ⟨oKey, oEntry⟩
      cases hCons : oEntry.consumed with
      | true =>
          simp only [hCons, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hNoneTail fun _ => Or.inr ⟨oKey, ⟨oEntry.opkSk, oEntry.opkPk, P.pow8 oEntry.opkPk, true⟩,
            by unfold liftActiveState; rw [list_find?_map_eq, hFindO]; simp [hCons], rfl⟩
      | false =>
          let opks' := st.opkEntries.map fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)
          have hOpkMap : ∀ ss', (liftActiveState P st ss').opkEntries.map (fun (idx, oe) =>
              if idx == (k.val, j.val, o.val) then (idx, { oe with consumed := true }) else (idx, oe)) =
              opks'.map (fun (idx, oe) => (idx, ActiveOpk.mk oe.opkSk oe.opkPk (P.pow8 oe.opkPk) oe.consumed)) := fun _ => by
            unfold liftActiveState; simp only [opks', List.map_map]; congr 1; funext ⟨idx, oe⟩; dsimp; split_ifs <;> rfl
          have hWfOpk : ∀ x ∈ opks', x.2.opkSk.length = 32 ∧ x.2.opkPk = P.x25519Base x.2.opkSk := fun x hx => by
            rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩; dsimp only; split_ifs <;> exact hWf.2.2.1 (idx, e) hy
          have hBody := hop0_accept_body hP true (.recvOPK k j o) k j o.val hdr st kIdx kEntry bEntry oEntry
            hHdr1 hAnyU hKosk hFindK hFindB (fun _ => ⟨oKey, hFindO, hCons⟩)
            opks' (fun ss' => by simpa using hOpkMap ss') hWfOpk hWf kR kH hIH
          simp only [hCons, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
          cases hAcc : SignalPqxdh.Model.acceptKeys P _ <;>
            (try cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt) <;>
            (try cases hFH : findHonestPrincipal P st.principals hdr.ikAPk) <;>
            simpa only [hAcc, hDec, hFH] using hBody

/-- **Hop 0 (`hndlModeExp =ᵈ activeKemHybridExp ... 0`):**
Exact zero-error equivalence between the real 3-mode handshake experiment `hndlModeExp` and the
creation-order KEM hybrid `H_0` (`kCutoff = 0`), under `CryptoWellFormedPrimitivesδ P`. -/
theorem evalDist_hndlModeExp_eq_activeKemHybrid0 {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    hndlModeExp S P roMode allowRevealDh hybridCheck A.1 =ᵈ
      activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 0 := by
  let M_send := activeMSend S b
  let realImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
    hndlModeImpl S P roMode allowRevealDh
  let h0Impl := activeKemHybridImpl (S := S) P M_send roMode allowRevealDh 0
  let runR (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : KeyIndState S) : ProbComp Bool :=
    (simulateQ realImpl oa).run st >>= fun (b', finalSt) =>
      if !modeAllTestedClean P hybridCheck finalSt then $ᵗ Bool else pure (b' == finalSt.secb)
  let runH (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : ActiveCoreState S) : ProbComp Bool :=
    (simulateQ h0Impl oa).run st >>= fun (b', finalSt) =>
      if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool
  have hMain : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (qOn qTot qSend : Nat) (st : KeyIndState S),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
      oa.IsQueryBoundP isKeyIndSendQuery qSend →
      RealStateWf P st → st.sessions.length + min (min qOn qTot) qSend ≤ M_send →
      runR oa st =ᵈ (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles >>= fun ss =>
        runH oa (liftActiveState P st ss)) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro _ _ _ st _ _ _ _ _
        simp only [runR, runH, simulateQ_pure, StateT.run_pure, pure_bind]
        refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ fun ss => by rw [lift_allTestedClean P hybridCheck st ss])
        refine (evalDistEq_bind_const (sampleAllFutureSlots P M_send st.sessions.length st.spkBundles) _).symm.trans ?_
        cases modeAllTestedClean P hybridCheck st <;> rfl
    | query_bind q cont ih =>
        intro qOn qTot qSend st hBOn hBTot hBSend hWf hSendLe
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot hBSend
        cases q with
        | inl u =>
            have hL : runR (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= cont) st =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => runR (cont v) st) := by
              simp only [runR]; rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, realImpl,
                QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
                StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]; rfl
            have hR : ∀ ss, runH (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= cont) (liftActiveState P st ss) =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => runH (cont v) (liftActiveState P st ss)) := fun ss => by
              simp only [runH]; rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, h0Impl, activeKemHybridImpl,
                QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
                StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]; rfl
            rw [hL]; simp only [hR]
            refine (EvalDistEq.bind_right _ fun v => ih v qOn qTot qSend st
              (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
              (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
              (by have h := hBSend.2 v; simp only [isKeyIndSendQuery, ↓reduceIte] at h; exact h) hWf hSendLe).trans
              (evalDistEq_bind_bind_swap _ _ _).symm
        | inr kq =>
            have hTotPos : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
            let qTot' := qTot - 1
            let qSend' := if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend
            have hSendLeSame : st.sessions.length + min (min qOn' qTot') qSend' ≤ M_send := by
              dsimp only [qOn', qTot', qSend']; split_ifs <;> omega
            have hSendInfo : isKeyIndSendQuery (.inr kq) →
                st.sessions.length < M_send ∧ (st.sessions.length + 1) + min (min qOn' qTot') qSend' ≤ M_send := fun hS => by
              have hO : isKeyIndOnlineQuery (.inr kq) := by cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at hS ⊢
              have hP1 : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hO)
              have hP2 : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hS)
              dsimp only [qOn', qTot', qSend']; simp only [hO, hS, ↓reduceIte]; omega
            have hLStep : runR (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= cont) st =
                ((hndlModeImpl S P roMode allowRevealDh kq).run st >>= fun p => runR (cont p.1) p.2) := by
              simp only [runR]; rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, realImpl,
                QueryImpl.add_apply_inr, StateT.run_bind, bind_assoc]; rfl
            have hRStep : ∀ ss, runH (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= cont) (liftActiveState P st ss) =
                (activeKemHybridStep P M_send roMode allowRevealDh 0 kq (liftActiveState P st ss) >>= fun p => runH (cont p.1) p.2) := fun ss => by
              simp only [runH]; rw [simulateQ_activeKemHybridImpl_inr]; simp only [bind_assoc]; rfl
            rw [hLStep]; simp only [hRStep]
            have hIHSame : ∀ r st', RealStateWf P st' → st'.sessions.length = st.sessions.length →
                runR (cont r) st' =ᵈ (sampleAllFutureSlots P M_send st'.sessions.length st'.spkBundles >>= fun ss =>
                  runH (cont r) (liftActiveState P st' ss)) := fun r st' hW' hLen =>
              ih r qOn' qTot' qSend' st' (hBOn.2 r) (hBTot.2 r) (hBSend.2 r) hW' (hLen ▸ hSendLeSame)
            have hIrrel : ∀ r s₁ s₂, StateAgreeH0 s₁ s₂ → runH (cont r) s₁ = runH (cont r) s₂ := fun r s₁ s₂ hA =>
              activeKemHybrid0_irrel_slots P M_send roMode allowRevealDh hybridCheck (cont r) s₁ s₂ hA
            cases kq with
            | genSPK u j =>
                exact hop0_step_genSPK hP roMode allowRevealDh u j st hWf (by omega)
                  (fun r => runR (cont r)) (fun r => runH (cont r)) hIrrel hIHSame
            | initiateOPK u i bu =>
                obtain ⟨hLtM, hIncLe⟩ := hSendInfo trivial
                simpa only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, StateT.run_bind, StateT.run_get, Bool.false_eq_true, ↓reduceIte,
                  bind_assoc, pure_bind] using
                  hop0_step_init hP true (.sendOPK u i) u bu st hWf hLtM
                    (fun r => runR (cont r)) (fun r => runH (cont r)) hIrrel
                    (fun r => hIHSame r st hWf rfl)
                    (fun r s0 => ih r qOn' qTot' qSend' { st with sessions := s0 :: st.sessions }
                      (hBOn.2 r) (hBTot.2 r) (hBSend.2 r) hWf hIncLe)
            | initiateNoOPK u i bu =>
                obtain ⟨hLtM, hIncLe⟩ := hSendInfo trivial
                simpa only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, StateT.run_bind, StateT.run_get, Bool.false_eq_true, ↓reduceIte,
                  bind_assoc, pure_bind] using
                  hop0_step_init hP false (.sendNoOPK u i) u bu st hWf hLtM
                    (fun r => runR (cont r)) (fun r => runH (cont r)) hIrrel
                    (fun r => hIHSame r st hWf rfl)
                    (fun r s0 => ih r qOn' qTot' qSend' { st with sessions := s0 :: st.sessions }
                      (hBOn.2 r) (hBTot.2 r) (hBSend.2 r) hWf hIncLe)
            | acceptOPK k j o hdr =>
                exact hop0_step_acceptOPK hP roMode allowRevealDh k j o hdr st hWf
                  (fun r => runR (cont r)) (fun r => runH (cont r))
                  (fun r st' hW' hLen hSpk => by simpa [hLen, hSpk] using hIHSame r st' hW' hLen)
            | acceptNoOPK k j l hdr =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                refine hop0_accept_guards false (.recvNoOPK k j l) k j l.val hdr st hWf
                  (hdr.opkId? == none) st.usedRecvNoOPK rfl rfl _
                  (fun r => runR (cont r)) (fun r => runH (cont r))
                  (fun r st' hW' hLen hSpk => by simpa [hLen, hSpk] using hIHSame r st' hW' hLen)
                  fun kIdx kEntry bEntry hHdr1 hAnyU hKosk hFindK hFindB => ?_
                have hBody := hop0_accept_body hP false (.recvNoOPK k j l) k j l.val hdr st kIdx kEntry bEntry
                  ⟨[], [], false⟩ hHdr1 hAnyU hKosk hFindK hFindB (fun h => nomatch h)
                  st.opkEntries (fun _ => rfl) hWf.2.2.1 hWf (fun r => runR (cont r)) (fun r => runH (cont r))
                  (fun r st' hW' hLen hSpk => by simpa [hLen, hSpk] using hIHSame r st' hW' hLen)
                simp only [Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                cases hAcc : SignalPqxdh.Model.acceptKeys P _ <;>
                  (try cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt) <;>
                  (try cases hFH : findHonestPrincipal P st.principals hdr.ikAPk) <;>
                  simpa only [hAcc, hDec, hFH] using hBody
            | initPrin u =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, activeKemHybridStep, stateT_run_ite,
                  activeDispatch, liftActiveState, list_any_map_eq, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                split_ifs
                · simp only [StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                · simp only [stateT_run_lift_unit, StateT.run_monadLift, monadLift_self, StateT.run_set,
                    StateT.run_pure, bind_assoc, pure_bind]
                  refine (evalDistEq_bind_right_of_mem_support sampleBytes32 fun sk hSk => by
                    simpa only [liftActiveState, List.map_cons] using
                      hIHSame _ { st with principals := (u.val, ⟨sk, P.x25519Base sk, sk, P.x25519Base sk, false⟩) :: st.principals }
                        ⟨fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl, rfl⟩
                          · exact hWf.1 x hx', hWf.2.1, hWf.2.2.1, hWf.2.2.2⟩ rfl).trans
                    (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
            | corruptIK u =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, liftActiveState, list_find?_map_eq, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                cases hF : st.principals.find? fun p => p.1 == u.val with
                | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                | some hit =>
                    have hEqS := (hWf.1 hit (List.mem_of_find?_eq_some hF)).2.2.1
                    have hMapPr : (st.principals.map fun (idx, e) => (idx, ActivePrin.mk e.secIKA0 e.ikAPk (P.pow8 e.ikAPk) e.corrupted)).map
                        (fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) =
                        (st.principals.map fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)).map
                          (fun (idx, e) => (idx, ActivePrin.mk e.secIKA0 e.ikAPk (P.pow8 e.ikAPk) e.corrupted)) := by
                      rw [List.map_map, List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp; split_ifs <;> rfl
                    simp only [Option.map_some, hEqS, hMapPr, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    exact hIHSame _ _ ⟨fun x hx => by
                      rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩; dsimp only; split_ifs <;> exact hWf.1 (idx, e) hy,
                      hWf.2.1, hWf.2.2.1, hWf.2.2.2⟩ rfl
            | genOPK u j o =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  stateT_run_ite, activeDispatch, liftActiveState, list_any_map_eq, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                split_ifs
                · simp only [StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                · simp only [stateT_run_lift_unit, StateT.run_monadLift, monadLift_self, StateT.run_set,
                    StateT.run_pure, bind_assoc, pure_bind]
                  refine (evalDistEq_bind_right_of_mem_support sampleBytes32 fun sk hSk => by
                    simpa only [liftActiveState, List.map_cons] using
                      hIHSame _ { st with opkEntries := ((u.val, j.val, o.val), ⟨sk, P.x25519Base sk, false⟩) :: st.opkEntries }
                        ⟨hWf.1, hWf.2.1, fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl⟩
                          · exact hWf.2.2.1 x hx', hWf.2.2.2⟩ rfl).trans
                    (evalDistEq_bind_bind_swap _ sampleBytes32 _).symm
            | testSession sid =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, liftActiveState, isKeyIndSessionTestable, list_find?_map_eq,
                  StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                have hMapS : (st.sessions.map (liftInitSess P)).map (fun s => if s.sid == sid then { s with tested := true } else s) =
                    (st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s).map (liftInitSess P) := by
                  rw [List.map_map, List.map_map]; congr 1; funext s; by_cases h : s.sid = sid <;> simp [liftInitSess, h]
                have hMapR : (st.respSessions.map (liftRespSess P)).map (fun x => if x.sid == sid then { x with tested := true } else x) =
                    (st.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x).map (liftRespSess P) := by
                  rw [List.map_map, List.map_map]; congr 1; funext x; by_cases h : x.sid = sid <;> simp [liftRespSess, h]
                rcases Option.eq_none_or_eq_some (st.sessions.find? fun s => s.sid == sid) with hFS | ⟨e, hFS⟩
                · simp only [show (st.sessions.find? fun x => (liftInitSess P x).sid == sid) = none from hFS, hFS, Option.map_none]
                  rcases Option.eq_none_or_eq_some (st.respSessions.find? fun r => r.sid == sid) with hFR | ⟨r, hFR⟩
                  · simp only [show (st.respSessions.find? fun x => (liftRespSess P x).sid == sid) = none from hFR, hFR,
                      Option.map_none, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                  · simp only [hFR, Option.map_some, liftRespSess, hMapR, stateT_run_ite]
                    cases (r.senderHonest && !r.tested && !r.revealed) with
                    | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                        by_cases hSec : st.secb = true <;>
                          simpa only [hSec, ↓reduceIte, liftActiveState, List.length_map] using
                            hIHSame _ { st with respSessions := st.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x } hWf rfl
                · simp only [hFS, Option.map_some, liftInitSess, hMapS, stateT_run_ite]
                  cases (e.fresh && !e.tested && !e.revealed) with
                  | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                      by_cases hSec : st.secb = true <;>
                        simpa only [hSec, ↓reduceIte, liftActiveState, List.length_map] using
                          hIHSame _ { st with sessions := st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s } hWf (List.length_map _)
            | roQuery _ =>
                cases roMode <;>
                  (simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, evalHkdfOrRo, Bool.false_eq_true,
                    Bool.not_false, activeKemHybridStep, activeDispatch, ↓reduceIte, StateT.run_bind,
                    StateT.run_get, StateT.run_pure, pure_bind]; exact hIHSame _ st hWf rfl)
            | revealDhSecrets =>
                cases allowRevealDh with
                | false =>
                    simp only [hndlModeImpl, activeKemHybridStep, activeDispatch, Bool.false_eq_true,
                      ↓reduceIte, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                | true =>
                    have hSpkSks : ∀ ss, (zipSpks P st.spkBundles ss).map (fun p => p.2.spkSk) =
                        st.spkBundles.map (fun p => p.2.spkSk) := fun ss => by
                      induction st.spkBundles generalizing ss with
                      | nil => rfl | cons hd tl ihL => rcases hd with ⟨k, b⟩; cases ss <;> simp [zipSpks, ihL]
                    simp only [hndlModeImpl, pqxdhKeyIndImpl, Bool.false_eq_true, activeKemHybridStep,
                      activeDispatch, liftActiveState, ↓reduceIte, StateT.run_bind, StateT.run_get,
                      StateT.run_pure, pure_bind, List.map_map, hSpkSks]
                    exact hIHSame _ st hWf rfl
            | revealSessionKey sid =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, liftActiveState, list_find?_map_eq, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                have hFS_eq : (st.sessions.find? fun x => (liftInitSess P x).sid == sid) = (st.sessions.find? fun s => s.sid == sid) := rfl
                have hFR_eq : (st.respSessions.find? fun x => (liftRespSess P x).sid == sid) = (st.respSessions.find? fun r => r.sid == sid) := rfl
                simp only [hFS_eq, hFR_eq]
                cases hFS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    have hMapS : (st.sessions.map (liftInitSess P)).map (fun s => if s.sid == sid then { s with revealed := true } else s) =
                        (st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s).map (liftInitSess P) := by
                      rw [List.map_map, List.map_map]; congr 1; funext s; by_cases h : s.sid = sid <;> simp [liftInitSess, h]
                    simp only [Option.map_some, liftInitSess, hMapS, stateT_run_ite]
                    cases e.tested with
                    | true => simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                        simpa only [liftActiveState, List.length_map] using
                          hIHSame _ { st with sessions := st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s }
                            hWf (List.length_map _)
                | none =>
                    simp only [Option.map_none]
                    cases hFR : st.respSessions.find? fun r => r.sid == sid with
                    | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                    | some r =>
                        have hMapR : (st.respSessions.map (liftRespSess P)).map (fun x => if x.sid == sid then { x with revealed := true } else x) =
                            (st.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x).map (liftRespSess P) := by
                          rw [List.map_map, List.map_map]; congr 1; funext x; by_cases h : x.sid = sid <;> simp [liftRespSess, h]
                        simp only [Option.map_some, liftRespSess, hMapR, stateT_run_ite]
                        cases r.tested with
                        | true => simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                        | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                            simpa only [liftActiveState, List.length_map] using
                              hIHSame _ { st with respSessions := st.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x }
                                hWf rfl
            | registerKey sk =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, registerAdvKey,
                  activeKemHybridStep, stateT_run_ite, activeDispatch, liftActiveState,
                  StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                cases hL : (sk.length == 32) with
                | false =>
                    have hNe : ¬sk.length = 32 := by simpa [beq_iff_eq] using hL
                    simp only [bne_iff_ne, ne_eq, hNe, not_false_eq_true, ↓reduceIte,
                      Bool.false_eq_true, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                | true =>
                    have hLen32 : sk.length = 32 := beq_iff_eq.mp hL
                    simp only [hLen32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                      StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    exact hIHSame _ _ ⟨hWf.1, hWf.2.1, hWf.2.2.1, fun x hx =>
                      (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨hLen32, rfl⟩) (hWf.2.2.2 x)⟩ rfl
            | revealSpkSk u j =>
                simp only [hndlModeImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, activeKemHybridStep,
                  activeDispatch, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
                cases hFB : st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
                | none =>
                    have hNoB : ∀ ss, (liftActiveState P st ss).spkBundles.find? (fun p => p.1 == (u.val, j.val)) = none :=
                      fun ss => (zipSpks_find?_key P st.spkBundles ss (· == (u.val, j.val))).mpr hFB
                    simp only [hNoB, StateT.run_pure, pure_bind]; exact hIHSame .noneResp st hWf rfl
                | some bPair =>
                    rcases bPair with ⟨bKey, bEntry⟩
                    have hBKey : bKey = (u.val, j.val) :=
                      beq_iff_eq.mp (List.find?_some (p := fun (p : (ℕ × ℕ) × SpkBundleEntry) => p.1 == (u.val, j.val)) hFB)
                    subst hBKey; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    have hWf' : RealStateWf P { st with spkBundles := st.spkBundles.map fun (idx, b) =>
                        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b) } :=
                      ⟨hWf.1, fun x hx => by
                        rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hy, rfl⟩; dsimp only; split_ifs <;> exact hWf.2.1 (idx, b) hy,
                       hWf.2.2.1, hWf.2.2.2⟩
                    have hFutEq : sampleAllFutureSlots P M_send st.sessions.length
                        (st.spkBundles.map fun (idx, b) =>
                          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) =
                        sampleAllFutureSlots P M_send st.sessions.length st.spkBundles := by
                      clear *-
                      induction st.spkBundles with
                      | nil => rfl
                      | cons hd tl ihL =>
                          rcases hd with ⟨idx, b⟩; simp only [List.map_cons]
                          cases (idx == (u.val, j.val)) <;> simp only [Bool.false_eq_true, ↓reduceIte, sampleAllFutureSlots, ihL]
                    have hIH := hIHSame (.spkSkResp bEntry.spkSk)
                      { st with spkBundles := st.spkBundles.map fun (idx, b) =>
                          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b) } hWf' rfl
                    rw [hFutEq] at hIH
                    refine hIH.trans (EvalDistEq.bind_right _ fun ss => ?_)
                    rcases zipSpks_find?_key_some P st.spkBundles ss (u.val, j.val) bEntry hFB with ⟨_, _, hF⟩
                    dsimp only [liftActiveState]; rw [hF]
                    simp only [StateT.run_pure, pure_bind, zipSpks_map_reveal, List.length_map]; rfl
  unfold hndlModeExp activeKemHybridExp
  refine EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_
  have h0 := hMain A.1.run b.q_on b.q_total S.N_send_tot (KeyIndState.empty S secb)
    A.2.2.2.2.2 A.2.2.2.2.1 A.2.2.1
    ⟨fun _ h => by simp [KeyIndState.empty] at h, fun _ h => by simp [KeyIndState.empty] at h,
     fun _ h => by simp [KeyIndState.empty] at h, fun _ h => by simp [KeyIndState.empty] at h⟩
    (by simp only [KeyIndState.empty, List.length_nil, Nat.zero_add, M_send, activeMSend, ActiveProgs.activeMOn]; omega)
  simp only [KeyIndState.empty, sampleAllFutureSlots, pure_bind, runR, runH] at h0
  refine (evalDistEq_bind_right_of_mem_support _ fun p hMem => by
    dsimp only; rw [hndlModeImpl_preserves_secb P roMode allowRevealDh A.1.run _ p.1 p.2 hMem]; rfl).trans
    (h0.trans (evalDistEq_bind_right_of_mem_support _ fun p hMem => by
      dsimp only; rw [activeKemHybridImpl_preserves_secb P M_send roMode allowRevealDh 0 A.1.run _ p.1 p.2 hMem]; rfl))

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0
