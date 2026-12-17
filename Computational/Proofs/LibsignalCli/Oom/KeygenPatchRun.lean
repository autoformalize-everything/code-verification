/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import (pqModelRun in exposed patchRunWithKeygen definition)
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Computational.Proofs.LibsignalCli.Oom.Agree
import Computational.Proofs.LibsignalCli.Oom.Bias
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.LibsignalCli.Oom.Transfer
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Patching Excused Aborts and Advantage Transfer for `cliPqExpWithKeygen`

Extends `Oom/PatchRun`, `Oom/Faithful`, `Oom/Agree`, and `Oom/Transfer` to the directory-opaque
`keygen`-backed CLI game `cliPqExpWithKeygen`. Defines total model completion
`pqModelRunWithKeygen` (covering `keygen <P> <n>` and `FsReadEquiv` `init`/`send`/`recv`
directories via `liftOutcomeWithPublic`) and `patchRunWithKeygen`, proves `CliSpecPqxdh`,
`CliSpecPqxdhKeygen`, and `FsReadEquiv` preservation on the patched runner, proves faithfulness
and off-`bad` agreement of `cliPqxdhExpFlaggedWithKeygen`, and proves `cliKeygenCoinsTape?` on
`keygen` inputs has length `452 + 352 * n ≠ 64` (invisible to `MlKem.KemFailBad`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun

open scoped ENNReal
open MeasureTheory (Measure lintegral_congr lintegral_indicator)
open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoGames.SM (ConfigR GameState)
open CryptoVerification.E2E (
  BHDrvMode CliGameAdversary CliKeygenExcusedAbort
  CliPqxdhWithKeygenAdvantage CliPqxdhWithKeygenFlagProb KeygenCliDriverState KeygenCliDrvM
  KeygenCliDrvMT KeygenCliInst KeygenCliPartyState MathPqxdhOracles ModelDriverInstanceMeta
  PEParams PEParamsWithKeygen PreKeyBundleFields PreKeyMessageFields SMSchemeRM
  UnreachedPqxdhPrimitives allTestedSessionsFresh bhDecodePreKeyMsgE bhDrCtlSpec bhNoExtWithSpqr
  challRM cliDrvCtlKeygenM cliDrvImplKeygenM cliDrvKeygenAcceptNoOpkM cliDrvKeygenAcceptOpkM
  cliDrvKeygenInitiateM cliDrvKeygenKiM cliDrvKeygenStartM cliDrvSMKeygenM cliGameDrSpec
  cliGameSmSpec cliGameSpec cliKeygenAfter cliKeygenIface cliKeygenInitM
  cliKeygenInputs cliKeygenLenOk cliKeygenReceiveM cliKeygenRecvM cliKeygenRunLogged
  cliKeygenRunPure cliKeygenSchemeM cliKeygenSendM cliKeygenTapeLen cliOracleImplRM
  cliPqExpWithKeygen cliPqxdhExpFlaggedWithKeygen cliRunStdSMKeygenM cliStepLocalSMKeygenM
  composedExp deliverRM injectRM initiateTapeLen keygenDirLookup keygenDrvGuard
  keygenDriverSomeInstanceWon keygenPubSignedPreKey? liftQueryImplStateT2 liftStateT
  modelPrimsWithKeygen partyAddressName runCliKeygenDriverLogged transmitRM wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (Address CliRun CliSpecDirReadEquiv CliSpecPqxdh CliSpecPqxdhKeygen CliSpecPqxdhKeygenOrExcusedAbort CliSpecPqxdhOrExcusedAbort Cmd DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv OutcomeOrExcusedAbort PksmRejectedAt PqParty PqSessionMatches PqxdhPartyInSpecDomain PublicBundle addressFile baseKeysBytes baseKeysFile bundleDir cliProcessInputs coinsFile encodeDir filesOf fsView identityFile identityKeyPairFile isBaseKeysPath isPublicPath keygenTapeLen lastResortKyberPreKeyFile markKyberUsed maxPlaintextBytes observe oneTimeKyberPreKeyFile oneTimePreKeyFile partyAddress pqInitInputs pqInitModel pqInputs pqKeygenExpectedOutcome pqKeygenInputs pqKeygenInputsFor pqModelRun pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome preKeysNamedBy publicBundleOf registrationIdFile removeOpk sessionFile signedPreKeyFile stdinCapBytes stdioPaths)
open LibsignalBinary.UntrustedSpecs.SignalSession (cliSpecPq_pqModelRun)
open Computational.Proofs.LibsignalCli.Oom.Agree (GoodLog goodLog_append_iff)
open Computational.Proofs.LibsignalCli.Oom.Bias (boolBias_le_add_two_mul_of_boolDist_le)
open Computational.Proofs.LibsignalCli.Oom.Faithful (
  LogM forgetS1 forgetS1_bind forgetS1_get forgetS1_ite forgetS1_lift forgetS1_liftM_prob
  forgetS1_liftStateT forgetS1_map forgetS1_pure forgetS1_run forgetS1_set forgetS2 forgetS2_add
  forgetS2_bind forgetS2_get forgetS2_ite forgetS2_lift forgetS2_liftM_prob
  forgetS2_liftQueryImplStateT2 forgetS2_map forgetS2_pure forgetS2_run forgetS2_set
  forgetS2_simulateQ forgetW forgetW_bind forgetW_ite forgetW_liftM forgetW_map forgetW_pure
)
open Computational.Proofs.LibsignalCli.Oom.Transfer (boolDist_fst_le_prEvent_of_agree)

/-! ## 1. Total `keygen`-extended patched runner -/

/-- Overlay `public/*` file contents from `f₂` onto a canonical model `Outcome`, preserving exit
code, stdout, and all non-`public/*` files verbatim. -/
@[expose] def liftOutcomeWithPublic (f₂ : String → Option (List (BitVec 8))) :
    Outcome → Outcome
  | .aborted => .aborted
  | .exited c out fs₁ =>
      .exited c out (fun p => if isPublicPath p then f₂ p else fs₁ p)

/-- Inputs in the exact 6-clause domain of `CliSpecPqxdh` (`init`, `send`, whisper `recv`,
matching-session pre-key `recv`, other `recv`, and rejected malformed/untyped pre-key `recv`). -/
@[expose] def CliPqxdhSpecInputs (W : PEParams) (i : Inputs) : Prop :=
  ∃ st : PqParty, PqxdhPartyInSpecDomain W st ∧
    ((st.session = none ∧
        ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
          i = pqInitInputs W st b t) ∨
      (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
        m.length < 2 ^ 32 ∧ i = pqSendInputs W st m r) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length < 2 ^ 32 ∧ i = pqRecvInputs W st (wireWhisper :: c) rc) ∨
      (∃ (m : PreKeyMessageFields) (rc : BitVec 256),
        m.inner.length + 2048 < 2 ^ 32 ∧
        (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) ∧
        i = pqRecvInputs W st (wirePrekey :: m.bytes) rc) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧ c.head? ≠ some wirePrekey ∧
        i = pqRecvInputs W st c rc) ∨
      (∃ (body : List (BitVec 8)) (rc : BitVec 256),
        body.length < 2 ^ 32 ∧ PksmRejectedAt st body ∧
        i = pqRecvInputs W st (wirePrekey :: body) rc))

/-- Strict ascending `.toNat` order on all four pre-key lists of a `PqParty`. -/
@[expose] def PqPartySorted (st : PqParty) : Prop :=
  (st.signed.map (·.1.toNat)).Pairwise (· < ·) ∧
  (st.oneTime.map (·.1.toNat)).Pairwise (· < ·) ∧
  (st.kyberOneTime.map (·.1.toNat)).Pairwise (· < ·) ∧
  (st.kyberLastResort.map (·.1.toNat)).Pairwise (· < ·)

/-- `CliPqxdhSpecInputs` restricted to `PqPartySorted` parties (canonical representative per
`FsReadEquiv` class). -/
@[expose] def CliPqxdhSpecInputsSorted (W : PEParams) (i : Inputs) : Prop :=
  ∃ st : PqParty, PqxdhPartyInSpecDomain W st ∧ PqPartySorted st ∧
    ((st.session = none ∧
        ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
          i = pqInitInputs W st b t) ∨
      (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
        m.length < 2 ^ 32 ∧ i = pqSendInputs W st m r) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length < 2 ^ 32 ∧ i = pqRecvInputs W st (wireWhisper :: c) rc) ∨
      (∃ (m : PreKeyMessageFields) (rc : BitVec 256),
        m.inner.length + 2048 < 2 ^ 32 ∧
        (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) ∧
        i = pqRecvInputs W st (wirePrekey :: m.bytes) rc) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧ c.head? ≠ some wirePrekey ∧
        i = pqRecvInputs W st c rc) ∨
      (∃ (body : List (BitVec 8)) (rc : BitVec 256),
        body.length < 2 ^ 32 ∧ PksmRejectedAt st body ∧
        i = pqRecvInputs W st (wirePrekey :: body) rc))

open Classical in
/-- Total pure model runner covering `keygen <P> <n>` (`n ≤ 100`), canonical `CliSpecPqxdh`
inputs, and `InputsFsValid` directories `FsReadEquiv` to a `CliPqxdhSpecInputsSorted` input. -/
@[expose] noncomputable def pqModelRunWithKeygen (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    CliRun := fun i =>
  if hKg : ∃ (P : Party) (n : Nat), n ≤ 100 ∧
      ∃ t : List.Vector (BitVec 8) (keygenTapeLen n), i = pqKeygenInputs P n t then
    let P := Classical.choose hKg
    let h1 := Classical.choose_spec hKg
    let n := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let t := Classical.choose h2.2
    some (pqKeygenExpectedOutcome W P n t)
  else if (pqModelRun X W i).isSome then
    pqModelRun X W i
  else if hDir : ∃ i₁, CliPqxdhSpecInputsSorted W i₁ ∧ InputsFsValid i ∧
      i₁.argv = i.argv ∧ i₁.stdin = i.stdin ∧
      FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
                  (Arm64.Process.initFsState (cliProcessInputs i)) then
    let i₁ := Classical.choose hDir
    (pqModelRun X W i₁).map (liftOutcomeWithPublic (filesOf i.files))
  else
    none

open Classical in
/-- Patched CLI runner replacing every excused abort (`CliKeygenExcusedAbort exc run i`) with
`pqModelRunWithKeygen X W i` and coinciding with `run` everywhere else. -/
@[expose] noncomputable def patchRunWithKeygen (exc : Inputs → Prop) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) : CliRun := fun i =>
  if CliKeygenExcusedAbort exc run i then pqModelRunWithKeygen X W i else run i

/-! ## 2. Total-spec preservation for `patchRunWithKeygen` -/

/-- Off `CliKeygenExcusedAbort exc run`, `patchRunWithKeygen` agrees identically with `run`. -/
theorem patchRunWithKeygen_eq_of_not {exc : Inputs → Prop} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {i : Inputs}
    (hi : ¬ CliKeygenExcusedAbort exc run i) :
    patchRunWithKeygen exc run X W i = run i := by
  simp only [patchRunWithKeygen, hi, ↓reduceIte]

private theorem pqKeygenInputs_inj {P₁ P₂ : Party} {n₁ n₂ : Nat}
    {t₁ : List.Vector (BitVec 8) (keygenTapeLen n₁)} {t₂ : List.Vector (BitVec 8) (keygenTapeLen n₂)}
    (h : pqKeygenInputs P₁ n₁ t₁ = pqKeygenInputs P₂ n₂ t₂) :
    P₁ = P₂ ∧ n₁ = n₂ ∧ t₁.toList = t₂.toList := by
  have hargv := congrArg Inputs.argv h
  have hfiles := congrArg Inputs.files h
  simp only [pqKeygenInputs, pqKeygenInputsFor, Cmd.argv, List.cons.injEq, Prod.mk.injEq] at hargv hfiles
  have hlen := congrArg List.length hfiles.1.2
  rw [t₁.toList_length, t₂.toList_length] at hlen
  refine ⟨by have htxt := hargv.2.1; cases P₁ <;> cases P₂ <;> first | rfl | (exfalso; revert htxt; decide),
    by unfold keygenTapeLen at hlen; omega, hfiles.1.2⟩

private theorem pqModelRunWithKeygen_pqKeygenInputs (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (P : Party) (n : Nat) (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    pqModelRunWithKeygen X W (pqKeygenInputs P n t) = some (pqKeygenExpectedOutcome W P n t) := by
  have hex : ∃ (P' : Party) (n' : Nat), n' ≤ 100 ∧
      ∃ t' : List.Vector (BitVec 8) (keygenTapeLen n'), pqKeygenInputs P n t = pqKeygenInputs P' n' t' := ⟨P,
        n, hn, t, rfl⟩
  unfold pqModelRunWithKeygen
  simp only [hex, ↓reduceDIte]
  obtain ⟨hP, hn', ht⟩ :=
    pqKeygenInputs_inj (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)).2)
  have hEq : ∀ {P₁ P₂ : Party} {n₁ n₂ : Nat} {t₁ : List.Vector (BitVec 8) (keygenTapeLen n₁)}
      {t₂ : List.Vector (BitVec 8) (keygenTapeLen n₂)}, P₁ = P₂ → n₁ = n₂ → t₁.toList = t₂.toList →
      pqKeygenExpectedOutcome W P₂ n₂ t₂ = pqKeygenExpectedOutcome W P₁ n₁ t₁ := fun hP hn ht => by
    subst hP hn
    rw [List.Vector.eq _ _ ht]
  exact congrArg some (hEq hP hn' ht)

/-- `patchRunWithKeygen` satisfies total `CliSpecPqxdhKeygen`. -/
theorem cliSpecPqxdhKeygen_patchRunWithKeygen {exc : Inputs → Prop} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hKg : CliSpecPqxdhKeygenOrExcusedAbort exc run W) :
    CliSpecPqxdhKeygen (patchRunWithKeygen exc run X W) W := fun P n hn t => by
  unfold patchRunWithKeygen
  by_cases hc : CliKeygenExcusedAbort exc run (pqKeygenInputs P n t)
  · simp only [hc, ↓reduceIte]
    exact pqModelRunWithKeygen_pqKeygenInputs X W P n hn t
  · simp only [hc, ↓reduceIte]
    rcases hKg P n hn t with ⟨_, hrun, rfl⟩ | ⟨hnone, hexc⟩
    · exact hrun
    · exact False.elim (hc ⟨hexc, Or.inl hnone⟩)

private theorem pqModelRunWithKeygen_of_pqModelRun {X : UnreachedPqxdhPrimitives} {W : PEParams}
    {i : Inputs} {e : Outcome} (hNotKg : i.argv.head? ≠ some "keygen") (hm : pqModelRun X W i = some e) :
    pqModelRunWithKeygen X W i = some e := by
  have hnoKg : ¬ ∃ (P : Party) (n : Nat), n ≤ 100 ∧
      ∃ t : List.Vector (BitVec 8) (keygenTapeLen n), i = pqKeygenInputs P n t := by
        rintro ⟨_, _, _, _, rfl⟩
        exact hNotKg rfl
  unfold pqModelRunWithKeygen
  simp only [hnoKg, ↓reduceDIte, hm, Option.isSome_some, ↓reduceIte]

private theorem patchRunWithKeygen_apply_of_outcomeUpTo {exc5 exc : Inputs → Prop} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {i : Inputs} {e : Outcome}
    (hImp : ∀ j, exc5 j → exc j) (hNotKg : i.argv.head? ≠ some "keygen")
    (hu : OutcomeOrExcusedAbort exc5 run i (· = e)) (hm : pqModelRun X W i = some e) :
    patchRunWithKeygen exc run X W i = some e := by
  unfold patchRunWithKeygen
  by_cases hc : CliKeygenExcusedAbort exc run i
  · simp only [hc, ↓reduceIte]
    exact pqModelRunWithKeygen_of_pqModelRun hNotKg hm
  · simp only [hc, ↓reduceIte]
    rcases hu with ⟨_, hrun, rfl⟩ | ⟨hab, hexc5⟩
    · exact hrun
    · exact False.elim (hc ⟨hImp i hexc5, Or.inl hab⟩)

/-- `patchRunWithKeygen` satisfies total `CliSpecPqxdh` whenever `exc` dominates `exc5`. -/
theorem cliSpecPq_patchRunWithKeygen {exc5 exc : Inputs → Prop} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hImp : ∀ i, exc5 i → exc i) (hSpec : CliSpecPqxdhOrExcusedAbort exc5 run X W) :
    CliSpecPqxdh (patchRunWithKeygen exc run X W) X W := by
  intro st hwf
  obtain ⟨hInit, hSend, hWhisper, hPrekey, hOther, hPksmReject⟩ := hSpec st hwf
  obtain ⟨mInit, mSend, mWhisper, mPrekey, mOther, mPksmReject⟩ := cliSpecPq_pqModelRun X W st hwf
  refine ⟨fun b t hsess =>
    patchRunWithKeygen_apply_of_outcomeUpTo hImp (by simp [pqInitInputs, pqInputs, Cmd.argv]) (hInit b t hsess)
    (mInit b t hsess),
    fun m r hm => ?_, fun c rc hc => ?_, fun m rc hm hmatch => ?_, fun c rc hc hnw hnp => ?_,
    fun body rc hbody hrej => ?_⟩
  · have hp := patchRunWithKeygen_apply_of_outcomeUpTo hImp (by simp [pqSendInputs, pqInputs, Cmd.argv])
      (hSend m r hm) (by rw [mSend m r hm]; split_ifs <;> rfl)
    rw [hp]
    split_ifs <;> rfl
  · have hp := patchRunWithKeygen_apply_of_outcomeUpTo hImp (by simp [pqRecvInputs, pqInputs, Cmd.argv])
      (hWhisper c rc hc) (by rw [mWhisper c rc hc]; split_ifs <;> rfl)
    rw [hp]
    split_ifs <;> rfl
  · have hp := patchRunWithKeygen_apply_of_outcomeUpTo hImp (by simp [pqRecvInputs, pqInputs, Cmd.argv])
      (hPrekey m rc hm hmatch) (by rw [mPrekey m rc hm hmatch]; split_ifs <;> rfl)
    rw [hp]
    split_ifs <;> rfl
  · have hp := patchRunWithKeygen_apply_of_outcomeUpTo hImp (by simp [pqRecvInputs, pqInputs, Cmd.argv])
      (hOther c rc hc hnw hnp) (by rw [mOther c rc hc hnw hnp]; split_ifs <;> rfl)
    rw [hp]
    split_ifs <;> rfl
  · have hp := patchRunWithKeygen_apply_of_outcomeUpTo hImp (by simp [pqRecvInputs, pqInputs, Cmd.argv])
      (hPksmReject body rc hbody hrej) (by rw [mPksmReject body rc hbody hrej]; split_ifs <;> rfl)
    rw [hp]
    split_ifs <;> rfl

/-! ### Helpers for `FsReadEquiv` preservation (`cliSpecDirReadEquiv_patchRunWithKeygen`) -/

private def insertById {α : Type} (x : BitVec 32 × α) : List (BitVec 32 × α) → List (BitVec 32 × α)
  | [] => [x]
  | y :: ys => if x.1.toNat ≤ y.1.toNat then x :: y :: ys else y :: insertById x ys

private def sortById {α : Type} : List (BitVec 32 × α) → List (BitVec 32 × α)
  | [] => []
  | x :: xs => insertById x (sortById xs)

private theorem insertById_perm {α : Type} (x : BitVec 32 × α) : ∀ l : List (BitVec 32 × α),
    (insertById x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys =>
    by dsimp only [insertById]; split_ifs <;>
      [exact .refl _; exact ((insertById_perm x ys).cons y).trans (.swap x y ys)]

private theorem sortById_perm {α : Type} : ∀ l : List (BitVec 32 × α), (sortById l).Perm l
  | [] => .refl _
  | x :: xs => (insertById_perm x (sortById xs)).trans ((sortById_perm xs).cons x)

private theorem insertById_pairwise_lt {α : Type} (x : BitVec 32 × α) :
    ∀ l : List (BitVec 32 × α), (l.map (·.1.toNat)).Pairwise (· < ·) → x.1.toNat ∉ l.map (·.1.toNat) →
      ((insertById x l).map (·.1.toNat)).Pairwise (· < ·)
  | [], _, _ => by simp [insertById]
  | y :: ys, hpw, hnot => by
      simp only [List.map_cons, List.mem_cons, not_or, List.pairwise_cons] at hnot hpw
      dsimp only [insertById]
      split_ifs with hle
      · simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
        exact ⟨fun z hz => hz.elim (fun h => h ▸ by omega) (fun hz => Nat.lt_trans (by omega) (hpw.1 z hz)),
          hpw.1, hpw.2⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun z hz => ?_, insertById_pairwise_lt x ys hpw.2 hnot.2⟩
        rcases List.mem_cons.mp (((insertById_perm x ys).map (·.1.toNat)).subset hz) with rfl | hz'
        · dsimp only at hle ⊢
          omega
        · exact hpw.1 z hz'

private theorem sortById_pairwise_lt {α : Type} :
    ∀ l : List (BitVec 32 × α), (l.map (·.1)).Nodup → ((sortById l).map (·.1.toNat)).Pairwise (· < ·)
  | [], _ => by simp [sortById]
  | x :: xs, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      refine insertById_pairwise_lt _ _ (sortById_pairwise_lt xs hnd.2) fun hmem => ?_
      rcases List.mem_map.mp (((sortById_perm xs).map (·.1.toNat)).subset hmem) with ⟨y, hy, hyeq⟩
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, BitVec.eq_of_toNat_eq hyeq⟩)

private theorem list_lookup_perm {α β : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List (α × β)}
    (hp : l₁.Perm l₂) (hnd : (l₁.map Prod.fst).Nodup) (k : α) : List.lookup k l₁ = List.lookup k l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
      rcases x with ⟨xk, xv⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.lookup]
      split <;> [rfl; exact ih hnd.2]
  | swap x y l =>
      rcases x with ⟨xk, xv⟩
      rcases y with ⟨yk, yv⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      simp only [List.lookup]
      by_cases h1 : (k == yk) = true
      · have hk := beq_iff_eq.mp h1
        subst hk
        simp [beq_eq_false_iff_ne.mpr hnd.1.1]
      · simp [Bool.eq_false_iff.mpr h1]
  | trans hp₁ _ ih₁ ih₂ => exact (ih₁ hnd).trans (ih₂ ((hp₁.map Prod.fst).nodup_iff.mp hnd))

private theorem lookup_eq_none_of_gt {α : Type} (k : BitVec 32) :
    ∀ l : List (BitVec 32 × α), (∀ y ∈ l.map (·.1.toNat), k.toNat < y) → List.lookup k l = none
  | [], _ => rfl
  | (xk, xv) :: xs, h => by
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h
      have hne : (k == xk) = false := beq_eq_false_iff_ne.mpr fun heq => by
        subst heq
        omega
      simp only [List.lookup, hne]
      exact lookup_eq_none_of_gt k xs h.2

private theorem pairwise_lt_list_eq_of_lookup_eq {α : Type} {l₁ l₂ : List (BitVec 32 × α)}
    (hp₁ : (l₁.map (·.1.toNat)).Pairwise (· < ·)) (hp₂ : (l₂.map (·.1.toNat)).Pairwise (· < ·))
    (hlk : ∀ k : BitVec 32, List.lookup k l₁ = List.lookup k l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons x₂ _ => have h := hlk x₂.1; simp [List.lookup] at h
  | cons x₁ t₁ ih =>
      rcases x₁ with ⟨k₁, v₁⟩
      cases l₂ with
      | nil =>
        have h := hlk k₁
        simp [List.lookup] at h
      | cons x₂ t₂ =>
          rcases x₂ with ⟨k₂, v₂⟩
          simp only [List.map_cons, List.pairwise_cons] at hp₁ hp₂
          have hgt_abs : ∀ {a b : BitVec 32} {va vb : α} {ta tb : List (BitVec 32 × α)},
              a.toNat < b.toNat → (∀ y ∈ tb.map (·.1.toNat), b.toNat < y) →
              List.lookup a ((a, va) :: ta) ≠ List.lookup a ((b, vb) :: tb) := fun {a b _ vb _ tb} hlt hpw h => by
            rw [lookup_eq_none_of_gt a ((b,
              vb) :: tb)
              (by simp only [List.map_cons, List.mem_cons]; rintro y (rfl | hy); exact hlt; exact Nat.lt_trans hlt (hpw y hy))] at h
            simp [List.lookup] at h
          by_cases hlt : k₁.toNat < k₂.toNat
          · exact absurd (hlk k₁) (hgt_abs hlt hp₂.1)
          · by_cases hgt : k₂.toNat < k₁.toNat
            · exact absurd (hlk k₂).symm (hgt_abs hgt hp₁.1)
            · have hk : k₁ = k₂ := BitVec.eq_of_toNat_eq (by omega)
              subst hk
              have hv : v₁ = v₂ := by
                have h := hlk k₁
                simpa [List.lookup] using h
              subst hv
              congr 1
              apply ih hp₁.2 hp₂.2
              intro k
              by_cases hkeq : k = k₁
              · subst hkeq
                rw [lookup_eq_none_of_gt _ _ hp₁.1, lookup_eq_none_of_gt _ _ hp₂.1]
              · have h := hlk k
                simpa only [List.lookup, beq_eq_false_iff_ne.mpr hkeq] using h

private def addFileEntry (fs : Arm64.FsState) (e : String × List (BitVec 8)) : Arm64.FsState :=
  let withAnc := ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs
  withAnc.setFile e.1 (some (.file e.2))

private def initDirsFs (dirs : List String) : Arm64.FsState :=
  dirs.foldl (fun fs d => (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs) ({} : Arm64.FsState)

private theorem initFsState_cliProcessInputs_entries (i : Inputs) :
    (Arm64.Process.initFsState (cliProcessInputs i)).entries =
      (i.files.foldl addFileEntry (initDirsFs i.dirs)).entries := rfl

private theorem initFsState_files_only_entries (files : List (String × List (BitVec 8))) :
    (Arm64.Process.initFsState { files := files }).entries = (files.foldl addFileEntry ({} : Arm64.FsState)).entries :=
      rfl

private def fileBytesOfEntry : Option Arm64.FsEntry → Option (List (BitVec 8))
  | some (.file bs) => some bs | _ => none

private theorem foldl_setEntry_entries (prefs : List Arm64.FsPath) (v : Option Arm64.FsEntry)
    (fs : Arm64.FsState) (q : Arm64.FsPath) :
    (prefs.foldl (fun acc pref => acc.setEntry pref v) fs).entries q = if q ∈ prefs then v else fs.entries q := by
  induction prefs generalizing fs with
  | nil => simp
  | cons p ps ih =>
      rw [List.foldl_cons, ih]
      by_cases hps : q ∈ ps
      · simp [hps]
      · simp only [hps, ↓reduceIte, List.mem_cons, or_false, Arm64.FsState.setEntry, beq_iff_eq]

private theorem addFileEntry_entries (fs : Arm64.FsState) (e : String × List (BitVec 8)) (q : Arm64.FsPath) :
    (addFileEntry fs e).entries q =
      if q = Arm64.normalizePath e.1 then some (.file e.2)
      else if q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast then some .dir
      else fs.entries q := by
  dsimp only [addFileEntry, Arm64.FsState.setFile]
  change (if (q == Arm64.normalizePath e.1) = true then some (.file e.2)
    else (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e.1)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q) = _
  by_cases hq : q = Arm64.normalizePath e.1
  · simp only [hq, beq_self_eq_true, ↓reduceIte]
  · simp only [beq_eq_false_iff_ne.mpr hq, Bool.false_eq_true, hq, ↓reduceIte]
    exact foldl_setEntry_entries _ (some .dir) fs q

private theorem foldl_addFileEntry_fileBytes (files : List (String × List (BitVec 8))) (fs₁ fs₂ : Arm64.FsState)
    (h : ∀ q, fileBytesOfEntry (fs₁.entries q) = fileBytesOfEntry (fs₂.entries q)) :
    ∀ q, fileBytesOfEntry ((files.foldl addFileEntry fs₁).entries q) =
         fileBytesOfEntry ((files.foldl addFileEntry fs₂).entries q) := by
  induction files generalizing fs₁ fs₂ with
  | nil => exact h
  | cons e tl ih =>
      intro q
      apply ih
      intro r
      rw [addFileEntry_entries, addFileEntry_entries]
      split_ifs <;> first | rfl | exact h r

private theorem emptyFsState_fileBytes (q : Arm64.FsPath) : fileBytesOfEntry (({} : Arm64.FsState).entries q) =
    none := by
  change fileBytesOfEntry (if q.isEmpty then some .dir else none) = none
  split_ifs <;> rfl

private theorem initDirsFs_fileBytes (dirs : List String) (q : Arm64.FsPath) :
    fileBytesOfEntry ((initDirsFs dirs).entries q) = none := by
  have hgen : ∀ (ds : List String) (fs : Arm64.FsState), (∀ r, fileBytesOfEntry (fs.entries r) = none) →
      ∀ r, fileBytesOfEntry ((ds.foldl (fun fs d => (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs) fs).entries r) = none := fun ds => by
    induction ds with
    | nil => exact fun _ h => h
    | cons d tl ih =>
        intro fs hfs
        apply ih
        intro r
        rw [foldl_setEntry_entries]
        split_ifs <;> [rfl; exact hfs r]
  exact hgen dirs {} emptyFsState_fileBytes q

private theorem fsView_initFsState_cliProcessInputs (i : Inputs) :
    fsView (Arm64.Process.initFsState (cliProcessInputs i)) = filesOf i.files := by
  funext p
  unfold filesOf fsView
  split_ifs
  · rfl
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
  cases (Arm64.normalizePath p).isEmpty
  swap
  · rfl
  change fileBytesOfEntry ((Arm64.Process.initFsState (cliProcessInputs i)).entries _) =
    fileBytesOfEntry ((Arm64.Process.initFsState { files := i.files }).entries _)
  rw [initFsState_cliProcessInputs_entries, initFsState_files_only_entries]
  exact foldl_addFileEntry_fileBytes i.files (initDirsFs i.dirs) {} (fun q =>
    (initDirsFs_fileBytes i.dirs q).trans (emptyFsState_fileBytes q).symm) _

private theorem foldl_addFileEntry_entries_congr (files : List (String × List (BitVec 8)))
    {fs₁ fs₂ : Arm64.FsState} (h : fs₁.entries = fs₂.entries) :
    (files.foldl addFileEntry fs₁).entries = (files.foldl addFileEntry fs₂).entries := by
  induction files generalizing fs₁ fs₂ with
  | nil => exact h
  | cons _ _ ih => exact ih (funext fun q => by rw [addFileEntry_entries, addFileEntry_entries, h])

private theorem addFileEntry_entries_comm (fs : Arm64.FsState) (e₁ e₂ : String × List (BitVec 8))
    (hne : Arm64.normalizePath e₁.1 ≠ Arm64.normalizePath e₂.1)
    (h12 : Arm64.normalizePath e₁.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e₂.1)).dropLast)
    (h21 : Arm64.normalizePath e₂.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e₁.1)).dropLast) :
    (addFileEntry (addFileEntry fs e₁) e₂).entries = (addFileEntry (addFileEntry fs e₂) e₁).entries := by
  funext q
  simp only [addFileEntry_entries]
  by_cases hq1 : q = Arm64.normalizePath e₁.1
  · subst hq1
    simp only [↓reduceIte, hne, h12]
  · by_cases hq2 : q = Arm64.normalizePath e₂.1
    · subst hq2
      simp only [↓reduceIte, hq1, h21]
    · simp only [hq1, hq2, ↓reduceIte]
      split_ifs <;> rfl

private def DisjointFiles (l : List (String × List (BitVec 8))) : Prop :=
  (∀ e ∈ l, (Arm64.normalizePath e.1).isEmpty = false ∧ Arm64.normalizePath e.1 ∉ stdioPaths.map Arm64.normalizePath) ∧
  (l.map fun e => Arm64.normalizePath e.1).Nodup ∧
  (∀ e₁ ∈ l, ∀ e₂ ∈ l, Arm64.normalizePath e₁.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath e₂.1)).dropLast)

private theorem DisjointFiles.perm {l₁ l₂ : List (String × List (BitVec 8))}
    (hp : l₁.Perm l₂) (hd : DisjointFiles l₁) : DisjointFiles l₂ :=
  ⟨fun e he => hd.1 e (hp.symm.subset he), (hp.map _).nodup_iff.mp hd.2.1,
   fun e₁ h₁ e₂ h₂ => hd.2.2 e₁ (hp.symm.subset h₁) e₂ (hp.symm.subset h₂)⟩

private theorem DisjointFiles.of_cons {e : String × List (BitVec 8)} {l : List (String × List (BitVec 8))}
    (hd : DisjointFiles (e :: l)) : DisjointFiles l :=
  ⟨fun x hx => hd.1 x (List.mem_cons_of_mem e hx), (List.nodup_cons.mp hd.2.1).2,
   fun e₁ h₁ e₂ h₂ => hd.2.2 e₁ (List.mem_cons_of_mem e h₁) e₂ (List.mem_cons_of_mem e h₂)⟩

private theorem foldl_addFileEntry_entries_perm {l₁ l₂ : List (String × List (BitVec 8))}
    (hp : l₁.Perm l₂) (hd : DisjointFiles l₁) (fs : Arm64.FsState) :
    (l₁.foldl addFileEntry fs).entries = (l₂.foldl addFileEntry fs).entries := by
  induction hp generalizing fs with
  | nil => rfl
  | cons e _ ih => exact ih hd.of_cons (addFileEntry fs e)
  | swap x y _ =>
      simp only [List.foldl_cons]
      apply foldl_addFileEntry_entries_congr
      exact addFileEntry_entries_comm fs y x (fun h => (List.nodup_cons.mp hd.2.1).1 (by simp [h]))
        (hd.2.2 y List.mem_cons_self x (List.mem_cons_of_mem y List.mem_cons_self))
        (hd.2.2 x (List.mem_cons_of_mem y List.mem_cons_self) y List.mem_cons_self)
  | trans hp₁ _ ih₁ ih₂ => exact (ih₁ hd fs).trans (ih₂ (hd.perm hp₁) fs)

private theorem foldl_addFileEntry_entries_mem {l : List (String × List (BitVec 8))}
    (hd : DisjointFiles l) {p : String} {bs : List (BitVec 8)} (hmem : (p, bs) ∈ l) (fs : Arm64.FsState) :
    (l.foldl addFileEntry fs).entries (Arm64.normalizePath p) = some (.file bs) := by
  induction l generalizing fs with
  | nil => cases hmem
  | cons e tl ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hnd := List.nodup_cons.mp hd.2.1
        have hpres : ∀ (rest : List (String × List (BitVec 8))) (acc : Arm64.FsState),
            (∀ x ∈ rest, Arm64.normalizePath p ≠ Arm64.normalizePath x.1 ∧
              Arm64.normalizePath p ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath x.1)).dropLast) →
            (rest.foldl addFileEntry acc).entries (Arm64.normalizePath p) = acc.entries (Arm64.normalizePath p) :=
              fun rest => by
          induction rest with
          | nil => exact fun _ _ => rfl
          | cons x _ ihx =>
              intro acc hx
              rw [List.foldl_cons, ihx _ (fun z hz => hx z (List.mem_cons_of_mem x hz)), addFileEntry_entries]
              have h1 := hx x List.mem_cons_self
              simp only [h1.1, h1.2, ↓reduceIte]
        rw [hpres tl _ (fun x hx => ⟨fun heq => hnd.1 (List.mem_map.mpr ⟨x, hx, heq.symm⟩),
          hd.2.2 (p, bs) List.mem_cons_self x (List.mem_cons_of_mem _ hx)⟩), addFileEntry_entries]; simp
      · exact ih hd.of_cons htl (addFileEntry fs e)

private theorem filesOf_disjoint_mem {l : List (String × List (BitVec 8))}
    (hd : DisjointFiles l) {p : String} {bs : List (BitVec 8)} (hmem : (p, bs) ∈ l) : filesOf l p = some bs := by
  have hp := hd.1 (p, bs) hmem
  unfold filesOf fsView
  simp only [hp.2, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry, hp.1, Bool.false_eq_true]
  rw [initFsState_files_only_entries, foldl_addFileEntry_entries_mem hd hmem]

private theorem filesOf_not_mem {l : List (String × List (BitVec 8))} {p : String}
    (hne : ∀ e ∈ l, Arm64.normalizePath p ≠ Arm64.normalizePath e.1) : filesOf l p = none := by
  unfold filesOf fsView
  split_ifs
  · rfl
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
  cases (Arm64.normalizePath p).isEmpty
  swap
  · rfl
  change fileBytesOfEntry ((Arm64.Process.initFsState { files := l }).entries _) = none
  rw [initFsState_files_only_entries]
  have hgen : ∀ (rest : List (String × List (BitVec 8))) (fs : Arm64.FsState),
      fileBytesOfEntry (fs.entries (Arm64.normalizePath p)) = none →
      (∀ e ∈ rest, Arm64.normalizePath p ≠ Arm64.normalizePath e.1) →
      fileBytesOfEntry ((rest.foldl addFileEntry fs).entries (Arm64.normalizePath p)) = none := fun rest => by
    induction rest with
    | nil => exact fun _ h _ => h
    | cons e _ ih =>
        intro fs hfs hne'
        rw [List.foldl_cons]
        apply ih _ _ (fun x hx => hne' x (List.mem_cons_of_mem e hx))
        rw [addFileEntry_entries]
        simp only [hne' e List.mem_cons_self, ↓reduceIte]
        split_ifs <;> first | rfl | exact hfs
  exact hgen l {} (emptyFsState_fileBytes _) hne

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: cs) = AsmCore.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold AsmCore.splitSlash.go
  split
  · contradiction
  · rename_i _ heq
    injection heq with hc' _
    exact absurd hc' hc
  · rename_i _ _ _ heq
    injection heq with h1 h2
    subst h1 h2
    rfl

private theorem splitSlash_go_prefix (cur pref rest : List Char) (h : ∀ c ∈ pref, c ≠ '/') :
    AsmCore.splitSlash.go cur (pref ++ rest) = AsmCore.splitSlash.go (pref.reverse ++ cur) rest := by
  induction pref generalizing cur with
  | nil => rfl
  | cons c _ ih =>
      rw [List.cons_append, splitSlash_go_cons_ne cur _ (h c List.mem_cons_self),
        ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
      simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_no_slash (cur cs : List Char) (h : ∀ c ∈ cs, c ≠ '/') :
    AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [AsmCore.splitSlash.go]
  | cons c _ ih =>
      rw [splitSlash_go_cons_ne cur _ (h c List.mem_cons_self),
        ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
      simp [List.reverse_cons, List.append_assoc]

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private theorem bv32_toString_inj {a b : BitVec 32} (h : toString a.toNat = toString b.toNat) : a = b :=
  BitVec.eq_of_toNat_eq (toString_nat_inj h)

private theorem toString_nat_chars (a : Nat) :
    (∀ c ∈ (toString a).toList, c.isDigit = true) ∧ (∀ c ∈ (toString a).toList, c ≠ '/') ∧
    (toString a).isEmpty = false ∧ toString a ≠ "." := by
  have hl : (toString a).toList = Nat.toDigits 10 a := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  refine ⟨hdig, fun c hc heq => absurd (heq ▸ hdig c hc) (by decide), ?_,
    fun heq => absurd (hdig '.' (by rw [heq]; decide)) (by decide)⟩
  cases h : (toString a).isEmpty
  · rfl
  rw [String.isEmpty_iff] at h
  exact absurd (congrArg String.toList h) (hl ▸ Nat.toDigits_ne_nil)

private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  simp [show "1".toList = ['1'] by decide, Nat.digitChar_eq_one.mpr rfl]

private theorem toString_baseKeys_chars (a : Nat) :
    (∀ c ∈ (toString a ++ ".base-keys").toList, c ≠ '/') ∧ (toString a ++ ".base-keys").isEmpty = false ∧
    (toString a ++ ".base-keys") ≠ "." := by
  have h10 : ".base-keys".toList.length = 10 := by decide
  refine ⟨fun c hc =>
    (List.mem_append.mp (String.toList_append ▸ hc)).elim ((toString_nat_chars a).2.1 c) (fun hc' heq =>
    absurd (heq ▸ hc') (by decide)),
    Bool.eq_false_iff.mpr fun h => by
      have hlen := congrArg List.length (congrArg String.toList (String.isEmpty_iff.mp h))
      simp only [String.toList_append, List.length_append, String.toList_empty, List.length_nil] at hlen
      omega,
    fun h => by
      have hlen := congrArg (fun s => s.toList.length) h
      rw [String.toList_append, List.length_append] at hlen; have h1 : ".".toList.length = 1 := (by decide); omega⟩

private theorem toString_ne_toString_baseKeys (a b : Nat) : toString a ≠ toString b ++ ".base-keys" := fun h =>
  absurd ((toString_nat_chars a).1 '.' (by rw [h, String.toList_append, List.mem_append]; right; decide)) (by decide)

private theorem toString_baseKeys_inj {a b : BitVec 32} (h : toString a.toNat ++ ".base-keys" = toString b.toNat ++
    ".base-keys") : a = b :=
  bv32_toString_inj (String.ext (List.append_cancel_right
    (by simpa only [String.toList_append] using congrArg String.toList h)))

private theorem normalizePath_dir_seg (dir seg : String)
    (hd1 : ∀ c ∈ dir.toList, c ≠ '/') (hd2 : (!dir.isEmpty && dir != ".") = true)
    (hs1 : ∀ c ∈ seg.toList, c ≠ '/') (hs2 : (!seg.isEmpty && seg != ".") = true) :
    Arm64.normalizePath ((dir ++ "/") ++ seg) = [dir, seg] := by
  have hgo : Arm64.splitSlash ((dir ++ "/") ++ seg) = [dir, seg] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append,
      show "/".toList = ['/'] by decide, List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] dir.toList _ hd1, show ∀ cur cs,
      AsmCore.splitSlash.go cur ('/' :: cs) = String.ofList cur.reverse :: AsmCore.splitSlash.go [] cs from fun _ _ => rfl,
      splitSlash_go_no_slash [] seg.toList hs1]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse, String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  simp only [List.filter_cons, List.filter_nil, hd2, hs2, ↓reduceIte]

private theorem normalizePath_dir_nat (dir : String) (hd1 : ∀ c ∈ dir.toList,
    c ≠ '/') (hd2 : (!dir.isEmpty && dir != ".") = true) (k : BitVec 32) :
    Arm64.normalizePath ((dir ++ "/") ++ toString k.toNat) = [dir, toString k.toNat] := by
  obtain ⟨_, h1, h2, h3⟩ := toString_nat_chars k.toNat
  exact normalizePath_dir_seg dir (toString k.toNat) hd1 hd2 h1
    (by simp only [h2, bne_iff_ne.mpr h3, Bool.not_false, Bool.and_self])

private theorem normalizePath_signed (k : BitVec 32) : Arm64.normalizePath (signedPreKeyFile k) = ["signed-pre-keys",
    toString k.toNat] :=
  normalizePath_dir_nat "signed-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) k
private theorem normalizePath_oneTime (k : BitVec 32) : Arm64.normalizePath (oneTimePreKeyFile k) =
    ["one-time-pre-keys", toString k.toNat] :=
  normalizePath_dir_nat "one-time-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) k
private theorem normalizePath_kyberOneTime (k : BitVec 32) : Arm64.normalizePath (oneTimeKyberPreKeyFile k) =
    ["one-time-kyber-pre-keys", toString k.toNat] :=
  normalizePath_dir_nat "one-time-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) k
private theorem normalizePath_lastResort (k : BitVec 32) : Arm64.normalizePath (lastResortKyberPreKeyFile k) =
    ["last-resort-kyber-pre-keys", toString k.toNat] :=
  normalizePath_dir_nat "last-resort-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) k

private theorem normalizePath_baseKeys (k : BitVec 32) :
    Arm64.normalizePath (baseKeysFile k) = ["last-resort-kyber-pre-keys", toString k.toNat ++ ".base-keys"] := by
  obtain ⟨h1, h2, h3⟩ := toString_baseKeys_chars k.toNat
  have h := normalizePath_dir_seg "last-resort-kyber-pre-keys" (toString k.toNat ++
    ".base-keys") (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) h1
    (by simp only [h2, bne_iff_ne.mpr h3, Bool.not_false, Bool.and_self])
  have hstr : ("last-resort-kyber-pre-keys" ++ "/") ++ (toString k.toNat ++ ".base-keys") = baseKeysFile k := by
    unfold baseKeysFile
    rw [show "last-resort-kyber-pre-keys" ++ "/" = "last-resort-kyber-pre-keys/" by decide, String.append_assoc]
  rwa [hstr] at h

private theorem normalizePath_address : Arm64.normalizePath addressFile = ["address"] := by decide
private theorem normalizePath_idkp : Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] := by
  decide
private theorem normalizePath_regId : Arm64.normalizePath registrationIdFile = ["registration-id"] := by
  decide
private theorem normalizePath_coins : Arm64.normalizePath coinsFile = ["coins"] := by decide
private theorem normalizePath_identity (P : Party) : Arm64.normalizePath (identityFile (partyAddressName P)) =
    ["identities", partyAddressName P] := by
  cases P <;> decide
private theorem normalizePath_session (P : Party) : Arm64.normalizePath (sessionFile (partyAddress P)) = ["sessions",
    (partyAddress P).text] := by
  unfold sessionFile Address.text partyAddress
  dsimp only
  rw [toString_one]
  cases P <;> decide
private theorem normalizePath_bundle_id : Arm64.normalizePath (bundleDir ++ "/identity-key") = ["bundle",
    "identity-key"] := by
  decide
private theorem normalizePath_bundle_reg : Arm64.normalizePath (bundleDir ++ "/registration-id") = ["bundle",
    "registration-id"] := by
  decide
private theorem normalizePath_bundle_spk : Arm64.normalizePath (bundleDir ++ "/signed-pre-key") = ["bundle",
    "signed-pre-key"] := by
  decide
private theorem normalizePath_bundle_kpk : Arm64.normalizePath (bundleDir ++ "/kyber-pre-key") = ["bundle",
    "kyber-pre-key"] := by
  decide
private theorem normalizePath_bundle_opk : Arm64.normalizePath (bundleDir ++ "/one-time-pre-key") = ["bundle",
    "one-time-pre-key"] := by
  decide
private theorem normalizePath_stdio : stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"],
    ["<stderr>"]] := by
  decide

private def pqRootNames : List String := ["address", "identity-key-pair", "registration-id", "coins"]
private def pqDirNames : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys",
    "last-resort-kyber-pre-keys", "bundle"]
private def IsPqPath (p : String) : Prop :=
  (∃ r ∈ pqRootNames, Arm64.normalizePath p = [r]) ∨ (∃ d ∈ pqDirNames, ∃ s, Arm64.normalizePath p = [d, s])

private theorem isPqPath_props {p : String} (hp : IsPqPath p) :
    (Arm64.normalizePath p).isEmpty = false ∧ Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath ∧
      isPublicPath p = false := by
  rw [normalizePath_stdio]
  unfold isPublicPath
  rcases hp with ⟨r, hr, hnorm⟩ | ⟨d, hd, _, hnorm⟩
  · rw [hnorm]
    simp only [pqRootNames, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide, rfl⟩
  · rw [hnorm]
    simp only [pqDirNames, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp, rfl⟩

private theorem isPqPath_not_anc {p₁ p₂ : String} (h₁ : IsPqPath p₁) (h₂ : IsPqPath p₂) :
    Arm64.normalizePath p₁ ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p₂)).dropLast := by
  rcases h₂ with ⟨_, _, hn₂⟩ | ⟨d₂, hd₂, _, hn₂⟩
  · rw [hn₂]
    simp [Arm64.FsPath.nonEmptyPrefixes]
  · rw [hn₂]
    change Arm64.normalizePath p₁ ∉ [[d₂]]
    rw [List.mem_singleton]
    rcases h₁ with ⟨r₁, hr₁, hn₁⟩ | ⟨_, _, _, hn₁⟩
    · rw [hn₁]
      simp only [pqRootNames, pqDirNames, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hd₂
      rcases hr₁ with rfl | rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [hn₁]
      simp

private theorem disjointFiles_of_isPqPath {l : List (String × List (BitVec 8))}
    (hp : ∀ e ∈ l, IsPqPath e.1) (hnd : (l.map fun e => Arm64.normalizePath e.1).Nodup) : DisjointFiles l :=
  ⟨fun e he => ⟨(isPqPath_props (hp e he)).1, (isPqPath_props (hp e he)).2.1⟩, hnd,
   fun e₁ h₁ e₂ h₂ => isPqPath_not_anc (hp e₁ h₁) (hp e₂ h₂)⟩

private theorem not_isPublicPath_mem_ne {l : List (String × List (BitVec 8))}
    (hp : ∀ e ∈ l, IsPqPath e.1) {p : String} (hpub : isPublicPath p = true) :
    ∀ e ∈ l, Arm64.normalizePath p ≠ Arm64.normalizePath e.1 := fun e he heq => by
  have h1 : isPublicPath e.1 = true := by
    unfold isPublicPath at hpub ⊢
    rwa [← heq]
  have h2 := (isPqPath_props (hp e he)).2.2
  rw [h1] at h2
  cases h2

private theorem encodeDir_isPqPath (W : PEParams) (st : PqParty) : ∀ e ∈ encodeDir W st, IsPqPath e.1 := by
  intro e he
  unfold encodeDir at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (((((((rfl | rfl | rfl) | hpeer) | hsess) | hsig) | hot) | hkot) | hklr)
  · exact Or.inl ⟨"address", by simp [pqRootNames], normalizePath_address⟩
  · exact Or.inl ⟨"identity-key-pair", by simp [pqRootNames], normalizePath_idkp⟩
  · exact Or.inl ⟨"registration-id", by simp [pqRootNames], normalizePath_regId⟩
  · cases hp : st.peerId <;> simp [hp] at hpeer
    subst hpeer
    exact Or.inr ⟨"identities", by simp [pqDirNames], _, normalizePath_identity _⟩
  · cases hs : st.session <;> simp [hs] at hsess
    subst hsess
    exact Or.inr ⟨"sessions", by simp [pqDirNames], _, normalizePath_session _⟩
  · rcases List.mem_map.mp hsig with ⟨⟨k, _⟩, _, rfl⟩
    exact Or.inr ⟨"signed-pre-keys", by simp [pqDirNames], _, normalizePath_signed k⟩
  · rcases List.mem_map.mp hot with ⟨⟨k, _⟩, _, rfl⟩
    exact Or.inr ⟨"one-time-pre-keys", by simp [pqDirNames], _, normalizePath_oneTime k⟩
  · rcases List.mem_map.mp hkot with ⟨⟨k, _⟩, _, rfl⟩
    exact Or.inr ⟨"one-time-kyber-pre-keys", by simp [pqDirNames], _, normalizePath_kyberOneTime k⟩
  · rcases List.mem_flatten.mp hklr with ⟨_, hxs, hex⟩
    rcases List.mem_map.mp hxs with ⟨⟨k, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
    rcases hex with rfl | rfl
    · exact Or.inr ⟨"last-resort-kyber-pre-keys", by simp [pqDirNames], _, normalizePath_lastResort k⟩
    · exact Or.inr ⟨"last-resort-kyber-pre-keys", by simp [pqDirNames], _, normalizePath_baseKeys k⟩

private theorem publicBundle_files_props (b : PublicBundle) :
    (∀ e ∈ b.files bundleDir, IsPqPath e.1 ∧ (Arm64.normalizePath e.1).head? = some "bundle") ∧
    ((b.files bundleDir).map fun e => Arm64.normalizePath e.1).Nodup := by
  refine ⟨fun e he => ?_, ?_⟩
  · unfold PublicBundle.files at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl | rfl) | hopk
    · exact ⟨Or.inr ⟨"bundle", by simp [pqDirNames], _, normalizePath_bundle_id⟩, by rw [normalizePath_bundle_id]; rfl⟩
    · exact ⟨Or.inr ⟨"bundle", by simp [pqDirNames], _, normalizePath_bundle_reg⟩, by rw [normalizePath_bundle_reg]; rfl⟩
    · exact ⟨Or.inr ⟨"bundle", by simp [pqDirNames], _, normalizePath_bundle_spk⟩, by rw [normalizePath_bundle_spk]; rfl⟩
    · exact ⟨Or.inr ⟨"bundle", by simp [pqDirNames], _, normalizePath_bundle_kpk⟩, by rw [normalizePath_bundle_kpk]; rfl⟩
    · cases ho : b.oneTime <;> simp [ho] at hopk
      subst hopk
      exact ⟨Or.inr ⟨"bundle", by simp [pqDirNames], _, normalizePath_bundle_opk⟩, by rw [normalizePath_bundle_opk]; rfl⟩
  · unfold PublicBundle.files
    cases b.oneTime with
    | none =>
      simp only [List.append_nil, List.map_cons, List.map_nil, normalizePath_bundle_id, normalizePath_bundle_reg,
        normalizePath_bundle_spk, normalizePath_bundle_kpk]
      decide
    | some _ =>
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, normalizePath_bundle_id,
        normalizePath_bundle_reg, normalizePath_bundle_spk, normalizePath_bundle_kpk, normalizePath_bundle_opk]
      decide

private theorem encodeDir_head_ne_bundle_coins (W : PEParams) (st : PqParty) :
    ∀ e ∈ encodeDir W st, (Arm64.normalizePath e.1).head? ≠ some "bundle" ∧ Arm64.normalizePath e.1 ≠ ["coins"] := by
  intro e he
  unfold encodeDir at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (((((((rfl | rfl | rfl) | hpeer) | hsess) | hsig) | hot) | hkot) | hklr)
  · rw [normalizePath_address]
    exact ⟨by decide, by decide⟩
  · rw [normalizePath_idkp]
    exact ⟨by decide, by decide⟩
  · rw [normalizePath_regId]
    exact ⟨by decide, by decide⟩
  · cases hp : st.peerId <;> simp [hp] at hpeer
    subst hpeer
    rw [normalizePath_identity]
    exact ⟨by simp, by simp⟩
  · cases hs : st.session <;> simp [hs] at hsess
    subst hsess
    rw [normalizePath_session]
    exact ⟨by simp, by simp⟩
  · rcases List.mem_map.mp hsig with ⟨⟨k, _⟩, _, rfl⟩
    rw [normalizePath_signed]
    exact ⟨by simp, by simp⟩
  · rcases List.mem_map.mp hot with ⟨⟨k, _⟩, _, rfl⟩
    rw [normalizePath_oneTime]
    exact ⟨by simp, by simp⟩
  · rcases List.mem_map.mp hkot with ⟨⟨k, _⟩, _, rfl⟩
    rw [normalizePath_kyberOneTime]
    exact ⟨by simp, by simp⟩
  · rcases List.mem_flatten.mp hklr with ⟨_, hxs, hex⟩
    rcases List.mem_map.mp hxs with ⟨⟨k, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
    rcases hex with rfl | rfl <;> [rw [normalizePath_lastResort]; rw [normalizePath_baseKeys]] <;> exact ⟨by simp, by simp⟩

private theorem lr_flatten_norm_nodup
    (l : List (BitVec 32 × CryptoVerification.SignalSession.PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)))
    (hnd : (l.map (·.1)).Nodup) :
    (((l.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i, CryptoVerification.SignalSession.kyberRecordBytes i k),
      (baseKeysFile i, baseKeysBytes seen)]).flatten).map fun e => Arm64.normalizePath e.1).Nodup := by
  induction l with
  | nil => simp
  | cons x tl ih =>
      rcases x with ⟨k, ky, seen⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append, List.nodup_cons,
        normalizePath_lastResort, normalizePath_baseKeys]
      refine ⟨?_, ?_, ih hnd.2⟩
      · intro hmem
        simp only [List.mem_cons, List.mem_map, List.mem_flatten] at hmem
        rcases hmem with heq | ⟨_, ⟨_, ⟨⟨k', ky', seen'⟩, hk', rfl⟩, hex⟩, heq⟩
        · injection heq with _ h2
          injection h2 with h3
          exact toString_ne_toString_baseKeys k.toNat k.toNat h3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
          rcases hex with rfl | rfl
          · rw [normalizePath_lastResort] at heq
            injection heq with _ h2
            injection h2 with h3
            exact hnd.1 (List.mem_map.mpr ⟨(k', ky', seen'), hk', bv32_toString_inj h3⟩)
          · rw [normalizePath_baseKeys] at heq
            injection heq with _ h2
            injection h2 with h3
            exact toString_ne_toString_baseKeys k.toNat k'.toNat h3.symm
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨_, he, heq⟩
        rcases List.mem_flatten.mp he with ⟨_, hxs, hex⟩
        rcases List.mem_map.mp hxs with ⟨⟨k', ky', seen'⟩, hk', rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
        rcases hex with rfl | rfl
        · rw [normalizePath_lastResort] at heq
          injection heq with _ h2
          injection h2 with h3
          exact toString_ne_toString_baseKeys k'.toNat k.toNat h3
        · rw [normalizePath_baseKeys] at heq
          injection heq with _ h2
          injection h2 with h3
          exact hnd.1 (List.mem_map.mpr ⟨(k', ky', seen'), hk', toString_baseKeys_inj h3⟩)

private theorem encodeDir_norm_nodup (W : PEParams) (st : PqParty)
    (hsig : (st.signed.map (·.1)).Nodup) (hot : (st.oneTime.map (·.1)).Nodup)
    (hkot : (st.kyberOneTime.map (·.1)).Nodup) (hklr : (st.kyberLastResort.map (·.1)).Nodup) :
    ((encodeDir W st).map fun e => Arm64.normalizePath e.1).Nodup := by
  have hmk : ∀ {α : Type} (l : List (BitVec 32 × α)) (d : String) (f : BitVec 32 × α → String × List (BitVec 8)),
      (l.map (·.1)).Nodup → (∀ x, Arm64.normalizePath (f x).1 = [d, toString x.1.toNat]) →
      ((l.map f).map fun e => Arm64.normalizePath e.1).Nodup ∧ ∀ e ∈ l.map f, (Arm64.normalizePath e.1).head? =
        some d := fun l d f hnd hnorm =>
    ⟨by have heq : ((l.map f).map fun e => Arm64.normalizePath e.1) = (l.map (·.1)).map (fun k => [d, toString k.toNat]) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun x _ => hnorm x
        rw [heq]
        exact List.Nodup.map (fun _ _ h => by injection h with _ h2; injection h2 with h3; exact bv32_toString_inj h3) hnd,
     fun e he => by rcases List.mem_map.mp he with ⟨x, _, rfl⟩; rw [hnorm x]; rfl⟩
  have hstep : ∀ {l₁ l₂ : List (String × List (BitVec 8))} {S : List (Option String)} {h : Option String},
      ((l₁.map fun e => Arm64.normalizePath e.1).Nodup ∧ ∀ e ∈ l₁, (Arm64.normalizePath e.1).head? ∈ S) →
      ((l₂.map fun e => Arm64.normalizePath e.1).Nodup ∧ ∀ e ∈ l₂, (Arm64.normalizePath e.1).head? = h) →
      h ∉ S →
      (((l₁ ++ l₂).map fun e => Arm64.normalizePath e.1).Nodup ∧ ∀ e ∈ l₁ ++ l₂,
        (Arm64.normalizePath e.1).head? ∈ h :: S) :=
    fun ⟨hn₁, hS₁⟩ ⟨hn₂, hS₂⟩ hnot =>
      ⟨by rw [List.map_append, List.nodup_append]; refine ⟨hn₁, hn₂, fun a ha b hb heq => ?_⟩
          rcases List.mem_map.mp ha with ⟨e₁, he₁, rfl⟩
          rcases List.mem_map.mp hb with ⟨e₂, he₂, rfl⟩
          exact hnot ((hS₂ e₂ he₂).symm ▸ (congrArg List.head? heq).symm ▸ hS₁ e₁ he₁),
       fun e he => (List.mem_append.mp he).elim (fun h1 => List.mem_cons_of_mem _ (hS₁ e h1)) (fun h2 => (hS₂ e h2) ▸ List.mem_cons_self)⟩
  have h0 : (([(addressFile, CryptoVerification.SignalSession.textBytes (partyAddress st.party).text),
      (identityKeyPairFile,
        CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨CryptoVerification.E2E.djbKey (CryptoVerification.E2E.keyPairOf W.C st.me.idPriv).publicKey.bytes,
        st.me.idPriv.toList⟩),
      (registrationIdFile,
        CryptoVerification.SignalSession.le32 st.me.regId)] : List _).map fun e => Arm64.normalizePath e.1).Nodup ∧
      ∀ e ∈ ([(addressFile, CryptoVerification.SignalSession.textBytes (partyAddress st.party).text),
        (identityKeyPairFile,
          CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨CryptoVerification.E2E.djbKey (CryptoVerification.E2E.keyPairOf W.C st.me.idPriv).publicKey.bytes,
          st.me.idPriv.toList⟩),
        (registrationIdFile, CryptoVerification.SignalSession.le32 st.me.regId)] : List _),
        (Arm64.normalizePath e.1).head? ∈ [some "address", some "identity-key-pair", some "registration-id"] :=
    ⟨by simp only [List.map_cons, List.map_nil, normalizePath_address, normalizePath_idkp, normalizePath_regId]; decide,
     fun e he => by
       simp only [List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl <;> [rw [normalizePath_address]; rw [normalizePath_idkp]; rw [normalizePath_regId]] <;> decide⟩
  let lPeer : List (String × List (BitVec 8)) :=
    match st.peerId with | some k => [(identityFile (partyAddressName st.party.other), k.serialize)] | none => []
  let lSess : List (String × List (BitVec 8)) :=
    match st.session with | some (x, g) => [(sessionFile (partyAddress st.party.other), CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g)] | none => []
  have hP : (lPeer.map fun e => Arm64.normalizePath e.1).Nodup ∧ ∀ e ∈ lPeer, (Arm64.normalizePath e.1).head? =
    some "identities" :=
    ⟨by dsimp only [lPeer]; cases st.peerId <;> simp, fun e he => by dsimp only [lPeer] at he; cases hp : st.peerId <;> simp [hp] at he; subst he; rw [normalizePath_identity]; rfl⟩
  have hS : (lSess.map fun e => Arm64.normalizePath e.1).Nodup ∧ ∀ e ∈ lSess, (Arm64.normalizePath e.1).head? =
    some "sessions" :=
    ⟨by dsimp only [lSess]; cases st.session <;> simp, fun e he => by dsimp only [lSess] at he; cases hs : st.session <;> simp [hs] at he; subst he; rw [normalizePath_session]; rfl⟩
  have h4 : (((st.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i,
    CryptoVerification.SignalSession.kyberRecordBytes i k),
      (baseKeysFile i, baseKeysBytes seen)]).flatten).map fun e => Arm64.normalizePath e.1).Nodup ∧
      ∀ e ∈ (st.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i,
        CryptoVerification.SignalSession.kyberRecordBytes i k),
        (baseKeysFile i,
          baseKeysBytes seen)]).flatten, (Arm64.normalizePath e.1).head? = some "last-resort-kyber-pre-keys" :=
    ⟨lr_flatten_norm_nodup st.kyberLastResort hklr, fun e he => by
      rcases List.mem_flatten.mp he with ⟨_, hxs, hex⟩
      rcases List.mem_map.mp hxs with ⟨⟨k, _, _⟩, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
      rcases hex with rfl | rfl <;> [rw [normalizePath_lastResort]; rw [normalizePath_baseKeys]] <;> rfl⟩
  unfold encodeDir
  exact (hstep (hstep (hstep (hstep (hstep (hstep h0 hP
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, String.reduceEq, not_false_eq_true])) hS
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, String.reduceEq, not_false_eq_true]))
    (hmk st.signed "signed-pre-keys" _ hsig (fun x => normalizePath_signed x.1))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, String.reduceEq, not_false_eq_true]))
    (hmk st.oneTime "one-time-pre-keys" _ hot (fun x => normalizePath_oneTime x.1))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, String.reduceEq, not_false_eq_true]))
    (hmk st.kyberOneTime "one-time-kyber-pre-keys" _ hkot (fun x => normalizePath_kyberOneTime x.1))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, String.reduceEq, not_false_eq_true]))
    h4
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, String.reduceEq, not_false_eq_true])).1

private theorem disjointFiles_encodeDir (W : PEParams) (st : PqParty)
    (hsig : (st.signed.map (·.1)).Nodup) (hot : (st.oneTime.map (·.1)).Nodup)
    (hkot : (st.kyberOneTime.map (·.1)).Nodup) (hklr : (st.kyberLastResort.map (·.1)).Nodup) : DisjointFiles
      (encodeDir W st) :=
  disjointFiles_of_isPqPath (encodeDir_isPqPath W st) (encodeDir_norm_nodup W st hsig hot hkot hklr)

private theorem disjointFiles_pqInputs_files (W : PEParams) (st : PqParty)
    (hwf : PqxdhPartyInSpecDomain W st) (extra : List (String × List (BitVec 8)))
    (hextra : extra = [] ∨ ∃ b : PublicBundle, extra = b.files bundleDir) (coins : List (BitVec 8)) :
    DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile, coins)]) ∧
    ∀ e ∈ encodeDir W st ++ extra ++ [(coinsFile, coins)], IsPqPath e.1 := by
  have hp : ∀ e ∈ encodeDir W st ++ extra ++ [(coinsFile, coins)], IsPqPath e.1 := fun e he => by
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · exact encodeDir_isPqPath W st e he
    · rcases hextra with rfl | ⟨b, rfl⟩ <;> [cases he; exact ((publicBundle_files_props b).1 e he).1]
    · exact Or.inl ⟨"coins", by simp [pqRootNames], normalizePath_coins⟩
  refine ⟨disjointFiles_of_isPqPath hp ?_, hp⟩
  have hextraBundle : ∀ e ∈ extra, (Arm64.normalizePath e.1).head? = some "bundle" := fun e he => by
    rcases hextra with rfl | ⟨b, rfl⟩ <;> [cases he; exact ((publicBundle_files_props b).1 e he).2]
  rw [List.map_append, List.map_append, List.nodup_append]
  refine ⟨?_, by simp, fun a ha b hb heq => ?_⟩
  · rw [List.nodup_append]
    refine ⟨encodeDir_norm_nodup W st hwf.2.2.1 hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2,
      by rcases hextra with rfl | ⟨b, rfl⟩ <;> [simp; exact (publicBundle_files_props b).2], fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp hb with ⟨e₂, he₂, rfl⟩
    exact (encodeDir_head_ne_bundle_coins W st e₁ he₁).1 (heq ▸ hextraBundle e₂ he₂)
  · simp only [List.map_cons, List.map_nil, List.mem_singleton, normalizePath_coins] at hb
    subst hb
    rw [List.mem_append, List.mem_map, List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (encodeDir_head_ne_bundle_coins W st e he).2 heq
    · have h2 := hextraBundle e he
      rw [heq] at h2
      simp at h2

private theorem perm_flatten {α : Type} {l₁ l₂ : List (List α)} (h : l₁.Perm l₂) : l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .append_left x ih
  | swap _ _ _ =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact .append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def sortParty (st : PqParty) : PqParty :=
  { st with
    signed := sortById st.signed, oneTime := sortById st.oneTime, kyberOneTime := sortById st.kyberOneTime,
    kyberLastResort := sortById st.kyberLastResort }

private def PqPartyPerm (st₁ st₂ : PqParty) : Prop :=
  st₁.party = st₂.party ∧ st₁.me = st₂.me ∧ st₁.peerId = st₂.peerId ∧ st₁.session = st₂.session ∧
  st₁.signed.Perm st₂.signed ∧ st₁.oneTime.Perm st₂.oneTime ∧ st₁.kyberOneTime.Perm st₂.kyberOneTime ∧
    st₁.kyberLastResort.Perm st₂.kyberLastResort

private def PqPartyNodup4 (st : PqParty) : Prop :=
  (st.signed.map (·.1)).Nodup ∧ (st.oneTime.map (·.1)).Nodup ∧ (st.kyberOneTime.map (·.1)).Nodup ∧
    (st.kyberLastResort.map (·.1)).Nodup

private theorem pqPartyPerm_sortParty (st : PqParty) : PqPartyPerm (sortParty st) st :=
  ⟨rfl, rfl, rfl, rfl, sortById_perm _, sortById_perm _, sortById_perm _, sortById_perm _⟩

private theorem encodeDir_perm_of_pqPartyPerm (W : PEParams) {st₁ st₂ : PqParty} (h : PqPartyPerm st₁ st₂) :
    (encodeDir W st₁).Perm (encodeDir W st₂) := by
  rcases st₁ with ⟨_, _, _, _, _, _, _, _⟩
  rcases st₂ with ⟨_, _, _, _, _, _, _, _⟩
  rcases h with ⟨rfl, rfl, rfl, rfl, hsg, hot, hkot, hklr⟩
  unfold encodeDir
  exact ((((List.Perm.refl _).append (hsg.map _)).append (hot.map _)).append (hkot.map _)).append
    (perm_flatten (hklr.map _))

private theorem pqxdhPartyInSpecDomain_sortParty (W : PEParams) (st : PqParty) (hwf : PqxdhPartyInSpecDomain W st) :
    PqxdhPartyInSpecDomain W (sortParty st) ∧ PqPartySorted (sortParty st) :=
  ⟨⟨hwf.1, fun f hf => hwf.2.1 f ((encodeDir_perm_of_pqPartyPerm W (pqPartyPerm_sortParty st)).subset hf),
    ((sortById_perm _).map (·.1)).nodup_iff.mpr hwf.2.2.1, ((sortById_perm _).map (·.1)).nodup_iff.mpr hwf.2.2.2.1,
    ((sortById_perm _).map (·.1)).nodup_iff.mpr hwf.2.2.2.2.1,
      ((sortById_perm _).map (·.1)).nodup_iff.mpr hwf.2.2.2.2.2⟩,
   sortById_pairwise_lt _ hwf.2.2.1, sortById_pairwise_lt _ hwf.2.2.2.1, sortById_pairwise_lt _ hwf.2.2.2.2.1,
     sortById_pairwise_lt _ hwf.2.2.2.2.2⟩

private theorem initFsState_entries_perm_eq {i₁ i₂ : Inputs} (hd : i₁.dirs = i₂.dirs)
    (hp : i₁.files.Perm i₂.files) (hdisj : DisjointFiles i₂.files) :
    (Arm64.Process.initFsState (cliProcessInputs i₁)).entries =
      (Arm64.Process.initFsState (cliProcessInputs i₂)).entries := by
  rw [initFsState_cliProcessInputs_entries, initFsState_cliProcessInputs_entries, hd]
  exact foldl_addFileEntry_entries_perm hp (hdisj.perm hp.symm) _

private theorem filesOf_perm_eq {l₁ l₂ : List (String × List (BitVec 8))} (hp : l₁.Perm l₂) (hdisj : DisjointFiles l₂) :
    filesOf l₁ = filesOf l₂ := by
  funext p
  unfold filesOf fsView Arm64.FsState.files Arm64.FsState.getEntry
  rw [initFsState_files_only_entries, initFsState_files_only_entries,
    foldl_addFileEntry_entries_perm hp (hdisj.perm hp.symm) _]

private theorem filesOf_append_perm_eq {f₁ f₂ w₁ w₂ : List (String × List (BitVec 8))}
    (hpf : f₁.Perm f₂) (hdf : DisjointFiles f₂) (hpw : w₁.Perm w₂) (hdw : DisjointFiles w₂) :
    filesOf (f₁ ++ w₁) = filesOf (f₂ ++ w₂) := by
  funext p
  unfold filesOf fsView Arm64.FsState.files Arm64.FsState.getEntry
  rw [initFsState_files_only_entries, initFsState_files_only_entries, List.foldl_append, List.foldl_append,
    foldl_addFileEntry_entries_congr w₁ (foldl_addFileEntry_entries_perm hpf (hdf.perm hpf.symm) _),
    foldl_addFileEntry_entries_perm hpw (hdw.perm hpw.symm) _]

private def ModelResPerm : Option (Option (PqParty × List (BitVec 8))) → Option (Option (PqParty × List (BitVec 8))) →
    Prop
  | none, none | some none, some none => True
  | some (some (st₁, out₁)), some (some (st₂, out₂)) => PqPartyPerm st₁ st₂ ∧ PqPartyNodup4 st₂ ∧ out₁ = out₂
  | _, _ => False

private theorem pqxdhExpectedOutcome_eq_of_modelResPerm (W : PEParams) {i₁ i₂ : Inputs}
    (hpf : i₁.files.Perm i₂.files) (hdf : DisjointFiles i₂.files)
    {r₁ r₂ : Option (Option (PqParty × List (BitVec 8)))} (hr : ModelResPerm r₁ r₂) :
    pqxdhExpectedOutcome W i₁ r₁ = pqxdhExpectedOutcome W i₂ r₂ := by
  rcases r₁ with _ | (_ | ⟨st₁', out₁⟩) <;> rcases r₂ with _ | (_ | ⟨st₂', out₂⟩) <;> try exact False.elim hr
  · rfl
  · unfold pqxdhExpectedOutcome observe
    dsimp only [Option.map]
    rw [filesOf_perm_eq hpf hdf]
  · rcases hr with ⟨hp', hnd', rfl⟩
    unfold pqxdhExpectedOutcome observe
    dsimp only [Option.map]
    rw [filesOf_append_perm_eq hpf hdf (encodeDir_perm_of_pqPartyPerm W hp')
      (disjointFiles_encodeDir W st₂' hnd'.1 hnd'.2.1 hnd'.2.2.1 hnd'.2.2.2)]

private theorem preKeysNamedBy_sortParty (W : PEParams) (st : PqParty) (hwf : PqxdhPartyInSpecDomain W st)
    (m : PreKeyMessageFields) :
    preKeysNamedBy (sortParty st) m = preKeysNamedBy st m := by
  have hwfS := (pqxdhPartyInSpecDomain_sortParty W st hwf).1
  unfold preKeysNamedBy
  dsimp only [sortParty]
  rw [list_lookup_perm (sortById_perm st.signed) hwfS.2.2.1 m.spkId,
      list_lookup_perm (sortById_perm st.kyberOneTime) hwfS.2.2.2.2.1 m.kpkId,
      list_lookup_perm (sortById_perm st.kyberLastResort) hwfS.2.2.2.2.2 m.kpkId]
  cases m.opkId with
  | none => rfl
  | some j =>
    dsimp only
    rw [list_lookup_perm (sortById_perm st.oneTime) hwfS.2.2.2.1 j]

private theorem pqRecvPrekeyModel_sortParty (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (st : PqParty) (hwf : PqxdhPartyInSpecDomain W st) (m : PreKeyMessageFields) (rc : BitVec 256) :
    ModelResPerm (pqRecvPrekeyModel X W (sortParty st) m rc) (pqRecvPrekeyModel X W st m rc) := by
  have hnd : PqPartyNodup4 st := ⟨hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
  have hwfS := (pqxdhPartyInSpecDomain_sortParty W st hwf).1
  have hmapFst : ∀ {α : Type} (l : List (BitVec 32 × α)) (f : BitVec 32 → α → α),
      (l.map fun (i, v) => (i, f i v)).map Prod.fst = l.map Prod.fst := fun l f => by
    rw [List.map_map]
    exact List.map_congr_left fun ⟨_, _⟩ _ => rfl
  unfold pqRecvPrekeyModel
  cases CryptoGames.LibsignalSession.SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec
    m.inner with
  | error _ => trivial
  | ok inner =>
      dsimp only
      rw [show ∀ k, (sortParty st).trusts k = st.trusts k from fun _ => rfl]
      split_ifs
      · trivial
      cases hs : st.session with
      | some xg =>
          rcases xg with ⟨x, g⟩
          dsimp only [sortParty]
          rw [hs]
          dsimp only
          split_ifs
          · trivial
          · cases CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord W.C
              (CryptoVerification.E2E.pqxdhSpqrSession W)
                ((CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs g.party) inner .preKey rc g.session with
            | mk res _ => cases res with
              | ok _ =>
                exact ⟨⟨rfl, rfl, rfl, rfl, sortById_perm _, sortById_perm _, sortById_perm _, sortById_perm _⟩,
                  hnd, rfl⟩
              | error e => cases e <;> trivial
          · trivial
      | none =>
          rw [show (sortParty st).session = none from hs]
          dsimp only
          rw [preKeysNamedBy_sortParty W st hwf m]
          cases preKeysNamedBy st m with
          | none => trivial
          | some k =>
              dsimp only [sortParty]
              cases CryptoVerification.E2E.recvPrekeyState X W st.party st.me k m rc with
              | none => trivial
              | some r =>
                  cases r with
                  | none => trivial
                  | some xgp =>
                      rcases xgp with ⟨x, g, pt⟩
                      have hkot := list_lookup_perm (sortById_perm st.kyberOneTime) hwfS.2.2.2.2.1 m.kpkId
                      have hklr := list_lookup_perm (sortById_perm st.kyberLastResort) hwfS.2.2.2.2.2 m.kpkId
                      have hRemove : ∀ {st₁ st₂ : PqParty}, PqPartyPerm st₁ st₂ → PqPartyNodup4 st₂ →
                          PqPartyPerm (removeOpk st₁ m) (removeOpk st₂ m) ∧ PqPartyNodup4 (removeOpk st₂ m) :=
                            fun {st₁ st₂} hp hnd₂ => by
                        unfold removeOpk
                        cases m.opkId with
                        | none => exact ⟨hp, hnd₂⟩
                        | some j =>
                            refine ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1.map _,
                              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩,
                              hnd₂.1, ?_, hnd₂.2.2.1, hnd₂.2.2.2⟩
                            have hm : (st₂.oneTime.map fun x => if x.1 = j then (x.1,
                              none) else x).map Prod.fst = st₂.oneTime.map Prod.fst := by
                              rw [List.map_map]
                              exact List.map_congr_left fun x _ => by
                                dsimp only [Function.comp]
                                split_ifs <;> rfl
                            rw [hm]
                            exact hnd₂.2.1
                      have hMark : (markKyberUsed (sortParty st) m = none ∧ markKyberUsed st m = none) ∨
                          (∃ st₁ st₂,
                            markKyberUsed (sortParty st) m = some st₁ ∧ markKyberUsed st m = some st₂ ∧
                            PqPartyPerm st₁ st₂ ∧ PqPartyNodup4 st₂) := by
                        unfold markKyberUsed
                        dsimp only [sortParty]
                        rw [hkot, hklr]
                        have hlrCase :
                            let lhs := match List.lookup m.kpkId st.kyberLastResort with
                              | none => none
                              | some (_,
                                  seen) => if 37 * seen.length > CryptoVerification.SignalSession.fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
                                else some
                                  { sortParty st with kyberLastResort := (sortById st.kyberLastResort).map fun x => if x.1 = m.kpkId then (x.1, x.2.1, x.2.2 ++ [(m.spkId, m.baseKey)]) else (x.1, x.2.1, x.2.2) }
                            let rhs := match List.lookup m.kpkId st.kyberLastResort with
                              | none => none
                              | some (_,
                                  seen) => if 37 * seen.length > CryptoVerification.SignalSession.fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
                                else some
                                  { st with kyberLastResort := st.kyberLastResort.map fun x => if x.1 = m.kpkId then (x.1, x.2.1, x.2.2 ++ [(m.spkId, m.baseKey)]) else (x.1, x.2.1, x.2.2) }
                            (lhs = none ∧ rhs = none) ∨ (∃ st₁ st₂,
                              lhs = some st₁ ∧ rhs = some st₂ ∧ PqPartyPerm st₁ st₂ ∧ PqPartyNodup4 st₂) := by
                          dsimp only
                          cases List.lookup m.kpkId st.kyberLastResort with
                          | none => exact Or.inl ⟨rfl, rfl⟩
                          | some ks =>
                              rcases ks with ⟨_, seen⟩
                              dsimp only
                              split_ifs
                              · exact Or.inl ⟨rfl, rfl⟩
                              exact Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, sortById_perm _, sortById_perm _,
                                sortById_perm _, (sortById_perm _).map _⟩,
                                hnd.1, hnd.2.1, hnd.2.2.1, by
                                  have hm : (st.kyberLastResort.map fun x => if x.1 = m.kpkId then (x.1, x.2.1, x.2.2 ++ [(m.spkId, m.baseKey)]) else (x.1, x.2.1, x.2.2)).map Prod.fst = st.kyberLastResort.map Prod.fst := by
                                    rw [List.map_map]
                                    exact List.map_congr_left fun x _ => by
                                      dsimp only [Function.comp]
                                      split_ifs <;> rfl
                                  rw [hm]; exact hnd.2.2.2⟩
                        cases List.lookup m.kpkId st.kyberOneTime with
                        | none => exact hlrCase
                        | some v => cases v with
                          | none => exact hlrCase
                          | some _ =>
                              exact Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, sortById_perm _, sortById_perm _,
                                (sortById_perm _).map _, sortById_perm _⟩,
                                hnd.1, hnd.2.1, by
                                  have hm : (st.kyberOneTime.map fun (i, k) => if i = m.kpkId then (i, none) else (i, k)).map Prod.fst = st.kyberOneTime.map Prod.fst := by
                                    rw [List.map_map]
                                    exact List.map_congr_left fun ⟨_, _⟩ _ => by
                                      dsimp only [Function.comp]
                                      split_ifs <;> rfl
                                  rw [hm]; exact hnd.2.2.1, hnd.2.2.2⟩
                      change ModelResPerm
                        (match markKyberUsed (sortParty st) m with | none => some none | some st1 => some (some ({ removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x, g) }, pt)))
                        (match markKyberUsed st m with | none => some none | some st1 => some (some ({ removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x, g) }, pt)))
                      rcases hMark with ⟨hm1, hm2⟩ | ⟨st₁, st₂, hm1, hm2, hp12, hnd2⟩
                      · rw [hm1, hm2]
                        trivial
                      · rw [hm1, hm2]
                        dsimp only
                        obtain ⟨hpR, hndR⟩ := hRemove hp12 hnd2
                        exact ⟨⟨hpR.1, hpR.2.1, rfl, rfl, hpR.2.2.2.2.1, hpR.2.2.2.2.2.1, hpR.2.2.2.2.2.2.1,
                          hpR.2.2.2.2.2.2.2⟩, hndR, rfl⟩

private theorem exists_sorted_of_cliPqxdhSpecInputs (X : UnreachedPqxdhPrimitives) (W : PEParams)
    {i : Inputs} (hi : CliPqxdhSpecInputs W i) :
    ∃ iS : Inputs, CliPqxdhSpecInputsSorted W iS ∧ iS.argv = i.argv ∧ iS.stdin = i.stdin ∧
      (Arm64.Process.initFsState (cliProcessInputs iS)).entries =
        (Arm64.Process.initFsState (cliProcessInputs i)).entries ∧
      filesOf iS.files = filesOf i.files ∧ pqModelRun X W iS = pqModelRun X W i := by
  rcases hi with ⟨st, hwf, hcase⟩
  have hnd : PqPartyNodup4 st := ⟨hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
  obtain ⟨hwfS, hsortS⟩ := pqxdhPartyInSpecDomain_sortParty W st hwf
  have hpermDir := encodeDir_perm_of_pqPartyPerm W (pqPartyPerm_sortParty st)
  have hMod := cliSpecPq_pqModelRun X W st hwf
  have hModS := cliSpecPq_pqModelRun X W (sortParty st) hwfS
  rcases hcase with ⟨hsess, b, t,
    rfl⟩ | ⟨m, r, hm, rfl⟩ | ⟨c, rc, hc, rfl⟩ | ⟨m, rc, hm, hmatch, rfl⟩ | ⟨c, rc, hc, hnw, hnp, rfl⟩ |
    ⟨body, rc, hbody, hrej, rfl⟩
  · have hpf : (pqInitInputs W (sortParty st) b t).files.Perm (pqInitInputs W st b t).files :=
      (hpermDir.append_right _).append_right _
    have hdf := (disjointFiles_pqInputs_files W st hwf ((publicBundleOf b).files bundleDir) (Or.inr ⟨publicBundleOf b,
      rfl⟩) t.toList).1
    refine ⟨pqInitInputs W (sortParty st) b t, ⟨sortParty st, hwfS, hsortS, Or.inl ⟨hsess, b, t, rfl⟩⟩, rfl, rfl,
      initFsState_entries_perm_eq rfl hpf hdf, filesOf_perm_eq hpf hdf, ?_⟩
    rw [hMod.1 b t hsess, hModS.1 b t hsess]
    congr 1
    refine pqxdhExpectedOutcome_eq_of_modelResPerm W hpf hdf ?_
    unfold pqInitModel
    change ModelResPerm
      (if !st.trusts
      ⟨⟨b.idPub⟩⟩ then some none else
      match CryptoVerification.E2E.initiateState X W st.party st.me b
      t with | none => some none | some (x, g) => some (some ({ sortParty st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }, [])))
      (if !st.trusts
        ⟨⟨b.idPub⟩⟩ then some none else
        match CryptoVerification.E2E.initiateState X W st.party st.me b
        t with | none => some none | some (x, g) => some (some ({ st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }, [])))
    split_ifs
    · trivial
    cases CryptoVerification.E2E.initiateState X W st.party st.me b t with
    | none =>
      trivial | some _ => exact ⟨⟨rfl, rfl, rfl, rfl, sortById_perm _, sortById_perm _, sortById_perm _, sortById_perm _⟩, hnd, rfl⟩
  · have hpf : (pqSendInputs W (sortParty st) m r).files.Perm (pqSendInputs W st m r).files :=
      (hpermDir.append_right _).append_right _
    have hdf := (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) r.toList).1
    refine ⟨pqSendInputs W (sortParty st) m r, ⟨sortParty st, hwfS, hsortS, Or.inr (Or.inl ⟨m, r, hm, rfl⟩)⟩, rfl, rfl,
      initFsState_entries_perm_eq rfl hpf hdf, filesOf_perm_eq hpf hdf, ?_⟩
    rw [hMod.2.1 m r hm, hModS.2.1 m r hm]
    split_ifs <;> try exact congrArg _ (by rw [filesOf_perm_eq hpf hdf])
    congr 1
    refine pqxdhExpectedOutcome_eq_of_modelResPerm W hpf hdf ?_
    unfold pqSendModel
    cases hs : st.session with
    | none =>
      rw [show (sortParty st).session = none from hs]
      trivial
    | some xg =>
        rcases xg with ⟨x, g⟩
        rw [show (sortParty st).session = some (x, g) from hs]
        dsimp only
        cases CryptoGames.LibsignalSession.SessionState.messageEncrypt W.C
          CryptoVerification.LibsignalProtoCodec.protoSignalCodec
            (CryptoVerification.E2E.pqxdhSpqrSession W)
              ((CryptoVerification.E2E.pqxdhSessionParams W).sendAddrs g.party) m r.toList g.session with
        | mk res _ => cases res with
          | error e => cases e <;> trivial
          | ok _ =>
              dsimp only
              cases g.session.remoteIdentity with
              | none => trivial
              | some k =>
                  dsimp only
                  rw [show (sortParty st).trusts k = st.trusts k from rfl]
                  by_cases htk : (!st.trusts k) = true
                  · simp [htk]
                    trivial
                  · rw [ite_eq_right (fun h => absurd h htk), ite_eq_right (fun h => absurd h htk)]
                    exact ⟨⟨rfl, rfl, rfl, rfl, sortById_perm _, sortById_perm _, sortById_perm _,
                      sortById_perm _⟩, hnd, rfl⟩
  · have hpf : (pqRecvInputs W (sortParty st) (wireWhisper :: c) rc).files.Perm
      (pqRecvInputs W st (wireWhisper :: c) rc).files := (hpermDir.append_right _).append_right _
    have hdf : DisjointFiles (pqRecvInputs W st (wireWhisper :: c) rc).files :=
      (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) _).1
    refine ⟨pqRecvInputs W (sortParty st) (wireWhisper :: c) rc, ⟨sortParty st, hwfS, hsortS,
      Or.inr (Or.inr (Or.inl ⟨c, rc, hc, rfl⟩))⟩, rfl, rfl,
      initFsState_entries_perm_eq rfl hpf hdf, filesOf_perm_eq hpf hdf, ?_⟩
    rw [hMod.2.2.1 c rc hc, hModS.2.2.1 c rc hc]
    split_ifs
    · rw [filesOf_perm_eq hpf hdf]
    congr 1
    refine pqxdhExpectedOutcome_eq_of_modelResPerm W hpf hdf ?_
    unfold pqRecvWhisperModel
    cases hs : st.session with
    | none =>
      rw [show (sortParty st).session = none from hs]
      trivial
    | some xg =>
        rcases xg with ⟨x, g⟩
        rw [show (sortParty st).session = some (x, g) from hs]
        dsimp only
        cases CryptoGames.LibsignalSession.SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec
          c with
        | error _ => trivial
        | ok msg =>
            dsimp only
            unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel
            cases CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord W.C
              (CryptoVerification.E2E.pqxdhSpqrSession W)
                ((CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session with
            | mk res s => cases res with
              | error e => cases e <;> trivial
              | ok _ =>
                  dsimp only
                  cases s.remoteIdentity with
                  | none => trivial
                  | some k =>
                      dsimp only
                      rw [show (sortParty st).trusts k = st.trusts k from rfl]
                      split_ifs
                      · trivial
                      exact ⟨⟨rfl, rfl, rfl, rfl, sortById_perm _, sortById_perm _, sortById_perm _,
                        sortById_perm _⟩, hnd, rfl⟩
  · have hpf : (pqRecvInputs W (sortParty st) (wirePrekey :: m.bytes) rc).files.Perm
      (pqRecvInputs W st (wirePrekey :: m.bytes) rc).files := (hpermDir.append_right _).append_right _
    have hdf : DisjointFiles (pqRecvInputs W st (wirePrekey :: m.bytes) rc).files :=
      (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) _).1
    refine ⟨pqRecvInputs W (sortParty st) (wirePrekey :: m.bytes) rc, ⟨sortParty st, hwfS, hsortS,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hm, hmatch, rfl⟩)))⟩,
      rfl, rfl, initFsState_entries_perm_eq rfl hpf hdf, filesOf_perm_eq hpf hdf, ?_⟩
    rw [hMod.2.2.2.1 m rc hm hmatch, hModS.2.2.2.1 m rc hm hmatch]
    split_ifs
    · rw [filesOf_perm_eq hpf hdf]
    exact congrArg some
      (pqxdhExpectedOutcome_eq_of_modelResPerm W hpf hdf (pqRecvPrekeyModel_sortParty X W st hwf m rc))
  · have hpf : (pqRecvInputs W (sortParty st) c rc).files.Perm (pqRecvInputs W st c rc).files :=
      (hpermDir.append_right _).append_right _
    have hdf : DisjointFiles (pqRecvInputs W st c rc).files :=
      (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) _).1
    refine ⟨pqRecvInputs W (sortParty st) c rc,
      ⟨sortParty st, hwfS, hsortS, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rc, hc, hnw, hnp, rfl⟩))))⟩,
      rfl, rfl, initFsState_entries_perm_eq rfl hpf hdf, filesOf_perm_eq hpf hdf, ?_⟩
    rw [hMod.2.2.2.2.1 c rc hc hnw hnp, hModS.2.2.2.2.1 c rc hc hnw hnp]
    split_ifs <;> rw [filesOf_perm_eq hpf hdf]
  · -- recv prekey reject
    have hpf : (pqRecvInputs W (sortParty st) (wirePrekey :: body) rc).files.Perm
        (pqRecvInputs W st (wirePrekey :: body) rc).files :=
      (hpermDir.append_right _).append_right _
    have hdf : DisjointFiles (pqRecvInputs W st (wirePrekey :: body) rc).files :=
      (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) _).1
    have hrejS : PksmRejectedAt (sortParty st) body := hrej
    refine ⟨pqRecvInputs W (sortParty st) (wirePrekey :: body) rc,
      ⟨sortParty st, hwfS, hsortS,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨body, rc, hbody, hrejS, rfl⟩))))⟩,
      rfl, rfl, initFsState_entries_perm_eq rfl hpf hdf, filesOf_perm_eq hpf hdf, ?_⟩
    rw [hMod.2.2.2.2.2 body rc hbody hrej, hModS.2.2.2.2.2 body rc hbody hrejS]
    split_ifs <;> rw [filesOf_perm_eq hpf hdf]

private theorem fsReadEquiv_symm {fs₁ fs₂ : Arm64.FsState} (h : FsReadEquiv fs₁ fs₂) : FsReadEquiv fs₂ fs₁ :=
  ⟨fun p hp hb => (h.1 p hp hb).symm, fun i => (h.2 i).elim (fun he => Or.inl he.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2,
    h1⟩)⟩

private theorem fsReadEquiv_trans {fs₁ fs₂ fs₃ : Arm64.FsState} (h₁₂ : FsReadEquiv fs₁ fs₂)
    (h₂₃ : FsReadEquiv fs₂ fs₃) : FsReadEquiv fs₁ fs₃ :=
  ⟨fun p hp hb => (h₁₂.1 p hp hb).trans (h₂₃.1 p hp hb), fun i => by
    rcases h₁₂.2 i with h12 | ⟨h1, h2⟩ <;> rcases h₂₃.2 i with h23 | ⟨h2', h3⟩
    · exact Or.inl (h12.trans h23)
    · exact Or.inr ⟨h12 ▸ h2', h3⟩
    · exact Or.inr ⟨h1, h23 ▸ h2⟩
    · exact Or.inr ⟨h1, h3⟩⟩

private theorem fsReadEquiv_of_entries_eq {fs₁ fs₂ : Arm64.FsState} (h : fs₁.entries =
    fs₂.entries) : FsReadEquiv fs₁ fs₂ :=
  have hf : ∀ p, fs₁.files p = fs₂.files p := fun _ => by
    unfold Arm64.FsState.files Arm64.FsState.getEntry
    rw [h]
  ⟨fun p _ _ => hf p, fun _ => Or.inl (hf _)⟩

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, List.lookup k l = some v → (k, v) ∈ l
  | [], h => by simp [List.lookup] at h
  | (xk, xv) :: tl, h => by
      simp only [List.lookup] at h
      by_cases hkx : (k == xk) = true
      · rw [hkx] at h
        injection h with hv
        rw [beq_iff_eq.mp hkx, hv]
        exact List.mem_cons_self
      · rw [Bool.eq_false_iff.mpr hkx] at h
        exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

private theorem not_mem_of_lookup_eq_none {α β : Type} [BEq α] [LawfulBEq α] {k : α} :
    ∀ {l : List (α × β)}, List.lookup k l = none → ∀ x ∈ l, x.1 ≠ k
  | [], _, _, hx => by cases hx
  | (xk, xv) :: tl, h, y, hy => by
      simp only [List.lookup] at h
      by_cases hkx : (k == xk) = true
      · rw [hkx] at h
        cases h
      · have hkf := Bool.eq_false_iff.mpr hkx
        rw [hkf] at h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Ne.symm (beq_eq_false_iff_ne.mp hkf)
        · exact not_mem_of_lookup_eq_none h y hy

private theorem pqInputs_files_head_classify (W : PEParams) (st : PqParty)
    (extra : List (String × List (BitVec 8))) (hextra : extra = [] ∨ ∃ b : PublicBundle, extra = b.files bundleDir)
    (coins : List (BitVec 8)) {e : String × List (BitVec 8)}
    (he : e ∈ encodeDir W st ++ extra ++ [(coinsFile, coins)]) :
    (Arm64.normalizePath e.1).head? = some "address" ∨ (Arm64.normalizePath e.1).head? = some "identity-key-pair" ∨
    (Arm64.normalizePath e.1).head? = some "registration-id" ∨ (Arm64.normalizePath e.1).head? = some "coins" ∨
    ((Arm64.normalizePath e.1).head? = some "bundle" ∧ e ∈ extra) ∨
    ((Arm64.normalizePath e.1).head? = some "identities" ∧ st.peerId.isSome) ∨
    ((Arm64.normalizePath e.1).head? = some "sessions" ∧ st.session.isSome) ∨
    (∃ j ∈ st.signed.map (·.1), Arm64.normalizePath e.1 = ["signed-pre-keys", toString j.toNat]) ∨
    (∃ j ∈ st.oneTime.map (·.1), Arm64.normalizePath e.1 = ["one-time-pre-keys", toString j.toNat]) ∨
    (∃ j ∈ st.kyberOneTime.map (·.1), Arm64.normalizePath e.1 = ["one-time-kyber-pre-keys", toString j.toNat]) ∨
    (∃ j ∈ st.kyberLastResort.map (·.1),
      Arm64.normalizePath e.1 = ["last-resort-kyber-pre-keys", toString j.toNat] ∨
      Arm64.normalizePath e.1 = ["last-resort-kyber-pre-keys", toString j.toNat ++ ".base-keys"]) := by
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with (hdir | hex) | rfl
  · unfold encodeDir at hdir
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hdir
    rcases hdir with (((((((rfl | rfl | rfl) | hpeer) | hsess) | hsig) | hot) | hkot) | hklr)
    · exact Or.inl (by rw [normalizePath_address]; rfl)
    · exact Or.inr (Or.inl (by rw [normalizePath_idkp]; rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [normalizePath_regId]; rfl)))
    · cases hp : st.peerId <;> simp [hp] at hpeer
      subst hpeer
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [normalizePath_identity]; rfl, rfl⟩)))))
    · cases hs : st.session <;> simp [hs] at hsess
      subst hsess
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [normalizePath_session]; rfl, rfl⟩))))))
    · rcases List.mem_map.mp hsig with ⟨⟨j, v⟩, hj, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, List.mem_map.mpr ⟨(j, v), hj,
        rfl⟩, normalizePath_signed j⟩)))))))
    · rcases List.mem_map.mp hot with ⟨⟨j, v⟩, hj, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, List.mem_map.mpr ⟨(j,
        v), hj, rfl⟩, normalizePath_oneTime j⟩))))))))
    · rcases List.mem_map.mp hkot with ⟨⟨j, v⟩, hj, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, List.mem_map.mpr ⟨(j,
        v), hj, rfl⟩, normalizePath_kyberOneTime j⟩)))))))))
    · rcases List.mem_flatten.mp hklr with ⟨_, hxs, hex'⟩
      rcases List.mem_map.mp hxs with ⟨⟨j, ky, seen⟩, hj, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hex'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, List.mem_map.mpr ⟨(j,
        ky, seen), hj, rfl⟩,
        hex'.elim (fun h => h ▸ Or.inl (normalizePath_lastResort j)) (fun h =>
          h ▸ Or.inr (normalizePath_baseKeys j))⟩)))))))))
  · rcases hextra with rfl | ⟨b, rfl⟩
    · cases hex
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨((publicBundle_files_props b).1 e hex).2, hex⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [normalizePath_coins]; rfl))))

private theorem pqInputs_files_lookup_common {α : Type} (W : PEParams) (st : PqParty)
    (extra : List (String × List (BitVec 8)))
    (coins : List (BitVec 8)) (hdisj : DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile, coins)]))
    (pathOf : BitVec 32 → String) (src : List (BitVec 32 × α)) (valOf : BitVec 32 → α → List (BitVec 8)) (k : BitVec 32)
    (hMem : ∀ j v, (j, v) ∈ src → (pathOf j, valOf j v) ∈ encodeDir W st)
    (hNone : ∀ e ∈ encodeDir W st ++ extra ++ [(coinsFile, coins)],
      Arm64.normalizePath (pathOf k) = Arm64.normalizePath e.1 → k ∈ src.map (·.1)) :
    filesOf (encodeDir W st ++ extra ++ [(coinsFile, coins)]) (pathOf k) = List.lookup k (src.map fun (j,
      v) => (j, valOf j v)) := by
  cases hlk : List.lookup k (src.map fun (j, v) => (j, valOf j v)) with
  | some bs =>
      rcases List.mem_map.mp (mem_of_lookup_eq_some hlk) with ⟨⟨j, v⟩, hj, heq⟩
      injection heq with hjk hbs
      subst j hbs
      exact filesOf_disjoint_mem hdisj (List.mem_append_left _ (List.mem_append_left _ (hMem k v hj)))
  | none =>
      refine filesOf_not_mem fun e he hnorm => ?_
      rcases List.mem_map.mp (hNone e he hnorm) with ⟨⟨k', v⟩, hk', rfl⟩
      exact not_mem_of_lookup_eq_none hlk (k', valOf k' v) (List.mem_map.mpr ⟨(k', v), hk', rfl⟩) rfl

private theorem pqInputs_files_lookup_signed (W : PEParams) (st : PqParty)
    (extra : List (String × List (BitVec 8))) (hextra : extra = [] ∨ ∃ b : PublicBundle, extra = b.files bundleDir)
    (coins : List (BitVec 8)) (hdisj : DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile,
      coins)])) (k : BitVec 32) :
    filesOf (encodeDir W st ++ extra ++ [(coinsFile, coins)]) (signedPreKeyFile k) =
      List.lookup k (st.signed.map fun (j, v) => (j, CryptoVerification.SignalSession.signedRecordBytes W.C j v)) :=
  pqInputs_files_lookup_common W st extra coins hdisj signedPreKeyFile st.signed
    (CryptoVerification.SignalSession.signedRecordBytes W.C) k
    (fun j v hj => by unfold encodeDir; simp only [List.mem_append]; left; left; left; right; exact List.mem_map.mpr ⟨(j, v), hj, rfl⟩)
    (fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "signed-pre-keys" := by
        rw [← hnorm, normalizePath_signed]
        rfl
      rcases pqInputs_files_head_classify W st extra hextra coins he with h | h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨j, hj, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h; done)
      rw [h, normalizePath_signed] at hnorm; injection hnorm with _ h2; injection h2 with h3; rwa [bv32_toString_inj h3])

private theorem pqInputs_files_lookup_oneTime (W : PEParams) (st : PqParty)
    (extra : List (String × List (BitVec 8))) (hextra : extra = [] ∨ ∃ b : PublicBundle, extra = b.files bundleDir)
    (coins : List (BitVec 8)) (hdisj : DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile,
      coins)])) (k : BitVec 32) :
    filesOf (encodeDir W st ++ extra ++ [(coinsFile, coins)]) (oneTimePreKeyFile k) =
      List.lookup k (st.oneTime.map fun (j, v) => (j,
        match v with | some sk => CryptoVerification.SignalSession.oneTimeRecordBytes W.C j sk | none => [])) :=
  pqInputs_files_lookup_common W st extra coins hdisj oneTimePreKeyFile st.oneTime (fun j v =>
    match v with | some sk => CryptoVerification.SignalSession.oneTimeRecordBytes W.C j sk | none => []) k
    (fun j v hj => by unfold encodeDir; simp only [List.mem_append]; left; left; right; exact List.mem_map.mpr ⟨(j, v), hj, rfl⟩)
    (fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "one-time-pre-keys" := by
        rw [← hnorm, normalizePath_oneTime]
        rfl
      rcases pqInputs_files_head_classify W st extra hextra coins he with h | h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨j, hj, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h; done)
      rw [h, normalizePath_oneTime] at hnorm; injection hnorm with _ h2; injection h2 with h3; rwa [bv32_toString_inj h3])

private theorem pqInputs_files_lookup_kyberOneTime (W : PEParams) (st : PqParty)
    (extra : List (String × List (BitVec 8))) (hextra : extra = [] ∨ ∃ b : PublicBundle, extra = b.files bundleDir)
    (coins : List (BitVec 8)) (hdisj : DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile,
      coins)])) (k : BitVec 32) :
    filesOf (encodeDir W st ++ extra ++ [(coinsFile, coins)]) (oneTimeKyberPreKeyFile k) =
      List.lookup k (st.kyberOneTime.map fun (j, v) => (j,
        match v with | some kv => CryptoVerification.SignalSession.kyberRecordBytes j kv | none => [])) :=
  pqInputs_files_lookup_common W st extra coins hdisj oneTimeKyberPreKeyFile st.kyberOneTime (fun j v =>
    match v with | some kv => CryptoVerification.SignalSession.kyberRecordBytes j kv | none => []) k
    (fun j v hj => by unfold encodeDir; simp only [List.mem_append]; left; right; exact List.mem_map.mpr ⟨(j, v), hj, rfl⟩)
    (fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "one-time-kyber-pre-keys" := by
        rw [← hnorm, normalizePath_kyberOneTime]
        rfl
      rcases pqInputs_files_head_classify W st extra hextra coins he with h | h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨j, hj, h⟩ | ⟨_, _, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h; done)
      rw [h, normalizePath_kyberOneTime] at hnorm; injection hnorm with _ h2; injection h2 with h3; rwa [bv32_toString_inj h3])

private theorem pqInputs_files_lookup_lastResort (W : PEParams) (st : PqParty)
    (extra : List (String × List (BitVec 8))) (hextra : extra = [] ∨ ∃ b : PublicBundle, extra = b.files bundleDir)
    (coins : List (BitVec 8)) (hdisj : DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile,
      coins)])) (k : BitVec 32) :
    filesOf (encodeDir W st ++ extra ++ [(coinsFile, coins)]) (lastResortKyberPreKeyFile k) =
      List.lookup k (st.kyberLastResort.map fun (j, kv, _) => (j,
        CryptoVerification.SignalSession.kyberRecordBytes j kv)) :=
  pqInputs_files_lookup_common W st extra coins hdisj lastResortKyberPreKeyFile st.kyberLastResort (fun j v =>
    CryptoVerification.SignalSession.kyberRecordBytes j v.1) k
    (fun j ⟨kv, seen⟩ hj => by unfold encodeDir; simp only [List.mem_append]; right; exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(j, kv, seen), hj, rfl⟩, List.mem_cons_self⟩)
    (fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "last-resort-kyber-pre-keys" := by
        rw [← hnorm, normalizePath_lastResort]
        rfl
      rcases pqInputs_files_head_classify W st extra hextra coins he with h | h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨j, hj, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h; done)
      · rw [h, normalizePath_lastResort] at hnorm
        injection hnorm with _ h2
        injection h2 with h3
        rwa [bv32_toString_inj h3]
      · rw [h, normalizePath_lastResort] at hnorm; injection hnorm with _ h2; injection h2 with h3; exact absurd h3 (toString_ne_toString_baseKeys k.toNat j.toNat))

private theorem pqInputs_files_lookup_baseKeys (W : PEParams) (st : PqParty)
    (extra : List (String × List (BitVec 8))) (hextra : extra = [] ∨ ∃ b : PublicBundle, extra = b.files bundleDir)
    (coins : List (BitVec 8)) (hdisj : DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile,
      coins)])) (k : BitVec 32) :
    filesOf (encodeDir W st ++ extra ++ [(coinsFile, coins)]) (baseKeysFile k) =
      List.lookup k (st.kyberLastResort.map fun (j, _, seen) => (j, baseKeysBytes seen)) :=
  pqInputs_files_lookup_common W st extra coins hdisj baseKeysFile st.kyberLastResort (fun _ v => baseKeysBytes v.2) k
    (fun j ⟨kv, seen⟩ hj => by unfold encodeDir; simp only [List.mem_append]; right; exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(j, kv, seen), hj, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    (fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "last-resort-kyber-pre-keys" := by
        rw [← hnorm, normalizePath_baseKeys]
        rfl
      rcases pqInputs_files_head_classify W st extra hextra coins he with h | h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨j, hj, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h; done)
      · rw [h, normalizePath_baseKeys] at hnorm
        injection hnorm with _ h2
        injection h2 with h3
        exact absurd h3.symm (toString_ne_toString_baseKeys j.toNat k.toNat)
      · rw [h, normalizePath_baseKeys] at hnorm; injection hnorm with _ h2; injection h2 with h3; rwa [toString_baseKeys_inj h3])

private theorem lookup_map_isSome_iff {α β γ : Type} [BEq α] [LawfulBEq α] (k : α) (l : List (α × β)) (f : α × β → γ) :
    (List.lookup k (l.map fun x => (x.1, f x))).isSome = (List.lookup k l).isSome := by
  induction l with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.lookup]
    cases k == x.1 <;> [exact ih; rfl]

private theorem filesOf_eq_of_norm_eq (files : List (String ×
    List (BitVec 8))) {p q : String} (h : Arm64.normalizePath p = Arm64.normalizePath q) :
    filesOf files p = filesOf files q := by
      unfold filesOf fsView Arm64.FsState.files Arm64.FsState.getEntry
      rw [h]

private theorem fs_files_eq_some_of_fsView_eq_some {fs : Arm64.FsState} {p : String} {bs : List (BitVec 8)}
    (h : fsView fs p = some bs) :
    fs.files p = some (.file bs) := by
  unfold fsView at h
  split at h
  · cases h
  cases hf : fs.files p with
  | none =>
    rw [hf] at h
    cases h
  | some e =>
    rw [hf] at h
    cases e with
    | dir => cases h
    | file _ =>
      injection h with hbs
      subst hbs
      rfl

private theorem filesOf_eq_of_pqInputs_fsReadEquiv (W : PEParams)
    {st₁ st₂ : PqParty} (hwf₁ : PqxdhPartyInSpecDomain W st₁) (hwf₂ : PqxdhPartyInSpecDomain W st₂)
    {cmd₁ cmd₂ : Cmd} {extra₁ extra₂ : List (String × List (BitVec 8))}
    (hex₁ : extra₁ = [] ∨ ∃ b : PublicBundle, extra₁ = b.files bundleDir)
    (hex₂ : extra₂ = [] ∨ ∃ b : PublicBundle, extra₂ = b.files bundleDir)
    {coins₁ coins₂ stdin₁ stdin₂ : List (BitVec 8)}
    (hFs : FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁)))
                       (Arm64.Process.initFsState (cliProcessInputs (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂)))) :
    filesOf (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁).files =
      filesOf (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).files := by
  obtain ⟨hdisj₁, hp₁⟩ := disjointFiles_pqInputs_files W st₁ hwf₁ extra₁ hex₁ coins₁
  obtain ⟨hdisj₂, hp₂⟩ := disjointFiles_pqInputs_files W st₂ hwf₂ extra₂ hex₂ coins₂
  have hNonBk : ∀ p, isPublicPath p = false → ¬ isBaseKeysPath p →
      filesOf (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁).files p =
        filesOf (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).files p := fun p hpub hnbk => by
    rw [← fsView_initFsState_cliProcessInputs, ← fsView_initFsState_cliProcessInputs]
    unfold fsView
    rw [hFs.1 p hpub hnbk]
  funext p
  by_cases hpub : isPublicPath p = true
  · unfold pqInputs
    dsimp only
    rw [filesOf_not_mem (not_isPublicPath_mem_ne hp₁ hpub), filesOf_not_mem (not_isPublicPath_mem_ne hp₂ hpub)]
  · have hpubF := Bool.eq_false_iff.mpr hpub
    by_cases hbk : isBaseKeysPath p
    · rcases hbk with ⟨k, hknorm⟩
      rw [filesOf_eq_of_norm_eq _ hknorm, filesOf_eq_of_norm_eq _ hknorm]
      have hlrEq : filesOf (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁).files (lastResortKyberPreKeyFile k) =
          filesOf (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).files (lastResortKyberPreKeyFile k) :=
        hNonBk _ (by unfold isPublicPath; rw [normalizePath_lastResort]; rfl) fun ⟨j, hj⟩ => by
          rw [normalizePath_lastResort, normalizePath_baseKeys] at hj
          injection hj with _ h2
          injection h2 with h3
          exact toString_ne_toString_baseKeys k.toNat j.toNat h3
      have hPres : ∀ {st : PqParty} {cmd : Cmd} {extra : List _} (hex : extra = [] ∨ ∃ b : PublicBundle,
        extra = b.files bundleDir)
          {coins stdin : List (BitVec 8)} (hd : DisjointFiles (encodeDir W st ++ extra ++ [(coinsFile, coins)])),
          (filesOf (pqInputs W st cmd extra coins stdin).files (baseKeysFile k)).isSome =
          (filesOf (pqInputs W st cmd extra coins stdin).files (lastResortKyberPreKeyFile k)).isSome :=
            fun {st _ _} hex {_ _} hd => by
        unfold pqInputs
        dsimp only
        rw [pqInputs_files_lookup_baseKeys W st _ hex _ hd k, pqInputs_files_lookup_lastResort W st _ hex _ hd k]
        exact (lookup_map_isSome_iff k st.kyberLastResort (fun x => baseKeysBytes x.2.2)).trans
          (lookup_map_isSome_iff k st.kyberLastResort (fun x =>
            CryptoVerification.SignalSession.kyberRecordBytes x.1 x.2.1)).symm
      have hPresEq : (filesOf (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁).files (baseKeysFile k)).isSome =
          (filesOf (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).files (baseKeysFile k)).isSome := by
        rw [hPres hex₁ hdisj₁, hPres hex₂ hdisj₂, hlrEq]
      cases hb1 : filesOf (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁).files (baseKeysFile k) with
      | none =>
        cases hb2 : filesOf (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).files (baseKeysFile k) with
        | none => rfl
        | some _ =>
          rw [hb1, hb2] at hPresEq
          cases hPresEq
      | some _ =>
        cases hb2 : filesOf (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).files (baseKeysFile k) with
        | none =>
          rw [hb1, hb2] at hPresEq
          cases hPresEq
        | some _ =>
          have hf1 := fs_files_eq_some_of_fsView_eq_some (by rw [fsView_initFsState_cliProcessInputs]; exact hb1)
          have hf2 := fs_files_eq_some_of_fsView_eq_some (by rw [fsView_initFsState_cliProcessInputs]; exact hb2)
          rcases hFs.2 k with hEq | ⟨h1e, h2e⟩
          · rw [hf1, hf2] at hEq
            exact congrArg some (AsmCore.FsEntry.file.inj (Option.some.inj hEq))
          · rw [hf1] at h1e
            rw [hf2] at h2e
            rcases h1e with h1e | h1e
            · cases h1e
            rcases h2e with h2e | h2e
            · cases h2e
            rw [AsmCore.FsEntry.file.inj (Option.some.inj h1e), AsmCore.FsEntry.file.inj (Option.some.inj h2e)]
    · exact hNonBk p hpubF hbk

private theorem encodeDir_eq_of_sorted_filesOf_eq (W : PEParams)
    {st₁ st₂ : PqParty} (hParty : st₁.party = st₂.party)
    (hwf₁ : PqxdhPartyInSpecDomain W st₁) (hsort₁ : PqPartySorted st₁)
    (hwf₂ : PqxdhPartyInSpecDomain W st₂) (hsort₂ : PqPartySorted st₂)
    {extra₁ extra₂ : List (String × List (BitVec 8))}
    (hex₁ : extra₁ = [] ∨ ∃ b : PublicBundle, extra₁ = b.files bundleDir)
    (hex₂ : extra₂ = [] ∨ ∃ b : PublicBundle, extra₂ = b.files bundleDir)
    {coins₁ coins₂ : List (BitVec 8)}
    (hEq : filesOf (encodeDir W st₁ ++ extra₁ ++ [(coinsFile,
      coins₁)]) = filesOf (encodeDir W st₂ ++ extra₂ ++ [(coinsFile, coins₂)])) :
    encodeDir W st₁ = encodeDir W st₂ ∧ coins₁ = coins₂ := by
  have hd₁ := (disjointFiles_pqInputs_files W st₁ hwf₁ extra₁ hex₁ coins₁).1
  have hd₂ := (disjointFiles_pqInputs_files W st₂ hwf₂ extra₂ hex₂ coins₂).1
  have hFileEq : ∀ p b₁ b₂, (p, b₁) ∈ encodeDir W st₁ ++ extra₁ ++ [(coinsFile, coins₁)] →
      (p, b₂) ∈ encodeDir W st₂ ++ extra₂ ++ [(coinsFile, coins₂)] → b₁ = b₂ := fun p b₁ b₂ h1 h2 => by
    have h := congrFun hEq p
    rw [filesOf_disjoint_mem hd₁ h1, filesOf_disjoint_mem hd₂ h2] at h
    exact Option.some.inj h
  have hIdkp : CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
    ⟨CryptoVerification.E2E.djbKey (CryptoVerification.E2E.keyPairOf W.C st₁.me.idPriv).publicKey.bytes,
    st₁.me.idPriv.toList⟩ =
      CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨CryptoVerification.E2E.djbKey (CryptoVerification.E2E.keyPairOf W.C st₂.me.idPriv).publicKey.bytes,
        st₂.me.idPriv.toList⟩ :=
    hFileEq identityKeyPairFile _ _ (by simp [encodeDir]) (by simp [encodeDir])
  have hReg : CryptoVerification.SignalSession.le32 st₁.me.regId = CryptoVerification.SignalSession.le32 st₂.me.regId :=
    hFileEq registrationIdFile _ _ (by simp [encodeDir]) (by simp [encodeDir])
  have hCoins := hFileEq coinsFile coins₁ coins₂ (by simp) (by simp)
  have hPeerNone : ∀ (st : PqParty) extra (hex : extra = [] ∨ ∃ b : PublicBundle,
    extra = b.files bundleDir) coins, st.peerId = none →
      filesOf (encodeDir W st ++ extra ++ [(coinsFile,
        coins)]) (identityFile (partyAddressName st.party.other)) = none := fun st extra hex coins hpn =>
    filesOf_not_mem fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "identities" := by
        rw [← hnorm, normalizePath_identity]
        rfl
      rcases pqInputs_files_head_classify W st extra hex coins he with h
        | h | h | h | ⟨h, _⟩ | ⟨_, hsome⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h)
      rw [hpn] at hsome
      cases hsome
  have hSessNone : ∀ (st : PqParty) extra (hex : extra = [] ∨ ∃ b : PublicBundle,
    extra = b.files bundleDir) coins, st.session = none →
      filesOf (encodeDir W st ++ extra ++ [(coinsFile,
        coins)]) (sessionFile (partyAddress st.party.other)) = none := fun st extra hex coins hsn =>
    filesOf_not_mem fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "sessions" := by
        rw [← hnorm, normalizePath_session]
        rfl
      rcases pqInputs_files_head_classify W st extra hex coins he with h
        | h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hsome⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h)
      rw [hsn] at hsome
      cases hsome
  have hMapEq : ∀ {α : Type} (l₁ l₂ : List (BitVec 32 × α)) (valOf : BitVec 32 → α →
    List (BitVec 8)) (pathOf : BitVec 32 → String),
      (l₁.map (·.1.toNat)).Pairwise (· < ·) → (l₂.map (·.1.toNat)).Pairwise (· < ·) →
      (∀ k, List.lookup k (l₁.map fun (j, v) => (j, valOf j v)) = List.lookup k (l₂.map fun (j, v) => (j, valOf j v))) →
      l₁.map (fun (i, v) => (pathOf i, valOf i v)) = l₂.map (fun (i, v) => (pathOf i,
        valOf i v)) := fun l₁ l₂ valOf pathOf hs₁ hs₂ hlk => by
    have hL := pairwise_lt_list_eq_of_lookup_eq (by rw [List.map_map]; exact hs₁) (by rw [List.map_map]; exact hs₂) hlk
    have h := congrArg (List.map fun (p : BitVec 32 × List (BitVec 8)) => (pathOf p.1, p.2)) hL
    rw [List.map_map, List.map_map] at h
    exact (List.map_congr_left fun ⟨_, _⟩ _ => rfl).trans (h.trans (List.map_congr_left fun ⟨_, _⟩ _ => rfl))
  have hSigned := hMapEq st₁.signed st₂.signed
    (CryptoVerification.SignalSession.signedRecordBytes W.C) signedPreKeyFile hsort₁.1 hsort₂.1
    fun k => by
      rw [← pqInputs_files_lookup_signed W st₁ extra₁ hex₁ coins₁ hd₁ k,
        ← pqInputs_files_lookup_signed W st₂ extra₂ hex₂ coins₂ hd₂ k, hEq]
  have hOneTime := hMapEq st₁.oneTime st₂.oneTime (fun j v =>
    match v with | some sk => CryptoVerification.SignalSession.oneTimeRecordBytes W.C j sk | none => []) oneTimePreKeyFile hsort₁.2.1 hsort₂.2.1
    fun k => by
      rw [← pqInputs_files_lookup_oneTime W st₁ extra₁ hex₁ coins₁ hd₁ k,
        ← pqInputs_files_lookup_oneTime W st₂ extra₂ hex₂ coins₂ hd₂ k, hEq]
  have hKyberOT := hMapEq st₁.kyberOneTime st₂.kyberOneTime (fun j v =>
    match v with | some kv => CryptoVerification.SignalSession.kyberRecordBytes j kv | none => []) oneTimeKyberPreKeyFile hsort₁.2.2.1 hsort₂.2.2.1
    fun k => by
      rw [← pqInputs_files_lookup_kyberOneTime W st₁ extra₁ hex₁ coins₁ hd₁ k,
        ← pqInputs_files_lookup_kyberOneTime W st₂ extra₂ hex₂ coins₂ hd₂ k, hEq]
  have hKyberLR :
      (st₁.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i,
        CryptoVerification.SignalSession.kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten =
      (st₂.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i,
        CryptoVerification.SignalSession.kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten := by
    have hpair : ∀ k (l : List (BitVec 32 × CryptoVerification.SignalSession.PqKyberKey × List (BitVec 32 ×
      List.Vector (BitVec 8) 32))),
        List.lookup k (l.map fun (j, kv, seen) => (j, (CryptoVerification.SignalSession.kyberRecordBytes j kv,
          baseKeysBytes seen))) =
        match List.lookup k (l.map fun (j, kv, _) => (j, CryptoVerification.SignalSession.kyberRecordBytes j kv)),
              List.lookup k (l.map fun (j, _, seen) => (j, baseKeysBytes seen)) with
        | some b1, some b2 => some (b1, b2) | _, _ => none := fun k l => by
      induction l with
      | nil => rfl
      | cons x _ ih =>
        simp only [List.map_cons, List.lookup]
        cases k == x.1 <;> [exact ih; rfl]
    have hL := pairwise_lt_list_eq_of_lookup_eq
      (l₁ := st₁.kyberLastResort.map fun (j, kv, seen) => (j, CryptoVerification.SignalSession.kyberRecordBytes j kv,
        baseKeysBytes seen))
      (l₂ := st₂.kyberLastResort.map fun (j, kv, seen) => (j, CryptoVerification.SignalSession.kyberRecordBytes j kv,
        baseKeysBytes seen))
      (by rw [List.map_map]; exact hsort₁.2.2.2) (by rw [List.map_map]; exact hsort₂.2.2.2)
      fun k => by rw [hpair, hpair, ← pqInputs_files_lookup_lastResort W st₁ extra₁ hex₁ coins₁ hd₁ k, ← pqInputs_files_lookup_lastResort W st₂ extra₂ hex₂ coins₂ hd₂ k,
        ← pqInputs_files_lookup_baseKeys W st₁ extra₁ hex₁ coins₁ hd₁ k,
          ← pqInputs_files_lookup_baseKeys W st₂ extra₂ hex₂ coins₂ hd₂ k, hEq]
    have h := congrArg (List.map fun (p : BitVec 32 × List (BitVec 8) × List (BitVec 8)) =>
      [(lastResortKyberPreKeyFile p.1, p.2.1), (baseKeysFile p.1, p.2.2)]) hL
    rw [List.map_map, List.map_map] at h
    exact congrArg List.flatten ((List.map_congr_left fun ⟨_, _,
      _⟩ _ => rfl).trans (h.trans (List.map_congr_left fun ⟨_, _, _⟩ _ => rfl)))
  refine ⟨?_, hCoins⟩
  unfold encodeDir
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (by rw [hParty, hIdkp, hReg]) ?_) ?_) hSigned) hOneTime) hKyberOT) hKyberLR
  · cases hp1 : st₁.peerId with
    | none =>
      cases hp2 : st₂.peerId with
      | none => rfl
      | some k2 =>
        have h := congrFun hEq (identityFile (partyAddressName st₁.party.other))
        rw [hPeerNone st₁ extra₁ hex₁ coins₁ hp1, hParty,
          filesOf_disjoint_mem hd₂ (by simp [encodeDir, hp2] : (_, k2.serialize) ∈ _)] at h
        cases h
    | some k1 =>
      cases hp2 : st₂.peerId with
      | none =>
        have h := congrFun hEq (identityFile (partyAddressName st₁.party.other))
        rw [filesOf_disjoint_mem hd₁ (by simp [encodeDir, hp1] : (_, k1.serialize) ∈ _), hParty,
          hPeerNone st₂ extra₂ hex₂ coins₂ hp2] at h
        cases h
      | some k2 =>
        dsimp only
        rw [hParty, hFileEq (identityFile (partyAddressName st₂.party.other)) k1.serialize k2.serialize
          (by rw [← hParty]; simp [encodeDir, hp1]) (by simp [encodeDir, hp2])]
  · cases hs1 : st₁.session with
    | none =>
      cases hs2 : st₂.session with
      | none => rfl
      | some xg2 =>
        have h := congrFun hEq (sessionFile (partyAddress st₁.party.other))
        rw [hSessNone st₁ extra₁ hex₁ coins₁ hs1, hParty,
          filesOf_disjoint_mem hd₂
          (by simp [encodeDir, hs2] : (_, CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xg2.1) xg2.2) ∈ _)] at h
        cases h
    | some xg1 =>
      cases hs2 : st₂.session with
      | none =>
        have h := congrFun hEq (sessionFile (partyAddress st₁.party.other))
        rw [filesOf_disjoint_mem hd₁
          (by simp [encodeDir, hs1] : (_, CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xg1.1) xg1.2) ∈ _),
          hParty, hSessNone st₂ extra₂ hex₂ coins₂ hs2] at h
        cases h
      | some xg2 =>
        dsimp only; rw [hParty,
          hFileEq (sessionFile (partyAddress st₂.party.other)) (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ =>
          xg1.1) xg1.2)
          (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ =>
            xg2.1) xg2.2) (by rw [← hParty]; simp [encodeDir, hs1]) (by simp [encodeDir, hs2])]

private theorem bundle_files_eq_of_filesOf_eq (W : PEParams)
    {st₁ st₂ : PqParty} (hwf₁ : PqxdhPartyInSpecDomain W st₁) (hwf₂ : PqxdhPartyInSpecDomain W st₂)
    (b₁ b₂ : PublicBundle) (coins₁ coins₂ : List (BitVec 8))
    (hEq : filesOf (encodeDir W st₁ ++ b₁.files bundleDir ++ [(coinsFile, coins₁)]) =
           filesOf (encodeDir W st₂ ++ b₂.files bundleDir ++ [(coinsFile, coins₂)])) :
    b₁.files bundleDir = b₂.files bundleDir := by
  have hd₁ := (disjointFiles_pqInputs_files W st₁ hwf₁ (b₁.files bundleDir) (Or.inr ⟨b₁, rfl⟩) coins₁).1
  have hd₂ := (disjointFiles_pqInputs_files W st₂ hwf₂ (b₂.files bundleDir) (Or.inr ⟨b₂, rfl⟩) coins₂).1
  have hB : ∀ p v₁ v₂, (p, v₁) ∈ b₁.files bundleDir → (p, v₂) ∈ b₂.files bundleDir → v₁ = v₂ := fun p v₁ v₂ h1 h2 => by
    have h := congrFun hEq p
    rw [filesOf_disjoint_mem hd₁ (List.mem_append_left _ (List.mem_append_right _ h1)),
        filesOf_disjoint_mem hd₂ (List.mem_append_left _ (List.mem_append_right _ h2))] at h; exact Option.some.inj h
  have hOpkNone : ∀ (st : PqParty) (b : PublicBundle) coins, b.oneTime = none →
      filesOf (encodeDir W st ++ b.files bundleDir ++ [(coinsFile,
        coins)]) (bundleDir ++ "/one-time-pre-key") = none := fun st b coins hbn =>
    filesOf_not_mem fun e he hnorm => by
      have hhead : (Arm64.normalizePath e.1).head? = some "bundle" := by
        rw [← hnorm, normalizePath_bundle_opk]
        rfl
      rcases pqInputs_files_head_classify W st (b.files bundleDir) (Or.inr ⟨b, rfl⟩) coins he with
        h | h | h | h | ⟨_, hex⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h | h⟩
      all_goals try ((first | rw [hhead] at h | rw [h] at hhead); simp at hhead h)
      unfold PublicBundle.files at hex
      rw [hbn] at hex
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hex
      rcases hex with rfl | rfl | rfl | rfl
      · rw [normalizePath_bundle_id, normalizePath_bundle_opk] at hnorm
        simp at hnorm
      · rw [normalizePath_bundle_reg, normalizePath_bundle_opk] at hnorm
        simp at hnorm
      · rw [normalizePath_bundle_spk, normalizePath_bundle_opk] at hnorm
        simp at hnorm
      · rw [normalizePath_bundle_kpk, normalizePath_bundle_opk] at hnorm
        simp at hnorm
  unfold PublicBundle.files
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [hB (bundleDir ++
      "/identity-key") b₁.identityKey b₂.identityKey (by simp [PublicBundle.files]) (by simp [PublicBundle.files]),
        hB (bundleDir ++
          "/registration-id") (CryptoVerification.SignalSession.le32 b₁.registrationId)
          (CryptoVerification.SignalSession.le32 b₂.registrationId) (by simp [PublicBundle.files])
          (by simp [PublicBundle.files]),
        hB (bundleDir ++ "/signed-pre-key") (CryptoVerification.SignalSession.le32 b₁.signedId ++ b₁.signedKey ++
          b₁.signedSig) (CryptoVerification.SignalSession.le32 b₂.signedId ++ b₂.signedKey ++
          b₂.signedSig) (by simp [PublicBundle.files]) (by simp [PublicBundle.files]),
        hB (bundleDir ++ "/kyber-pre-key") (CryptoVerification.SignalSession.le32 b₁.kyberId ++ b₁.kyberKey ++
          b₁.kyberSig) (CryptoVerification.SignalSession.le32 b₂.kyberId ++ b₂.kyberKey ++
          b₂.kyberSig) (by simp [PublicBundle.files]) (by simp [PublicBundle.files])]
  · cases ho1 : b₁.oneTime with
    | none =>
      cases ho2 : b₂.oneTime with
      | none => rfl
      | some o2 =>
        have h := congrFun hEq (bundleDir ++ "/one-time-pre-key")
        rw [hOpkNone st₁ b₁ coins₁ ho1,
          filesOf_disjoint_mem hd₂
          (by simp [PublicBundle.files, ho2] : (_, CryptoVerification.SignalSession.le32 o2.1 ++ o2.2) ∈ _)] at h
        cases h
    | some o1 =>
      cases ho2 : b₂.oneTime with
      | none =>
        have h := congrFun hEq (bundleDir ++ "/one-time-pre-key")
        rw [filesOf_disjoint_mem hd₁
          (by simp [PublicBundle.files, ho1] : (_, CryptoVerification.SignalSession.le32 o1.1 ++ o1.2) ∈ _),
          hOpkNone st₂ b₂ coins₂ ho2] at h
        cases h
      | some o2 =>
        dsimp only
        rw [hB (bundleDir ++ "/one-time-pre-key") (CryptoVerification.SignalSession.le32 o1.1 ++
          o1.2) (CryptoVerification.SignalSession.le32 o2.1 ++
          o2.2) (by simp [PublicBundle.files, ho1]) (by simp [PublicBundle.files, ho2])]

private theorem cliPqxdhSpecInputsSorted_eq_of_fsReadEquiv (W : PEParams) {i₁ i₂ : Inputs}
    (h₁ : CliPqxdhSpecInputsSorted W i₁) (h₂ : CliPqxdhSpecInputsSorted W i₂)
    (hArgv : i₁.argv = i₂.argv) (hStdin : i₁.stdin = i₂.stdin)
    (hFs : FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁)) (Arm64.Process.initFsState
      (cliProcessInputs i₂))) :
    i₁ = i₂ := by
  rcases h₁ with ⟨st₁, hwf₁, hsort₁, hc₁⟩
  rcases h₂ with ⟨st₂, hwf₂, hsort₂, hc₂⟩
  have hUnpack : ∀ {st : PqParty} {i : Inputs},
      ((st.session = none ∧ ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
        i = pqInitInputs W st b t) ∨
       (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64), m.length < 2 ^ 32 ∧ i = pqSendInputs W st m r) ∨
       (∃ (c : List (BitVec 8)) (rc : BitVec 256), c.length < 2 ^ 32 ∧ i = pqRecvInputs W st (wireWhisper :: c) rc) ∨
       (∃ (m : PreKeyMessageFields) (rc : BitVec 256), m.inner.length + 2048 < 2 ^ 32 ∧ (∀ x g, st.session = some (x,
         g) → PqSessionMatches x g m) ∧ i = pqRecvInputs W st (wirePrekey :: m.bytes) rc) ∨
       (∃ (c : List (BitVec 8)) (rc : BitVec 256),
         c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧ c.head? ≠ some wirePrekey ∧ i = pqRecvInputs W st c rc) ∨
       (∃ (body : List (BitVec 8)) (rc : BitVec 256),
         body.length < 2 ^ 32 ∧ PksmRejectedAt st body ∧ i = pqRecvInputs W st (wirePrekey :: body) rc)) →
      ∃ (cmd : Cmd) (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8)),
        i = pqInputs W st cmd extra coins stdin ∧ i.argv[1]? = some (partyAddress st.party.other).text ∧
        ((i.argv.head? = some "init" ∧ i.dirs = CryptoVerification.SignalSession.partyDirs ++ [bundleDir] ∧
          ∃ b : PublicBundle, extra = b.files bundleDir) ∨
         (i.argv.head? ≠ some "init" ∧ i.dirs = CryptoVerification.SignalSession.partyDirs ∧ extra = [])) :=
           fun hc => by
    rcases hc with ⟨_, b, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, rfl, rfl, Or.inl ⟨rfl, rfl, publicBundleOf b, rfl⟩⟩
    · exact ⟨_, _, _, _, rfl, rfl, Or.inr ⟨by simp [pqSendInputs, pqInputs, Cmd.argv], rfl, rfl⟩⟩
    all_goals exact ⟨_, _, _, _, rfl, rfl, Or.inr ⟨by simp [pqRecvInputs, pqInputs, Cmd.argv], rfl, rfl⟩⟩
  rcases hUnpack hc₁ with ⟨cmd₁, extra₁, coins₁, stdin₁, rfl, harg1₁, hkind₁⟩
  rcases hUnpack hc₂ with ⟨cmd₂, extra₂, coins₂, stdin₂, rfl, harg1₂, hkind₂⟩
  have hParty : st₁.party = st₂.party := by
    have h1 : (partyAddress st₁.party.other).text = (partyAddress st₂.party.other).text :=
      Option.some.inj (harg1₁.symm.trans ((congrArg (fun l => l[1]?) hArgv).trans harg1₂))
    cases hp1 : st₁.party <;> cases hp2 : st₂.party
    · rfl
    · rw [hp1, hp2] at h1
      unfold partyAddress Address.text at h1
      dsimp only [Party.other] at h1
      rw [toString_one] at h1
      exact absurd h1 (by decide)
    · rw [hp1, hp2] at h1
      unfold partyAddress Address.text at h1
      dsimp only [Party.other] at h1
      rw [toString_one] at h1
      exact absurd h1 (by decide)
    · rfl
  have hex₁ := hkind₁.elim (fun ⟨_, _, hb⟩ => Or.inr hb) (fun ⟨_, _, he⟩ => Or.inl he)
  have hex₂ := hkind₂.elim (fun ⟨_, _, hb⟩ => Or.inr hb) (fun ⟨_, _, he⟩ => Or.inl he)
  have hFilesOfEq := filesOf_eq_of_pqInputs_fsReadEquiv W hwf₁ hwf₂ hex₁ hex₂ hFs
  obtain ⟨hDirEq, hCoinsEq⟩ := encodeDir_eq_of_sorted_filesOf_eq W hParty hwf₁ hsort₁ hwf₂ hsort₂ hex₁ hex₂ hFilesOfEq
  have ⟨hDirsEq, hExtraEq⟩ : (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁).dirs =
    (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).dirs ∧ extra₁ = extra₂ := by
    rcases hkind₁ with ⟨ha1, hd1, b1,
      rfl⟩ | ⟨ha1, hd1, rfl⟩ <;> rcases hkind₂ with ⟨ha2, hd2, b2, rfl⟩ | ⟨ha2, hd2, rfl⟩
    · exact ⟨hd1.trans hd2.symm, bundle_files_eq_of_filesOf_eq W hwf₁ hwf₂ b1 b2 coins₁ coins₂ hFilesOfEq⟩
    · rw [hArgv] at ha1
      exact absurd ha1 ha2
    · rw [← hArgv] at ha2
      exact absurd ha2 ha1
    · exact ⟨hd1.trans hd2.symm, rfl⟩
  have hFilesEq : (pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁).files =
    (pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂).files := by
    unfold pqInputs
    dsimp only
    rw [hDirEq, hExtraEq, hCoinsEq]
  cases h1 : pqInputs W st₁ cmd₁ extra₁ coins₁ stdin₁
  cases h2 : pqInputs W st₂ cmd₂ extra₂ coins₂ stdin₂
  rw [h1, h2] at hArgv hStdin hDirsEq hFilesEq
  dsimp only at hArgv hStdin hDirsEq hFilesEq
  subst hArgv hStdin hDirsEq hFilesEq
  rfl

private theorem cliPqxdhSpecInputs_of_pqModelRun_isSome (X : UnreachedPqxdhPrimitives) (W : PEParams)
    {i : Inputs} (h : (pqModelRun X W i).isSome = true) : CliPqxdhSpecInputs W i := by
  unfold pqModelRun at h
  by_cases h1 : ∃ p, CryptoVerification.SignalSession.InitWitness W i p
  · rcases h1 with ⟨⟨st, b, t⟩, hwf, hsess, rfl⟩
    exact ⟨st, hwf, Or.inl ⟨hsess, b, t, rfl⟩⟩
  · by_cases h2 : ∃ p, CryptoVerification.SignalSession.SendWitness W i p
    · rcases h2 with ⟨⟨st, m, r⟩, hwf, hm, rfl⟩
      exact ⟨st, hwf, Or.inr (Or.inl ⟨m, r, hm, rfl⟩)⟩
    · by_cases h3 : ∃ p, CryptoVerification.SignalSession.RecvWhisperWitness W i p
      · rcases h3 with ⟨⟨st, c, rc⟩, hwf, hc, rfl⟩
        exact ⟨st, hwf, Or.inr (Or.inr (Or.inl ⟨c, rc, hc, rfl⟩))⟩
      · by_cases h4 : ∃ p, CryptoVerification.SignalSession.RecvPrekeyWitness W i p
        · rcases h4 with ⟨⟨st, m, rc⟩, hwf, hm, hmatch, rfl⟩
          exact ⟨st, hwf, Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hm, hmatch, rfl⟩)))⟩
        · by_cases h5 : ∃ p, CryptoVerification.SignalSession.RecvOtherWitness W i p
          · rcases h5 with ⟨⟨st, c, rc⟩, hwf, hc, hnw, hnp, rfl⟩
            exact ⟨st, hwf, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rc, hc, hnw, hnp, rfl⟩))))⟩
          · by_cases h6 : ∃ p, CryptoVerification.SignalSession.RecvPrekeyRejectWitness W i p
            · rcases h6 with ⟨⟨st, body, rc⟩, hwf, hbody, hrej, rfl⟩
              exact ⟨st, hwf, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨body, rc, hbody, hrej, rfl⟩))))⟩
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at h
              cases h

private theorem pqxdhExpectedOutcome_public_unchanged (W : PEParams) (i : Inputs)
    (hp : ∀ e ∈ i.files, IsPqPath e.1) (r : Option (Option (PqParty × List (BitVec 8)))) :
    ∀ c out fs, pqxdhExpectedOutcome W i r = .exited c out fs → ∀ p, isPublicPath p = true → fs p =
      filesOf i.files p := by
  intro c out fs hEq p hpub
  rcases r with _ | (_ | ⟨st', _⟩)
  · unfold pqxdhExpectedOutcome observe at hEq
    cases hEq
  · unfold pqxdhExpectedOutcome observe at hEq
    dsimp only [Option.map] at hEq
    injection hEq with _ _ hfs
    rw [← hfs]
  · unfold pqxdhExpectedOutcome observe at hEq
    dsimp only [Option.map] at hEq
    injection hEq with _ _ hfs
    subst hfs
    have hpAll : ∀ e ∈ i.files ++ encodeDir W st', IsPqPath e.1 := fun e he =>
      (List.mem_append.mp he).elim (hp e) (encodeDir_isPqPath W st' e)
    rw [filesOf_not_mem (not_isPublicPath_mem_ne hpAll hpub), filesOf_not_mem (not_isPublicPath_mem_ne hp hpub)]

private theorem outcome_info_of_cliPqxdhSpecInputs (X : UnreachedPqxdhPrimitives) (W : PEParams)
    {i : Inputs} (hi : CliPqxdhSpecInputs W i) :
    ∃ oₘ, pqModelRun X W i = some oₘ ∧
      (∀ c out fs, oₘ = .exited c out fs → ∀ p, isPublicPath p = true → fs p = filesOf i.files p) ∧
      i.argv.head? ≠ some "keygen" := by
  rcases hi with ⟨st, hwf, hcase⟩
  have hMod := cliSpecPq_pqModelRun X W st hwf
  rcases hcase with ⟨hsess, b, t,
    rfl⟩ | ⟨m, r, hm, rfl⟩ | ⟨c, rc, hc, rfl⟩ | ⟨m, rc, hm, hmatch, rfl⟩ | ⟨c, rc, hc, hnw, hnp, rfl⟩ |
    ⟨body, rc, hbody, hrej, rfl⟩
  · exact ⟨_, hMod.1 b t hsess, pqxdhExpectedOutcome_public_unchanged W _
      (disjointFiles_pqInputs_files W st hwf ((publicBundleOf b).files bundleDir) (Or.inr ⟨publicBundleOf b,
        rfl⟩) t.toList).2 _,
      by simp [pqInitInputs, pqInputs, Cmd.argv]⟩
  · have hM := hMod.2.1 m r hm
    split_ifs at hM
    all_goals exact ⟨_,
      hM, by first | exact (fun _ _ _ hEq _ _ => by injection hEq with _ _ hfs; rw [← hfs]) | exact pqxdhExpectedOutcome_public_unchanged W _ (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) r.toList).2 _,
      by simp [pqSendInputs, pqInputs, Cmd.argv]⟩
  · have hM := hMod.2.2.1 c rc hc
    split_ifs at hM
    all_goals exact ⟨_,
      hM, by first | exact (fun _ _ _ hEq _ _ => by injection hEq with _ _ hfs; rw [← hfs]) | exact pqxdhExpectedOutcome_public_unchanged W _ (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) _).2 _,
      by simp [pqRecvInputs, pqInputs, Cmd.argv]⟩
  · have hM := hMod.2.2.2.1 m rc hm hmatch
    split_ifs at hM
    all_goals exact ⟨_,
      hM, by first | exact (fun _ _ _ hEq _ _ => by injection hEq with _ _ hfs; rw [← hfs]) | exact pqxdhExpectedOutcome_public_unchanged W _ (disjointFiles_pqInputs_files W st hwf [] (Or.inl rfl) _).2 _,
      by simp [pqRecvInputs, pqInputs, Cmd.argv]⟩
  · have hM := hMod.2.2.2.2.1 c rc hc hnw hnp
    split_ifs at hM
    all_goals exact ⟨_, hM,
      fun _ _ _ hEq _ _ => by injection hEq with _ _ hfs; rw [← hfs], by simp [pqRecvInputs, pqInputs, Cmd.argv]⟩
  · have hM := hMod.2.2.2.2.2 body rc hbody hrej
    split_ifs at hM
    all_goals exact ⟨_, hM,
      fun _ _ _ hEq _ _ => by injection hEq with _ _ hfs; rw [← hfs], by simp [pqRecvInputs, pqInputs, Cmd.argv]⟩

private theorem pqModelRunWithKeygen_of_cliPqxdhSpecInputs_fsReadEquiv
    (X : UnreachedPqxdhPrimitives) (W : PEParams) {i₁ i₂ : Inputs}
    (hi₁ : CliPqxdhSpecInputs W i₁) (hValid₂ : InputsFsValid i₂) (hArgv : i₁.argv = i₂.argv) (hStdin : i₁.stdin =
      i₂.stdin)
    (hFs : FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁)) (Arm64.Process.initFsState
      (cliProcessInputs i₂))) :
    ∃ o₁ o₂, pqModelRun X W i₁ = some o₁ ∧ pqModelRunWithKeygen X W i₁ = some o₁ ∧
      pqModelRunWithKeygen X W i₂ = some o₂ ∧ OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂ := by
  rcases outcome_info_of_cliPqxdhSpecInputs X W hi₁ with ⟨o₁, hMod₁, hPub₁, hNotKg₁⟩
  have hRun₁ := pqModelRunWithKeygen_of_pqModelRun hNotKg₁ hMod₁
  have hNotKg₂ : i₂.argv.head? ≠ some "keygen" := by
    rw [← hArgv]
    exact hNotKg₁
  have hnoKg₂ : ¬ ∃ (P : Party) (n : Nat), n ≤ 100 ∧ ∃ t : List.Vector (BitVec 8) (keygenTapeLen n), i₂ =
    pqKeygenInputs P n t := by
    rintro ⟨_, _, _, _, rfl⟩
    exact hNotKg₂ rfl
  rcases exists_sorted_of_cliPqxdhSpecInputs X W hi₁ with ⟨i₁S, hS₁, hArgv₁S, hStdin₁S, hEnt₁S, hFiles₁S, hMod₁S⟩
  have hFs₁S_₂ := fsReadEquiv_trans (fsReadEquiv_of_entries_eq hEnt₁S) hFs
  by_cases hm2 : (pqModelRun X W i₂).isSome = true
  · rcases exists_sorted_of_cliPqxdhSpecInputs X W (cliPqxdhSpecInputs_of_pqModelRun_isSome X W hm2) with ⟨i₂S,
      hS₂, hArgv₂S, hStdin₂S, hEnt₂S, hFiles₂S, hMod₂S⟩
    have hiSEq := cliPqxdhSpecInputsSorted_eq_of_fsReadEquiv W hS₁ hS₂ (hArgv₁S.trans (hArgv.trans hArgv₂S.symm))
      (hStdin₁S.trans (hStdin.trans hStdin₂S.symm)) (fsReadEquiv_trans hFs₁S_₂ (fsReadEquiv_of_entries_eq hEnt₂S.symm))
    refine ⟨o₁, o₁, hMod₁, hRun₁, pqModelRunWithKeygen_of_pqModelRun hNotKg₂ (by rw [← hMod₂S, ← hiSEq, hMod₁S, hMod₁]),
      ?_⟩
    rw [show filesOf i₂.files = filesOf i₁.files by rw [← hFiles₂S, ← hiSEq, hFiles₁S]]
    cases o₁ with
    | aborted => trivial
    | exited c out fs =>
      exact ⟨rfl, rfl, ⟨fun _ _ _ => rfl, fun _ => rfl⟩, fun p hp => ⟨hPub₁ c out fs rfl p hp, hPub₁ c out fs rfl p hp⟩⟩
  · have hDirEx : ∃ j, CliPqxdhSpecInputsSorted W j ∧ InputsFsValid i₂ ∧ j.argv = i₂.argv ∧ j.stdin = i₂.stdin ∧
        FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs j))
          (Arm64.Process.initFsState (cliProcessInputs i₂)) :=
      ⟨i₁S, hS₁, hValid₂, hArgv₁S.trans hArgv, hStdin₁S.trans hStdin, hFs₁S_₂⟩
    have hRun₂ : pqModelRunWithKeygen X W i₂ =
      (pqModelRun X W (Classical.choose hDirEx)).map (liftOutcomeWithPublic (filesOf i₂.files)) := by
      unfold pqModelRunWithKeygen
      simp only [hnoKg₂, ↓reduceDIte, Bool.eq_false_iff.mpr hm2, Bool.false_eq_true, ↓reduceIte, hDirEx]
    have hCh := Classical.choose_spec hDirEx
    rw [cliPqxdhSpecInputsSorted_eq_of_fsReadEquiv W hCh.1 hS₁ (hCh.2.2.1.trans (hArgv₁S.trans hArgv).symm)
        (hCh.2.2.2.1.trans (hStdin₁S.trans hStdin).symm) (fsReadEquiv_trans hCh.2.2.2.2 (fsReadEquiv_symm hFs₁S_₂)),
          hMod₁S, hMod₁] at hRun₂
    refine ⟨o₁, liftOutcomeWithPublic (filesOf i₂.files) o₁, hMod₁, hRun₁, hRun₂, ?_⟩
    cases o₁ with
    | aborted => trivial
    | exited c out fs =>
        refine ⟨rfl, rfl, ⟨fun _ hp _ => by simp [hp], fun k => by
          have hnb : isPublicPath (baseKeysFile k) = false := by
            unfold isPublicPath
            rw [normalizePath_baseKeys]
            rfl
          simp [hnb]⟩, fun p hp => ⟨hPub₁ c out fs rfl p hp, by simp [hp]⟩⟩

private theorem outcomeUpTo_of_cliPqxdhSpecInputs {exc5 : Inputs → Prop} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} (hSpec : CliSpecPqxdhOrExcusedAbort exc5 run X W)
    {i : Inputs} {oₘ : Outcome} (hi : CliPqxdhSpecInputs W i) (hMod : pqModelRun X W i = some oₘ) :
    OutcomeOrExcusedAbort exc5 run i (· = oₘ) := by
  rcases hi with ⟨st, hwf, hcase⟩
  have hS := hSpec st hwf
  have hM := cliSpecPq_pqModelRun X W st hwf
  rcases hcase with ⟨hsess, b, t,
    rfl⟩ | ⟨m, r, hm, rfl⟩ | ⟨c, rc, hc, rfl⟩ | ⟨m, rc, hm, hmatch, rfl⟩ | ⟨c, rc, hc, hnw, hnp, rfl⟩ |
    ⟨body, rc, hbody, hrej, rfl⟩
  · rw [← Option.some.inj ((hM.1 b t hsess).symm.trans hMod)]
    exact hS.1 b t hsess
  · have hS2 := hS.2.1 m r hm
    have hM2 := hM.2.1 m r hm
    split_ifs at hS2 hM2 <;> (rw [← Option.some.inj (hM2.symm.trans hMod)]; exact hS2)
  · have hS3 := hS.2.2.1 c rc hc
    have hM3 := hM.2.2.1 c rc hc
    split_ifs at hS3 hM3 <;> (rw [← Option.some.inj (hM3.symm.trans hMod)]; exact hS3)
  · have hS4 := hS.2.2.2.1 m rc hm hmatch
    have hM4 := hM.2.2.2.1 m rc hm hmatch
    split_ifs at hS4 hM4 <;> (rw [← Option.some.inj (hM4.symm.trans hMod)]; exact hS4)
  · have hS5 := hS.2.2.2.2.1 c rc hc hnw hnp
    have hM5 := hM.2.2.2.2.1 c rc hc hnw hnp
    split_ifs at hS5 hM5 <;> (rw [← Option.some.inj (hM5.symm.trans hMod)]; exact hS5)
  · have hS6 := hS.2.2.2.2.2 body rc hbody hrej
    have hM6 := hM.2.2.2.2.2 body rc hbody hrej
    split_ifs at hS6 hM6 <;> (rw [← Option.some.inj (hM6.symm.trans hMod)]; exact hS6)

private theorem outcomeDirUpTo_of_cliPqxdhSpecInputs {exc5 : Inputs → Prop} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} (hDir : CliSpecDirReadEquiv exc5 run X W)
    {i₁ i₂ : Inputs} {o₁ : Outcome} (hi₁ : CliPqxdhSpecInputs W i₁) (hMod₁ : pqModelRun X W i₁ = some o₁)
    (hValid₂ : InputsFsValid i₂) (hArgv : i₁.argv = i₂.argv) (hStdin : i₁.stdin = i₂.stdin)
    (hFs : FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁)) (Arm64.Process.initFsState
      (cliProcessInputs i₂))) :
    OutcomeOrExcusedAbort exc5 run i₂ (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁) := by
  rcases hi₁ with ⟨st, hwf, hcase⟩
  have hD := hDir st hwf
  have hM := cliSpecPq_pqModelRun X W st hwf
  rcases hcase with ⟨hsess, b, t,
    rfl⟩ | ⟨m, r, hm, rfl⟩ | ⟨c, rc, hc, rfl⟩ | ⟨m, rc, hm, hmatch, rfl⟩ | ⟨c, rc, hc, hnw, hnp, rfl⟩ |
    ⟨body, rc, hbody, hrej, rfl⟩
  · rw [← Option.some.inj ((hM.1 b t hsess).symm.trans hMod₁)]
    exact hD.1 b t i₂ hsess hValid₂ hArgv hStdin hFs
  · have hD2 := hD.2.1 m r i₂ hm hValid₂ hArgv hStdin hFs
    have hM2 := hM.2.1 m r hm
    split_ifs at hD2 hM2 <;> (rw [← Option.some.inj (hM2.symm.trans hMod₁)]; exact hD2)
  · have hD3 := hD.2.2.1 c rc i₂ hc hValid₂ hArgv hStdin hFs
    have hM3 := hM.2.2.1 c rc hc
    split_ifs at hD3 hM3 <;> (rw [← Option.some.inj (hM3.symm.trans hMod₁)]; exact hD3)
  · have hD4 := hD.2.2.2.1 m rc i₂ hm hmatch hValid₂ hArgv hStdin hFs
    have hM4 := hM.2.2.2.1 m rc hm hmatch
    split_ifs at hD4 hM4 <;> (rw [← Option.some.inj (hM4.symm.trans hMod₁)]; exact hD4)
  · have hD5 := hD.2.2.2.2.1 c rc i₂ hc hnw hnp hValid₂ hArgv hStdin hFs
    have hM5 := hM.2.2.2.2.1 c rc hc hnw hnp
    split_ifs at hD5 hM5 <;> (rw [← Option.some.inj (hM5.symm.trans hMod₁)]; exact hD5)
  · have hD6 := hD.2.2.2.2.2.1 body rc i₂ hbody hrej hValid₂ hArgv hStdin hFs
    have hM6 := hM.2.2.2.2.2 body rc hbody hrej
    split_ifs at hD6 hM6 <;> (rw [← Option.some.inj (hM6.symm.trans hMod₁)]; exact hD6)

/-- `patchRunWithKeygen` preserves `OutcomeDirReadEquiv` on every `InputsFsValid`, `FsReadEquiv`
partner `i₂` of any canonical `CliPqxdhSpecInputs W i₁` (with totality: `some o₁` and `some o₂`),
whenever `exc` dominates the 5-target `exc5` of `CliSpecPqxdhOrExcusedAbort` and
`CliSpecDirReadEquiv`. -/
theorem cliSpecDirReadEquiv_patchRunWithKeygen {exc5 exc : Inputs → Prop} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hImp : ∀ i, exc5 i → exc i) (hSpec : CliSpecPqxdhOrExcusedAbort exc5 run X W)
    (hDir : CliSpecDirReadEquiv exc5 run X W) :
    ∀ i₁ i₂ : Inputs, CliPqxdhSpecInputs W i₁ → InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁)) (Arm64.Process.initFsState (cliProcessInputs i₂)) →
      ∃ o₁ o₂, patchRunWithKeygen exc run X W i₁ = some o₁ ∧ patchRunWithKeygen exc run X W i₂ = some o₂ ∧
        OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂ := by
  intro i₁ i₂ hi₁ hValid₂ hArgv hStdin hFs
  rcases pqModelRunWithKeygen_of_cliPqxdhSpecInputs_fsReadEquiv X W hi₁ hValid₂ hArgv hStdin hFs with ⟨o₁, o₂m,
    hMod₁, hKg₁, hKg₂, hEqm⟩
  have hPatch₁ : patchRunWithKeygen exc run X W i₁ = some o₁ := by
    unfold patchRunWithKeygen
    by_cases hc₁ : CliKeygenExcusedAbort exc run i₁
    · simp only [hc₁, ↓reduceIte]
      exact hKg₁
    · simp only [hc₁, ↓reduceIte]
      rcases outcomeUpTo_of_cliPqxdhSpecInputs hSpec hi₁ hMod₁ with ⟨_, hrun₁, rfl⟩ | ⟨hab₁, hexc₁⟩
      · exact hrun₁
      · exact False.elim (hc₁ ⟨hImp i₁ hexc₁, Or.inl hab₁⟩)
  by_cases hc₂ : CliKeygenExcusedAbort exc run i₂
  · exact ⟨o₁, o₂m, hPatch₁, by unfold patchRunWithKeygen; simp only [hc₂, ↓reduceIte]; exact hKg₂, hEqm⟩
  · rcases outcomeDirUpTo_of_cliPqxdhSpecInputs hDir hi₁ hMod₁ hValid₂ hArgv hStdin hFs with ⟨o₂, hrun₂,
      hEq₂⟩ | ⟨hab₂, hexc₂⟩
    · exact ⟨o₁, o₂, hPatch₁, by unfold patchRunWithKeygen; simp only [hc₂, ↓reduceIte]; exact hrun₂, hEq₂⟩
    · exact False.elim (hc₂ ⟨hImp i₂ hexc₂, Or.inl hab₂⟩)

/-! ## 3. Faithfulness, off-`bad` agreement, advantage transfer, and `KemFailBad` invariance -/

private theorem forgetW_cliKeygenRunLogged (run : CliRun) (i : Inputs) :
    forgetW (cliKeygenRunLogged run i) = cliKeygenRunPure run i := by
      simp [forgetW, cliKeygenRunLogged, cliKeygenRunPure]

private theorem forgetS2_modify {σ₁ σ₂ : Type} (f : σ₁ → σ₁) :
    forgetS2 (modify f : StateT σ₁ (StateT σ₂ LogM) PUnit) = modify f := by
      ext s₁ s₂
      exact forgetW_pure ((PUnit.unit, f s₁), s₂)

private theorem liftStateT_id {σ α : Type} (x : StateT σ ProbComp α) : liftStateT (n := ProbComp) x = x := rfl

private theorem forgetW_cliKeygenReceiveM (run : CliRun) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (s : KeygenCliPartyState) (c : List (BitVec 8)) (rc : BitVec 256) :
    forgetW (cliKeygenReceiveM (cliKeygenRunLogged run) l regIdA hdr s c rc) =
      cliKeygenReceiveM (cliKeygenRunPure run) l regIdA hdr s c rc := by
  dsimp only [cliKeygenReceiveM]
  cases cliKeygenLenOk c
  · simp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases s.bin.party
  · dsimp only
    split_ifs <;> simp [cliKeygenRecvM, forgetW_cliKeygenRunLogged]
  · dsimp only
    cases bhDecodePreKeyMsgE c <;> (dsimp only; split_ifs <;> simp [cliKeygenRecvM, forgetW_cliKeygenRunLogged])

private theorem forgetS1_cliOracleImplRM_cliKeygenSchemeM (run : CliRun) (l : Nat)
    (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr) (stA0 stB0 : KeygenCliPartyState)
    (Δ qep : ℕ) (cfg : ConfigR KeygenCliPartyState (Plain l) (List (BitVec 8)))
    (q : (CryptoGames.SM.spec CryptoVerification.E2E.BinState (Plain l) (BitVec 512) (List (BitVec 8))).Domain) :
    forgetS1 (cliOracleImplRM KeygenCliPartyState.bin (cliKeygenSchemeM
      (cliKeygenRunLogged run) l regIdA hdr stA0 stB0) Δ qep cfg q) =
      cliOracleImplRM KeygenCliPartyState.bin
        (cliKeygenSchemeM (cliKeygenRunPure run) l regIdA hdr stA0 stB0) Δ qep cfg q := by
  have hsend : ∀ s (m : Plain l) rs,
    forgetW ((cliKeygenSchemeM (cliKeygenRunLogged run) l regIdA hdr stA0 stB0).send s m rs) =
      (cliKeygenSchemeM (cliKeygenRunPure run) l regIdA hdr stA0 stB0).send s m rs := fun _ _ _ => by
        simp [cliKeygenSchemeM, cliKeygenSendM, forgetW_cliKeygenRunLogged]
  have hrecv : ∀ s c rc, forgetW ((cliKeygenSchemeM (cliKeygenRunLogged run) l regIdA hdr stA0 stB0).receive s c rc) =
      (cliKeygenSchemeM (cliKeygenRunPure run) l regIdA hdr stA0 stB0).receive s c rc :=
        forgetW_cliKeygenReceiveM run l regIdA hdr
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | _
  · change forgetS1 (transmitRM _ Δ qep cfg (P, m, r)) = transmitRM _ Δ qep cfg (P, m, r)
    unfold transmitRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1
    funext s
    cases cfg.sendOK s P
    · simp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte, forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1
    funext ⟨_, bf⟩
    cases s.epMgmt Δ qep P bf <;> [exact forgetS1_pure _; simp [hsend]]
  · change forgetS1 (challRM _ Δ qep cfg (P, m₀, m₁, r)) = challRM _ Δ qep cfg (P, m₀, m₁, r)
    unfold challRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1
    funext s
    cases cfg.sendOK s P
    · simp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte, forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1
    funext ⟨_, bf⟩
    cases s.epMgmt Δ qep P bf with
    | none => exact forgetS1_pure _
    | some s₁ =>
      dsimp only
      cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;> simp [hsend]
  · change forgetS1 (deliverRM _ cfg (P, c)) = deliverRM _ cfg (P, c)
    unfold deliverRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1
    funext s
    cases s.win
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.inTransit P.other c
    · exact forgetS1_pure _
    dsimp only
    simp only [forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1
    funext rc
    rw [hrecv]
    congr 1
    funext out
    cases out <;> (dsimp only; split_ifs <;> simp)
  · change forgetS1 (injectRM _ Δ qep cfg (P, c)) = injectRM _ Δ qep cfg (P, c)
    unfold injectRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1
    funext s
    cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte, forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1
    funext rc
    rw [hrecv]
    congr 1
    funext out
    cases out <;> [exact forgetS1_pure _; (dsimp only; split_ifs <;> simp)]
  · exact forgetS1_liftStateT _

private theorem forgetS2_cliRunStdSMKeygenM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l) (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) (List (BitVec 8))) (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    forgetS2 (cliRunStdSMKeygenM S l (cliKeygenRunLogged run) qep decT encT ds i bi im gs q) =
      cliRunStdSMKeygenM S l (cliKeygenRunPure run) qep decT encT ds i bi im gs q := by
  unfold cliRunStdSMKeygenM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_lift, ← forgetS1_run, forgetS1_cliOracleImplRM_cliKeygenSchemeM]
  congr 1

private theorem forgetS2_cliDrvKeygenStartM (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (run : CliRun) (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S) :
    forgetS2 (cliDrvKeygenStartM S l P (cliKeygenRunLogged run) mode sid) =
      cliDrvKeygenStartM S l P (cliKeygenRunPure run) mode sid := by
  unfold cliDrvKeygenStartM
  simp only [forgetS2_bind, forgetS2_get]
  congr 1
  funext ds
  split
  swap
  · exact forgetS2_pure _
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get, forgetS1_liftM_prob]
  congr 1
  funext _
  congr 1
  funext ⟨resp1, _⟩
  cases resp1 <;> try exact forgetS2_pure _
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1
  funext ⟨resp2, _⟩
  cases resp2 <;> try exact forgetS2_pure _
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1
  funext _
  repeat (first | split_ifs | (split <;> try exact forgetS2_pure _))
  all_goals
    simp only [forgetS2_bind, forgetS2_lift, forgetS1_lift, cliKeygenInitM, forgetW_map, forgetW_cliKeygenRunLogged]
    congr 1
    funext stA0?
    cases stA0? <;> [exact forgetS2_pure _; simp [SMSchemeRM.initState, cliKeygenSchemeM]]

private theorem forgetS2_cliDrvKeygenInitiateM (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
      (bundle : SignalPqxdh.PreKeyBundleInput) :
    forgetS2 (cliDrvKeygenInitiateM (M := LogM) S (l := l) P sid u bundle) =
      cliDrvKeygenInitiateM (M := ProbComp) S (l := l) P sid u bundle := by
  unfold cliDrvKeygenInitiateM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
  congr 1
  funext st
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  cases st.principals.find? (fun (idx, _) => idx == u.val) with | none => exact forgetS2_pure _ | some p =>
  dsimp only
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1
  funext t_init
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  cases P.kemEncaps bundle.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
  | none => exact forgetS2_pure _
  | some enc =>
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1
  funext ⟨_, _⟩
  cases SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with
  | some _ =>
    dsimp only
    simp only [forgetS2_bind, forgetS2_pure, forgetS2_lift, forgetS1_set, forgetS2_modify]
    cases SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;> simp
  | none =>
    dsimp only
    simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_set, forgetS2_modify]
    congr 1
    funext _
    cases SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;> simp

private theorem forgetS2_cliDrvKeygenAcceptOpkM (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
      (hdr : SignalPqxdh.HandshakeHdr) :
    forgetS2 (cliDrvKeygenAcceptOpkM (M := LogM) S (l := l) P k j o hdr) =
      cliDrvKeygenAcceptOpkM (M := ProbComp) S (l := l) P k j o hdr := by
  unfold cliDrvKeygenAcceptOpkM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
  congr 1
  funext st
  split_ifs <;> try exact forgetS2_pure _
  cases st.principals.find? (fun (idx, _) => idx == k.val) with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => exact forgetS2_pure _ | some b =>
  dsimp only
  cases st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
  | none => exact forgetS2_pure _
  | some _ =>
  dsimp only
  split_ifs
  · exact forgetS2_pure _
  cases SignalPqxdh.Model.acceptKeys P _ with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  cases P.kemDecaps b.2.pqspkSk hdr.kemCt with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_set, forgetS1_liftStateT, liftStateT_id]
  congr 1
  funext ⟨_, _⟩
  cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;> simp

private theorem forgetS2_cliDrvKeygenAcceptNoOpkM (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk)
      (hdr : SignalPqxdh.HandshakeHdr) :
    forgetS2 (cliDrvKeygenAcceptNoOpkM (M := LogM) S (l := l) P k j rIdx hdr) =
      cliDrvKeygenAcceptNoOpkM (M := ProbComp) S (l := l) P k j rIdx hdr := by
  unfold cliDrvKeygenAcceptNoOpkM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
  congr 1
  funext st
  split_ifs <;> try exact forgetS2_pure _
  cases st.principals.find? (fun (idx, _) => idx == k.val) with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => exact forgetS2_pure _ | some b =>
  dsimp only
  cases SignalPqxdh.Model.acceptKeys P _ with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  cases P.kemDecaps b.2.pqspkSk hdr.kemCt with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_set, forgetS1_liftStateT, liftStateT_id]
  congr 1
  funext ⟨_, _⟩
  cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;> simp

private theorem forgetS2_cliDrvKeygenKiM (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (run : CliRun) (q : (SignalPqxdh.keyIndSpec S).Domain) :
    forgetS2 (cliDrvKeygenKiM S l P (cliKeygenRunLogged run) q) = cliDrvKeygenKiM S l P (cliKeygenRunPure run) q := by
  cases q with
  | testSession _ | revealDhSecrets => exact forgetS2_pure _
  | initPrin _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
      congr 1
      funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_lift, forgetW_cliKeygenRunLogged]
      congr 1
      funext _
      congr 1
      funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_set, forgetS2_modify, forgetS2_pure]
  | genSPK _ _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
      congr 1
      funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_get]
      congr 1
      funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_set, forgetS2_modify, forgetS2_pure]
  | genOPK _ _ _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
      congr 1
      funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_get]
      congr 1
      funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_set, forgetS2_modify, forgetS2_pure]
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1
      funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_cliDrvKeygenInitiateM, forgetS2_modify, forgetS2_pure]
  | acceptOPK _ _ _ _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1
      funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_cliDrvKeygenAcceptOpkM, forgetS2_modify, forgetS2_pure]
  | acceptNoOPK _ _ _ _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1
      funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_cliDrvKeygenAcceptNoOpkM, forgetS2_modify, forgetS2_pure]
  | roQuery _ =>
    dsimp only [cliDrvKeygenKiM]
    simp only [forgetS2_bind, forgetS2_lift, forgetS1_get, forgetS1_liftM_prob, forgetS1_set, forgetS2_pure]
  | corruptIK _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1
      funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftStateT, liftStateT_id, forgetS2_modify, forgetS2_pure]
  | registerKey _ | revealSpkSk _ _ | revealSessionKey _ =>
      dsimp only [cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftStateT, liftStateT_id, forgetS2_modify, forgetS2_pure]

private theorem forgetS2_cliDrvImplKeygenM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    forgetS2 (cliDrvImplKeygenM S l P (cliKeygenRunLogged run) qep decT encT (liftQueryImplStateT2 (n :=
      LogM) ext) mode t) =
      cliDrvImplKeygenM S l P (cliKeygenRunPure run) qep decT encT ext mode t := by
  refine forgetS2_add
    (forgetS2_add (forgetS2_add
    (fun _ => by rw [QueryImpl.liftTarget_apply, QueryImpl.liftTarget_apply, forgetS2_liftM_prob])
    (forgetS2_cliDrvKeygenKiM S l P run))
      (fun q => by cases q; exact forgetS2_cliDrvKeygenStartM S l P run mode _)) ?_ t
  intro ⟨i, sq⟩
  dsimp only [cliDrvSMKeygenM]
  simp only [forgetS2_bind, forgetS2_get]
  congr 1
  funext ds
  split_ifs
  · exact forgetS2_pure _
  cases ds.insts[i]? with | none => exact forgetS2_pure _ | some bi =>
  cases ds.instMeta[i]? with | none => exact forgetS2_pure _ | some im =>
  dsimp only
  split_ifs
  · simp
  cases bi.gs with | none => simp | some gs =>
  rcases sq with (((_ | _) | ⟨p, _⟩) | ⟨p,
    _⟩) | _ <;> try exact forgetS2_cliRunStdSMKeygenM S l run qep decT encT ds i bi im gs _
  all_goals cases p <;> dsimp only [cliStepLocalSMKeygenM] <;> split_ifs <;>
    first | exact forgetS2_pure _
          | exact forgetS2_cliRunStdSMKeygenM S l run qep decT encT ds i bi im gs _
          | (rw [forgetS2_bind, forgetS2_cliRunStdSMKeygenM S l run qep decT encT ds i bi im gs _]; simp only [forgetS2_pure])

/-- Projecting `cliPqxdhExpFlaggedWithKeygen` onto its `Bool` outcome recovers `cliPqExpWithKeygen`. -/
theorem cliPqxdhExpFlaggedWithKeygen_faithful (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512)) :
    𝒟[Prod.fst <$> cliPqxdhExpFlaggedWithKeygen S run M W l qep decT encT A] =
      𝒟[cliPqExpWithKeygen S run M W l qep decT encT A] := by
  apply congrArg evalDist
  change forgetW (do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ← (runCliKeygenDriverLogged S l P run qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool) else return (b' == b || keygenDriverSomeInstanceWon ds b)) =
    composedExp (cliKeygenIface S run M W l qep decT encT) A.run
  unfold composedExp cliKeygenIface
  dsimp only
  simp only [forgetW_bind, forgetW_liftM]
  congr 1
  funext b
  unfold runCliKeygenDriverLogged
  rw [← forgetS1_run, ← forgetS2_run,
    forgetS2_simulateQ _ _
    (forgetS2_cliDrvImplKeygenM S l (modelPrimsWithKeygen M W) run qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ =>
    some b)) A.run]
  congr 1
  funext ⟨⟨_, _⟩, _⟩
  split_ifs <;> simp

private def AgreeW (bad : Inputs → Prop) {α : Type} (m₁ m₂ : LogM α) : Prop :=
  ∀ p : α × List Inputs → Prop, Pr{let z ← m₁.run}[p z ∧ GoodLog bad z.2] = Pr{let z ← m₂.run}[p z ∧ GoodLog bad z.2]

private theorem AgreeW.refl {bad : Inputs → Prop} {α : Type} (m : LogM α) : AgreeW bad m m := fun _ => rfl

private theorem AgreeW.map {bad : Inputs → Prop} {α β : Type} (f : α →
    β) {m₁ m₂ : LogM α} (hm : AgreeW bad m₁ m₂) : AgreeW bad (f <$> m₁) (f <$> m₂) :=
  fun p => by
    simp only [WriterT.run_map, prEvent_map]
    exact hm fun x => p (f x.1, x.2)

private theorem AgreeW.runLogged {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i =
      run₀ i) (i : Inputs) : AgreeW bad (cliKeygenRunLogged run i) (cliKeygenRunLogged run₀ i) := fun p => by
  have hrunEq : ∀ r, (cliKeygenRunLogged r i).run = pure (r i, [i]) := fun _ => by
    simp [cliKeygenRunLogged, MonadWriter.tell]
  by_cases hi : bad i
  · rw [hrunEq, hrunEq,
      prEvent_eq_zero_of_forall_mem_support _ _
      (by intro z hz ⟨_, hg⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hg i (List.mem_singleton.mpr rfl) hi),
      prEvent_eq_zero_of_forall_mem_support _ _
        (by intro z hz ⟨_, hg⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hg i (List.mem_singleton.mpr rfl) hi)]
  · rw [hrunEq, hrunEq, hrun i hi]

private theorem AgreeW.bind {bad : Inputs → Prop} {α β : Type} {m₁ m₂ : LogM α}
    {k₁ k₂ : α → LogM β} (hm : AgreeW bad m₁ m₂) (hk : ∀ a,
      AgreeW bad (k₁ a) (k₂ a)) : AgreeW bad (m₁ >>= k₁) (m₂ >>= k₂) := by
  intro p
  simp only [WriterT.run_bind]
  let : MeasurableSpace (α × List Inputs) := ⊤
  let G : Set (α × List Inputs) := {x | GoodLog bad x.2}
  let F (k : α → LogM β) (x : α × List Inputs) : ℝ≥0∞ :=
    Pr{let z ← (fun (b, w₂) => (b, x.2 ++ w₂)) <$> (k x.1).run}[p z ∧ GoodLog bad z.2]
  have hF_eq (x : α × List Inputs) : F k₁ x = F k₂ x := by
    dsimp only [F]; rw [prEvent_map, prEvent_map,
      prEvent_congr _ _ (fun y => (p (y.1,
        x.2 ++ y.2) ∧ GoodLog bad x.2) ∧ GoodLog bad y.2) (fun y => by rw [goodLog_append_iff]; tauto),
      prEvent_congr ((k₂ x.1).run) _ (fun y => (p (y.1,
        x.2 ++ y.2) ∧ GoodLog bad x.2) ∧ GoodLog bad y.2) (fun y => by rw [goodLog_append_iff]; tauto)]
    exact hk x.1 (fun y => p (y.1, x.2 ++ y.2) ∧ GoodLog bad x.2)
  have hF_ind (k : α → LogM β) (x : α × List Inputs) : F k x = G.indicator (F k) x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem hx]
    dsimp only [F]
    rw [prEvent_map]
    exact prEvent_eq_zero_of_forall_not _ _ fun y ⟨_, hg⟩ => hx ((goodLog_append_iff bad x.2 y.2).mp hg).1
  have hrestrict : 𝒟[m₁.run].restrict G = 𝒟[m₂.run].restrict G := Measure.ext fun A hA => by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change 𝒟[m₁.run] {z | z ∈ A ∧ GoodLog bad z.2} = 𝒟[m₂.run] {z | z ∈ A ∧ GoodLog bad z.2}
    rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    exact hm (· ∈ A)
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  change ∫⁻ x, F k₁ x ∂𝒟[m₁.run] = ∫⁻ x, F k₂ x ∂𝒟[m₂.run]
  calc ∫⁻ x, F k₁ x ∂𝒟[m₁.run] = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₁.run] :=
    lintegral_congr fun x => by rw [hF_eq x, ← hF_ind k₂ x]
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₁.run].restrict G) := lintegral_indicator MeasurableSet.of_discrete _
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₂.run].restrict G) := by rw [hrestrict]
    _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₂.run] := (lintegral_indicator MeasurableSet.of_discrete _).symm
    _ = ∫⁻ x, F k₂ x ∂𝒟[m₂.run] := lintegral_congr fun x => (hF_ind k₂ x).symm

private def AgreeS1 (bad : Inputs → Prop) {σ α : Type} (m₁ m₂ : StateT σ LogM α) : Prop :=
    ∀ s, AgreeW bad (m₁.run s) (m₂.run s)
private theorem AgreeS1.refl {bad : Inputs → Prop} {σ α : Type} (m : StateT σ LogM α) : AgreeS1 bad m m :=
    fun _ => AgreeW.refl _
private theorem AgreeS1.bind {bad : Inputs → Prop} {σ α β : Type} {m₁ m₂ : StateT σ LogM α}
    {k₁ k₂ : α → StateT σ LogM β}
    (hm : AgreeS1 bad m₁ m₂) (hk : ∀ a, AgreeS1 bad (k₁ a) (k₂ a)) : AgreeS1 bad (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun s => by
    simp only [StateT.run_bind]
    exact AgreeW.bind (hm s) fun x => hk x.1 x.2
private theorem AgreeS1.lift {bad : Inputs → Prop} {σ α : Type} {m₁ m₂ : LogM α} (hm : AgreeW bad m₁ m₂) :
    AgreeS1 bad (StateT.lift m₁ : StateT σ LogM α) (StateT.lift m₂ : StateT σ LogM α) :=
  fun _ => by
    simp only [StateT.run_lift]
    exact AgreeW.bind hm fun _ => AgreeW.refl _

private def AgreeS2 (bad : Inputs → Prop) {σ₁ σ₂ α : Type} (m₁ m₂ : StateT σ₁ (StateT σ₂ LogM) α) : Prop :=
    ∀ s₁, AgreeS1 bad (m₁.run s₁) (m₂.run s₁)
private theorem AgreeS2.refl {bad : Inputs → Prop} {σ₁ σ₂ α : Type}
    (m : StateT σ₁ (StateT σ₂ LogM) α) : AgreeS2 bad m m := fun _ => AgreeS1.refl _
private theorem AgreeS2.bind {bad : Inputs → Prop} {σ₁ σ₂ α β : Type} {m₁ m₂ : StateT σ₁ (StateT σ₂ LogM) α}
    {k₁ k₂ : α → StateT σ₁ (StateT σ₂ LogM) β}
    (hm : AgreeS2 bad m₁ m₂) (hk : ∀ a, AgreeS2 bad (k₁ a) (k₂ a)) : AgreeS2 bad (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun s₁ => by
    simp only [StateT.run_bind]
    exact AgreeS1.bind (hm s₁) fun x => hk x.1 x.2
private theorem AgreeS2.lift2 {bad : Inputs → Prop} {σ₁ σ₂ α : Type} {m₁ m₂ : LogM α} (hm : AgreeW bad m₁ m₂) :
    AgreeS2 bad (StateT.lift (StateT.lift m₁) : StateT σ₁ (StateT σ₂ LogM) α) (StateT.lift (StateT.lift m₂)) :=
  fun _ => by
    simp only [StateT.run_lift]
    exact AgreeS1.bind (AgreeS1.lift hm) fun _ => AgreeS1.refl _
private theorem AgreeS2.ite {bad : Inputs → Prop} {σ₁ σ₂ α : Type} {c : Prop} [Decidable c]
    {t₁ t₂ e₁ e₂ : StateT σ₁ (StateT σ₂ LogM) α}
    (ht : AgreeS2 bad t₁ t₂) (he : AgreeS2 bad e₁ e₂) : AgreeS2 bad (if c then t₁ else e₁) (if c then t₂ else e₂) := by
      split_ifs <;> assumption
private theorem AgreeS2.add {bad : Inputs → Prop} {ι₁ ι₂ σ₁ σ₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {h₁ g₁ : QueryImpl spec₁ (StateT σ₁ (StateT σ₂ LogM))} {h₂ g₂ : QueryImpl spec₂ (StateT σ₁ (StateT σ₂ LogM))}
    (hh₁ : ∀ q, AgreeS2 bad (h₁ q) (g₁ q)) (hh₂ : ∀ q, AgreeS2 bad (h₂ q) (g₂ q)) (q : (spec₁ + spec₂).Domain) :
    AgreeS2 bad ((h₁ + h₂) q) ((g₁ + g₂) q) := by
      rcases q with q₁ | q₂
      exact hh₁ q₁
      exact hh₂ q₂
private theorem AgreeS2.simulateQ {bad : Inputs → Prop} {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl₁ impl₂ : QueryImpl spec (StateT σ₁ (StateT σ₂ LogM))) (himpl : ∀ t, AgreeS2 bad (impl₁ t) (impl₂ t))
    {α : Type} (oa : OracleComp spec α) : AgreeS2 bad (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact AgreeS2.refl _
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact AgreeS2.bind (himpl t) ih

private theorem agreeW_cliKeygenReceiveM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (s : KeygenCliPartyState) (c : List (BitVec 8)) (rc : BitVec 256) :
    AgreeW bad (cliKeygenReceiveM (cliKeygenRunLogged run) l regIdA hdr s c rc)
      (cliKeygenReceiveM (cliKeygenRunLogged run₀) l regIdA hdr s c rc) := by
  dsimp only [cliKeygenReceiveM]
  cases cliKeygenLenOk c
  · exact AgreeW.refl _
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases s.bin.party
  · dsimp only
    split_ifs <;> first | exact AgreeW.refl _ | exact AgreeW.map _ (AgreeW.map _ (AgreeW.runLogged hrun _))
  · dsimp only
    cases bhDecodePreKeyMsgE c <;>
      (dsimp only; split_ifs <;> first | exact AgreeW.refl _ | exact AgreeW.map _ (AgreeW.map _ (AgreeW.runLogged hrun _)))

private theorem agreeS1_cliOracleImplRM {bad : Inputs → Prop} {Key St' St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (proj : St' → St) (sm₁ sm₂ : SMSchemeRM LogM Key St' Msg Coins RCoins C)
    (hsend : ∀ s m coins, AgreeW bad (sm₁.send s m coins) (sm₂.send s m coins))
    (hrecv : ∀ s c rc, AgreeW bad (sm₁.receive s c rc) (sm₂.receive s c rc))
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C) (q : (CryptoGames.SM.spec St Msg Coins C).Domain) :
    AgreeS1 bad (cliOracleImplRM proj sm₁ Δ qep cfg q) (cliOracleImplRM proj sm₂ Δ qep cfg q) := by
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change AgreeS1 bad (transmitRM sm₁ Δ qep cfg (P, m, r)) (transmitRM sm₂ Δ qep cfg (P, m, r))
    unfold transmitRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases cfg.sendOK s P
    · exact AgreeS1.refl _
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    swap
    · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine AgreeS1.bind (AgreeS1.refl _) fun ⟨_, bf⟩ => ?_
    cases s.epMgmt Δ qep P bf <;>
      [exact AgreeS1.refl _; exact AgreeS1.bind (AgreeS1.lift (hsend _ _ _)) fun _ => AgreeS1.refl _]
  · change AgreeS1 bad (challRM sm₁ Δ qep cfg (P, m₀, m₁, r)) (challRM sm₂ Δ qep cfg (P, m₀, m₁, r))
    unfold challRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases cfg.sendOK s P
    · exact AgreeS1.refl _
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    swap
    · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine AgreeS1.bind (AgreeS1.refl _) fun ⟨_, bf⟩ => ?_
    cases s.epMgmt Δ qep P bf with
    | none => exact AgreeS1.refl _
    | some s₁ =>
      dsimp only
      cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      swap
      · exact AgreeS1.refl _
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact AgreeS1.bind (AgreeS1.lift (hsend _ _ _)) fun _ => AgreeS1.refl _
  · change AgreeS1 bad (deliverRM sm₁ cfg (P, c)) (deliverRM sm₂ cfg (P, c))
    unfold deliverRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases s.win
    swap
    · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.inTransit P.other c
    · exact AgreeS1.refl _
    dsimp only
    exact AgreeS1.bind (AgreeS1.refl _) fun _ => AgreeS1.bind (AgreeS1.lift (hrecv _ _ _)) fun _ => AgreeS1.refl _
  · change AgreeS1 bad (injectRM sm₁ Δ qep cfg (P, c)) (injectRM sm₂ Δ qep cfg (P, c))
    unfold injectRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
    swap
    · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact AgreeS1.bind (AgreeS1.refl _) fun _ => AgreeS1.bind (AgreeS1.lift (hrecv _ _ _)) fun _ => AgreeS1.refl _
  · exact AgreeS1.refl _

private theorem agreeS2_cliDrvImplKeygenM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l LogM)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    AgreeS2 bad (cliDrvImplKeygenM S l P (cliKeygenRunLogged run) qep decT encT ext mode t)
      (cliDrvImplKeygenM S l P (cliKeygenRunLogged run₀) qep decT encT ext mode t) := by
  refine AgreeS2.add (AgreeS2.add (AgreeS2.add (fun _ => AgreeS2.refl _) ?_) ?_) ?_ t
  · intro q
    cases q with
    | initPrin _ =>
        dsimp only [cliDrvKeygenKiM]
        refine AgreeS2.bind (AgreeS2.refl _) fun _ => AgreeS2.ite (AgreeS2.refl _) ?_
        exact AgreeS2.bind (AgreeS2.refl _) fun _ => AgreeS2.bind (AgreeS2.lift2 (AgreeW.runLogged hrun _)) fun _ =>
          AgreeS2.refl _
    | _ => exact AgreeS2.refl _
  · intro q
    cases q with | startDR sid =>
    unfold cliDrvCtlKeygenM cliDrvKeygenStartM
    refine AgreeS2.bind (AgreeS2.refl _) fun _ => ?_
    split
    swap
    · exact AgreeS2.refl _
    refine AgreeS2.bind (AgreeS2.refl _) fun _ => AgreeS2.bind (AgreeS2.refl _) fun ⟨resp1, _⟩ => ?_
    cases resp1 <;> try (dsimp only; with_reducible exact AgreeS2.refl _)
    dsimp only
    refine AgreeS2.bind (AgreeS2.refl _) fun ⟨resp2, _⟩ => ?_
    cases resp2 <;> try (dsimp only; with_reducible exact AgreeS2.refl _)
    dsimp only
    refine AgreeS2.bind (AgreeS2.refl _) fun _ => ?_
    repeat (first | (split_ifs <;> try (with_reducible exact AgreeS2.refl _)) | (split <;> try (with_reducible exact AgreeS2.refl _)))
    all_goals
      refine AgreeS2.bind (AgreeS2.lift2 (AgreeW.map _ (AgreeW.runLogged hrun _))) fun stA0? => ?_
      cases stA0? <;>
        [exact AgreeS2.refl _; (dsimp only [SMSchemeRM.initState, cliKeygenSchemeM]; exact AgreeS2.refl _)]
  · intro ⟨i, sq⟩
    dsimp only [cliDrvSMKeygenM]
    refine AgreeS2.bind (AgreeS2.refl _) fun ds => AgreeS2.ite (AgreeS2.refl _) ?_
    cases ds.insts[i]? with | none => exact AgreeS2.refl _ | some bi =>
    cases ds.instMeta[i]? with | none => exact AgreeS2.refl _ | some im =>
    dsimp only
    refine AgreeS2.ite (AgreeS2.refl _) ?_
    cases bi.gs with | none => exact AgreeS2.refl _ | some gs =>
    have hStd : ∀ q', AgreeS2 bad (cliRunStdSMKeygenM S l (cliKeygenRunLogged run) qep decT encT ds i bi im gs q')
        (cliRunStdSMKeygenM S l (cliKeygenRunLogged run₀) qep decT encT ds i bi im gs q') := fun q' => by
      unfold cliRunStdSMKeygenM
      refine AgreeS2.bind (AgreeS2.lift2 ?_) fun _ => AgreeS2.refl _
      exact agreeS1_cliOracleImplRM KeygenCliPartyState.bin _ _ (fun _ _ _ => AgreeW.map _ (AgreeW.runLogged hrun _))
        (agreeW_cliKeygenReceiveM hrun l bi.regIdA bi.hdr) (2 + 1) qep _ q' _
    rcases sq with (((_ | _) | ⟨p, _⟩) | ⟨p, _⟩) | _ <;> try exact hStd _
    · cases p <;> exact AgreeS2.ite (AgreeS2.refl _) (hStd _)
    · cases p <;>
        [exact AgreeS2.ite (AgreeS2.refl _) (hStd _);
         exact AgreeS2.ite (AgreeS2.bind (hStd _) fun _ => AgreeS2.refl _)
           (AgreeS2.ite (AgreeS2.refl _) (AgreeS2.ite (AgreeS2.refl _) (hStd _)))]

/-- Two runners agreeing off `bad` induce identical event probabilities on all `bad`-free logs in
`cliPqxdhExpFlaggedWithKeygen`. -/
theorem cliPqxdhExpFlaggedWithKeygen_agree (S : SignalPqxdh.Setup) {run run₀ : CliRun}
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512))
    {bad : Inputs → Prop} (hrun : ∀ i, ¬ bad i → run i = run₀ i) (p : Bool × List Inputs → Prop) :
    Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run M W l qep decT encT A}[p z ∧ ¬ (∃ i ∈ z.2, bad i)] =
      Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run₀ M W l qep decT encT A}[p z ∧ ¬ (∃ i ∈ z.2, bad i)] := by
  have hnot (z : Bool × List Inputs) : ¬ (∃ i ∈ z.2, bad i) ↔ GoodLog bad z.2 :=
    ⟨fun h i hi hb => h ⟨i, hi, hb⟩, fun hg ⟨i, hi, hb⟩ => hg i hi hb⟩
  rw [prEvent_congr _ _ (fun z => p z ∧ GoodLog bad z.2) (fun z => and_congr_right fun _ => hnot z),
      prEvent_congr _ _ (fun z => p z ∧ GoodLog bad z.2) (fun z => and_congr_right fun _ => hnot z)]
  unfold cliPqxdhExpFlaggedWithKeygen runCliKeygenDriverLogged
  refine AgreeW.bind (AgreeW.refl _) (fun b => AgreeW.bind
    (AgreeS2.simulateQ _ _ (agreeS2_cliDrvImplKeygenM hrun S l (modelPrimsWithKeygen M W) qep decT encT
      (liftQueryImplStateT2 (n := LogM) bhNoExtWithSpqr) (fun _ _ _ _ _ =>
        some b)) A.run {} (SignalPqxdh.KeyIndState.empty S true))
    (fun _ => AgreeW.refl _)) p

/-- Clean advantage transfer for `cliPqExpWithKeygen` off `bad` without any `KemFailBad` side event:
if `run` and `run₀` agree on all inputs with `¬ bad i`, then
`CliPqxdhWithKeygenAdvantage run A ≤ CliPqxdhWithKeygenAdvantage run₀ A + 2 * CliPqxdhWithKeygenFlagProb run A bad`. -/
theorem cliPqWithKeygenAdvantage_le_add_badProb (S : SignalPqxdh.Setup)
    {run run₀ : CliRun} (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512))
    {bad : Inputs → Prop} (hrun : ∀ i, ¬ bad i → run i = run₀ i) :
    CliPqxdhWithKeygenAdvantage S run M W l qep decT encT A ≤
      CliPqxdhWithKeygenAdvantage S run₀ M W l qep decT encT A +
        2 * CliPqxdhWithKeygenFlagProb S run M W l qep decT encT A bad := by
  unfold CliPqxdhWithKeygenAdvantage CliPqxdhWithKeygenFlagProb
  rw [← cliPqxdhExpFlaggedWithKeygen_faithful S run M W l qep decT encT A,
      ← cliPqxdhExpFlaggedWithKeygen_faithful S run₀ M W l qep decT encT A]
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _ (boolDist_fst_le_prEvent_of_agree _ _ (fun z => ∃ i ∈ z.2, bad i)
    (fun p => cliPqxdhExpFlaggedWithKeygen_agree S M W l qep decT encT A hrun p))

end Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
