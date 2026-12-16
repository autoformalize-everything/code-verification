/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.CliPqAdapterDefs
public import Computational.Specifications.Assumptions.KeyInd1KeyReal
import Computational.Proofs.E2E.BhKindCouplingV1
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.ReductionDsl.SM.GameCosted
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.E2E.ComposedKeyIndHop

/-!
# Helpers for 1-key `KeyInd`, `Unif`, and `startDR` adapter step coupling

**Checked by Lean.** Proves tape-marginal `DEq` equivalences, `spkBundles` replacement commutation
for `pqxdhKeyIndImpl` and `pqxdhKeyIndImpl1KeyReal`, projection `DEq` for `bhDrvKeyInd`, and
monotonicity of `CliAdapterInstRel`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

open scoped ENNReal BigOperators
open ReductionDsl OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession

@[simp] theorem stateT_lift_run_cli {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

@[simp] theorem stateT_monadLift_run_cli {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (liftM x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

theorem stateT_run_get_bind_cli {m : Type → Type} [Monad m] [LawfulMonad m] {σ α : Type}
    (k : σ → StateT σ m α) (s : σ) : ((get >>= k : StateT σ m α).run s) = (k s).run s := by
  simp [StateT.run_bind, StateT.run_get]

/-- Extract Alice's 256-bit initial ratchet coins from the 32-byte DR initiate tape `t_dr`. -/
@[expose] def cliTape32AliceCoins (t_dr : List.Vector (BitVec 8) 32) : BitVec 256 :=
  HKDF.bytesToKey32 t_dr.toList

private def wordToVec32Step (w : BitVec 256) : List.Vector (BitVec 8) 32 :=
  ⟨HMAC.keyToBytes32 w, by simp [HMAC.keyToBytes32]⟩

private theorem bijective_wordToVec32Step : Function.Bijective wordToVec32Step :=
  Function.bijective_iff_has_inverse.mpr ⟨cliTape32AliceCoins, bytesToKey32_keyToBytes32,
    fun v => Subtype.ext (keyToBytes32_bytesToKey32 v.toList v.2)⟩

theorem deq_cliTape32_aliceCoins :
    CryptoGames.Lazy.DEq (do let t_dr ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _); return cliTape32AliceCoins t_dr)
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) :=
  fun F => ((Computational.Proofs.GameHop.Rnd.evalDistEq_uniformSample_return_of_bijective
    (Function.bijective_iff_has_inverse.mpr ⟨wordToVec32Step,
      fun v => Subtype.ext (keyToBytes32_bytesToKey32 v.toList v.2),
      bytesToKey32_keyToBytes32⟩)).bind_left F).evalDist_eq

private theorem evalDistEq_vec32_sampleBytes32 {α : Type} (k : SignalPqxdh.Bytes → ProbComp α) :
    (do let v ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _); k (vecU8 v)) =ᵈ
      (do let bs ← SignalPqxdh.sampleBytes32; k bs) := by
  have heq : (SignalPqxdh.sampleBytes32 : ProbComp SignalPqxdh.Bytes) =
    (fun w => vecU8 (wordToVec32Step w)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
    unfold SignalPqxdh.sampleBytes32
    congr 1
    funext w
    exact word256ToBytes_eq_toU8_keyToBytes32 w
  rw [heq, bind_map_left]
  exact (Computational.Proofs.GameHop.Rnd.evalDistEq_uniformSample_bind_of_bijective bijective_wordToVec32Step (fun v =>
    k (vecU8 v))).symm

private def joinTape160Step (p : (List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 32) ×
    List.Vector (BitVec 8) 96) : List.Vector (BitVec 8) 160 :=
  List.Vector.ofFn fun k : Fin 160 =>
    if h : k.val < 32 then p.1.1.get ⟨k.val, h⟩
    else if (k.val - 32) % 4 = 0 then p.1.2.get ⟨(k.val - 32) / 4, by omega⟩
    else p.2.get ⟨3 * ((k.val - 32) / 4) + ((k.val - 32) % 4 - 1), by omega⟩

private def splitTape160Step (t : List.Vector (BitVec 8) 160) : (List.Vector (BitVec 8) 32 ×
    List.Vector (BitVec 8) 32) × List.Vector (BitVec 8) 96 :=
  ((List.Vector.ofFn (fun i : Fin 32 => t.get ⟨i.val, by omega⟩),
    List.Vector.ofFn (fun i : Fin 32 => t.get ⟨32 + 4 * i.val, by omega⟩)),
   List.Vector.ofFn (fun j : Fin 96 => t.get ⟨32 + 4 * (j.val / 3) + (j.val % 3 + 1), by omega⟩))

private theorem bijective_splitTape160Step : Function.Bijective splitTape160Step :=
  Function.bijective_iff_has_inverse.mpr ⟨joinTape160Step,
    fun t => List.Vector.ext fun k => by
      simp only [joinTape160Step, splitTape160Step, List.Vector.get_ofFn]
      split_ifs with h1 h2
      · rfl
      · congr 1
        ext
        dsimp only
        omega
      · congr 1
        ext
        dsimp only
        omega,
    fun ⟨⟨ek, kem⟩, pad⟩ => by
      ext : 1
      · ext : 1
        · exact List.Vector.ext fun i => by
            simp only [splitTape160Step, joinTape160Step, List.Vector.get_ofFn]
            simp [i.2]
        · exact List.Vector.ext fun i => by
            simp only [splitTape160Step, joinTape160Step, List.Vector.get_ofFn]
            simp [show ¬ (32 + 4 * i.val < 32) by omega]
      · exact List.Vector.ext fun j => by
          simp only [splitTape160Step, joinTape160Step, List.Vector.get_ofFn]
          simp [show ¬ (32 + 4 * (j.val / 3) + (j.val % 3 + 1) < 32) by omega, show (32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) % 4 ≠ 0 by omega, show 3 * ((32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) / 4) + ((32 + 4 * (j.val / 3) + (j.val % 3 + 1) - 32) % 4 - 1) = j.val by omega]⟩

theorem deq_tape160_ekASk_kemCoins :
    CryptoGames.Lazy.DEq
      (do let t_init ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _); return (CryptoVerification.E2E.tapeEkASk t_init, CryptoVerification.E2E.tapeKemCoins t_init))
      (do let ekASk ← SignalPqxdh.sampleScalar32; let kemCoins ← SignalPqxdh.sampleCoins32; return (ekASk, kemCoins)) := by
  have hEk : ∀ t : List.Vector (BitVec 8) 160, CryptoVerification.E2E.tapeEkASk t = vecU8 (splitTape160Step t).1.1 :=
    fun t => by
    unfold CryptoVerification.E2E.tapeEkASk vecU8
    apply congrArg toU8
    refine List.ext_getElem (by simp [List.Vector.toList_length]) fun i hi1 hi2 => ?_
    have hget : ∀ {n} (v : List.Vector (BitVec 8) n) (k : ℕ) (hk : k < v.toList.length), v.toList[k] =
      v.get ⟨k, by simpa [List.Vector.toList_length] using hk⟩ := fun v _ _ => by
      cases v
      rfl
    rw [List.getElem_take, hget t i (by simp [List.Vector.toList_length] at hi2 ⊢; omega), hget _ i hi2]
    simp only [splitTape160Step, List.Vector.get_ofFn]
  have hEq : (do let t_init ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _); return (CryptoVerification.E2E.tapeEkASk t_init, CryptoVerification.E2E.tapeKemCoins t_init)) =ᵈ (do let ekASk ← SignalPqxdh.sampleScalar32; let kemCoins ← SignalPqxdh.sampleCoins32; return (ekASk, kemCoins)) := by
    rw [show (do let t_init ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _); return (CryptoVerification.E2E.tapeEkASk t_init, CryptoVerification.E2E.tapeKemCoins t_init)) = (fun p => (vecU8 p.1, vecU8 p.2)) <$> ((fun t => (splitTape160Step t).1) <$> ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)) by rw [Functor.map_map]; simp only [map_eq_bind_pure_comp, Function.comp_def, hEk]; rfl]
    refine (((Computational.Proofs.GameHop.Rnd.evalDistEq_marginal_fst_of_bijective bijective_splitTape160Step).trans
      Computational.Proofs.GameHop.Rnd.evalDistEq_uniformSample_prod).map (fun p => (vecU8 p.1, vecU8 p.2))).trans ?_
    unfold SignalPqxdh.sampleScalar32 SignalPqxdh.sampleCoins32
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact (evalDistEq_vec32_sampleBytes32 fun ekASk => do let v ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _); pure (ekASk, vecU8 v)).trans (EvalDistEq.bind_right _ fun ekASk => evalDistEq_vec32_sampleBytes32 fun kemCoins => pure (ekASk, kemCoins))
  exact fun F => (hEq.bind_left F).evalDist_eq

@[simp] theorem simulateQ_cliE2EDrvImplWith_liftM_query {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) (liftM ((unifSpec +
      bhTargetGameSpec S ℓ (BitVec 512)).query q) : OracleComp _ _) =
      cliE2EDrvImplWith P ki C K qep decT encT q := by
  simp [simulateQ_query, OracleSpec.query_def]

/-- Coupling when `c_ad` is a deterministic function `g_ad (r, st_cli')` of a computation `c₂`
that is `DEq` to the `(r, st_cli')`-projection of `c_cli`. -/
theorem cliAdapterStepCoupled_of_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (c_cli : ProbComp ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S))
    (c₂ : ProbComp (α × SignalPqxdh.KeyIndState S))
    (g_ad : α × SignalPqxdh.KeyIndState S → (α × CliAdapterState S) × BHE2EDrvState S ℓ)
    (c_ad : ProbComp ((α × CliAdapterState S) × BHE2EDrvState S ℓ))
    (hProj : CryptoGames.Lazy.DEq (c_cli >>= fun x => pure (x.1.1, x.2)) c₂)
    (hAd : CryptoGames.Lazy.DEq c_ad (c₂ >>= fun p => pure (g_ad p)))
    (hInv : ∀ x ∈ support c_cli, x.1.1 = (g_ad (x.1.1,
      x.2)).1.1 ∧ CliAdapterDrvRel S ℓ X W b qStart' qs_rem' x.2 x.1.2 (g_ad (x.1.1, x.2)).1.2 (g_ad (x.1.1, x.2)).2) :
    cliAdapterStepCoupled X W b qStart' qs_rem' c_cli c_ad :=
  ⟨c_cli >>= fun x => pure (x, g_ad (x.1.1, x.2)),
   by simp [CryptoGames.Lazy.DEq, map_eq_bind_pure_comp, bind_assoc],
   by rw [show (Prod.snd <$> (c_cli >>= fun x => pure (x, g_ad (x.1.1, x.2)))) = ((c_cli >>= fun x => pure (x.1.1,
     x.2)) >>= fun p => pure (g_ad p)) by simp [map_eq_bind_pure_comp, bind_assoc]]
      exact (hProj.bind_left fun p => pure (g_ad p)).trans hAd.symm,
   fun x y hmem => by simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; rcases hmem with ⟨x', hx', rfl, rfl⟩; exact hInv x hx'⟩

/-- True when `kq` is refused by promoted-instance metadata (`bhKiRefusedByInstMeta`): either
`.corruptIK u` on a promoted no-OPK responder or `.acceptOPK u j o _` on a promoted OPK. -/
@[expose] def cliKiNoOpkCorrupt {S : SignalPqxdh.Setup} (instMeta : List (ModelDriverInstanceMeta S))
    (kq : SignalPqxdh.KeyIndQuery S) : Bool :=
  bhKiRefusedByInstMeta instMeta kq

theorem cliComposedAdapterImplWith_keyInd_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (kq : SignalPqxdh.KeyIndQuery S) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inl (.inl (.inr kq)))).run σ_ad).run σ_e2e) =
      if !bhDrvKiQueryOk P σ_e2e.toModelDriverBase kq then pure ((.noneResp, (σ_ad.1, σ_ad.2.1,
        bhBaseMirror σ_ad.2.2 kq .noneResp)), σ_e2e)
      else if cliKiNoOpkCorrupt σ_e2e.instMeta kq then pure ((.noneResp, (σ_ad.1, σ_ad.2.1,
        bhBaseMirror σ_ad.2.2 kq .noneResp)), σ_e2e)
      else do
        let (kr, st') ← (ki kq).run σ_e2e.st
        return ((kr, (σ_ad.1, σ_ad.2.1, bhBaseMirror σ_ad.2.2 kq kr)), bhE2EMirror { σ_e2e with st := st' } kq kr) := by
  dsimp [cliComposedAdapterImplWith, cliAdapterStepImplWith, bhShallowAdapterImpl, bhShallowAdapterGameStep,
    bhShallowQueryTarget, bhShallowStepMirrorGuard]
  simp only [simulateQ_bind, simulateQ_cliE2EDrvImplWith_liftM_query, simulateQ_pure, id_map, pure_bind,
    bind_assoc, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def]
  unfold cliE2EDrvImplWith
  cases h : bhDrvKiQueryOk P σ_e2e.toModelDriverBase kq
  · simp [cliKiNoOpkCorrupt, h, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, bind_assoc]
  · cases hProm : bhKiRefusedByInstMeta σ_e2e.instMeta kq <;>
      simp [cliKiNoOpkCorrupt, h, hProm, StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set,
        StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]

abbrev cliReplaceSpkBundles {S : SignalPqxdh.Setup} (st : SignalPqxdh.KeyIndState S)
    (spks : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) (opks : List ((ℕ × ℕ × ℕ) ×
      SignalPqxdh.OpkEntry)) : SignalPqxdh.KeyIndState S :=
  { st with spkBundles := spks, opkEntries := opks }

@[simp] theorem isFreshKeyIndSession_cliReplaceSpkBundles {S : SignalPqxdh.Setup}
    (st₁ : SignalPqxdh.KeyIndState S) (spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry))
    (opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)) (sid : SignalPqxdh.SessionId S) :
    SignalPqxdh.isKeyIndSessionTestable (cliReplaceSpkBundles st₁ spks₂ opks₂) sid =
      SignalPqxdh.isKeyIndSessionTestable st₁ sid := rfl

theorem eq_cliReplaceSpkBundles_of_cliKeyIndStateRel {S : SignalPqxdh.Setup} {P : SignalPqxdh.Primitives}
    {st₁ st₂ : SignalPqxdh.KeyIndState S} (hRel : CliKeyIndStateRel P st₁ st₂) :
    st₂ = cliReplaceSpkBundles st₁ st₂.spkBundles st₂.opkEntries := by
  cases st₁
  cases st₂
  dsimp [cliReplaceSpkBundles]
  congr 1
  exacts [hRel.secb_e2e.trans hRel.secb_cli.symm, hRel.principals_eq.symm, hRel.sessions_eq.symm,
    hRel.respSessions_eq.symm, hRel.usedRecvOPK_eq.symm, hRel.usedRecvNoOPK_eq.symm, hRel.usedKyberTriples_eq.symm,
    hRel.roCache_eq.symm, hRel.advKeys_eq.symm]

theorem forall2_cliSpkBundles_any {spks₁ spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    (h : List.Forall₂ CliSpkBundleRel spks₁ spks₂) (f : (ℕ × ℕ) × SignalPqxdh.SpkBundleEntry → Bool)
    (hf : ∀ x₁ x₂, CliSpkBundleRel x₁ x₂ → f x₁ = f x₂) : spks₁.any f = spks₂.any f := by
  induction h with | nil => rfl | cons hh _ ih => simp [List.any_cons, hf _ _ hh, ih]

theorem forall2_cliOpkEntries_any {opks₁ opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)}
    (h : List.Forall₂ CliOpkEntryRel opks₁ opks₂) (f : (ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry → Bool)
    (hf : ∀ x₁ x₂, CliOpkEntryRel x₁ x₂ → f x₁ = f x₂) : opks₁.any f = opks₂.any f := by
  induction h with | nil => rfl | cons hh _ ih => simp [List.any_cons, hf _ _ hh, ih]

private theorem find_rel_of_forall2 {α β : Type} [BEq α] {R : (α × β) → (α × β) → Prop} {l₁ l₂ : List (α × β)}
    (h : List.Forall₂ R l₁ l₂) (hKey : ∀ x₁ x₂, R x₁ x₂ → x₁.1 = x₂.1) (target : α) :
    (l₁.find? (fun x => x.1 == target) = none ∧ l₂.find? (fun x => x.1 == target) = none) ∨
    ∃ x₁ x₂, l₁.find? (fun x => x.1 == target) = some x₁ ∧ l₂.find? (fun x => x.1 == target) = some x₂ ∧ R x₁ x₂ := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons p₁ p₂ t₁ t₂ hh _ ih =>
    simp only [List.find?_cons, hKey p₁ p₂ hh]
    cases p₂.1 == target
    · exact ih
    · exact Or.inr ⟨p₁, p₂, rfl, rfl, hh⟩

theorem find_cliSpkBundles_rel_of_forall2 {spks₁ spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    (h : List.Forall₂ CliSpkBundleRel spks₁ spks₂) (target : ℕ × ℕ) :
    (spks₁.find? (fun x => x.1 == target) = none ∧ spks₂.find? (fun x => x.1 == target) = none) ∨
    ∃ x₁ x₂, spks₁.find? (fun x => x.1 == target) = some x₁ ∧ spks₂.find? (fun x => x.1 == target) = some x₂ ∧
      CliSpkBundleRel x₁ x₂ :=
  find_rel_of_forall2 h (fun _ _ hx => hx.1) target

theorem find_cliOpkEntries_rel_of_forall2 {opks₁ opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)}
    (h : List.Forall₂ CliOpkEntryRel opks₁ opks₂) (target : ℕ × ℕ × ℕ) :
    (opks₁.find? (fun x => x.1 == target) = none ∧ opks₂.find? (fun x => x.1 == target) = none) ∨
    ∃ x₁ x₂, opks₁.find? (fun x => x.1 == target) = some x₁ ∧ opks₂.find? (fun x => x.1 == target) = some x₂ ∧
      CliOpkEntryRel x₁ x₂ :=
  find_rel_of_forall2 h (fun _ _ hx => hx.1) target

theorem opk_consumed_eq_of_not_promoted_cli {S : SignalPqxdh.Setup}
    {instMeta : List (ModelDriverInstanceMeta S)} {opks₁ opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)}
    (hRel : List.Forall₂ CliOpkEntryRel opks₁ opks₂)
    (hAgree : List.Forall₂ (fun p₁ p₂ => p₁.2.consumed ≠ p₂.2.consumed → ∃ im ∈ instMeta, ∃ u j opkId,
      im.respPrin = some u ∧ im.respSpkIdx = some j ∧ im.instOpkId? = some opkId ∧ p₁.1 = (u.val, j.val,
      opkId.toNat)) opks₁ opks₂)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hNoProm : bhOpkRespPromoted instMeta k j o = false)
    {x₁ x₂ : (ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry}
    (hf₁ : opks₁.find? (fun x => x.1 == (k.val, j.val, o.val)) = some x₁)
    (hf₂ : opks₂.find? (fun x => x.1 == (k.val, j.val, o.val)) = some x₂) : x₁.2.consumed = x₂.2.consumed := by
  induction hRel generalizing x₁ x₂ with
  | nil => simp at hf₁
  | @cons p₁ p₂ t₁ t₂ hh _ ih =>
    cases hAgree with
    | cons hAh hA' =>
      simp only [List.find?_cons, hh.1] at hf₁ hf₂
      cases hc : (p₂.1 == (k.val, j.val, o.val))
      · simp only [hc] at hf₁ hf₂
        exact ih hA' hf₁ hf₂
      · simp only [hc, Option.some.injEq] at hf₁ hf₂
        subst hf₁ hf₂
        by_contra hne
        obtain ⟨im, him, u, j', opkId, h1', h2', h3', hidx⟩ := hAh hne
        have heq : (k.val, j.val, o.val) = (u.val, j'.val,
          opkId.toNat) := (hh.1.trans (beq_iff_eq.mp hc)).symm.trans hidx
        rcases Prod.mk.inj heq with ⟨hu, hj_o⟩
        rcases Prod.mk.inj hj_o with ⟨hj', ho'⟩
        have := Fin.ext hu.symm
        have := Fin.ext hj'.symm
        subst this
        subst_vars
        have hbad := (List.any_eq_false.mp hNoProm) im him
        simp [h1', h2', h3', ho'] at hbad

@[expose] def cliUpdateOpkEntriesForQuery {S : SignalPqxdh.Setup} (kq : SignalPqxdh.KeyIndQuery S)
    (opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)) (r : SignalPqxdh.KeyIndResponse)
    (st₁' : SignalPqxdh.KeyIndState S) : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry) :=
  match kq, r with
  | .genOPK _ _ _, .pkResp _ => match st₁'.opkEntries with | head :: _ => head :: opks₂ | [] => opks₂
  | .acceptOPK k j o _, .acceptFreshResp =>
    opks₂.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  | .acceptOPK k j o _, .drKeyResp _ =>
    opks₂.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  | _, _ => opks₂

@[simp] theorem cliUpdateOpkEntriesForQuery_noneResp {S : SignalPqxdh.Setup} (kq : SignalPqxdh.KeyIndQuery S)
    (opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)) (st₁' : SignalPqxdh.KeyIndState S) :
    cliUpdateOpkEntriesForQuery kq opks₂ .noneResp st₁' = opks₂ := by cases kq <;> rfl

theorem forall2_cliOpkEntries_map_consumed {opks₁ opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)}
    (h : List.Forall₂ CliOpkEntryRel opks₁ opks₂) (target : ℕ × ℕ × ℕ) :
    List.Forall₂ CliOpkEntryRel
      (opks₁.map (fun (idx, e) => if idx == target then (idx, { e with consumed := true }) else (idx, e)))
      (opks₂.map (fun (idx, e) => if idx == target then (idx, { e with consumed := true }) else (idx, e))) := by
  induction h with
  | nil => exact .nil
  | cons hh _ ih =>
    rcases hh with ⟨hi, h1, h2⟩
    exact .cons (by dsimp only; rw [hi]; split_ifs <;> exact ⟨rfl, h1, h2⟩) ih

theorem forall2_cliOpkEntries_consumed_agree_map_consumed {S : SignalPqxdh.Setup}
    {instMeta : List (ModelDriverInstanceMeta S)} {opks₁ opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)}
    (hRel : List.Forall₂ CliOpkEntryRel opks₁ opks₂)
    (hAgree : List.Forall₂ (fun p₁ p₂ => p₁.2.consumed ≠ p₂.2.consumed → ∃ im ∈ instMeta, ∃ u j opkId,
      im.respPrin = some u ∧ im.respSpkIdx = some j ∧ im.instOpkId? = some opkId ∧ p₁.1 = (u.val, j.val,
      opkId.toNat)) opks₁ opks₂)
    (target : ℕ × ℕ × ℕ) :
    List.Forall₂ (fun p₁ p₂ => p₁.2.consumed ≠ p₂.2.consumed → ∃ im ∈ instMeta, ∃ u j opkId,
      im.respPrin = some u ∧ im.respSpkIdx = some j ∧ im.instOpkId? = some opkId ∧ p₁.1 = (u.val, j.val, opkId.toNat))
      (opks₁.map (fun (idx, e) => if idx == target then (idx, { e with consumed := true }) else (idx, e)))
      (opks₂.map (fun (idx, e) => if idx == target then (idx, { e with consumed := true }) else (idx, e))) := by
  induction hRel with
  | nil =>
    cases hAgree
    exact .nil
  | @cons p₁ p₂ _ _ hh _ ih =>
    cases hAgree with
    | cons hAh hA' =>
      refine .cons ?_ (ih hA')
      dsimp only
      have hbeq : (p₁.1 == target) = (p₂.1 == target) := by rw [hh.1]
      rw [hbeq]
      split_ifs
      · exact fun hne => False.elim (hne rfl)
      · exact hAh

@[expose] def cliUpdateSpkBundlesForQuery {S : SignalPqxdh.Setup} (kq : SignalPqxdh.KeyIndQuery S)
    (spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) (r : SignalPqxdh.KeyIndResponse)
    (st₁' : SignalPqxdh.KeyIndState S) : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry) :=
  match kq, r with
  | .genSPK _ _, .bundleResp _ => match st₁'.spkBundles with | head :: _ => head :: spks₂ | [] => spks₂
  | .revealSpkSk u j, .spkSkResp _ =>
    spks₂.map (fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))
  | _, _ => spks₂

@[simp] theorem cliUpdateSpkBundlesForQuery_noneResp {S : SignalPqxdh.Setup} (kq : SignalPqxdh.KeyIndQuery S)
    (spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) (st₁' : SignalPqxdh.KeyIndState S) :
    cliUpdateSpkBundlesForQuery kq spks₂ .noneResp st₁' = spks₂ := by cases kq <;> rfl

theorem forall2_cliSpkBundles_map_reveal {spks₁ spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    (h : List.Forall₂ CliSpkBundleRel spks₁ spks₂) (target : ℕ × ℕ) :
    List.Forall₂ CliSpkBundleRel
      (spks₁.map (fun (idx, b) => if idx == target then (idx, { b with revealed := true }) else (idx, b)))
      (spks₂.map (fun (idx, b) => if idx == target then (idx, { b with revealed := true }) else (idx, b))) := by
  induction h with
  | nil => exact .nil
  | cons hh _ ih =>
    rcases hh with ⟨hi, h1, h2, h3, h4, h5, h6⟩
    exact .cons (by dsimp only; rw [hi]; split_ifs <;> exact ⟨rfl, h1, h2, h3, h4, h5, h6⟩) ih

theorem isSpkRevealed_cons_of_true_cli (P : SignalPqxdh.Primitives) (head : (ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)
    (spks : List ((ℕ × ℕ) ×
      SignalPqxdh.SpkBundleEntry)) (pk : SignalPqxdh.Bytes) (h : SignalPqxdh.isSpkRevealed P spks pk = true) :
    SignalPqxdh.isSpkRevealed P (head :: spks) pk = true := by
      unfold SignalPqxdh.isSpkRevealed at h ⊢
      simp [List.any_cons, h]

theorem isSpkRevealed_map_reveal_of_true_cli (P : SignalPqxdh.Primitives) (spks : List ((ℕ × ℕ) ×
    SignalPqxdh.SpkBundleEntry))
    (target : ℕ × ℕ) (pk : SignalPqxdh.Bytes) (h : SignalPqxdh.isSpkRevealed P spks pk = true) :
    SignalPqxdh.isSpkRevealed P (spks.map (fun (idx, b) => if idx == target then (idx,
      { b with revealed := true }) else (idx, b))) pk = true := by
  unfold SignalPqxdh.isSpkRevealed at h ⊢
  rw [List.any_eq_true] at h ⊢
  rcases h with ⟨⟨idx, b⟩, hm, hp⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨if idx == target then (idx, { b with revealed := true }) else (idx, b),
    List.mem_map_of_mem hm, by split_ifs <;> simp [hp.1, hp.2]⟩

private theorem recordKeyIndResp_run_cliReplaceSpkBundles {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (rEntry : SignalPqxdh.KeyIndRespEntry S) (st₁ : SignalPqxdh.KeyIndState S)
    (spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) (opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)) :
    (SignalPqxdh.recordKeyIndResp S P rEntry).run (cliReplaceSpkBundles st₁ spks₂ opks₂) =
      ((SignalPqxdh.recordKeyIndResp S P rEntry).run st₁ >>= fun (u, st₁') => pure (u,
        cliReplaceSpkBundles st₁' spks₂ opks₂)) := by
  unfold SignalPqxdh.recordKeyIndResp
  rw [stateT_run_get_bind_cli, stateT_run_get_bind_cli]
  rcases st₁.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s rEntry) with _ | s <;>
    simp [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self,
      pure_bind, bind_assoc]

private theorem runKeyIndInitiate_run_cliReplaceSpkBundles {S : SignalPqxdh.Setup}
    (useRo : Bool) (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
      (bundle : SignalPqxdh.PreKeyBundleInput)
    (st₁ : SignalPqxdh.KeyIndState S) (spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) (opks₂ : List ((ℕ ×
      ℕ × ℕ) × SignalPqxdh.OpkEntry))
    (hForall : List.Forall₂ CliSpkBundleRel st₁.spkBundles spks₂)
      (hOpkForall : List.Forall₂ CliOpkEntryRel st₁.opkEntries opks₂) :
    (SignalPqxdh.runKeyIndInitiate useRo S P sid u bundle).run (cliReplaceSpkBundles st₁ spks₂ opks₂) =
      ((SignalPqxdh.runKeyIndInitiate useRo S P sid u bundle).run st₁ >>= fun (r, st₁') => pure (r,
        cliReplaceSpkBundles st₁' spks₂ opks₂)) := by
  have hKosk : SignalPqxdh.koskBundleOk P st₁.principals st₁.spkBundles st₁.opkEntries st₁.advKeys bundle =
    SignalPqxdh.koskBundleOk P st₁.principals spks₂ opks₂ st₁.advKeys bundle := by
    unfold SignalPqxdh.koskBundleOk SignalPqxdh.isGameSpk SignalPqxdh.isGameOpk
    rw [forall2_cliSpkBundles_any hForall _ fun _ _ hx => by dsimp only; rw [hx.2.2.1]]
    cases bundle.opkB? with
    | none => rfl
    | some opk =>
      rcases opk with ⟨_, opkPk⟩
      dsimp only
      rw [forall2_cliOpkEntries_any hOpkForall _ fun _ _ hx => by rw [hx.2.2]]
  have hProv : SignalPqxdh.checkBundleProvenance P st₁.principals st₁.spkBundles st₁.opkEntries bundle =
    SignalPqxdh.checkBundleProvenance P st₁.principals spks₂ opks₂ bundle := by
    unfold SignalPqxdh.checkBundleProvenance
    rcases SignalPqxdh.findHonestPrincipal P st₁.principals bundle.ikB with _ | ⟨k, _⟩
    · rfl
    dsimp only
    rw [forall2_cliSpkBundles_any hForall _ fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ hx => by rcases hx with ⟨hi, _, hspk, _⟩; cases hi; dsimp only; rw [hspk],
        forall2_cliSpkBundles_any hForall _ fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ hx => by rcases hx with ⟨hi, _, _, _, _, hpq, _⟩; cases hi; dsimp only; rw [hpq]]
    cases bundle.opkB? with
    | none => rfl
    | some opk =>
      rcases opk with ⟨_, opkPk⟩
      dsimp only
      rw [forall2_cliOpkEntries_any hOpkForall _ fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ hx => by rcases hx with ⟨hi, _, hpk⟩; cases hi; dsimp only; rw [hpk]]
  unfold SignalPqxdh.runKeyIndInitiate
  rw [stateT_run_get_bind_cli, stateT_run_get_bind_cli]
  dsimp only [cliReplaceSpkBundles]
  rw [← hKosk, ← hProv]
  rcases h1 : st₁.sessions.any (fun e => e.sid == sid) with _ | _
  · rcases h2 : st₁.principals.find? (fun x => x.1 == u.val) with _ | ⟨_, uEntry⟩
    · simp [h1, h2]
    rcases h3 : SignalPqxdh.koskBundleOk P st₁.principals st₁.spkBundles st₁.opkEntries st₁.advKeys bundle with _ | _
    · simp [h1, h2, h3]
    simp only [h1, h2, h3, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, bind_assoc, pure_bind]
    congr 1
    funext ekASk
    congr 1
    funext kemCoins
    rcases h4 : (P.sigVerify (SignalPqxdh.resolveSigPk P st₁.principals bundle.ikB)
      (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig && P.sigVerify
      (SignalPqxdh.resolveSigPk P st₁.principals bundle.ikB)
      (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) with _ | _
    · simp [h4]
    rcases h5 : P.kemEncaps bundle.pqspkB kemCoins with _ | ⟨ss, kemCt⟩
    · simp [h4, h5]
    simp only [h4, h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, bind_assoc, pure_bind]
    congr 1
    funext ⟨drKeyReal, roCache'⟩
    rcases h6 : SignalPqxdh.keyIndPartnerRandKey? P st₁.respSessions _ with _
      | dk <;> rcases h7 : SignalPqxdh.findHonestPrincipal P st₁.principals bundle.ikB with _ | _ <;>
      simp [h6, h7, StateT.run_bind, StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self,
        pure_bind, bind_assoc]
  · simp [h1]

theorem pqxdhKeyIndImpl_false_run_cliReplaceSpkBundles {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (kq : SignalPqxdh.KeyIndQuery S) (st₁ : SignalPqxdh.KeyIndState S)
    (spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) (opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry))
    (hForall : List.Forall₂ CliSpkBundleRel st₁.spkBundles spks₂)
      (hOpkForall : List.Forall₂ CliOpkEntryRel st₁.opkEntries opks₂)
    (hOpkCons : ∀ k j o hdr, kq = .acceptOPK k j o hdr → ∀ x₁ x₂, st₁.opkEntries.find? (fun x => x.1 == (k.val,
      j.val, o.val)) = some x₁ → opks₂.find? (fun x => x.1 == (k.val, j.val,
      o.val)) = some x₂ → x₁.2.consumed = x₂.2.consumed) :
    (SignalPqxdh.pqxdhKeyIndImpl false S P kq).run (cliReplaceSpkBundles st₁ spks₂ opks₂) =
      ((SignalPqxdh.pqxdhKeyIndImpl false S P kq).run st₁ >>= fun (r, st₁') =>
        pure (r, cliReplaceSpkBundles st₁' (cliUpdateSpkBundlesForQuery kq spks₂ r st₁')
          (cliUpdateOpkEntriesForQuery kq opks₂ r st₁'))) := by
  unfold SignalPqxdh.pqxdhKeyIndImpl
  rw [stateT_run_get_bind_cli, stateT_run_get_bind_cli]
  cases kq <;> dsimp only [cliUpdateSpkBundlesForQuery, cliUpdateOpkEntriesForQuery, cliReplaceSpkBundles]
  case initPrin u =>
    rcases st₁.principals.any (fun x => x.1 ==
      u.val) with _ | _ <;> simp [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
  case corruptIK u =>
    rcases h1 : st₁.principals.find? (fun x => x.1 ==
      u.val) with _ | ⟨_, entry⟩ <;> (simp only [h1]; simp [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, pure_bind, bind_assoc])
  case genSPK u j =>
    have hany := (forall2_cliSpkBundles_any hForall (fun x => x.1 == (u.val, j.val)) fun _ _ hx => by rw [hx.1]).symm
    rcases h1 : st₁.spkBundles.any (fun x => x.1 == (u.val, j.val)) with _ | _
    · rcases h2 : st₁.principals.find? (fun x => x.1 ==
        u.val) with _
        | ⟨_, uEntry⟩ <;>
        (simp only [hany, h1, h2]; simp [cliUpdateSpkBundlesForQuery, StateT.run_bind, StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc])
    · simp only [hany, h1]
      simp [cliUpdateSpkBundlesForQuery]
  case genOPK u j o =>
    have hany := (forall2_cliOpkEntries_any hOpkForall (fun x => x.1 == (u.val, j.val,
      o.val)) fun _ _ hx => by rw [hx.1]).symm
    rcases h1 : st₁.opkEntries.any (fun x => x.1 == (u.val, j.val,
      o.val)) with _
      | _ <;> (simp only [hany, h1]; simp [cliUpdateOpkEntriesForQuery, StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc])
  case initiateOPK u i bundle =>
    rcases h1 : bundle.opkB?.isNone with _ | _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact runKeyIndInitiate_run_cliReplaceSpkBundles false P
        (.sendOPK u i) u bundle st₁ spks₂ opks₂ hForall hOpkForall
    · simp [h1]
  case initiateNoOPK u i bundle =>
    rcases h1 : bundle.opkB?.isSome with _ | _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact runKeyIndInitiate_run_cliReplaceSpkBundles false P
        (.sendNoOPK u i) u bundle st₁ spks₂ opks₂ hForall hOpkForall
    · simp [h1]
  case acceptOPK k j o hdr =>
    split_ifs <;> try (simp [cliUpdateOpkEntriesForQuery]; done)
    rcases hkp : st₁.principals.find? (fun x => x.1 == k.val) with _ | ⟨_, kEntry⟩
    · simp only [hkp]
      simp [cliUpdateOpkEntriesForQuery]
    rcases find_cliSpkBundles_rel_of_forall2 hForall (k.val, j.val) with ⟨hn1,
      hn2⟩ | ⟨⟨_, b₁⟩, ⟨_, b₂⟩, hs1, hs2, ⟨_, h1, h2, _, h4, h5, _⟩⟩
    · simp only [hkp, hn1, hn2]
      simp [cliUpdateOpkEntriesForQuery]
    · dsimp only at h1 h2 h4 h5
      rcases find_cliOpkEntries_rel_of_forall2 hOpkForall (k.val, j.val, o.val) with ⟨hon1,
        hon2⟩ | ⟨⟨oidx₁, oe₁⟩, ⟨oidx₂, oe₂⟩, hos1, hos2, ⟨_, ho1, ho2⟩⟩
      · simp only [hkp, hs1, hs2, hon1, hon2]
        simp [cliUpdateOpkEntriesForQuery]
      · dsimp only at ho1 ho2
        have hconsEq : oe₂.consumed = oe₁.consumed := (hOpkCons k j o hdr rfl (oidx₁, oe₁) (oidx₂, oe₂) hos1 hos2).symm
        simp only [hkp, hs1, hs2, hos1, hos2, hconsEq]
        rcases hcons : oe₁.consumed with _ | _
        · simp only [hcons, Bool.false_eq_true, ↓reduceIte]
          rw [← h1, ← h2, ← h4, ← h5, ← ho1, ← ho2]
          rcases SignalPqxdh.Model.acceptKeys P _ with _ | _
          · simp [cliUpdateOpkEntriesForQuery]
          rcases P.kemDecaps b₁.pqspkSk hdr.kemCt with _ | ss
          · simp [cliUpdateOpkEntriesForQuery]
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind]
          congr 1
          funext ⟨drKey, roCache'⟩
          let opks₂' := opks₂.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx,
            { e with consumed := true }) else (idx, e))
          rw [recordKeyIndResp_run_cliReplaceSpkBundles P
            { sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := b₁.spkPk, opkPk? := some oe₁.opkPk, pqspkPk := b₁.pqspkPk, hdr := hdr, senderHonest := (SignalPqxdh.findHonestPrincipal P st₁.principals hdr.ikAPk).isSome, drKeyReal := drKey, drKeyRand := drKey } { st₁ with opkEntries := st₁.opkEntries.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)), usedRecvOPK := (k.val, j.val, o.val) :: st₁.usedRecvOPK, seenKyberBaseKeys := (SignalPqxdh.checkAndMarkKyberBaseKeySeen st₁.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2, roCache := roCache' } spks₂ opks₂']
          rcases SignalPqxdh.findHonestPrincipal P st₁.principals hdr.ikAPk with _
            | _ <;> simp [cliUpdateOpkEntriesForQuery, opks₂', bind_assoc, pure_bind]
        · simp [hcons, cliUpdateOpkEntriesForQuery]
  case acceptNoOPK k j l hdr =>
    split_ifs <;> try (simp; done)
    rcases hkp : st₁.principals.find? (fun x => x.1 == k.val) with _ | ⟨_, kEntry⟩
    · simp only [hkp]
      simp
    rcases find_cliSpkBundles_rel_of_forall2 hForall (k.val, j.val) with ⟨hn1,
      hn2⟩ | ⟨⟨_, b₁⟩, ⟨_, b₂⟩, hs1, hs2, ⟨_, h1, h2, _, h4, h5, _⟩⟩
    · simp only [hkp, hn1, hn2]
      simp
    · dsimp only at h1 h2 h4 h5
      simp only [hkp, hs1, hs2]
      rw [← h1, ← h2, ← h4, ← h5]
      rcases SignalPqxdh.Model.acceptKeys P _ with _ | _
      · simp
      rcases P.kemDecaps b₁.pqspkSk hdr.kemCt with _ | ss
      · simp
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind]
      congr 1
      funext ⟨drKey, roCache'⟩
      rw [recordKeyIndResp_run_cliReplaceSpkBundles P
        { sid := .recvNoOPK k j l, respIkPk := kEntry.ikAPk, spkPk := b₁.spkPk, opkPk? := none, pqspkPk := b₁.pqspkPk, hdr := hdr, senderHonest := (SignalPqxdh.findHonestPrincipal P st₁.principals hdr.ikAPk).isSome, drKeyReal := drKey, drKeyRand := drKey } { st₁ with usedRecvNoOPK := (k.val, j.val, l.val) :: st₁.usedRecvNoOPK, seenKyberBaseKeys := (SignalPqxdh.checkAndMarkKyberBaseKeySeen st₁.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2, roCache := roCache' } spks₂ opks₂]
      rcases SignalPqxdh.findHonestPrincipal P st₁.principals hdr.ikAPk with _ | _ <;> simp [bind_assoc, pure_bind]
  case testSession sid =>
    rw [isFreshKeyIndSession_cliReplaceSpkBundles]
    rcases hfresh : SignalPqxdh.isKeyIndSessionTestable st₁ sid with _ | _
    · simp [hfresh]
    rcases h1 : st₁.sessions.find? (fun e => e.sid == sid) with _ | e
    · rcases h2 : st₁.respSessions.find? (fun r => r.sid ==
        sid) with _ | r <;> simp [hfresh, h1, h2, StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind, bind_assoc]
    · simp [hfresh, h1, StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind, bind_assoc]
  case revealSessionKey sid =>
    rcases h1 : st₁.sessions.find? (fun e => e.sid == sid) with _ | e
    · rcases h2 : st₁.respSessions.find? (fun r => r.sid == sid) with _ | r
      · simp [h1, h2]
      rcases h3 : r.tested with _
        | _ <;> simp [h1, h2, h3, StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind, bind_assoc]
    · rcases h3 : e.tested with _
        | _ <;> simp [h1, h3, StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind, bind_assoc]
  case revealSpkSk u j =>
    rcases find_cliSpkBundles_rel_of_forall2 hForall (u.val, j.val) with ⟨hn1,
      hn2⟩ | ⟨⟨_, b₁⟩, ⟨_, b₂⟩, hs1, hs2, ⟨_, h1, _⟩⟩
    · simp [hn1, hn2]
    · dsimp only at h1
      simp [hs1, hs2, h1, StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind, bind_assoc]
  case registerKey sk =>
    rcases h1 : SignalPqxdh.registerAdvKey P st₁.advKeys sk with _
      | ⟨pk, advKeys'⟩ <;> simp [h1, StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind, bind_assoc]
  case roQuery secrets =>
    simp [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self,
      pure_bind, bind_assoc]
  case revealDhSecrets =>
    have hmap : (spks₂.map fun x => x.2.spkSk) = (st₁.spkBundles.map fun x => x.2.spkSk) := by
      generalize st₁.spkBundles = spks₁ at hForall ⊢
      induction hForall with
      | nil => rfl
      | cons hh _ ih =>
        rcases hh with ⟨_, h1, _⟩
        simp [h1, ih]
    simp [hmap, (opkEntries_map_opkSk_eq_of_rel hOpkForall).symm]

theorem pqxdhKeyIndImpl1KeyReal_run_cliReplaceSpkBundles {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (kq : SignalPqxdh.KeyIndQuery S) (st₁ : SignalPqxdh.KeyIndState S)
    (spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)) (opks₂ : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry))
    (hForall : List.Forall₂ CliSpkBundleRel st₁.spkBundles spks₂)
      (hOpkForall : List.Forall₂ CliOpkEntryRel st₁.opkEntries opks₂)
    (hOpkCons : ∀ k j o hdr, kq = .acceptOPK k j o hdr → ∀ x₁ x₂, st₁.opkEntries.find? (fun x => x.1 == (k.val,
      j.val, o.val)) = some x₁ → opks₂.find? (fun x => x.1 == (k.val, j.val,
      o.val)) = some x₂ → x₁.2.consumed = x₂.2.consumed) :
    (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P kq).run (cliReplaceSpkBundles st₁ spks₂ opks₂) =
      ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P kq).run st₁ >>= fun (r, st₁') =>
        pure (r, cliReplaceSpkBundles st₁' (cliUpdateSpkBundlesForQuery kq spks₂ r st₁')
          (cliUpdateOpkEntriesForQuery kq opks₂ r st₁'))) := by
  cases kq with
  | initPrin u =>
    unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal
    rw [stateT_run_get_bind_cli, stateT_run_get_bind_cli]
    rcases st₁.principals.any (fun (idx,
      _) => idx == u.val) with _
      | _ <;> simp [cliUpdateSpkBundlesForQuery, cliUpdateOpkEntriesForQuery, StateT.run_bind, StateT.run_get,
      StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
  | roQuery _ =>
    unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal
    rw [stateT_run_get_bind_cli, stateT_run_get_bind_cli]
    simp [cliUpdateSpkBundlesForQuery, cliUpdateOpkEntriesForQuery, StateT.run_bind, StateT.run_get,
      StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
  | revealDhSecrets =>
    unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal
    simp [cliUpdateSpkBundlesForQuery, cliUpdateOpkEntriesForQuery]
  | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    exact pqxdhKeyIndImpl_false_run_cliReplaceSpkBundles P _ st₁ spks₂ opks₂ hForall hOpkForall hOpkCons

private theorem bhRunInitiate_deq_runKeyIndInitiate_false {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
      (bundle : SignalPqxdh.PreKeyBundleInput)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S)
    (hHonIk : (match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with | some (_, e) => e.ikAPk == bundle.ikB | none => true) = true) :
    CryptoGames.Lazy.DEq ((((bhRunInitiate S P sid u bundle false).run ds).run st) >>= fun x => pure (x.1.1, x.2))
      ((SignalPqxdh.runKeyIndInitiate false S P sid u bundle).run st) := by
  have hL1 : ∀ {α β} (c : ProbComp α) (f : α → BHDrvM S ℓ β), (((StateT.lift (liftM c : StateT _ ProbComp α) >>=
    f).run ds).run st) = (c >>= fun a => (((f a).run ds).run st)) := fun c f => by
    simp [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, stateT_lift_run_cli,
      stateT_monadLift_run_cli, bind_assoc, pure_bind]
  have hL2 : ∀ {α β} (c : ProbComp α) (f : α → StateT (SignalPqxdh.KeyIndState S) ProbComp β), ((liftM c >>=
    f).run st) = (c >>= fun a => (f a).run st) := fun c f => by
    simp [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, stateT_monadLift_run_cli,
      bind_assoc, pure_bind]
  unfold bhRunInitiate SignalPqxdh.runKeyIndInitiate
  rw [stateT_run_get_bind_cli, StateT.run_bind, StateT.run_bind, stateT_lift_run_cli, StateT.run_bind, StateT.run_get]
  simp only [StateT.run_pure, bind_assoc, pure_bind]
  rcases h1 : st.sessions.any (fun e => e.sid == sid) with _ | _
  swap
  simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
  exact .refl _
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rcases h2 : st.principals.find? (fun (idx, _) => idx == u.val) with _ | ⟨_, uEntry⟩
  · simp only [h2, StateT.run_pure, pure_bind]
    exact .refl _
  simp only [h2]
  rw [ite_eq_right_iff.mpr fun hbad => by rcases hF : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | ⟨_, e⟩ <;> simp_all]
  rcases h3 : SignalPqxdh.koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle with _ | _
  · simp only [h3, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
    exact .refl _
  simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hL1, bind_assoc, hL2]
  let k (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) : ProbComp (SignalPqxdh.KeyIndResponse ×
    SignalPqxdh.KeyIndState S) :=
    let sigPkB := SignalPqxdh.resolveSigPk P st.principals bundle.ikB
    if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig && P.sigVerify sigPkB
      (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) then pure (.noneResp, st)
    else match P.kemEncaps bundle.pqspkB p.2 with
    | none => pure (.noneResp, st)
    | some (ss, kemCt) =>
      let secrets :=
        SignalPqxdh.buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 p.1 bundle.ikB)
        (P.x25519 p.1 bundle.spkB) (bundle.opkB?.map (fun (_, opkPk) => P.x25519 p.1 opkPk)) ss
      SignalPqxdh.evalHkdfOrRo false P st.roCache secrets >>= fun (drKeyReal, roCache') =>
        let hdr : SignalPqxdh.HandshakeHdr :=
          { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base p.1, spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
        let honestPeer := SignalPqxdh.isHonestUncorruptedPeer P st.principals bundle.ikB
        let (spkHon, opkHon,
          pqspkHon) := SignalPqxdh.checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
        let sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
          { sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := p.1, fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
        (match SignalPqxdh.keyIndPartnerRandKey? P st.respSessions sessEntry with | some dk => pure dk | none => SignalPqxdh.sampleDRKey96) >>= fun drKeyRand =>
          let st' :=
            { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions, roCache := roCache' }
          match SignalPqxdh.findHonestPrincipal P st.principals
            bundle.ikB with | some _ => pure (.hdrResp hdr, st') | none => pure (.initUnfreshResp drKeyReal hdr, st')
  refine Eq.mpr (congrArg₂ CryptoGames.Lazy.DEq ?_ ?_)
    (by simpa only [bind_assoc, pure_bind] using deq_tape160_ekASk_kemCoins.bind_left k)
  · refine congrArg (_ >>= ·) <| funext fun t_init => ?_
    dsimp only [k]
    rcases hsig : (P.sigVerify (SignalPqxdh.resolveSigPk P st.principals bundle.ikB)
      (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig && P.sigVerify
      (SignalPqxdh.resolveSigPk P st.principals bundle.ikB)
      (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) with _ | _
    · simp [hsig, StateT.run_pure, pure_bind]
    simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases henc : P.kemEncaps bundle.pqspkB (tapeKemCoins t_init) with _ | ⟨ss, kemCt⟩
    · simp [henc, StateT.run_pure, pure_bind]
    dsimp only
    rw [hL1, bind_assoc]
    refine congrArg (_ >>= ·) <| funext fun ⟨_, _⟩ => ?_
    rcases hkp : SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with _
      | dk <;> rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | _ <;>
      simp [hkp, hfhp, StateT.run_bind, StateT.run_pure, StateT.run_set, StateT.run_modify, StateT.run_monadLift,
        monadLift_self, stateT_lift_run_cli, stateT_monadLift_run_cli, bind_assoc, pure_bind]
  · refine congrArg (_ >>= ·) <| funext fun ekASk => ?_
    rw [hL2]
    refine congrArg (_ >>= ·) <| funext fun kemCoins => ?_
    dsimp only [k]
    rcases hsig : (P.sigVerify (SignalPqxdh.resolveSigPk P st.principals bundle.ikB)
      (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig && P.sigVerify
      (SignalPqxdh.resolveSigPk P st.principals bundle.ikB)
      (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) with _ | _
    · simp [hsig, StateT.run_pure]
    simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases henc : P.kemEncaps bundle.pqspkB kemCoins with _ | ⟨ss, kemCt⟩
    · simp [henc, StateT.run_pure]
    dsimp only
    rw [hL2]
    refine congrArg (_ >>= ·) <| funext fun ⟨_, _⟩ => ?_
    rcases hkp : SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with _
      | dk <;> rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | _ <;>
      simp [hkp, hfhp, StateT.run_bind, StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self,
        stateT_monadLift_run_cli, bind_assoc, pure_bind]

theorem honIk_of_bhDrvInitiateIkOk_cli {S : SignalPqxdh.Setup} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {W : PEParams}
    {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ} (hInv : CliAdapterKeyIndInv S P W st ds)
    (bnd : SignalPqxdh.PreKeyBundleInput) (hOk : bhDrvInitiateIkOk P ds.toModelDriverBase bnd = true) :
    (match SignalPqxdh.findHonestPrincipal P st.principals bnd.ikB with | some (_, e) => e.ikAPk == bnd.ikB | none => true) = true := by
  unfold SignalPqxdh.findHonestPrincipal
  rcases hfind : st.principals.find? (fun x => P.pow8 bnd.ikB == P.pow8 x.2.ikAPk) with _ | ⟨idx, e⟩
  · rw [hfind]
  · rw [hfind]
    have hpow : (P.pow8 e.ikAPk == P.pow8 bnd.ikB) = true :=
      beq_iff_eq.mpr (beq_iff_eq.mp (by simpa using List.find?_some hfind)).symm
    obtain ⟨u, hu⟩ := hInv.prins_ds idx e (List.mem_of_find?_eq_some hfind)
    unfold bhDrvInitiateIkOk at hOk
    simp only [Bool.not_eq_true', List.any_eq_false] at hOk
    have hnot := hOk (u, e.ikAPk) hu
    simp [hpow] at hnot
    exact beq_iff_eq.mpr hnot

theorem cliDrvKeyInd_proj_deq {S : SignalPqxdh.Setup} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {W : PEParams}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
      (hInv : CliAdapterKeyIndInv S P W st_cli ds_cli)
    (kq : SignalPqxdh.KeyIndQuery S) (hOk : bhDrvKiQueryOk P ds_cli.toModelDriverBase kq = true)
    (hNoProm : cliKiNoOpkCorrupt ds_cli.instMeta kq = false) :
    CryptoGames.Lazy.DEq ((((bhDrvKeyInd S ℓ P false kq).run ds_cli).run st_cli) >>= fun x => pure (x.1.1, x.2))
      ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P kq).run st_cli) := by
  have hMod : ∀ {α} (m : BHDrvM S ℓ α) (f : α → ModelDriverState S ℓ → ModelDriverState S ℓ),
    ((((do let r ← m; modify (f r); return r : BHDrvM S ℓ α).run ds_cli).run st_cli) >>= fun x => pure (x.1.1,
    x.2)) = (((m.run ds_cli).run st_cli) >>= fun x => pure (x.1.1, x.2)) := fun _ _ => by
    simp [StateT.run_bind, StateT.run_pure, StateT.run_modify, bind_assoc, pure_bind]
  have hLift : ∀ q, bhDrvKeyInd S ℓ P false q =
    (do let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl false S P q); modify (fun ds => bhDrvMirror ds q r); return r)
    → SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P q = SignalPqxdh.pqxdhKeyIndImpl false S P q →
    CryptoGames.Lazy.DEq ((((bhDrvKeyInd S ℓ P false q).run ds_cli).run st_cli) >>= fun x => pure (x.1.1,
    x.2)) ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P q).run st_cli) := fun q hc hk => by
    rw [hc, hk, hMod]
    simp [stateT_lift_run_cli, bind_assoc, pure_bind, CryptoGames.Lazy.DEq]
  cases kq with
  | testSession _ | revealDhSecrets => simp [bhDrvKiQueryOk] at hOk
  | initPrin u =>
    unfold bhDrvKeyInd SignalPqxdh.pqxdhKeyIndImpl1KeyReal
    simp [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_modify, StateT.run_monadLift,
      monadLift_self, stateT_lift_run_cli, bind_assoc, pure_bind]
    rcases st_cli.principals.any (fun (idx,
      _) => idx == u.val) with _ | _ <;> simp [CryptoGames.Lazy.DEq, bind_assoc, pure_bind]
  | initiateOPK u i bnd =>
    simp only [bhDrvKiQueryOk, Bool.and_eq_true] at hOk
    rcases hOk with ⟨hopk, hik⟩
    have hnone : bnd.opkB?.isNone = false := by cases h : bnd.opkB? <;> simp_all
    change CryptoGames.Lazy.DEq
      ((((do let ds ← get; if bnd.opkB?.isNone || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return SignalPqxdh.KeyIndResponse.noneResp else do let r ← bhRunInitiate S P (.sendOPK u i) u bnd false; modify (fun ds => bhDrvMirror ds (.initiateOPK u i bnd) r); return r : BHDrvM S ℓ _).run ds_cli).run st_cli) >>= fun x => pure (x.1.1, x.2)) ((do let _ ← get; if bnd.opkB?.isNone then return SignalPqxdh.KeyIndResponse.noneResp else SignalPqxdh.runKeyIndInitiate false S P (.sendOPK u i) u bnd).run st_cli)
    rw [stateT_run_get_bind_cli, stateT_run_get_bind_cli]
    simp only [hnone, hik, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [hMod]
    exact bhRunInitiate_deq_runKeyIndInitiate_false P (.sendOPK u i) u bnd ds_cli st_cli
      (honIk_of_bhDrvInitiateIkOk_cli hInv bnd hik)
  | initiateNoOPK u i bnd =>
    simp only [bhDrvKiQueryOk, Bool.and_eq_true] at hOk
    rcases hOk with ⟨hopk, hik⟩
    have hsome : bnd.opkB?.isSome = false := by cases h : bnd.opkB? <;> simp_all
    change CryptoGames.Lazy.DEq
      ((((do let ds ← get; if bnd.opkB?.isSome || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return SignalPqxdh.KeyIndResponse.noneResp else do let r ← bhRunInitiate S P (.sendNoOPK u i) u bnd false; modify (fun ds => bhDrvMirror ds (.initiateNoOPK u i bnd) r); return r : BHDrvM S ℓ _).run ds_cli).run st_cli) >>= fun x => pure (x.1.1, x.2)) ((do let _ ← get; if bnd.opkB?.isSome then return SignalPqxdh.KeyIndResponse.noneResp else SignalPqxdh.runKeyIndInitiate false S P (.sendNoOPK u i) u bnd).run st_cli)
    rw [stateT_run_get_bind_cli, stateT_run_get_bind_cli]
    simp only [hsome, hik, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [hMod]
    exact bhRunInitiate_deq_runKeyIndInitiate_false P (.sendNoOPK u i) u bnd ds_cli st_cli
      (honIk_of_bhDrvInitiateIkOk_cli hInv bnd hik)
  | acceptOPK k j o hdr =>
    simp only [bhDrvKiQueryOk] at hOk
    dsimp only [cliKiNoOpkCorrupt, bhKiRefusedByInstMeta] at hNoProm
    change CryptoGames.Lazy.DEq
      ((((do let ds ← get; if !bhDrvAcceptIkOk ds.toModelDriverBase hdr || bhOpkRespPromoted ds.instMeta k j o then return SignalPqxdh.KeyIndResponse.noneResp else do let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl false S P (.acceptOPK k j o hdr)); modify (fun ds => bhDrvMirror ds (.acceptOPK k j o hdr) r); return r : BHDrvM S ℓ _).run ds_cli).run st_cli) >>= fun x => pure (x.1.1, x.2)) ((SignalPqxdh.pqxdhKeyIndImpl false S P (.acceptOPK k j o hdr)).run st_cli)
    rw [stateT_run_get_bind_cli]
    simp only [hOk, hNoProm, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hMod]
    simp [stateT_lift_run_cli, bind_assoc, pure_bind, CryptoGames.Lazy.DEq]
  | acceptNoOPK k j l hdr =>
    simp only [bhDrvKiQueryOk] at hOk
    change CryptoGames.Lazy.DEq
      ((((do let ds ← get; if !bhDrvAcceptIkOk ds.toModelDriverBase hdr then return SignalPqxdh.KeyIndResponse.noneResp else do let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl false S P (.acceptNoOPK k j l hdr)); modify (fun ds => bhDrvMirror ds (.acceptNoOPK k j l hdr) r); return r : BHDrvM S ℓ _).run ds_cli).run st_cli) >>= fun x => pure (x.1.1, x.2)) ((SignalPqxdh.pqxdhKeyIndImpl false S P (.acceptNoOPK k j l hdr)).run st_cli)
    rw [stateT_run_get_bind_cli]
    simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hMod]
    simp [stateT_lift_run_cli, bind_assoc, pure_bind, CryptoGames.Lazy.DEq]
  | roQuery _ =>
    unfold bhDrvKeyInd SignalPqxdh.pqxdhKeyIndImpl1KeyReal
    rw [stateT_run_get_bind_cli]
    simp [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift, monadLift_self,
      stateT_lift_run_cli, bind_assoc, pure_bind, CryptoGames.Lazy.DEq]
  | corruptIK u =>
    dsimp only [cliKiNoOpkCorrupt, bhKiRefusedByInstMeta] at hNoProm
    change CryptoGames.Lazy.DEq
      ((((do let ds ← get; if bhNoOpkRespPromoted ds.instMeta u then return SignalPqxdh.KeyIndResponse.noneResp else do let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)); modify (fun ds => bhDrvMirror ds (.corruptIK u) r); return r : BHDrvM S ℓ _).run ds_cli).run st_cli) >>= fun x => pure (x.1.1, x.2)) ((SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)).run st_cli)
    rw [stateT_run_get_bind_cli]
    simp only [hNoProm, Bool.false_eq_true, ↓reduceIte]
    rw [hMod]
    simp [stateT_lift_run_cli, bind_assoc, pure_bind, CryptoGames.Lazy.DEq]
  | genSPK _ _ | genOPK _ _ _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ => exact hLift _ rfl rfl

theorem find?_map_fst_eq_cli {α β : Type} (l : List (α × β)) (f : α × β → α × β) (hf : ∀ x, (f x).1 = x.1)
    (p : α × β → Bool) (hp : ∀ x y, x.1 = y.1 → p x = p y) : (l.map f).find? p = (l.find? p).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons, hp (f hd) hd (hf hd)]
    cases p hd <;> simp [ih]

theorem cliPqSigsOf_eq_of_spkBundles_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {st st' : SignalPqxdh.KeyIndState S}
    (h : st'.spkBundles = st.spkBundles) (bi : ModelDriverInstance S ℓ) : cliPqSigsOf st' bi = cliPqSigsOf st bi := by
  unfold cliPqSigsOf
  rw [h]

theorem cliPqSigsOf_cons_ne {S : SignalPqxdh.Setup} {ℓ : ℕ} {st st' : SignalPqxdh.KeyIndState S}
    {idx₀ : ℕ × ℕ} {b₀ : SignalPqxdh.SpkBundleEntry} (h : st'.spkBundles = (idx₀, b₀) :: st.spkBundles)
    (bi : ModelDriverInstance S ℓ) (hne : idx₀ ≠ (bi.respSlot.1.val, bi.respSlot.2.val)) :
    cliPqSigsOf st' bi = cliPqSigsOf st bi := by
  unfold cliPqSigsOf
  rw [h, List.find?_cons]
  simp [beq_false_of_ne hne]

theorem cliPqSigsOf_map_reveal {S : SignalPqxdh.Setup} {ℓ : ℕ} {st st' : SignalPqxdh.KeyIndState S}
    (target : ℕ × ℕ) {f : (ℕ × ℕ) × SignalPqxdh.SpkBundleEntry → (ℕ × ℕ) × SignalPqxdh.SpkBundleEntry}
    (hf : ∀ idx b, f (idx, b) = if idx == target then (idx, { b with revealed := true }) else (idx, b))
    (h : st'.spkBundles = st.spkBundles.map f) (bi : ModelDriverInstance S ℓ) : cliPqSigsOf st' bi =
      cliPqSigsOf st bi := by
  unfold cliPqSigsOf
  rw [h, find?_map_fst_eq_cli st.spkBundles f (fun ⟨idx, b⟩ => by rw [hf]; split_ifs <;> rfl) _
    (fun ⟨_, _⟩ ⟨_, _⟩ hi => by dsimp only at hi ⊢; rw [hi])]
  cases List.find? _ st.spkBundles with
  | none => rfl
  | some x =>
    rcases x with ⟨idx, e⟩
    dsimp only [Option.map]
    rw [hf]
    split_ifs <;> rfl

/-- Monotonicity of `CliAdapterInstRel` when `(st_cli, ds_cli)` advances to `(st_cli', ds_cli')`
preserving existing `initTapes`, responder bundle secrets/public keys, and `cliPqSigsOf`. -/
theorem cliAdapterInstRel_mono {S : SignalPqxdh.Setup} {ℓ : ℕ} {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli st_cli' : SignalPqxdh.KeyIndState S} {ds_cli ds_cli' : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
      (hInst : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (hTapes : ∀ x ∈ ds_cli.initTapes, x ∈ ds_cli'.initTapes)
    (hSpkFwd : ∀ b, ((bi.respSlot.1.val, bi.respSlot.2.val), b) ∈ st_cli.spkBundles → ∃ b', ((bi.respSlot.1.val,
      bi.respSlot.2.val), b') ∈ st_cli'.spkBundles ∧ b'.spkSk = b.spkSk ∧ b'.spkSig = b.spkSig ∧ b'.pqspkSk =
      b.pqspkSk ∧ b'.pqspkSig = b.pqspkSig)
    (hSpkBwd : ∀ b', ((bi.respSlot.1.val, bi.respSlot.2.val), b') ∈ st_cli'.spkBundles → ∃ b, ((bi.respSlot.1.val,
      bi.respSlot.2.val), b) ∈ st_cli.spkBundles ∧ b'.pqspkPk = b.pqspkPk ∧ b'.pqspkSk = b.pqspkSk)
    (hSigs : cliPqSigsOf st_cli' bi = cliPqSigsOf st_cli bi) :
    CliAdapterInstRel X W q_rem st_cli' ds_cli' bi d im im_e2e inst ack :=
  { hInst with
    resp_bundle_rel := by
      obtain ⟨bE, hm, h1, h2, h3, h4⟩ := hInst.resp_bundle_rel
      obtain ⟨bE', hm', e1, e2, e3, e4⟩ := hSpkFwd bE hm
      exact ⟨bE', hm', e1 ▸ h1, e1 ▸ h2, e3 ▸ h3, by rw [hSigs, h4, e2, e4]⟩
    handshake_rel := by
      obtain ⟨bE, dk, ac, ui, bnd, ti, ss, hA, ht, hall, hB⟩ := hInst.handshake_rel
      exact ⟨bE, dk, ac, ui, bnd, ti, ss, hA, hTapes _ ht,
        fun bE' hm' => by obtain ⟨bE0, hm0, hp, hs⟩ := hSpkBwd bE' hm'; rw [hp, hs]; exact hall bE0 hm0, hB⟩
    gs_rel := by have hgs := hInst.gs_rel; cases h1 : bi.gs <;> cases h2 : d.gs <;> simp only [h1, h2] at hgs ⊢; rwa [hSigs] }

theorem cliAdapterInstRel_of_st_ds_unchanged {S : SignalPqxdh.Setup} {ℓ : ℕ} {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {q_rem : ℕ}
    {st_cli st_cli' : SignalPqxdh.KeyIndState S} {ds_cli ds_cli' : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
      (hInst : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (hTapes : ∀ x ∈ ds_cli.initTapes, x ∈ ds_cli'.initTapes) (hSpks : st_cli'.spkBundles = st_cli.spkBundles) :
    CliAdapterInstRel X W q_rem st_cli' ds_cli' bi d im im_e2e inst ack :=
  cliAdapterInstRel_mono hInst hTapes (fun b hb => ⟨b, hSpks ▸ hb, rfl, rfl, rfl, rfl⟩) (fun b' hb' => ⟨b',
    hSpks.symm ▸ hb', rfl, rfl⟩) (cliPqSigsOf_eq_of_spkBundles_eq hSpks bi)

theorem cliAdapterInstRel_of_cons_spk {S : SignalPqxdh.Setup} {ℓ : ℕ} {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {q_rem : ℕ}
    {st_cli st_cli' : SignalPqxdh.KeyIndState S} {ds_cli ds_cli' : ModelDriverState S ℓ}
    {idx₀ : ℕ × ℕ} {b₀ : SignalPqxdh.SpkBundleEntry} {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ}
    {im im_e2e : ModelDriverInstanceMeta S} {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInst : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (hTapes : ∀ x ∈ ds_cli.initTapes, x ∈ ds_cli'.initTapes) (hSpks : st_cli'.spkBundles = (idx₀,
      b₀) :: st_cli.spkBundles)
    (hFresh : st_cli.spkBundles.any (fun (k, _) => k == idx₀) = false) :
    CliAdapterInstRel X W q_rem st_cli' ds_cli' bi d im im_e2e inst ack := by
  obtain ⟨_, hb_wit, _⟩ := hInst.resp_bundle_rel
  have hne : idx₀ ≠ (bi.respSlot.1.val, bi.respSlot.2.val) := fun heq => by
    subst heq
    have := (List.any_eq_false.mp hFresh) _ hb_wit
    simp at this
  exact cliAdapterInstRel_mono hInst hTapes (fun b hb => ⟨b, hSpks ▸ List.mem_cons_of_mem _ hb, rfl, rfl, rfl, rfl⟩)
    (fun b' hb' => by
      rw [hSpks] at hb'
      rcases List.mem_cons.mp hb' with heq | htl
      · exact False.elim (hne (Prod.mk.inj heq).1.symm)
      · exact ⟨b', htl, rfl, rfl⟩)
    (cliPqSigsOf_cons_ne hSpks bi hne)

theorem cliAdapterInstRel_of_map_reveal_spk {S : SignalPqxdh.Setup} {ℓ : ℕ} {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {q_rem : ℕ}
    {st_cli st_cli' : SignalPqxdh.KeyIndState S} {ds_cli ds_cli' : ModelDriverState S ℓ}
    {target : ℕ × ℕ} {f : (ℕ × ℕ) × SignalPqxdh.SpkBundleEntry → (ℕ × ℕ) × SignalPqxdh.SpkBundleEntry}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
      (hInst : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (hTapes : ∀ x ∈ ds_cli.initTapes, x ∈ ds_cli'.initTapes)
    (hf : ∀ idx b, f (idx, b) = if idx == target then (idx, { b with revealed := true }) else (idx, b))
    (hSpks : st_cli'.spkBundles = st_cli.spkBundles.map f) :
    CliAdapterInstRel X W q_rem st_cli' ds_cli' bi d im im_e2e inst ack :=
  cliAdapterInstRel_mono hInst hTapes
    (fun b hb => ⟨if (bi.respSlot.1.val, bi.respSlot.2.val) == target then { b with revealed := true } else b,
      by rw [hSpks]; have hm := List.mem_map_of_mem (f := f) hb; rw [hf] at hm; split_ifs at hm ⊢ <;>
        exact hm, by split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩)
    (fun b' hb' => by rw [hSpks, List.mem_map] at hb'; rcases hb' with ⟨⟨idx, b⟩, hm, heq⟩; rw [hf] at heq; split_ifs at heq <;> (rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨b, hm, rfl, rfl⟩))
    (cliPqSigsOf_map_reveal target hf hSpks bi)

end CryptoVerification.E2E
