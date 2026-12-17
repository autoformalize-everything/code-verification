/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.CliPqAdapterRemoteIdInv -- proof-setup: allow-public-import
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.Session.StatementComposed
import Computational.Proofs.SpqrV1Sync.SendTotalExtras
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap

/-!
# SM adapter step coupling: corrupt, send, challenge, and Alice deliver/inject

Proves step-level coupling between `cliDrvSM` and `cliComposedAdapterImplWith` for early exits,
corruption, transmit, challenge, and Alice deliver/inject queries.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

open scoped ENNReal BigOperators
open ReductionDsl OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.Lazy CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession
  CryptoVerification.LibsignalCli.Entry
open CryptoGames.LibsignalSM.Proofs.Refinement

/-! ## Cleanliness and remote-identity invariants -/

/-- Per-instance cleanliness agrees across the CLI↔E2E coupling (`DEV-C17`). -/
theorem bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) :
    bhDrvInstClean ds_cli i = bhE2EDrvInstClean σ_e2e i := by
  unfold bhDrvInstClean bhE2EDrvInstClean
  by_cases hi_cli : i < ds_cli.bhInsts.length
  · have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    obtain ⟨_, _, hI⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    rw [List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi_e2e,
      List.getElem?_eq_getElem hi_mb, List.getElem?_eq_getElem hi_me]
    dsimp only
    rw [← hI.im_eq, hI.respMeta_eq.1, hI.respMeta_eq.2, hI.sid_eq.1, hRel.revealedSpks_eq]
  · have hi_e2e : ¬ i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi_cli), List.getElem?_eq_none (Nat.le_of_not_lt hi_e2e)]

theorem bhDrvInstClean_imp_ikACorrAtAccept_false {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds_cli : ModelDriverState S ℓ} {i : ℕ} (hclean : bhDrvInstClean ds_cli i = true)
    (hi_cli : i < ds_cli.bhInsts.length) (hi : i < ds_cli.instMeta.length) :
    ds_cli.instMeta[i].ikACorrAtAccept = false := by
  unfold bhDrvInstClean at hclean
  rw [List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi] at hclean
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclean
  exact hclean.1.2

theorem cliPartyActiveInv_mono {W : PEParams} {d0 : PqParty} {x : RecordExtras}
    {g : GhostState Bytes} {q_rem q_rem' : ℕ}
    (h : CliPartyActiveInv W d0 x g q_rem) (_hle : q_rem' ≤ q_rem) :
    CliPartyActiveInv W d0 x g q_rem' := h

theorem cliAdapterInstRel_mono_q_rem {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem q_rem' : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (h : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (hle : q_rem' ≤ q_rem) :
    CliAdapterInstRel X W q_rem' st_cli ds_cli bi d im im_e2e inst ack := by
  refine { h with gs_rel := ?_ }
  have hgs := h.gs_rel
  cases hbi : bi.gs with
  | none =>
    rw [hbi] at hgs
    exact False.elim hgs
  | some _ => cases hd : d.gs with
    | none =>
      rw [hbi, hd] at hgs
      exact False.elim hgs
    | some _ =>
      rw [hbi, hd] at hgs
      dsimp only at hgs ⊢
      refine ⟨hgs.1, ?_⟩
      split_ifs at hgs ⊢
      · exact hgs.2
      · rcases hgs.2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
          h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
          h19, h20, h21, h22, h23, h24, h25, h26, cliPartyActiveInv_mono h27 hle, fun hb =>
            cliPartyActiveInv_mono (h28 hb) hle⟩

theorem cliAdapterDrvRel_mono_qs_rem {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem qs_rem' : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hle : ∀ k, qs_rem' k ≤ qs_rem k) :
    CliAdapterDrvRel S ℓ X W b qStart qs_rem' st_cli ds_cli σ_ad σ_e2e :=
  { hRel with insts_rel := fun i h1 h2 h3 h4 =>
    let ⟨inst, had, hI⟩ := hRel.insts_rel i h1 h2 h3 h4; ⟨inst, had, cliAdapterInstRel_mono_q_rem hI (hle i)⟩ }

theorem cliAdapterDrvRel_decrement_i {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) :
    CliAdapterDrvRel S ℓ X W b qStart (Function.update qs_rem i (qs_rem i - 1)) st_cli ds_cli σ_ad σ_e2e :=
  cliAdapterDrvRel_mono_qs_rem hRel fun k => by by_cases hk : k = i <;> simp [Function.update, hk]

theorem cliAdapterKeyIndInv_with_insts {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {W : PEParams} {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ}
    (hInv : CliAdapterKeyIndInv S P W st ds)
    (bhInsts' : List (ModelDriverInstance S ℓ)) (instMeta' : List (ModelDriverInstanceMeta S))
    (hMeta : ∀ im ∈ ds.instMeta, ∃ im₁ ∈ instMeta',
      im₁.respPrin = im.respPrin ∧ im₁.respSpkIdx = im.respSpkIdx ∧ im₁.instOpkId? = im.instOpkId?) :
    CliAdapterKeyIndInv S P W st { ds with bhInsts := bhInsts', instMeta := instMeta' } :=
  { hInv with
    opk_consumed_tracked := fun idx oe hmem hcons =>
      (hInv.opk_consumed_tracked idx oe hmem hcons).elim Or.inl fun ⟨im, him, u, j, opkId, h1, h2, h3, hidx⟩ =>
        let ⟨im₁, him₁, r1, r2, r3⟩ := hMeta im him
        Or.inr ⟨im₁, him₁, u, j, opkId, r1.trans h1, r2.trans h2, r3.trans h3, hidx⟩ }

theorem cliAdapterInstRel_with_insts {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (h : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (bhInsts' : List (ModelDriverInstance S ℓ)) (instMeta' : List (ModelDriverInstanceMeta S)) :
    CliAdapterInstRel X W q_rem st_cli
      { ds_cli with bhInsts := bhInsts', instMeta := instMeta' } bi d im im_e2e inst ack :=
  { h with }

theorem cliAdapterDrvRel_update_inst_ad {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad σ_ad' : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    {i : ℕ} (hi_cli : i < ds_cli.bhInsts.length)
    (bi' : ModelDriverInstance S ℓ) (d' : BHModelInst S ℓ) (im' im_e2e' : ModelDriverInstanceMeta S)
    (inst' : BHAdapterInstMeta S) (ack' : Bool)
    (had_base : σ_ad'.2.2 = σ_ad.2.2) (had1_eq : σ_ad'.1 i = some inst') (had2_eq : σ_ad'.2.1 i = ack')
    (had1_ne : ∀ k, k ≠ i → σ_ad'.1 k = σ_ad.1 k) (had2_ne : ∀ k, k ≠ i → σ_ad'.2.1 k = σ_ad.2.1 k)
    (hInst' : CliAdapterInstRel X W (qs_rem i - 1) st_cli ds_cli bi' d' im' im_e2e' inst' ack')
    (hImSame : im'.respPrin = (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).respPrin ∧
      im'.respSpkIdx = (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).respSpkIdx ∧
      im'.instOpkId? =
        (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).instOpkId? := by exact ⟨rfl, rfl, rfl⟩) :
    CliAdapterDrvRel S ℓ X W b qStart (Function.update qs_rem i (qs_rem i - 1)) st_cli
      { ds_cli with bhInsts := ds_cli.bhInsts.set i bi', instMeta := ds_cli.instMeta.set i im' } σ_ad'
      { σ_e2e with insts := σ_e2e.insts.set i d', instMeta := σ_e2e.instMeta.set i im_e2e' } := by
  have hMetaSet : ∀ im ∈ ds_cli.instMeta, ∃ im₁ ∈ ds_cli.instMeta.set i im',
      im₁.respPrin = im.respPrin ∧ im₁.respSpkIdx = im.respSpkIdx ∧ im₁.instOpkId? = im.instOpkId? := fun im him => by
    rcases List.mem_iff_getElem.mp him with ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki
      exact ⟨im', List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩, hImSame⟩
    · exact ⟨ds_cli.instMeta[k],
        List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp [List.getElem_set_ne (Ne.symm hki)]⟩, rfl, rfl, rfl⟩
  refine ⟨hRel.b_eq, hRel.st_rel, cliAdapterKeyIndInv_with_insts hRel.ki_inv _ _ hMetaSet,
    hRel.base_e2e_eq, had_base.trans hRel.base_ad_eq, hRel.corrPrins_eq, hRel.revealedSpks_eq, hRel.consumedOpks_eq,
    hRel.opk_consumed_agree.imp fun _ _ h hne => let ⟨im, him, u, j, opkId, h1, h2, h3, hidx⟩ := h hne
      let ⟨im₁, him₁, r1, r2, r3⟩ := hMetaSet im him
      ⟨im₁, him₁, u, j, opkId, r1.trans h1, r2.trans h2, r3.trans h3, hidx⟩,
    by simp [hRel.insts_len_le], by simp [hRel.insts_len_eq], by simp [hRel.meta_cli_len_eq], by simp [hRel.meta_e2e_len_eq],
    fun k hk => by
      simp only [List.length_set] at hk
      have hne : k ≠ i := by
        have : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
        omega
      rw [had1_ne k hne, had2_ne k hne]
      exact hRel.ad_none_of_ge k hk,
    fun k h_cli h_e2e h_mb h_me => by
      simp only [List.length_set] at h_cli h_e2e h_mb h_me
      by_cases hki : k = i
      · subst hki
        exact ⟨inst',
          had1_eq, by simp only [Function.update_self, had2_eq, List.getElem_set_self]; exact cliAdapterInstRel_with_insts hInst' _ _⟩
      · obtain ⟨inst_k, had_k, hInst_k⟩ := hRel.insts_rel k h_cli h_e2e h_mb h_me
        exact ⟨inst_k, (had1_ne k hki).trans had_k, by simp only [Function.update_of_ne hki, had2_ne k hki, List.getElem_set_ne (Ne.symm hki)]; exact cliAdapterInstRel_with_insts hInst_k _ _⟩⟩

/-- Per-instance remote-identity agreement with CLI directory peer keys. -/
@[expose] def CliAdapterInstRemoteIdInv {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S) : Prop :=
  ∀ gs_m, d.gs = some gs_m → !im.ikACorrAtAccept →
    (gs_m.st .A).session.remoteIdentity = some d.idB ∧
    (im.bobAccepted → (gs_m.st .B).session.remoteIdentity = some d.idA)

/-- Driver-wide remote-identity invariant across all active `BHModelInst` instances. -/
@[expose] def CliAdapterDrvRemoteIdInv (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (ds_cli : ModelDriverState S ℓ) (σ_e2e : BHE2EDrvState S ℓ) : Prop :=
  ∀ i (hi_e2e : i < σ_e2e.insts.length) (hi_mb : i < ds_cli.instMeta.length),
    CliAdapterInstRemoteIdInv σ_e2e.insts[i] ds_cli.instMeta[i]

theorem cliAdapterDrvRemoteIdInv_of_cliE2ERemoteIdInv {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds_cli : ModelDriverState S ℓ} {σ_e2e : BHE2EDrvState S ℓ} (hE2E : CliE2ERemoteIdInv σ_e2e) :
    CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e :=
  fun i hi_e2e _ gs_m hgs _ => let h := hE2E σ_e2e.insts[i] (List.getElem_mem hi_e2e) gs_m hgs; ⟨h.1, fun _ => h.2⟩

theorem cliAdapterDrvRemoteIdInv_update_inst {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds_cli : ModelDriverState S ℓ} {σ_e2e : BHE2EDrvState S ℓ}
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (bi' : ModelDriverInstance S ℓ) (d' : BHModelInst S ℓ) (im' im_e2e' : ModelDriverInstanceMeta S)
    (hInstRem' : CliAdapterInstRemoteIdInv d' im') :
    CliAdapterDrvRemoteIdInv S ℓ
      { ds_cli with bhInsts := ds_cli.bhInsts.set i bi', instMeta := ds_cli.instMeta.set i im' }
      { σ_e2e with insts := σ_e2e.insts.set i d', instMeta := σ_e2e.instMeta.set i im_e2e' } := by
  intro j hj_e2e hj_mb
  simp only [List.length_set] at hj_e2e hj_mb
  by_cases hji : j = i
  · subst hji
    simpa only [List.getElem_set_self] using hInstRem'
  · simpa only [List.getElem_set_ne (Ne.symm hji)] using hRem j hj_e2e hj_mb

/-- Step-level exact coupling preserving `CliAdapterDrvRel` and `CliAdapterDrvRemoteIdInv`. -/
def cliAdapterStepCoupledRem {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (b : Bool) (qStart' : ℕ) (qs_rem' : ℕ → ℕ)
    (c_cli : ProbComp ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S))
    (c_ad : ProbComp ((α × CliAdapterState S) × BHE2EDrvState S ℓ)) : Prop :=
  ∃ μ : ProbComp (((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) ×
                  ((α × CliAdapterState S) × BHE2EDrvState S ℓ)),
    CryptoGames.Lazy.DEq (Prod.fst <$> μ) c_cli ∧
    CryptoGames.Lazy.DEq (Prod.snd <$> μ) c_ad ∧
    ∀ x y, (x, y) ∈ support μ →
      x.1.1 = y.1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' x.2 x.1.2 y.1.2 y.2 ∧
      CliAdapterDrvRemoteIdInv S ℓ x.1.2 y.2

theorem cliAdapterStepCoupledRem.toStepCoupled {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    {c_cli : ProbComp ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)}
    {c_ad : ProbComp ((α × CliAdapterState S) × BHE2EDrvState S ℓ)}
    (h : cliAdapterStepCoupledRem X W b qStart' qs_rem' c_cli c_ad) :
    cliAdapterStepCoupled X W b qStart' qs_rem' c_cli c_ad :=
  let ⟨μ, h1, h2, hsupp⟩ := h
  ⟨μ, h1, h2, fun x y hxy => ⟨(hsupp x y hxy).1, (hsupp x y hxy).2.1⟩⟩

theorem cliAdapterStepCoupledRem_ret {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (r : α) (st_cli' : SignalPqxdh.KeyIndState S) (ds_cli' : ModelDriverState S ℓ)
    (σ_ad' : CliAdapterState S) (σ_e2e' : BHE2EDrvState S ℓ)
    (hRel' : CliAdapterDrvRel S ℓ X W b qStart' qs_rem' st_cli' ds_cli' σ_ad' σ_e2e')
    (hRem' : CliAdapterDrvRemoteIdInv S ℓ ds_cli' σ_e2e') :
    cliAdapterStepCoupledRem X W b qStart' qs_rem' (pure ((r, ds_cli'), st_cli')) (pure ((r, σ_ad'), σ_e2e')) :=
  ⟨pure (((r, ds_cli'), st_cli'), ((r, σ_ad'), σ_e2e')), by simp [map_pure]; rfl, by simp [map_pure]; rfl,
   fun _ _ hmem => by simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; rcases hmem with ⟨rfl, rfl⟩; exact ⟨rfl, hRel', hRem'⟩⟩

theorem cliAdapterStepCoupledRem_bind_pure {S : SignalPqxdh.Setup} {ℓ : ℕ} {α β : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (m : ProbComp β)
    (f_cli : β → (α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)
    (f_ad : β → (α × CliAdapterState S) × BHE2EDrvState S ℓ)
    (h : ∀ x ∈ support m, (f_cli x).1.1 = (f_ad x).1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' (f_cli x).2 (f_cli x).1.2 (f_ad x).1.2 (f_ad x).2 ∧
      CliAdapterDrvRemoteIdInv S ℓ (f_cli x).1.2 (f_ad x).2) :
    cliAdapterStepCoupledRem X W b qStart' qs_rem' (m >>= fun x => pure (f_cli x)) (m >>= fun x => pure (f_ad x)) :=
  ⟨(fun x => (f_cli x, f_ad x)) <$> m, by rw [Functor.map_map, map_eq_bind_pure_comp]; rfl,
   by rw [Functor.map_map, map_eq_bind_pure_comp]; rfl,
   fun _ _ huv => by simp only [support_map, Set.mem_image, Prod.mk.injEq] at huv; rcases huv with ⟨x, hx, rfl, rfl⟩; exact h x hx⟩

private theorem list_set_getElem_self {α : Type} (xs : List α) (i : ℕ) (hi : i < xs.length) : xs.set i xs[i] = xs :=
  List.ext_getElem (by simp) fun j _ _ => by by_cases h : j = i <;> simp [List.getElem_set, h]

private theorem bhInst_set_same_gs {S : SignalPqxdh.Setup} {ℓ : ℕ} {bi : ModelDriverInstance S ℓ}
    {gs : SM.GameState BinState (Plain ℓ) Bytes} (hgs : bi.gs = some gs) : { bi with gs := some gs } = bi := by
  cases bi
  dsimp only at hgs ⊢
  rw [hgs]

private theorem bhModelInst_set_same_gs {S : SignalPqxdh.Setup} {ℓ : ℕ} {d : BHModelInst S ℓ}
    {gs : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes} (hgs : d.gs = some gs) : { d with gs := some gs } = d := by
  cases d
  dsimp only at hgs ⊢
  rw [hgs]

private theorem bhDrvState_set_same_gs {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : ModelDriverState S ℓ) (i : ℕ)
    (hi : i < ds.bhInsts.length) (hi_m : i < ds.instMeta.length) (gs : SM.GameState BinState (Plain ℓ) Bytes)
    (hgs : ds.bhInsts[i].gs = some gs) :
    { ds with
      bhInsts := ds.bhInsts.set i { ds.bhInsts[i] with gs := some gs },
      instMeta := ds.instMeta.set i ds.instMeta[i] } = ds := by
  rw [bhInst_set_same_gs hgs, list_set_getElem_self ds.bhInsts i hi, list_set_getElem_self ds.instMeta i hi_m]

private theorem bhE2EDrvState_set_same_gs {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (hi : i < σ.insts.length) (hi_m : i < σ.instMeta.length) (gs : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hgs : σ.insts[i].gs = some gs) :
    { σ with
      insts := σ.insts.set i { σ.insts[i] with gs := some gs },
      instMeta := σ.instMeta.set i σ.instMeta[i] } = σ := by
  rw [bhModelInst_set_same_gs hgs, list_set_getElem_self σ.insts i hi, list_set_getElem_self σ.instMeta i hi_m]

theorem cliAdapterTrans_any_pos {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (f : SM.Pos → Bool) :
    trans_cli.any (fun r => f r.pos) = trans_m.any (fun r => f r.pos) := by
  induction h with | nil => rfl | cons hrel _ ih => simp only [List.any_cons, hrel.1, ih]

theorem cliAdapterTrans_filter_map_pos {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (f : SM.Pos → Bool) :
    (trans_cli.filter (fun r => f r.pos)).map (fun r => r.pos) =
      (trans_m.filter (fun r => f r.pos)).map (fun r => r.pos) := by
  induction h with
  | nil => rfl
  | cons hrel _ ih =>
    simp only [List.filter_cons, hrel.1]
    cases f _ <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, hrel.1, ih]

/-! ## Early-exit and corrupt coupling -/

@[expose] def cliAliceAdapterUpdate {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (σ_ad : CliAdapterState S) (i : ℕ) (optRr : Option (SM.RecvResult (Plain ℓ))) : CliAdapterState S :=
  match optRr with
  | some (.accepted _ _ _) => (σ_ad.1, (fun j => if j = i then true else σ_ad.2.1 j), σ_ad.2.2)
  | _ => σ_ad

@[expose] def cliWrapAdapterSend {S : SignalPqxdh.Setup}
    (inst : BHAdapterInstMeta S) (ack : Bool) (p : Party) (ct : Bytes) : Bytes :=
  if SM.partyEnc p then if ct.isEmpty then [] else wireWhisper :: ct
  else if ack then if ct.isEmpty then [] else wireWhisper :: ct
  else bhWrapSendOut inst .A ct

section AdapterRun
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (P : SignalPqxdh.Primitives)
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

theorem cliE2EDrvImplWith_run_sm (i : ℕ)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) (σ_e2e : BHE2EDrvState S ℓ) :
    ((cliE2EDrvImplWith P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run σ_e2e) =
      (bhE2EStepLocalSm C K qep decT encT σ_e2e i sq >>= fun (sr, σ') => pure (bhUnpackSmResp sq sr, σ')) := by
  dsimp only [cliE2EDrvImplWith]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
    StateT.run_pure, bind_assoc]

private theorem simulateQ_cliE2EDrvImplWith_sm_bind {α : Type} (i : ℕ)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (k : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ_e2e : BHE2EDrvState S ℓ) :
    (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
      ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, sq⟩))) :
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _) >>= k)).run σ_e2e =
    (bhE2EStepLocalSm C K qep decT encT σ_e2e i sq >>= fun (sr, σ_e2e') =>
      (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) (k (bhUnpackSmResp sq sr))).run σ_e2e') := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleSpec.query_def]
  dsimp [OracleQuery.cont, OracleQuery.input]
  rw [id_map, cliE2EDrvImplWith_run_sm]
  simp only [bind_assoc, pure_bind]

theorem cliComposedAdapterImplWith_cr_run (i : ℕ) (p : Party) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inr p⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inr p) >>= fun (sr, σ_e2e') =>
          match sr.2.2 with | none => pure ((none, σ_ad), σ_e2e') | some g => pure ((some (bhBinStateOfParty inst g), σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inr p⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget]
  rcases σ_ad.1 i with _ | inst
  · simp only [simulateQ_pure, StateT.run_pure]
  dsimp only
  rw [simulateQ_cliE2EDrvImplWith_sm_bind]
  congr 1
  funext x
  rcases x with ⟨⟨_, _, _ | g⟩, _⟩ <;> simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]

theorem cliComposedAdapterImplWith_tr_run (i : ℕ) (p : Party) (m : Plain ℓ) (r : Option (BitVec 512))
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p, m,
      r))))⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inl (.inl (p, m, r))))) >>= fun (sr, σ_e2e') =>
          match sr.1 with | none => pure ((none, σ_ad), σ_e2e') | some ct => pure ((some (cliWrapAdapterSend inst (σ_ad.2.1 i) p ct), σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inl (.inl (.inl (p, m, r))))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper, cliWrapAdapterSend]
  rcases σ_ad.1 i with _ | inst
  · simp only [simulateQ_pure, StateT.run_pure]
  dsimp only
  rw [simulateQ_cliE2EDrvImplWith_sm_bind]
  congr 1
  funext x
  rcases x with ⟨⟨_ | ct, _, _⟩, _⟩ <;> simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]

theorem cliComposedAdapterImplWith_ch_run (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (r : Option (BitVec 512))
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1,
      r))))⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inl (.inr (p, m0, m1, r))))) >>= fun (sr, σ_e2e') =>
          match sr.1 with | none => pure ((none, σ_ad), σ_e2e') | some ct => pure ((some (cliWrapAdapterSend inst (σ_ad.2.1 i) p ct), σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper, cliWrapAdapterSend]
  rcases σ_ad.1 i with _ | inst
  · simp only [simulateQ_pure, StateT.run_pure]
  dsimp only
  rw [simulateQ_cliE2EDrvImplWith_sm_bind]
  congr 1
  funext x
  rcases x with ⟨⟨_ | ct, _, _⟩, _⟩ <;> simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]

theorem cliComposedAdapterImplWith_dl_A_run (i : ℕ) (c : Bytes) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run σ_ad).run σ_e2e) =
      match c with
      | [] =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.A, [])))) >>= fun (sr,
          σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
      | t :: body =>
        if t == wireWhisper then
          match body with
          | [] => pure ((none, σ_ad), σ_e2e)
          | b :: bs =>
            bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.A, b :: bs)))) >>= fun (sr,
              σ_e2e') => pure ((sr.2.1, cliAliceAdapterUpdate σ_ad i sr.2.1), σ_e2e')
        else pure ((none, σ_ad), σ_e2e) := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inl (.inr (.A, c)))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowAliceUpdate, cliAliceAdapterUpdate]
  rcases c with _ | ⟨t, body⟩
  · simp only [List.isEmpty_nil, ↓reduceIte]
    rw [simulateQ_cliE2EDrvImplWith_sm_bind]
    congr 1
  · dsimp only
    cases t == wireWhisper
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, BEq.rfl, simulateQ_pure, StateT.run_pure]
    · rcases body with _ | ⟨b, bs⟩
      · simp only [↓reduceIte, List.isEmpty_nil, simulateQ_pure, StateT.run_pure]
      · simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, BEq.rfl]
        rw [simulateQ_cliE2EDrvImplWith_sm_bind]
        congr 1

local macro "simp_ij_ad" : tactic =>
  `(tactic| simp (config := {failIfUnchanged := false}) only [beq_self_eq_true, ↓reduceIte,
      Option.map_some, Option.map_none, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true,
      Bool.and_true, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      simulateQ_pure, StateT.run_pure, map_pure])

theorem cliComposedAdapterImplWith_ij_A_run (i : ℕ) (c : Bytes) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inr (.A, c))⟩)).run σ_ad).run σ_e2e) =
      match (match c with | t :: body => if t == wireWhisper then some body else none | [] => none) with
      | none => pure ((none, σ_ad), σ_e2e)
      | some body =>
        if decide (c.length ≤ stdinCapBytes) && shortCiphertext c then
          match bhDecodePreKeyMsgE body with
          | some _ => bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.A,
              if body.isEmpty then [] else wireWhisper :: body))) >>=
              fun (sr, σ_e2e') => pure ((sr.2.1, cliAliceAdapterUpdate σ_ad i sr.2.1), σ_e2e')
          | none =>
            if body.isEmpty then bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.A,
              if c.isEmpty then [] else wireWhisper :: c))) >>= fun (sr, σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
            else bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.A, body))) >>= fun (sr,
              σ_e2e') => pure ((sr.2.1, cliAliceAdapterUpdate σ_ad i sr.2.1), σ_e2e')
        else pure ((none, σ_ad), σ_e2e) := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inr (.A, c))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowParsePreKey, bhShallowAliceUpdate, cliAliceAdapterUpdate]
  rcases c with _ | ⟨t, body⟩
  · simp_ij_ad
  · dsimp only
    cases t == wireWhisper
    · simp_ij_ad
    · simp_ij_ad
      cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body))
      · simp_ij_ad
      · simp_ij_ad
        rcases bhDecodePreKeyMsgE body with _ | m
        · rcases body with _ | ⟨b0, bs⟩ <;> (simp_ij_ad; rw [simulateQ_cliE2EDrvImplWith_sm_bind]; congr 1)
        · simp_ij_ad
          rw [simulateQ_cliE2EDrvImplWith_sm_bind]
          congr 1

theorem cliComposedAdapterImplWith_sm_of_stepLocalSm_id_none (i : ℕ)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ)
    (hStep : ∀ sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain,
      bhE2EStepLocalSm C K qep decT encT σ_e2e i sq = pure ((none, none, none), σ_e2e)) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, q⟩)).run σ_ad).run σ_e2e) =
      pure ((bhSmDefaultWithSpqr q, σ_ad), σ_e2e) := by
  have hQueryNone : ∀ (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
      (k : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Option (SM.RecvResult (Plain ℓ)) ×
          CliAdapterState S)),
      (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC :=
        BitVec 512) (.inr ⟨i, sq⟩) >>= k)).run σ_e2e =
      (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) (k (bhUnpackSmResp sq (none, none,
        none)))).run σ_e2e := fun sq k => by
    dsimp only [bhShallowQueryTarget]
    rw [simulateQ_cliE2EDrvImplWith_sm_bind, hStep _, pure_bind]
  rcases q with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨_ | _, c⟩) | ⟨_ | _, c⟩) | p
  · rw [cliComposedAdapterImplWith_tr_run]
    rcases σ_ad.1 i with _ | _ <;> simp only [hStep _, pure_bind] <;> rfl
  · rw [cliComposedAdapterImplWith_ch_run]
    rcases σ_ad.1 i with _ | _ <;> simp only [hStep _, pure_bind] <;> rfl
  · rw [cliComposedAdapterImplWith_dl_A_run]
    rcases c with _ | ⟨t, _ | ⟨b, bs⟩⟩
    · simp only [hStep _, pure_bind]
      rfl
    · dsimp only
      cases (t == wireWhisper) <;> rfl
    · dsimp only
      cases (t == wireWhisper) <;> simp only [↓reduceIte, Bool.false_eq_true, hStep _, pure_bind,
        cliAliceAdapterUpdate] <;> rfl
  · change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) (bhShallowAdapterGameStep (.inr ⟨i,
      .inl (.inl (.inr (.B, c)))⟩) σ_ad)).run σ_e2e = _
    dsimp only [bhShallowAdapterGameStep]
    rcases σ_ad.1 i with _ | _
    · simp only [simulateQ_pure, StateT.run_pure]
      rfl
    dsimp only
    cases bhShallowParsePreKey c with
    | none =>
      dsimp only
      cases bhShallowSplitWhisper c with
      | none =>
        dsimp only
        rw [hQueryNone]
        simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
        rfl
      | some body =>
        dsimp only
        cases bhShallowParsePreKey body with
        | none =>
          dsimp only
          cases bhShallowSplitWhisper (bhShallowWrapWhisper body) <;>
            (dsimp only; rw [hQueryNone]; simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]; rfl)
        | some _ =>
          dsimp only
          rw [hQueryNone]
          simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
          rfl
    | some hi =>
      dsimp only
      cases bhShallowSplitWhisper (bhShallowWrapWhisper hi.2) <;>
        (dsimp only; rw [hQueryNone]; simp only [bhUnpackSmResp, bhShallowBobUpdate, simulateQ_pure, StateT.run_pure]; rfl)
  · rw [cliComposedAdapterImplWith_ij_A_run]
    rcases c with _ | ⟨t, body⟩
    · rfl
    dsimp only
    cases (t == wireWhisper)
    · rfl
    simp only [↓reduceIte]
    cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body))
    · rfl
    · simp only [↓reduceIte]
      rcases bhDecodePreKeyMsgE body with _ | _
      · cases body.isEmpty <;> simp only [↓reduceIte, Bool.false_eq_true, hStep _, pure_bind,
          cliAliceAdapterUpdate] <;> rfl
      · simp only [hStep _, pure_bind, cliAliceAdapterUpdate]
        rfl
  · change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) (bhShallowAdapterGameStep (.inr ⟨i,
      .inl (.inr (.B, c))⟩) σ_ad)).run σ_e2e = _
    dsimp only [bhShallowAdapterGameStep]
    cases bhShallowSplitWhisper c with
    | none =>
      dsimp only
      cases bhShallowParsePreKey c with
      | none =>
        dsimp only
        rw [hQueryNone]
        simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
        rfl
      | some hi =>
        dsimp only
        cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c && decide (hi.2.length + 2048 < 2 ^ 32))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hQueryNone]
          simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
          rfl
        · simp only [↓reduceIte]
          rcases σ_ad.1 i with _ | inst
          · dsimp only
            rw [hQueryNone]
            simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
            rfl
          · dsimp only
            cases bhShallowSplitWhisper (bhShallowWrapWhisper hi.2) with
            | none =>
              dsimp only
              cases (bhShallowUpdateInstMeta inst false false c).1 <;>
                (simp only [Bool.false_eq_true, ↓reduceIte]; rw [hQueryNone]; simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]; rfl)
            | some _ =>
              dsimp only
              rw [hQueryNone]
              simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
              rfl
    | some body =>
      dsimp only
      cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hQueryNone]
        simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
        rfl
      · simp only [↓reduceIte]
        cases bhShallowParsePreKey body with
        | none =>
          dsimp only
          cases bhShallowSplitWhisper (bhShallowWrapWhisper body) <;>
            (dsimp only; rw [hQueryNone]; simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]; rfl)
        | some _ =>
          dsimp only
          rw [hQueryNone]
          simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]
          rfl
  · rw [cliComposedAdapterImplWith_cr_run]
    rcases σ_ad.1 i with _ | _ <;> simp only [hStep _, pure_bind] <;> rfl

end AdapterRun

private theorem stateT_lift_get_bind_run {σ₁ σ₂ α : Type} (f : σ₂ →
    StateT σ₁ (StateT σ₂ ProbComp) α) (s₁ : σ₁) (s₂ : σ₂) :
    (((StateT.lift (get : StateT σ₂ ProbComp σ₂) >>= f).run s₁).run s₂) = (((f s₂).run s₁).run s₂) := by
  change (((get : StateT σ₂ ProbComp σ₂) >>= fun a => pure (a, s₁)) >>= fun p => (f p.1).run p.2).run s₂ = _
  simp only [bind_assoc, pure_bind, StateT.run_bind, StateT.run_get]

private theorem stateT_lift_liftM_bind_run {σ₁ σ₂ α β : Type} (c : ProbComp α) (f : α →
    StateT σ₁ (StateT σ₂ ProbComp) β) (s₁ : σ₁) (s₂ : σ₂) :
    (((StateT.lift (liftM c : StateT σ₂ ProbComp α) >>= f).run s₁).run s₂) =
      (c >>= fun a => ((f a).run s₁).run s₂) := by
  change (((liftM c : StateT σ₂ ProbComp α) >>= fun a => pure (a, s₁)) >>= fun p => (f p.1).run p.2).run s₂ = _
  simp only [bind_assoc, pure_bind, StateT.run_bind, StateT.run_monadLift, monadLift_self]

private theorem cliRunStdSM_nonBobDl_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S) (gs : SM.GameState BinState (Plain ℓ) Bytes)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hq_bob : bhIsBobRecvSMQuery q = false) :
    (((cliRunStdSM S ℓ run W qep decT encT ds i bi im gs q).run ds).run st) =
      (((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st bi) bi.stA0 bi.stB0)
          (2 + 1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT) q).run gs) >>= fun (r, gsOut) =>
        pure ((r, { ds with bhInsts := ds.bhInsts.set i { bi with gs := some gsOut }, instMeta := ds.instMeta.set i im }), st)) := by
  rcases q with (((_ | _) | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _ <;> try cases hq_bob
  all_goals
    unfold cliRunStdSM bhMetaAfterSM bhIsBobAcceptSMResp
    rw [stateT_lift_get_bind_run]
    dsimp only
    rw [stateT_lift_liftM_bind_run]
    exact bind_congr fun ⟨_, _⟩ => by
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]

section EarlyAndCorrupt
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

private theorem cliDrvSM_not_clean_eq (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hDirty : bhDrvInstClean ds_cli i = false) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli) = pure ((bhSmDefaultWithSpqr q,
      ds_cli), st_cli) ∧
    (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, q⟩)).run σ_ad).run σ_e2e) =
      pure ((bhSmDefaultWithSpqr q, σ_ad), σ_e2e) :=
  ⟨by unfold cliDrvSM; simp only [StateT.run_bind, StateT.run_get, pure_bind, hDirty, Bool.not_false, ↓reduceIte, StateT.run_pure],
   cliComposedAdapterImplWith_sm_of_stepLocalSm_id_none _ _ _ _ _ _ _ _ _ _ _ fun _ => by
     unfold bhE2EStepLocalSm; simp only [(bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hDirty, Bool.not_false, ↓reduceIte]⟩

theorem cliDrvSM_adapter_couplingRem_not_clean
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hDirty : bhDrvInstClean ds_cli i = false) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        q⟩)).run σ_ad).run σ_e2e) := by
  obtain ⟨h1, h2⟩ := cliDrvSM_not_clean_eq run X W qep decT encT ext ki hRel i q hDirty
  rw [h1, h2]
  exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem

private theorem cliDrvSM_oob_eq (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hOob : ds_cli.bhInsts.length ≤ i) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli) = pure ((bhSmDefaultWithSpqr q,
      ds_cli), st_cli) ∧
    (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, q⟩)).run σ_ad).run σ_e2e) =
      pure ((bhSmDefaultWithSpqr q, σ_ad), σ_e2e) :=
  ⟨by unfold cliDrvSM; simp only [StateT.run_bind, StateT.run_get, pure_bind, List.getElem?_eq_none hOob]; split_ifs <;> simp only [StateT.run_pure],
   cliComposedAdapterImplWith_sm_of_stepLocalSm_id_none _ _ _ _ _ _ _ _ _ _ _ fun _ => by
     unfold bhE2EStepLocalSm; simp only [List.getElem?_eq_none (hRel.insts_len_eq ▸ hOob)]; split_ifs <;> rfl⟩

theorem cliDrvSM_adapter_coupling_oob
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hOob : ds_cli.bhInsts.length ≤ i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        q⟩)).run σ_ad).run σ_e2e) := by
  obtain ⟨h1, h2⟩ := cliDrvSM_oob_eq run X W qep decT encT ext ki hRel i q hOob
  rw [h1, h2]
  exact cliAdapterStepCoupled_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i)

theorem cliDrvSM_adapter_couplingRem_oob
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hOob : ds_cli.bhInsts.length ≤ i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        q⟩)).run σ_ad).run σ_e2e) := by
  obtain ⟨h1, h2⟩ := cliDrvSM_oob_eq run X W qep decT encT ext ki hRel i q hOob
  rw [h1, h2]
  exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem

/-- SM corrupt step coupling. -/
theorem cliDrvSM_adapter_coupling_cr
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) (p : Party) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inr p⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        .inr p⟩)).run σ_ad).run σ_e2e) := by
  cases hClean : bhDrvInstClean ds_cli i
  · obtain ⟨h1, h2⟩ := cliDrvSM_not_clean_eq run X W qep decT encT ext ki hRel i (.inr p) hClean
    rw [h1, h2]
    exact cliAdapterStepCoupled_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i)
  · by_cases hi_cli : i < ds_cli.bhInsts.length
    swap
    · exact cliDrvSM_adapter_coupling_oob run X W qep decT encT ext ki hRel i (.inr p) (Nat.le_of_not_lt hi_cli)
    have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
    obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    set bi := ds_cli.bhInsts[i]; set d := σ_e2e.insts[i]; set im := ds_cli.instMeta[i]; set im_e2e := σ_e2e.instMeta[i]
    have hbi_opt : ds_cli.bhInsts[i]? = some bi := List.getElem?_eq_getElem hi_cli
    have hd_opt : σ_e2e.insts[i]? = some d := List.getElem?_eq_getElem hi_e2e
    have him_opt : ds_cli.instMeta[i]? = some im := List.getElem?_eq_getElem hi_mb
    have hime_opt : σ_e2e.instMeta[i]? = some im_e2e := List.getElem?_eq_getElem hi_me
    have hClean_e2e := (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean
    have hgs := hInstRel.gs_rel
    cases hgs_cli : bi.gs with
    | none =>
      rw [hgs_cli] at hgs
      exact False.elim hgs
    | some gs_cli =>
    cases hgs_m : d.gs with
    | none =>
      rw [hgs_cli, hgs_m] at hgs
      exact False.elim hgs
    | some gs_m =>
    rw [hgs_cli, hgs_m] at hgs
    rcases hgs with ⟨hb_eq, hrest⟩
    simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨h_acc, h_win, h_ep, h_idx, h_max, h_ch, h_comp, h_tL, h_lk, h_cr, h_tr, h_ppkA, h_ppkB,
      h_idA, h_ack0, h_epA0, h_epB0, h_trA0, _, _, h_epB1, h_stA, h_stB0, h_stB1, h_pA, h_pB, h_actA, h_actB⟩
    have h_guard :
        (gs_cli.win || !gs_cli.corrAllowed p || ((bhConfigSpkS (Msg :=
          Plain ℓ) decT encT).r1 && SM.inWindow gs_cli p) || !(bhConfigSpkS (Msg :=
          Plain ℓ) decT encT).corrOK gs_cli p) =
        (gs_m.win || !gs_m.corrAllowed p || ((configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
          Plain ℓ) decT encT).r1 && SM.inWindow gs_m p) || !(configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
          Plain ℓ) decT encT).corrOK gs_m p) := by
      have hca : gs_cli.corrAllowed p = gs_m.corrAllowed p := by
        unfold SM.GameState.corrAllowed
        rw [h_ch, h_comp]
        congr 2
        exact cliAdapterTrans_any_pos h_tr (fun pos => pos.sender == p.other && !gs_m.comp.contains pos)
      have hiw : SM.inWindow gs_cli p = SM.inWindow gs_m p := by
        unfold SM.inWindow
        rw [h_ep]
      have hco : (bhConfigSpkS (Msg := Plain ℓ) decT encT).corrOK gs_cli p =
        (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).corrOK gs_m p := by
        dsimp [bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1,
          SM.noAliceCorrWhileAliceBelowEpoch10, noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10]
        rw [h_ep]
      rw [h_win, hca, hiw, hco]
      rfl
    have h_cli_step : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inr p⟩).run ds_cli).run st_cli) =
        (((cliRunStdSM S ℓ run W qep decT encT ds_cli i bi im gs_cli (.inr p)).run ds_cli).run st_cli) := by
      unfold cliDrvSM cliStepLocalSM
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hClean, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hbi_opt, him_opt, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs_cli]
    rw [h_cli_step, cliRunStdSM_nonBobDl_run _ _ _ _ _ _ _ _ _ _ _ _ rfl, cliComposedAdapterImplWith_cr_run, hinst_ad]
    dsimp [bhE2EStepLocalSm, SM.oracleImplR, SM.corrR]
    by_cases hG : (gs_m.win || !gs_m.corrAllowed p || ((configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
      Plain ℓ) decT encT).r1 && SM.inWindow gs_m p) || !(configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
      Plain ℓ) decT encT).corrOK gs_m p) = true
    · simp only [h_guard.trans hG, hG, hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery, bhIsBobAcceptSMResp,
        StateT.run_pure, pure_bind, bhPackSmResp,
        Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte, bi, im, d, im_e2e,
        bhDrvState_set_same_gs ds_cli i hi_cli hi_mb gs_cli hgs_cli,
          bhE2EDrvState_set_same_gs σ_e2e i hi_e2e hi_me gs_m hgs_m]
      exact cliAdapterStepCoupled_ret none st_cli ds_cli σ_ad σ_e2e (cliAdapterDrvRel_decrement_i hRel i)
    · simp only [Bool.not_eq_true] at hG
      have hacc_true : im.bobAccepted = true := by
        by_contra hn
        have hn' : (!im.bobAccepted) = true := by
          cases hb : im.bobAccepted <;> [rfl; exact False.elim (hn hb)]
        have hA := h_epA0 hn'
        have hB := h_epB0 hn'
        have hok : (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).corrOK gs_m p =
          false := by
          dsimp [configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1, SM.noAliceCorrWhileAliceBelowEpoch10,
            noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10]
          cases p <;> [simp [show gs_m.epoch .A < 10 by omega]; simp [hB]]
        rw [hok] at hG
        simp at hG
      have hst_p : gs_cli.st p = bhBinStateOfParty inst (gs_m.st p) := by
        cases p <;> [exact h_stA; exact h_stB1 hacc_true]
      simp only [h_guard.trans hG, hG, hst_p, hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery,
        bhIsBobAcceptSMResp,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, bhPackSmResp, Bool.not_true,
          Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
      refine cliAdapterStepCoupled_ret _ st_cli _ σ_ad _
        (cliAdapterDrvRel_update_inst_ad hRel hi_cli _ _ im im_e2e inst (σ_ad.2.1 i) rfl hinst_ad rfl (fun _ _ =>
        rfl) (fun _ _ => rfl) ?_)
      refine ⟨hInstRel.im_eq, hInstRel.sid_eq, hInstRel.hdr_eq, hInstRel.idB_eq, hInstRel.respSlot_eq,
        hInstRel.respMeta_eq,
        hInstRel.regIdA_eq, hInstRel.regIdB_eq, hInstRel.aliceAcked_false, hInstRel.idA_pub_eq, hInstRel.idB_pub_eq,
        hInstRel.extrasB_eq, hInstRel.stB0_empty, hInstRel.resp_bundle_rel,
        by obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, h4⟩ := hInstRel.handshake_rel
           exact ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, fun _ _ hc₁ hm₁ hcorr₁ hacc₁ => by cases hc₁; cases hm₁; exact h4 gs_cli gs_m hgs_cli hgs_m hcorr₁ hacc₁⟩,
        by dsimp only; refine ⟨hb_eq, ?_⟩; simp only [hCorr, Bool.false_eq_true, ↓reduceIte]
           have hna : ∀ {P : Prop}, !im.bobAccepted → P := fun hn => by
             rw [hacc_true] at hn
             cases hn
           exact ⟨h_acc, h_win, h_ep, h_idx, h_max, h_ch,
             by dsimp [SM.GameState.afterCorr, SM.GameState.leak]; rw [h_comp,
               cliAdapterTrans_filter_map_pos h_tr (fun pos => pos.sender == p.other)],
             by simp [SM.GameState.afterCorr, SM.GameState.leak, h_ep, h_tL],
             by simp [SM.GameState.afterCorr, SM.GameState.leak, h_ep, h_tL, h_lk],
             by simp [SM.GameState.afterCorr, SM.GameState.leak, h_ep, h_cr],
             h_tr, h_ppkA, h_ppkB, h_idA, h_ack0, h_epA0, h_epB0, h_trA0, fun hn => hna hn, fun hn => hna hn,
             h_epB1, h_stA, h_stB0, h_stB1, h_pA, h_pB, cliPartyActiveInv_mono h_actA (Nat.sub_le _ _), fun hb => cliPartyActiveInv_mono (h_actB hb) (Nat.sub_le _ _)⟩⟩

end EarlyAndCorrupt

/-! ## Per-entry `cliPqSend` and Alice `cliPqReceive` bridges -/

private def cliInstDir {S : SignalPqxdh.Setup} {ℓ : ℕ} (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) : Party → PqParty
  | .A => cliPqDirA bi | .B => cliPqxdhDirBobAfterAccept bi sigs
private def cliInstExtras {S : SignalPqxdh.Setup} (inst : BHAdapterInstMeta S) : Party → RecordExtras
  | .A => bhInstExtrasA inst | .B => bhInstExtrasB inst
private def cliPeerKey {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : BHModelInst S ℓ) : Party → IdentityKey
  | .A => d.idB | .B => d.idA

private theorem wfPq_of_session_party_eq {W : PEParams} {d0 : PqParty} {x : RecordExtras} {g₁ g₂ : GhostState Bytes}
    (hwf : PqxdhPartyInSpecDomain W { d0 with session := some (x, g₁) }) (hp : g₁.party = g₂.party) (hs : g₁.session =
      g₂.session) :
    PqxdhPartyInSpecDomain W { d0 with session := some (x, g₂) } :=
  ⟨fun x' g' hs' => by
     simp only [Option.some.injEq, Prod.mk.injEq] at hs'
     rcases hs' with ⟨rfl, rfl⟩
     obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp₁, hlen₁⟩ := hwf.1 x g₁ rfl
     exact ⟨⟨g₀, hR₀, hp₀.trans hp, hs₀.trans hs⟩, hp.symm.trans hgp₁,
       (show encodeRecordUnderExtras (fun _ => x) g₁ = encodeRecordUnderExtras (fun _ => x) g₂ by unfold encodeRecordUnderExtras; rw [hs]) ▸ hlen₁⟩,
   by rw [show encodeDir W { d0 with session := some (x, g₂) } = encodeDir W { d0 with session := some (x, g₁) } by unfold encodeDir encodeRecordUnderExtras; simp [hs]]; exact hwf.2.1,
   hwf.2.2⟩

private theorem cliInstDir_party_peerId {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) (p : Party) :
    (cliInstDir bi sigs p).party = p ∧ (cliInstDir bi sigs p).peerId = some (cliPeerKey d p) := by
  cases p
  · exact ⟨rfl, congrArg some hInstRel.idB_eq.2.2.symm⟩
  · have hidA : bhIdKeyOf bi.hdr.ikAPk = d.idA := by rw [hInstRel.hdr_eq.1, hInstRel.idB_eq.2.1]
    dsimp [cliInstDir, cliPeerKey, cliPqxdhDirBobAfterAccept, cliPqxdhDirBobBeforeAccept]
    unfold removeOpk markKyberUsed
    repeat' split
    all_goals simp only [Option.getD, hidA, and_self]

private theorem addrsE_len_36 (s r : Party) (a : Bytes)
    (h : serializedPartyAddresses LibsignalTripleRatchetRepr.uuidTryParse s r = some a) : a.length = 36 := by
  unfold serializedPartyAddresses at h
  rcases hs : LibsignalTripleRatchetRepr.serviceIdParse LibsignalTripleRatchetRepr.uuidTryParse
    (LibsignalTripleRatchetRepr.utf8 (partyAddressName s)) with _ | vs <;> rw [hs] at h
  · cases h
  dsimp only [bind, Option.bind] at h
  rcases hr : LibsignalTripleRatchetRepr.serviceIdParse LibsignalTripleRatchetRepr.uuidTryParse
    (LibsignalTripleRatchetRepr.utf8 (partyAddressName r)) with _ | vr <;> rw [hr] at h
  · cases h
  simp only [bind, Option.bind, pure, Option.some.injEq] at h
  subst h
  simp [LibsignalTripleRatchetRepr.addrBytes]

private theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s =
      match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  cases h : m s with
  | mk r s' =>
    cases r <;> (simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run, ExceptT.run]; try rfl)
private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
private theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) : Mut.exec (throw e : Mut σ α) s =
    (.error e, s) := rfl
private theorem mut_exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem mut_exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
private theorem mut_exec_modify {σ : Type} (f : σ → σ) (s : σ) : Mut.exec (modify f : Mut σ Unit) s = (.ok (),
    f s) := rfl
private theorem mut_exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) : Mut.exec (modifyGet f : Mut σ α) s =
    (.ok (f s).1, (f s).2) := rfl
private theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) : Mut.exec
    (liftE r : Mut σ α) s = (r, s) := by
  cases r <;> rfl

private theorem bhDecodePreKeyMsgE_head_ne (t : BitVec 8) (xs : Bytes) (ht : t ≠ wirePrekey) : bhDecodePreKeyMsgE
    (t :: xs) = none := by
  unfold bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw
  rcases xs with _ | ⟨_, _⟩ <;> simp [ht]

private theorem messageEncrypt_ok_cli_props (W : PEParams) (g : GhostState Bytes)
    (m : Bytes) (r : BitVec 512) (msg : SignalMessage) (s : SessionState Bytes)
    (hver : g.session.sessionVersion = 4)
    (hm : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).sendAddrs g.party) m (coinBytesVec64 r).toList g.session = (.ok msg, s)) :
    msg.serialized.length ≤ m.length + 300 ∧ msg.serialized ≠ [] ∧ msg.serialized.isEmpty = false ∧
    (∀ body, msg.serialized ≠ wireWhisper :: body) ∧ bhDecodePreKeyMsgE msg.serialized = none ∧
    s.pendingPreKey = g.session.pendingPreKey ∧ s.localIdentity = g.session.localIdentity ∧ s.remoteIdentity =
      g.session.remoteIdentity := by
  have hhe := hm
  rw [coinBytesVec64_toList] at hhe
  unfold SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hhe
  simp only [mut_exec_bind, mut_exec_pure, mut_exec_throw, mut_exec_get, mut_exec_set, mut_exec_modify,
    mut_exec_modifyGet, mut_exec_liftE] at hhe
  rcases hsc : g.session.senderChain with _ | sc
  · simp [hsc, mut_exec_throw] at hhe
  simp only [hsc, mut_exec_pure, mut_exec_bind, mut_exec_modifyGet, mut_exec_get] at hhe
  split_ifs at hhe
  · simp [mut_exec_throw] at hhe
  rcases hrem : g.session.remoteIdentity with _ | remote
  · simp [hrem, mut_exec_throw] at hhe
  simp only [hrem, mut_exec_pure, mut_exec_bind, mut_exec_modifyGet] at hhe
  unfold OutgoingTripleRatchet.encrypt OutgoingTripleRatchet.applyToSessionState at hhe
  simp only [mut_exec_bind, mut_exec_pure, mut_exec_throw, mut_exec_get, mut_exec_set, mut_exec_modify,
    mut_exec_modifyGet, mut_exec_liftE] at hhe
  cases hpan : (pqxdhSpqrSession W).sendPanics g.session.pqRatchetState (coinBytes r)
  case true => simp [hpan, mut_exec_throw] at hhe
  simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hhe
  rcases hs : (pqxdhSpqrSession W).send g.session.pqRatchetState (coinBytes r) with _ | ⟨pq', key, pm⟩
  · simp [hs, mut_exec_throw] at hhe
  have hpmlen := CryptoVerification.SpqrV1Sync.SendTotal.spqrV1Send_msg_len_le W.C.F W.Q.K g.session.pqRatchetState
    r pq' key pm hs
  simp only [hs, mut_exec_pure, mut_exec_bind] at hhe
  rcases hn : sc.chainKey.nextChainKey W.C.F with _ | next
  · simp [hn, mut_exec_liftE] at hhe
  simp only [hn, mut_exec_liftE, mut_exec_bind, mut_exec_pure, mut_exec_get, mut_exec_set, Prod.mk.injEq,
    Except.ok.injEq] at hhe
  rcases hhe with ⟨rfl, rfl⟩
  have hvar : ∀ k v, (encodeVarintAux k v).length ≤ k := fun k => by
    induction k with
    | zero => simp [encodeVarintAux]
    | succ k ih =>
      intro v
      unfold encodeVarintAux
      split <;> [simp; (simp only [List.length_cons]; have := ih (v >>> 7); omega)]
  have hu32 : ∀ tag v, (encodeUint32Field tag v).length ≤ 20 := fun tag v => by
    cases v with
    | none => simp [encodeUint32Field]
    | some v =>
      simp only [encodeUint32Field, List.length_append]
      have := hvar 10 (BitVec.ofNat 64 (tag * 8 + WireType.varint.toNat))
      have := hvar 10 (v.zeroExtend 64)
      unfold encodeKey CryptoVerification.LibsignalProtoCodec.encodeVarint at *
      omega
  have hbf : ∀ tag bs, (encodeBytesField tag (some bs)).length ≤ 20 + bs.length := fun tag bs => by
    simp only [encodeBytesField, List.length_append]
    have := hvar 10 (BitVec.ofNat 64 (tag * 8 + WireType.lengthDelimited.toNat))
    have := hvar 10 (BitVec.ofNat 64 bs.length)
    unfold encodeKey CryptoVerification.LibsignalProtoCodec.encodeVarint at *
    omega
  have hblk : ∀ l : List (BitVec 128), (l.flatMap CBC.blockToBytesLE).length = 16 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons b t ih =>
      have hb : (CBC.blockToBytesLE b).length = 16 := (by simp [CBC.blockToBytesLE])
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, hb]
      omega
  have hct : ∀ k iv, (aesCbcEncrypt W.C.E k iv m).length = 16 * (m.length / 16 + 1) := fun _ _ => by
    unfold aesCbcEncrypt
    rw [hblk, List.Vector.toList_length]
    rfl
  have had6 : (encodeBytesField 6 (g.session.encryptAddresses ((pqxdhSessionParams W).sendAddrs g.party))).length ≤
    56 := by
    unfold SessionState.encryptAddresses pqxdhSessionParams Params.sendAddrs
    split_ifs
    · cases g.party <;>
        (dsimp only; cases had : serializedPartyAddresses LibsignalTripleRatchetRepr.uuidTryParse _ _ with | none => simp [encodeBytesField] | some ad => have := hbf 6 ad; have := addrsE_len_36 _ _ ad had; omega)
    · simp [encodeBytesField]
  have hrk : sc.ratchetKey.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have h5 : (encodeBytesField 5 (if pm.isEmpty then none else some pm)).length ≤ 20 + pm.length := by
    split <;> [simp [encodeBytesField]; exact hbf 5 pm]
  refine ⟨?_, List.cons_ne_nil _ _, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · dsimp only [SignalMessage.new]
    rw [List.length_append]
    refine Nat.le_trans (Nat.add_le_add_left (List.length_take_le 8 _) _) ?_
    dsimp only [serializeContent, protoSignalCodec, CryptoVerification.LibsignalProtoCodec.encode]
    simp only [List.length_append, List.length_cons]
    have := hbf 1 sc.ratchetKey.publicKey.serialize
    have := hu32 2 (some sc.chainKey.index)
    have := hu32 3 (some g.session.previousCounter)
    have := hbf 4 (aesCbcEncrypt W.C.E ((sc.chainKey.messageKeys W.C.F).generateKeys W.C.F key).cipherKey
      ((sc.chainKey.messageKeys W.C.F).generateKeys W.C.F key).iv m)
    have := hct ((sc.chainKey.messageKeys W.C.F).generateKeys W.C.F key).cipherKey
      ((sc.chainKey.messageKeys W.C.F).generateKeys W.C.F key).iv
    omega
  · intro body heq
    dsimp only [SignalMessage.new, serializeContent, BitVec.setWidth, SessionState.version, List.cons_append] at heq
    rw [hver] at heq
    injection heq with h0 _
    revert h0
    decide
  · dsimp only [SignalMessage.new, serializeContent, BitVec.setWidth, SessionState.version, List.cons_append]
    apply bhDecodePreKeyMsgE_head_ne
    rw [hver]
    decide

private theorem bhWireInnerBytes_wireWhisper_local (body : Bytes) : bhWireInnerBytes (wireWhisper :: body) =
    some body := by
  have hdec : bhDecodePreKeyMsgE (wireWhisper :: body) = none := by
    unfold bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw
    cases body <;> rfl
  unfold bhWireInnerBytes
  simp [hdec]

private theorem bhWireInnerBytes_wirePrekey_local (m : PreKeyMessageFields) : bhWireInnerBytes (wirePrekey :: m.bytes) =
    some m.inner := by
  have hk1 : Prost.key 1 0 = [0x08#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hk2 : Prost.key 2 2 = [0x12#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hk3 : Prost.key 3 2 = [0x1a#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hk4 : Prost.key 4 2 = [0x22#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hk5 : Prost.key 5 0 = [0x28#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hk6 : Prost.key 6 0 = [0x30#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hk7 : Prost.key 7 0 = [0x38#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hk8 : Prost.key 8 2 = [0x42#8] := by
    rw [Prost.key, Prost.varint.eq_def]
    decide
  have hv33 : Prost.varint 33 = [0x21#8] := by
    rw [Prost.varint.eq_def]
    decide
  have hv1569 : Prost.varint 1569 = [0xa1#8, 0x0c#8] := by
    rw [Prost.varint.eq_def]
    change [0xa1#8] ++ Prost.varint 12 = _
    rw [Prost.varint.eq_def]
    decide
  have hdjb : ∀ tag kb, Prost.key tag 2 = [kb] →
    ∀ (k : List.Vector (BitVec 8) 32) rest, bhParseDjbKeyField kb (Prost.bytesField tag (some (djbKey k)) ++ rest) =
    some (k.toList, rest) :=
    fun _ _ hkey ⟨kl, hkl⟩ rest => by
      simp [Prost.bytesField, hkey, djbKey, hkl, hv33, bhParseDjbKeyField,
        show (kl ++ rest).take 32 =
        kl by rw [← hkl, List.take_left], show (kl ++ rest).drop 32 = rest by rw [← hkl, List.drop_left]]
  have hu32f : ∀ tag kb, Prost.key tag 0 = [kb] →
    ∀ (v : BitVec 32) rest, bhParseUint32Field kb (Prost.uint32Field tag (some v) ++ rest) = some (u32 v, rest) :=
    fun _ _ hkey _ _ => by
      simp [Prost.uint32Field, hkey, bhParseUint32Field, bhReadProstVarint_varint_append, u32]
  have hraw : bhDecodePreKeyMsgERaw (wirePrekey :: m.bytes) = some m := by
    rcases m with ⟨regId, opkId, spkId, kpkId, ⟨ctL, hct⟩, ⟨bkL, hbk⟩, ⟨idL, hid⟩, inner⟩
    unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode bhDecodePreKeyMsgERaw
    simp only [BEq.rfl, Bool.and_self, ↓reduceIte, List.append_assoc]
    have hopk : bhParseOptPreKeyId (Prost.uint32Field 1 opkId ++ (Prost.bytesField 2 (some (djbKey ⟨bkL,
      hbk⟩)) ++ (Prost.bytesField 3 (some (djbKey ⟨idL, hid⟩)) ++
        (Prost.bytesField 4 (some inner) ++ (Prost.uint32Field 5 (some regId) ++ (Prost.uint32Field 6 (some spkId) ++
          (Prost.uint32Field 7 (some kpkId) ++ Prost.bytesField 8 (some (kyberKey ⟨ctL, hct⟩))))))))) =
        some (opkId.map u32, Prost.bytesField 2 (some (djbKey ⟨bkL, hbk⟩)) ++ (Prost.bytesField 3 (some (djbKey ⟨idL,
          hid⟩)) ++
        (Prost.bytesField 4 (some inner) ++ (Prost.uint32Field 5 (some regId) ++ (Prost.uint32Field 6 (some spkId) ++
          (Prost.uint32Field 7 (some kpkId) ++ Prost.bytesField 8 (some (kyberKey ⟨ctL, hct⟩)))))))) := by
      cases opkId <;> simp [Prost.uint32Field, Prost.bytesField, hk1, hk2, djbKey, hbk, hv33, bhParseOptPreKeyId,
        bhReadProstVarint_varint_append, u32]
    rw [hopk]
    dsimp only [Option.bind]
    rw [hdjb 2 0x12#8 hk2 ⟨bkL, hbk⟩]
    dsimp only [Option.bind]
    rw [hdjb 3 0x1a#8 hk3 ⟨idL, hid⟩]
    dsimp only [Option.bind]
    rw [show ∀ rest, bhParseInnerMsgFieldWithRest (Prost.bytesField 4 (some inner) ++ rest) = some (inner,
      rest) from fun _ => by simp [Prost.bytesField, hk4, bhParseInnerMsgFieldWithRest, bhReadProstVarint_varint_append]]
    dsimp only [Option.bind]
    rw [hu32f 5 0x28#8 hk5 regId]
    dsimp only [Option.bind]
    rw [hu32f 6 0x30#8 hk6 spkId]
    dsimp only [Option.bind]
    rw [hu32f 7 0x38#8 hk7 kpkId]
    dsimp only [Option.bind]
    rw [show bhParseKyberCtField (Prost.bytesField 8 (some (kyberKey ⟨ctL,
      hct⟩))) = some ctL by simp [Prost.bytesField, hk8, kyberKey, hct, hv1569, bhParseKyberCtField]]
    dsimp only [Option.bind, List.Vector.toList]
    simp only [hbk, hid, hct, ↓reduceDIte, show ∀ o : Option (BitVec 32), (o.map u32).map UInt32.toBitVec = o from fun o => by cases o <;> rfl, u32, UInt32.toBitVec_ofBitVec]
  unfold bhWireInnerBytes bhDecodePreKeyMsgE
  simp [hraw]

private theorem pqParty_with_peer_session_eq (d0 : PqParty) (k : IdentityKey) (s₀ s₁ : Option (RecordExtras ×
    GhostState Bytes)) (hp : d0.peerId = some k) :
    { { d0 with session := s₀ } with peerId := some k, session := s₁ } = { d0 with session := s₁ } := by
  cases d0
  dsimp only at hp ⊢
  rw [hp]

private theorem cliPqSend_party_adapter_props {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    {q_rem : ℕ} (_hq_pos : 0 < q_rem) {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (p : Party) (g : GhostState Bytes) (m : Plain ℓ) (r : BitVec 512) (pos : SM.Pos)
    (hpos : pos.sender = p) (hParty : g.party = p)
    (hppk : g.session.pendingPreKey = match p with | .A => !ack | .B => false)
    (hidA : p = .A → g.session.localIdentity = d.idA) (hack0 : !im.bobAccepted → ack = false)
    (hRemP : g.session.remoteIdentity = some (cliPeerKey d p))
    (hAct : CliPartyActiveInv W (cliInstDir bi (cliPqSigsOf st_cli bi) p) (cliInstExtras inst p) g q_rem) :
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB
    let out_m := P_v1.send g m.toList r
    let s_bin := bhBinStateOfParty inst g
    let sigs := cliPqSigsOf st_cli bi
    let out_cli := cliPqSend run W (cliPqDirOf bi sigs s_bin) s_bin m.toList r
    out_cli.1 = bhBinStateOfParty inst out_m.1 ∧ out_cli.2 = cliWrapAdapterSend inst ack p out_m.2 ∧
    CliAdapterTransEntryRel im.bobAccepted d.sid d.hdr ⟨pos, m, out_cli.2⟩ ⟨pos, m, out_m.2⟩ ∧
    out_m.1.party = p ∧ out_m.1.session.pendingPreKey = g.session.pendingPreKey ∧
    out_m.1.session.localIdentity = g.session.localIdentity ∧ out_m.1.session.remoteIdentity = some (cliPeerKey d p) ∧
    g.epoch ≤ out_m.1.epoch ∧
      CliPartyActiveInv W (cliInstDir bi sigs p) (cliInstExtras inst p) out_m.1 (q_rem - 1) := by
  intro P_v1 out_m s_bin sigs out_cli
  set d0 := cliInstDir bi sigs p; set x := cliInstExtras inst p; set k := cliPeerKey d p
  set st : PqParty := { d0 with session := some (x, g) }
  obtain ⟨hd0_party, hd0_peer⟩ := cliInstDir_party_peerId hInstRel sigs p
  have hs_bin_eq : s_bin = binStateOfUnderExtras (fun _ => x) g := by
    dsimp only [s_bin, x, cliInstExtras]
    unfold bhBinStateOfParty
    rw [hParty]
    cases p <;> rfl
  have hs_bin_party : s_bin.party = p := hs_bin_eq ▸ hParty
  have hdirOf : cliPqDirOf bi sigs s_bin = d0 := by
    rw [hs_bin_eq]
    unfold cliPqDirOf binStateOfUnderExtras
    dsimp only [d0, cliInstDir]
    rw [hParty]
    cases p <;> [rfl; simp [encodeRecordX_isEmpty_eq_false]]
  have hm32 : m.toList.length < 2 ^ 32 := by
    have := m.toList_length
    omega
  have hinp : cliPqInputs W d0 s_bin.bytes (.send (partyAddress p.other)) [] (coinBytes r) m.toList =
    pqSendInputs W st m.toList (coinBytesVec64 r) := by
    rw [hs_bin_eq]
    unfold cliPqInputs pqSendInputs pqInputs binStateOfUnderExtras
    dsimp only [st]
    have hraw : cliPqDirRaw W d0 (encodeRecordUnderExtras (fun _ => x) g) =
      encodeDir W { d0 with session := some (x, g) } :=
      cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d0 x g
    rw [hraw, coinBytesVec64_toList, hd0_party]
  have hrun : run (pqSendInputs W st m.toList (coinBytesVec64 r)) =
    some (pqxdhExpectedOutcome W (pqSendInputs W st m.toList (coinBytesVec64 r)) (pqSendModel W st m.toList
    (coinBytesVec64 r).toList)) := by
    have hm_sc : ¬ m.toList.length > stdinCapBytes := by
      have := m.toList_length
      unfold stdinCapBytes
      omega
    have hm_pc : ¬ m.toList.length > maxPlaintextBytes := by
      have := m.toList_length
      unfold maxPlaintextBytes
      omega
    simpa only [hm_sc, hm_pc, ↓reduceIte] using (hCli st hAct.1).2.1 m.toList (coinBytesVec64 r) hm32
  have hSendEq : out_m = (pqxdhSessionParams W).send g m.toList (coinBytesVec64 r).toList := by
    change (paramsPqBIds W d.idA d.idB).send g m.toList r = _
    rw [paramsPqBIds_send_eq, ← paramsPqIds_idOfE W]
    unfold Params.send paramsPqIds Params.sendAddrs
    cases g.party <;> rfl
  have htrust : st.trusts k = true := by
    unfold PqParty.trusts
    dsimp only [st, d0, k]
    rw [hd0_peer]
    exact decide_eq_true rfl
  obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _, _⟩ := hAct.1.1 x g rfl
  have hver : g.session.sessionVersion = 4 := hs₀ ▸ (reachPq_invCli hR₀).sessionVersion_eq
  have hal_send := aligned_send_gen (pqxdhSessionParams W) g m.toList (coinBytesVec64 r).toList hAct.2.2.1
  rcases henc : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
    ((pqxdhSessionParams W).sendAddrs g.party) m.toList (coinBytesVec64 r).toList g.session with ⟨err | msg, s⟩
  · have hout_m : out_m = (g,
      []) := by rw [hSendEq]; unfold Params.send; rw [show (pqxdhSessionParams W).C = W.C from rfl, show (pqxdhSessionParams W).codec = protoSignalCodec from rfl, show (pqxdhSessionParams W).spqr = pqxdhSpqrSession W from rfl, henc]
    have hafter : cliPqAfter p (run (pqSendInputs W st m.toList (coinBytesVec64 r))) = none := by
      rw [hrun]
      change cliPqAfterSpec p _ = none
      rw [cliPqAfterSpec_pqObserve_eq W p _ _
        (fun _ _ hr => by unfold pqSendModel at hr; dsimp only [st] at hr; rw [henc] at hr; cases err <;> cases hr)]
      unfold pqSendModel
      dsimp only [st]
      rw [henc]
      cases err <;> rfl
    have hout_cli : out_cli = (s_bin, []) := by
      dsimp only [out_cli]
      unfold cliPqSend
      rw [hdirOf, hs_bin_party, hinp, hafter]
    have hwire : cliWrapAdapterSend inst ack p [] = [] := by
      cases p <;> (try cases ack) <;> simp [cliWrapAdapterSend, SM.partyEnc, bhWrapSendOut]
    rw [hout_cli, hout_m]
    exact ⟨rfl, hwire.symm, ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, hParty, rfl, rfl, hRemP, Nat.le_refl _,
      cliPartyActiveInv_mono hAct (Nat.sub_le _ _)⟩
  · let st_raw : PqParty := { d0 with session := some (x, { g with session := s }) }
    let rawWire := if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session msg else
      wireWhisper :: msg.serialized
    have hnt : (!st.trusts k) = false := by simp [htrust]
    have hmod : pqSendModel W st m.toList (coinBytesVec64 r).toList = some (some (st_raw, rawWire)) := by
      unfold pqSendModel rawWire
      rw [show st.session = some (x, g) from rfl]
      dsimp only
      rw [henc]
      dsimp only
      rw [hRemP]
      dsimp only
      rw [hnt]
      simp only [Bool.false_eq_true, ↓reduceIte, st, st_raw, d0, k]
      rw [hd0_peer]
    have hwf_raw := (wfPq_step_r3 (X := X) hAct.1 (PqStep.send (X :=
      X) m.toList (coinBytesVec64 r) st_raw rawWire hm32 hmod) (by simpa [lastResortUses, st_raw] using hAct.2.1)).1
    have hafter : cliPqAfter p (run (pqSendInputs W st m.toList (coinBytesVec64 r))) =
      some (encodeRecordUnderExtras (fun _ => x) { g with session := s }, rawWire) := by
      rw [hrun]
      change cliPqAfterSpec p _ = _
      rw [cliPqAfterSpec_pqObserve_eq W p _ _
        (fun _ _ hr => by rw [hmod] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨hd0_party, x, { g with session := s }, rfl⟩), hmod]
      rfl
    have hout_m_eq : out_m =
      ({ g with session := s, epoch := if g.party.sendsIn g.epoch then g.epoch else g.epoch + 1 }, msg.serialized) := by
      rw [hSendEq]
      unfold Params.send
      rw [show (pqxdhSessionParams W).C = W.C from rfl, show (pqxdhSessionParams W).codec = protoSignalCodec from rfl,
        show (pqxdhSessionParams W).spqr = pqxdhSpqrSession W from rfl, henc]
    have hout_m_sess : ({ g with session := s } : GhostState Bytes).session = out_m.1.session := by
      rw [hout_m_eq]
    have hout_m_party : out_m.1.party = p := by
      rw [hout_m_eq]
      exact hParty
    have hep' : EpochGhost.ofGhost out_m.1 = s_bin.epochs.send p := by
      have h2 := hal_send.2
      rw [← hSendEq, show (pqxdhSessionParams W).C = W.C from rfl,
        show (pqxdhSessionParams W).codec = protoSignalCodec from rfl, show (pqxdhSessionParams W).spqr =
        pqxdhSpqrSession W from rfl, henc, hParty] at h2
      simpa [hs_bin_eq, binStateOfUnderExtras, Except.isOk, Except.toBool] using h2
    have hout_cli_eq : out_cli = (bhBinStateOfParty inst out_m.1, rawWire) := by
      dsimp only [out_cli]
      unfold cliPqSend
      rw [hdirOf, hs_bin_party, hinp, hafter, show encodeRecordUnderExtras (fun _ => x) { g with session := s } = encodeRecordUnderExtras (fun _ => x) out_m.1 by unfold encodeRecordUnderExtras; rw [hout_m_sess], ← hep']
      unfold bhBinStateOfParty binStateOfUnderExtras
      rw [hout_m_party]
      cases p <;> rfl
    obtain ⟨hser_le, hser_ne, hser_emp, hser_no2, hser_no3, hs_ppk, hs_loc,
      hs_rem⟩ := messageEncrypt_ok_cli_props W g m.toList r msg s hver henc
    have hwf_out := wfPq_of_session_party_eq hwf_raw (hParty.trans hout_m_party.symm) hout_m_sess
    have hser_bound : msg.serialized.length ≤ 1_000_300 ∧ msg.serialized.length + 2048 < 2 ^ 32 := by
      have := m.toList_length
      omega
    have hwire_rel : rawWire = cliWrapAdapterSend inst ack p msg.serialized ∧
      CliAdapterTransEntryRel im.bobAccepted d.sid d.hdr ⟨pos, m, rawWire⟩ ⟨pos, m, msg.serialized⟩ := by
      cases p
      · have hidA' : g.session.localIdentity =
          bhIdKeyOf inst.hdr.ikAPk := by rw [hidA rfl, hInstRel.idB_eq.2.1, hInstRel.hdr_eq.2]
        have hfmb : firstMessageBody (bhInstExtrasA inst) g.session msg =
          (bhAlicePreKeyMsgE inst msg.serialized).bytes := by
          unfold firstMessageBody bhAlicePreKeyMsgE bhExpectedPreKeyMsg PreKeyMessageFields.bytes bhInstExtrasA
            PreKeySignalMessage.new SessionState.version
          rw [hver, hidA', bhIdKeyOf]
          rfl
        have hexp_eq : bhAlicePreKeyMsgE inst msg.serialized =
          bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr msg.serialized := by
          unfold bhAlicePreKeyMsgE bhExpectedPreKeyMsg
          rw [hInstRel.sid_eq.2, hInstRel.hdr_eq.2]
        cases hack : ack
        · rw [show rawWire = wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr msg.serialized).bytes by dsimp only [rawWire, x, cliInstExtras]; rw [show g.session.pendingPreKey = true by rw [hppk, hack]; rfl, hfmb, hexp_eq]; rfl,
              show cliWrapAdapterSend inst false .A msg.serialized = wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr msg.serialized).bytes by unfold cliWrapAdapterSend SM.partyEnc bhWrapSendOut; rw [hser_emp, hInstRel.aliceAcked_false, hexp_eq]; rfl]
          exact ⟨rfl, rfl, rfl, Or.inr ⟨hser_ne, hser_no3, hser_no2, hser_bound,
            fun _ => ⟨bhWireInnerBytes_wirePrekey_local _,
            fun _ => rfl⟩, fun hB => Party.noConfusion (hpos.symm.trans hB)⟩⟩
        · rw [show rawWire = wireWhisper :: msg.serialized by dsimp only [rawWire]; rw [show g.session.pendingPreKey = false by rw [hppk, hack]; rfl]; rfl,
              show cliWrapAdapterSend inst true .A msg.serialized = wireWhisper :: msg.serialized by unfold cliWrapAdapterSend SM.partyEnc; rw [hser_emp]; rfl]
          exact ⟨rfl, rfl, rfl, Or.inr ⟨hser_ne, hser_no3, hser_no2, hser_bound,
            fun _ => ⟨bhWireInnerBytes_wireWhisper_local _,
            fun hnot => False.elim (Bool.false_ne_true ((hack0 hnot).symm.trans hack))⟩, fun hB =>
            Party.noConfusion (hpos.symm.trans hB)⟩⟩
      · rw [show rawWire = wireWhisper :: msg.serialized by dsimp only [rawWire]; rw [hppk]; rfl,
            show cliWrapAdapterSend inst ack .B msg.serialized = wireWhisper :: msg.serialized by unfold cliWrapAdapterSend SM.partyEnc; rw [hser_emp]; rfl]
        exact ⟨rfl, rfl, rfl, Or.inr ⟨hser_ne, hser_no3, hser_no2, hser_bound,
          fun hA => Party.noConfusion (hpos.symm.trans hA), fun _ => rfl⟩⟩
    have hout_m_2 : out_m.2 = msg.serialized := by rw [hout_m_eq]
    exact ⟨congrArg Prod.fst hout_cli_eq, (congrArg Prod.snd hout_cli_eq).trans (hout_m_2 ▸ hwire_rel.1),
      (congrArg Prod.snd hout_cli_eq).symm ▸ hout_m_2 ▸ hwire_rel.2, hout_m_party,
      by rw [hout_m_eq]; exact hs_ppk, by rw [hout_m_eq]; exact hs_loc, by rw [hout_m_eq]; exact hs_rem.trans hRemP,
      by rw [hout_m_eq]; dsimp only; split_ifs <;> omega,
      ⟨hwf_out, by simpa [lastResortUses] using hAct.2.1, hSendEq ▸ hal_send.1, pqLength_le_286196_of_wfPq hwf_out⟩⟩

theorem cliPqReceive_A_nonWhisper_eq_none {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} (hCli : CliSpecPqxdh run X W)
    {q_rem : ℕ} (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (x : RecordExtras) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (hParty : g.party = .A) (hAct : CliPartyActiveInv W (cliPqDirA bi) x g q_rem)
    (hno : ¬ ((∃ body, c = wireWhisper :: body) ∧ c.length < 2 ^ 32)) :
    cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) c rc = none := by
  unfold cliPqReceive
  cases hlen : cliPqLenOk c
  · simp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hc32 : c.length < 2 ^ 32 := by
    unfold cliPqLenOk shortCiphertext at hlen
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
    exact hlen.1
  rw [show (binStateOfUnderExtras (fun _ => x) g).party = .A from hParty]
  dsimp only
  cases hpk : (c.head? == some wirePrekey)
  swap
  · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hne3 : c.head? ≠ some wirePrekey := fun h => by
    rw [h] at hpk
    simp at hpk
  have hne2 : c.head? ≠ some wireWhisper := by
    rcases c with _ | ⟨_, body⟩ <;> [simp; (intro h; simp only [List.head?, Option.some.injEq] at h; exact hno ⟨⟨body, congrArg (· :: body) h⟩, hc32⟩)]
  set st : PqParty := { cliPqDirA bi with session := some (x, g) }
  have hinp : cliPqInputs W (cliPqDirA bi) (encodeRecordUnderExtras (fun _ =>
    x) g) (.recv (partyAddress Party.A.other)) [] (HMAC.keyToBytes32 rc) c = pqRecvInputs W st c rc := by
    unfold cliPqInputs pqRecvInputs pqInputs
    have hraw : cliPqDirRaw W (cliPqDirA bi) (encodeRecordUnderExtras (fun _ => x) g) = encodeDir W st :=
      cliPqDirRawSpec_encodeRecordX_eq_encodeDir W (cliPqDirA bi) x g
    rw [hraw]
    rfl
  unfold cliPqRecv cliPqDirOf binStateOfUnderExtras
  dsimp only
  rw [hParty]
  dsimp only
  rw [hinp, (hCli st hAct.1).2.2.2.2.1 c rc hc32 hne2 hne3]
  by_cases hc_cap : c.length > stdinCapBytes <;> simp [hc_cap, cliPqAfter]

theorem cliPqReceive_A_nil_eq_none {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} (hCli : CliSpecPqxdh run X W)
    {q_rem : ℕ} (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (x : RecordExtras) (g : GhostState Bytes) (rc : BitVec 256)
    (hParty : g.party = .A) (hAct : CliPartyActiveInv W (cliPqDirA bi) x g q_rem) :
    cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) [] rc = none :=
  cliPqReceive_A_nonWhisper_eq_none hCli bi sigs x g [] rc hParty hAct (by rintro ⟨⟨_, h⟩, _⟩; cases h)

open CryptoVerification.E2E.BhAdapterIjHelpersV1 in
theorem cliPqReceive_A_whisper_props {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} (hCli : CliSpecPqxdh run X W)
    {q_rem : ℕ} (_hq_pos : 0 < q_rem) {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (g : GhostState Bytes) (body : Bytes) (rc : BitVec 256)
    (hParty : g.party = .A) (hRemA : g.session.remoteIdentity = some d.idB)
    (hAct : CliPartyActiveInv W (cliPqDirA bi) (bhInstExtrasA inst) g q_rem)
    (hc32 : (wireWhisper :: body).length < 2 ^ 32) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB
    let x := bhInstExtrasA inst
    let sigs := cliPqSigsOf st_cli bi
    cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) (wireWhisper :: body) rc =
      (P_v1.receive g body rc).map (fun (g', t', idx', pt') => (binStateOfUnderExtras (fun _ => x) g', t',
        idx', padOrTruncatePlain ℓ pt')) ∧
    (∀ g' t' idx' pt', P_v1.receive g body rc = some (g', t', idx', pt') →
      g'.party = .A ∧ g'.session.pendingPreKey = false ∧ g'.session.localIdentity = g.session.localIdentity ∧
      g'.session.remoteIdentity = some d.idB ∧ CliPartyActiveInv W (cliPqDirA bi) x g' (q_rem - 1)) := by
  intro P_v1 x sigs
  set d0 := cliPqDirA bi; set st : PqParty := { d0 with session := some (x, g) }
  have hbody32 : body.length < 2 ^ 32 := by
    simp only [List.length_cons] at hc32
    omega
  have hpeer : d0.peerId = some d.idB := congrArg some hInstRel.idB_eq.2.2.symm
  have htrust : st.trusts d.idB = true := by
    unfold PqParty.trusts
    dsimp only [st, d0]
    rw [hpeer]
    exact decide_eq_true rfl
  obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _, _⟩ := hAct.1.1 x g rfl
  have hinv₀ := reachPq_invCli hR₀
  have hchains : g.session.receiverChains.length ≤ maxReceiverChains := hs₀ ▸ hinv₀.receiverChains_len
  have hRecvEq : P_v1.receive g body rc = (pqxdhSessionParams W).receive g body rc := by
    change (paramsPqBIds W d.idA d.idB).receive g body rc = _
    rw [paramsPqBIds_receive_eq, ← paramsPqIds_idOfE W]
    unfold Params.receive paramsPqIds Params.expectedAddrs
    cases g.party <;> rfl
  have hP_C : (pqxdhSessionParams W).C = W.C := rfl
  have hP_codec : (pqxdhSessionParams W).codec = protoSignalCodec := rfl
  have hP_spqr : (pqxdhSessionParams W).spqr = pqxdhSpqrSession W := rfl
  have hmod_ok : ∀ msg pt s, SignalMessage.tryFrom protoSignalCodec body = .ok msg →
      SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session = (.ok pt, s) →
      s.remoteIdentity = some d.idB ∧ pqRecvWhisperModel W st body rc =
        some (some ({ d0 with session := some (x, { g with session := s }) }, pt)) := fun msg pt s htry hdec => by
    have hs_rem : s.remoteIdentity = some d.idB := by
      have hvr := (LibsignalBinary.UntrustedSpecs.SignalSession.tryDecryptFromRecord_sessionVersion_remoteIdentity W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session).2
      rw [hdec, hRemA] at hvr
      exact hvr
    exact ⟨hs_rem, by simp [pqRecvWhisperModel, pqxdhSessionDecryptModel, st, htry, hdec, hs_rem, show (!st.trusts d.idB) = false by simp [htrust], pqParty_with_peer_session_eq d0 d.idB _ _ hpeer]⟩
  refine ⟨?_, ?_⟩
  · have hdc_ww : bhDecodePreKeyMsgE (wireWhisper :: body) =
      none := by unfold bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw; rcases body with _ | ⟨_, _⟩ <;> rfl
    have hlenOk : cliPqLenOk (wireWhisper :: body) = true := by
      unfold cliPqLenOk shortCiphertext
      rw [hdc_ww]
      dsimp only
      rw [Bool.and_true]
      exact decide_eq_true hc32
    have hinp : cliPqInputs W (cliPqDirA bi) (encodeRecordUnderExtras (fun _ =>
      x) g) (.recv (partyAddress Party.A.other)) [] (HMAC.keyToBytes32 rc) (wireWhisper :: body) =
      pqRecvInputs W st (wireWhisper :: body) rc := by
      unfold cliPqInputs pqRecvInputs pqInputs
      have hraw : cliPqDirRaw W (cliPqDirA bi) (encodeRecordUnderExtras (fun _ => x) g) = encodeDir W st :=
        cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d0 x g
      rw [hraw]
      rfl
    have hrun : run (pqRecvInputs W st (wireWhisper :: body) rc) =
      some (pqxdhExpectedOutcome W (pqRecvInputs W st (wireWhisper :: body) rc) (pqRecvWhisperModel W st body rc)) := by
      simpa only [Nat.not_lt.mpr hcap, ↓reduceIte] using (hCli st hAct.1).2.2.1 body rc hbody32
    unfold cliPqReceive cliPqRecv cliPqDirOf
    dsimp only [binStateOfUnderExtras]
    rw [hlenOk, hParty, show ((wireWhisper :: body).head? == some wirePrekey) = false by dsimp only [List.head?]; decide]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinp, hrun, hRecvEq]
    rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | msg
    · have hmod : pqRecvWhisperModel W st body rc = some none := by simp [pqRecvWhisperModel, st, htry]
      have hafter : cliPqAfter .A
        (some (pqxdhExpectedOutcome W (pqRecvInputs W st (wireWhisper :: body) rc) (pqRecvWhisperModel W st body rc))) =
        none := by
        change cliPqAfterSpec .A _ = none
        rw [cliPqAfterSpec_pqObserve_eq W .A _ _ (fun _ _ hr => by rw [hmod] at hr; cases hr), hmod]
        rfl
      rw [hafter, show (pqxdhSessionParams W).receive g body rc = none by unfold Params.receive; rw [hP_codec, htry]]
      rfl
    · rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session with ⟨err | pt, s⟩
      · have hafter : cliPqAfter .A
          (some (pqxdhExpectedOutcome W (pqRecvInputs W st (wireWhisper :: body) rc)
          (pqRecvWhisperModel W st body rc))) = none := by
          change cliPqAfterSpec .A _ = none
          rw [cliPqAfterSpec_pqObserve_eq W .A _ _
            (fun _ _ hr => by unfold pqRecvWhisperModel pqxdhSessionDecryptModel at hr; dsimp only [st] at hr; rw [htry] at hr; dsimp only at hr; rw [hdec] at hr; cases err <;> cases hr)]
          unfold pqRecvWhisperModel pqxdhSessionDecryptModel
          dsimp only [st]
          rw [htry]
          dsimp only
          rw [hdec]
          cases err <;> rfl
        rw [hafter, show (pqxdhSessionParams W).receive g body rc = none by unfold Params.receive; rw [hP_codec, htry]; dsimp only; rw [hP_C, hP_spqr, hdec]]
        rfl
      · obtain ⟨_, hmod⟩ := hmod_ok msg pt s htry hdec
        have hafter : cliPqAfter .A
          (some (pqxdhExpectedOutcome W (pqRecvInputs W st (wireWhisper :: body) rc)
          (pqRecvWhisperModel W st body rc))) = some (encodeRecordUnderExtras (fun _ => x) { g with session := s },
          pt) := by
          change cliPqAfterSpec .A _ = _
          rw [cliPqAfterSpec_pqObserve_eq W .A _ _
            (fun _ _ hr => by rw [hmod] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨rfl, x, { g with session := s }, rfl⟩), hmod]
          rfl
        rcases hrec : (pqxdhSessionParams W).receive g body rc with _ | ⟨g', t', idx', pt'⟩
        · exfalso
          unfold Params.receive at hrec
          rw [hP_codec, htry] at hrec
          dsimp only at hrec
          rw [hP_C, hP_spqr, hdec] at hrec
          simp at hrec
        · have hrae :=
            recv_aligned_and_epochs_gen (pqxdhSessionParams W) g body rc hAct.2.2.1 hchains msg
            (by rw [hP_codec]; exact htry) (g', t', idx', pt') hrec
          have hg'_sp : g'.session = s ∧ pt' = pt := by
            unfold Params.receive at hrec
            rw [hP_codec, htry] at hrec
            dsimp only at hrec
            rw [hP_C, hP_spqr, hdec] at hrec
            simp only [Option.some.injEq, Prod.mk.injEq] at hrec
            exact ⟨hrec.1.symm ▸ rfl, hrec.2.2.2.symm⟩
          rw [hafter]
          dsimp only [Option.map, binStateOfUnderExtras]
          rw [bhWireInnerBytes_wireWhisper_local body]
          dsimp only [Option.map]
          rw [htry]
          dsimp only
          rw [hrae.2.2.1]
          dsimp only
          rw [show encodeRecordUnderExtras (fun _ => x) { g with session := s } = encodeRecordUnderExtras (fun _ => x) g' by unfold encodeRecordUnderExtras; rw [hg'_sp.1], ← hrae.2.2.2.1, ← hg'_sp.2, hrae.2.2.2.2, hParty]
  · intro g' t' idx' pt' hrcv
    obtain ⟨hgp, hgppk, hgloc, _, _, hgAl, _, _⟩ := paramsV1_receive_whisper_props W W.Q.K d.idA d.idB g body rc hrcv
      (fun rc hrc mk hmk =>
        (hs₀ ▸ hinv₀.receiverChains_inv) rc hrc
        |>.2.2.2 mk hmk) hchains hAct.2.2.1 (hs₀ ▸ reachPq_validState_cli hR₀) (by have := hAct.2.2.2; omega)
    have hrec_pq : (pqxdhSessionParams W).receive g body rc = some (g', t', idx', pt') := hRecvEq ▸ hrcv
    unfold Params.receive at hrec_pq
    rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | msg
    · rw [hP_codec, htry] at hrec_pq
      simp at hrec_pq
    rw [hP_codec, htry] at hrec_pq
    dsimp only at hrec_pq
    rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session with ⟨_ | pt, s⟩
    · rw [hP_C, hP_spqr, hdec] at hrec_pq
      simp at hrec_pq
    · rw [hP_C, hP_spqr, hdec] at hrec_pq
      simp only [Option.some.injEq, Prod.mk.injEq] at hrec_pq
      have hg'_sess : g'.session = s := hrec_pq.1 ▸ rfl
      obtain ⟨hs_rem, hmod⟩ := hmod_ok msg pt s htry hdec
      have hwf_raw :=
        (wfPq_step_r3 (X := X) hAct.1 (PqStep.recvWhisper (X :=
        X) body rc _ pt hbody32 hmod) (by simpa [lastResortUses] using hAct.2.1)).1
      have hwf_out := wfPq_of_session_party_eq hwf_raw hgp.symm hg'_sess.symm
      exact ⟨hgp.trans hParty, hgppk, hgloc, (congrArg SessionState.remoteIdentity hg'_sess).trans hs_rem,
        ⟨hwf_out, by simpa [lastResortUses] using hAct.2.1, hgAl, pqLength_le_286196_of_wfPq hwf_out⟩⟩

/-! ## SM transmit and challenge coupling -/

private theorem cliDrvSM_clean_std_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S) (gs : SM.GameState BinState (Plain ℓ) Bytes)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hClean : bhDrvInstClean ds i = true) (hbi_opt : ds.bhInsts[i]? = some bi)
    (him_opt : ds.instMeta[i]? = some im) (hgs : bi.gs = some gs)
    (hq_bob : bhIsBobRecvSMQuery q = false)
    (h_no_pk : match q with
      | .inl (.inl (.inr (.A, c))) => (bhDecodePreKeyMsgE c).isSome = false
      | .inl (.inr (.A, c)) => (c.head? == some wirePrekey) = false
      | _ => True) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds).run st) =
      (((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st bi) bi.stA0 bi.stB0)
          (2 + 1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT) q).run gs) >>= fun (r, gsOut) =>
        pure ((r, { ds with bhInsts := ds.bhInsts.set i { bi with gs := some gsOut }, instMeta := ds.instMeta.set i im }), st)) := by
  have h1 : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds).run st) =
      (((cliRunStdSM S ℓ run W qep decT encT ds i bi im gs q).run ds).run st) := by
    unfold cliDrvSM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hbi_opt, him_opt, hq_bob, Bool.and_false, Bool.false_and, hgs]
    rcases q with (((_ | _) | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _ <;> try cases hq_bob
    all_goals (dsimp [cliStepLocalSM] at h_no_pk ⊢; try simp only [h_no_pk, Bool.false_eq_true, ↓reduceIte])
  rw [h1, cliRunStdSM_nonBobDl_run _ _ _ _ _ _ _ _ _ _ _ _ hq_bob]

private theorem epMgmt_rel_of_gs_rel {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {im : ModelDriverInstanceMeta S} {gs_cli : SM.GameState BinState (Plain ℓ) Bytes}
    {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (qep : ℕ) (p : Party) (bad : Bool)
    (hb_eq : gs_cli.b = gs_m.b) (h_win : gs_cli.win = gs_m.win)
    (h_ep : gs_cli.epoch = gs_m.epoch) (h_idx : gs_cli.idx = gs_m.idx)
    (h_max : gs_cli.maxAcc = gs_m.maxAcc) (h_ch : gs_cli.chall = gs_m.chall)
    (h_comp : gs_cli.comp = gs_m.comp) (h_tL : gs_cli.tL = gs_m.tL)
    (h_lk : gs_cli.leaks = gs_m.leaks) (h_cr : gs_cli.corrs = gs_m.corrs)
    (h_epA0 : !im.bobAccepted → gs_m.epoch .A ≤ 1) (h_epB0 : !im.bobAccepted → gs_m.epoch .B = 0)
    (h_cpA0 : !im.bobAccepted → ∀ pos ∈ gs_m.comp, pos.sender = .A) (h_tL0 : !im.bobAccepted → gs_m.tL = none)
    (hbob_of_B : p = .B → im.bobAccepted = true) :
    (gs_cli.epMgmt (2 + 1) qep p bad = none ∧ gs_m.epMgmt (2 + 1) qep p bad = none) ∨
    (∃ s_cli s_m, gs_cli.epMgmt (2 + 1) qep p bad = some s_cli ∧ gs_m.epMgmt (2 + 1) qep p bad = some s_m ∧
      s_cli.st = gs_cli.st ∧ s_m.st = gs_m.st ∧ s_cli.trans = gs_cli.trans ∧ s_m.trans = gs_m.trans ∧
      s_cli.b = s_m.b ∧ s_cli.win = s_m.win ∧ s_cli.epoch = s_m.epoch ∧ s_cli.idx = s_m.idx ∧
      s_cli.maxAcc = s_m.maxAcc ∧ s_cli.chall = s_m.chall ∧ s_cli.comp = s_m.comp ∧
      s_cli.tL = s_m.tL ∧ s_cli.leaks = s_m.leaks ∧ s_cli.corrs = s_m.corrs ∧
      (!im.bobAccepted → s_m.epoch .A ≤ 1) ∧ (!im.bobAccepted → s_m.epoch .B = 0) ∧
      (!im.bobAccepted → ∀ pos ∈ s_m.comp, pos.sender = .A) ∧ (!im.bobAccepted → s_m.tL = none)) := by
  have h_safeCh : gs_cli.safeCh (2 + 1) p = gs_m.safeCh (2 + 1) p := by
    unfold SM.GameState.safeCh SM.healedBy
    rw [h_tL, h_ep]
  unfold SM.GameState.epMgmt SM.GameState.leak
  rw [h_ep, h_safeCh]
  have hinc : ∀ (h1 : p.sendsIn (gs_m.epoch p + 1) = true),
      (!im.bobAccepted → Function.update gs_m.epoch p (gs_m.epoch p + 1) .A ≤ 1) ∧
      (!im.bobAccepted → Function.update gs_m.epoch p (gs_m.epoch p + 1) .B = 0) := fun h1 =>
    ⟨fun hnot => by cases p <;> [(rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h_epA0 hnot) with h0 | h1' <;> [simp [Function.update, h0]; (rw [h1'] at h1; cases h1)]); (rw [hbob_of_B rfl] at hnot; cases hnot)],
     fun hnot => by cases p <;> [simp [Function.update, h_epB0 hnot]; (rw [hbob_of_B rfl] at hnot; cases hnot)]⟩
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, hb_eq, h_win, rfl, by rw [h_idx], h_max, h_ch, h_comp,
      by dsimp only; rw [h_tL], by dsimp only; rw [h_tL, h_lk], h_cr, (hinc h1).1, (hinc h1).2, h_cpA0,
      fun hnot => False.elim (by simp [SM.GameState.safeCh, SM.healedBy, h_tL0 hnot] at h3)⟩
  · exact Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, hb_eq, h_win, by dsimp only; rw [h_ep], by rw [h_idx],
      h_max, h_ch, h_comp, h_tL, h_lk, h_cr, (hinc h1).1, (hinc h1).2, h_cpA0, h_tL0⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨gs_cli, gs_m, rfl, rfl, rfl, rfl, rfl, rfl, hb_eq, h_win, h_ep, h_idx, h_max, h_ch, h_comp,
      h_tL, h_lk, h_cr, h_epA0, h_epB0, h_cpA0, h_tL0⟩

private theorem cliAdapterInstRel_of_send_record {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) {q_rem : ℕ} (hq_pos : 0 < q_rem)
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (hInstRem : CliAdapterInstRemoteIdInv d im)
    {gs_cli s_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m s_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : bi.gs = some gs_cli) (hgs_m : d.gs = some gs_m) (hCorr : im.ikACorrAtAccept = false)
    (p : Party) (m_send : Plain ℓ) (coins : BitVec 512) (isChall : Bool) (hbob_of_B : p = .B → im.bobAccepted = true)
    (hs_st_cli : s_cli.st = gs_cli.st) (hs_st_m : s_m.st = gs_m.st)
    (hs_tr_cli : s_cli.trans = gs_cli.trans) (hs_tr_m : s_m.trans = gs_m.trans)
    (hs_b : s_cli.b = s_m.b) (hs_win : s_cli.win = s_m.win) (hs_ep : s_cli.epoch = s_m.epoch) (hs_idx : s_cli.idx =
      s_m.idx)
    (hs_max : s_cli.maxAcc = s_m.maxAcc) (hs_ch : s_cli.chall = s_m.chall) (hs_comp : s_cli.comp = s_m.comp)
    (hs_tL : s_cli.tL = s_m.tL) (hs_lk : s_cli.leaks = s_m.leaks) (hs_cr : s_cli.corrs = s_m.corrs)
    (hs_epA0 : !im.bobAccepted → s_m.epoch .A ≤ 1) (hs_epB0 : !im.bobAccepted → s_m.epoch .B = 0)
    (hs_cpA0 : !im.bobAccepted → ∀ pos ∈ s_m.comp, pos.sender = .A) (hs_tL0 : !im.bobAccepted → s_m.tL = none) :
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB
    let out_m := (sessionSchemeSpkWithSpqr P_v1 ℓ d.spkCoins).sendPart.send (s_m.st p) m_send coins
    let out_cli := (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).sendPart.send
      (s_cli.st p) m_send coins
    let pos_cli : SM.Pos := ⟨p, s_cli.epoch p, s_cli.idx p + 1⟩
    let pos_m : SM.Pos := ⟨p, s_m.epoch p, s_m.idx p + 1⟩
    let gs_cli' := s_cli.record (2 + 1) p out_cli.1 ⟨pos_cli, m_send, out_cli.2⟩ isChall
    let gs_m' := s_m.record (2 + 1) p out_m.1 ⟨pos_m, m_send, out_m.2⟩ isChall
    out_cli.2 = cliWrapAdapterSend inst ack p out_m.2 ∧
    CliAdapterInstRel X W (q_rem - 1) st_cli ds_cli { bi with gs := some gs_cli' }
      { d with gs := some gs_m' } im im_e2e inst ack ∧
    CliAdapterInstRemoteIdInv { d with gs := some gs_m' } im := by
  intro P_v1 out_m out_cli pos_cli pos_m gs_cli' gs_m'
  have hgs := hInstRel.gs_rel
  rw [hgs_cli, hgs_m] at hgs
  rcases hgs with ⟨_, hrest⟩
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨h_acc, _, _, _, _, _, _, _, _, _, h_tr, h_ppkA, h_ppkB, h_idA, h_ack0, _, _, h_trA0, _,
    _, h_epB1, h_stA, h_stB0, h_stB1, h_pA, h_pB, h_actA, h_actB⟩
  have hRem_m := hInstRem gs_m hgs_m (by simp [hCorr])
  have hpos_eq : pos_cli = pos_m := by
    dsimp only [pos_cli, pos_m]
    rw [hs_ep, hs_idx]
  have hst_p : gs_cli.st p = bhBinStateOfParty inst (gs_m.st p) := by
    cases p <;> [exact h_stA; exact h_stB1 (hbob_of_B rfl)]
  have hout_cli_eq : out_cli =
    cliPqSend run W (cliPqDirOf bi (cliPqSigsOf st_cli bi) (bhBinStateOfParty inst (gs_m.st p)))
    (bhBinStateOfParty inst (gs_m.st p)) m_send.toList coins := by
    dsimp only [out_cli, SMSchemeR.sendPart, cliPqScheme]
    rw [hs_st_cli, hst_p]
  have hout_m_eq : out_m = P_v1.send (gs_m.st p) m_send.toList coins := by
    dsimp only [out_m, SMSchemeR.sendPart, sessionSchemeSpkWithSpqr, sessionSchemeFixedSpk]
    rw [hs_st_m]
  have hSendProps := cliPqSend_party_adapter_props hCli hℓ hq_pos hInstRel p (gs_m.st p) m_send coins pos_m rfl
    (by cases p <;> [exact h_pA; exact h_pB]) (by cases p <;> [exact h_ppkA; exact h_ppkB]) (fun hA =>
      hA ▸ h_idA) h_ack0
    (by cases p <;> [exact hRem_m.1; exact hRem_m.2 (hbob_of_B rfl)])
      (by cases p <;> [exact h_actA; exact h_actB (hbob_of_B rfl)])
  dsimp only at hSendProps
  rw [← hout_cli_eq, ← hout_m_eq] at hSendProps
  rcases hSendProps with ⟨hout1, hout2, hEntryRel, hp_out, hppk_out, hid_out, hrem_out, hep_out, hAct_out⟩
  have hneBA : Party.B ≠ Party.A := by decide
  refine ⟨hout2, { hInstRel with handshake_rel := ?_, gs_rel := ?_ }, fun gs₁ hgs₁ _ => by
    cases hgs₁
    dsimp [gs_m', SM.GameState.record]
    rw [hs_st_m]
    exact ⟨by cases p <;> [(rw [Function.update_self]; exact hrem_out); (rw [Function.update_of_ne (by decide)]; exact hRem_m.1)],
           fun hacc => by cases p <;> [(rw [Function.update_of_ne hneBA]; exact hRem_m.2 hacc); (rw [Function.update_self]; exact hrem_out)]⟩⟩
  · obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, h4⟩ := hInstRel.handshake_rel
    exact ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, fun _ _ hc₁ hm₁ hcorr₁ hacc₁ => by
      cases hc₁
      cases hm₁
      have hpA : p = .A := by cases p <;> [rfl; (rw [hbob_of_B rfl] at hacc₁; cases hacc₁)]
      subst hpA
      rw [show gs_m'.st .B = gs_m.st .B by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; simp [Function.update, hneBA]]
      exact h4 gs_cli gs_m hgs_cli hgs_m hcorr₁ hacc₁⟩
  · dsimp only
    refine ⟨hs_b, ?_⟩
    simp only [hCorr, Bool.false_eq_true, ↓reduceIte]
    have h_safeCh_s : s_cli.safeCh (2 + 1) p = s_m.safeCh (2 + 1) p := by
      unfold SM.GameState.safeCh SM.healedBy
      rw [hs_tL, hs_ep]
    refine ⟨h_acc, hs_win, hs_ep, by dsimp [gs_cli', gs_m', SM.GameState.record]; rw [hs_idx, hpos_eq], hs_max,
      by dsimp [gs_cli', gs_m', SM.GameState.record]; rw [hs_ch, hpos_eq],
      by dsimp [gs_cli', gs_m', SM.GameState.record]; rw [h_safeCh_s, hs_comp, hpos_eq], hs_tL, hs_lk, hs_cr,
      by dsimp [gs_cli', gs_m', SM.GameState.record]; rw [hs_tr_cli, hs_tr_m, hpos_eq]; exact .cons hEntryRel h_tr,
      by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; cases p <;> simp [Function.update, hppk_out, h_ppkA],
      by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; cases p <;> simp [Function.update, hppk_out, h_ppkB],
      by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; cases p <;> simp [Function.update, hid_out, h_idA],
      h_ack0, hs_epA0, hs_epB0,
      fun hnot r hr => by
        dsimp [gs_m', SM.GameState.record] at hr
        rw [hs_tr_m] at hr
        rcases List.mem_cons.mp hr with rfl | h0 <;> [(dsimp [pos_m]; cases p <;> [rfl; (rw [hbob_of_B rfl] at hnot; cases hnot)]); exact h_trA0 hnot r h0],
      fun hnot pos hp => by
        dsimp [gs_m', SM.GameState.record] at hp
        split_ifs at hp <;> [exact hs_cpA0 hnot pos hp; (rcases List.mem_cons.mp hp with rfl | h0 <;> [(dsimp [pos_m]; cases p <;> [rfl; (rw [hbob_of_B rfl] at hnot; cases hnot)]); exact hs_cpA0 hnot pos h0])],
      hs_tL0,
      fun hacc => by
        dsimp [gs_m', SM.GameState.record]
        rw [hs_st_m]
        cases p <;> [simp [Function.update, hneBA, h_epB1 hacc]; (simp only [Function.update, ↓reduceDIte]; exact Nat.lt_of_lt_of_le (h_epB1 hacc) hep_out)],
      by dsimp [gs_cli', gs_m', SM.GameState.record]; rw [hs_st_cli, hs_st_m]; cases p <;> simp [Function.update, hout1, h_stA],
      fun hnot => by
        dsimp [gs_cli', SM.GameState.record]
        rw [hs_st_cli]
        cases p <;> [simp [Function.update, hneBA, h_stB0 hnot]; (rw [hbob_of_B rfl] at hnot; cases hnot)],
      fun hacc => by
        dsimp [gs_cli', gs_m', SM.GameState.record]
        rw [hs_st_cli, hs_st_m]
        cases p <;> simp [Function.update, hout1, h_stB1 hacc],
      by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; cases p <;> simp [Function.update, hp_out, h_pA],
      by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; cases p <;> simp [Function.update, hp_out, h_pB],
      by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; cases p <;> [(rw [Function.update_self]; exact hAct_out); (rw [Function.update_of_ne (by decide)]; exact cliPartyActiveInv_mono h_actA (Nat.sub_le _ _))],
      fun hacc => by dsimp [gs_m', SM.GameState.record]; rw [hs_st_m]; cases p <;> [(rw [Function.update_of_ne hneBA]; exact cliPartyActiveInv_mono (h_actB hacc) (Nat.sub_le _ _)); (rw [Function.update_self]; exact hAct_out)]⟩

section SendAndChallenge
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- Unified transmit (`isChall = false`) and challenge (`isChall = true`) SM step coupling. -/
private theorem cliDrvSM_send_or_chall_core
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (isChall : Bool) (m0 m1 : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (if isChall then (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inr (p, m0, m1,
        r))))⟩).run ds_cli).run st_cli)
       else (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inl (p, m0, r))))⟩).run ds_cli).run st_cli))
      (if isChall then (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩)).run σ_ad).run σ_e2e)
       else (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
         .inl (.inl (.inl (.inl (p, m0, r))))⟩)).run σ_ad).run σ_e2e)) := by
  cases hClean : bhDrvInstClean ds_cli i
  · cases isChall <;> exact cliDrvSM_adapter_couplingRem_not_clean run X W qep decT encT ext ki hRel hRem i _ hClean
  · by_cases hi_cli : i < ds_cli.bhInsts.length
    swap
    · cases isChall <;>
        exact cliDrvSM_adapter_couplingRem_oob run X W qep decT encT ext ki hRel hRem i _ (Nat.le_of_not_lt hi_cli)
    have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
    obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    have hInstRem := hRem i hi_e2e hi_mb
    set bi := ds_cli.bhInsts[i]; set d := σ_e2e.insts[i]; set im := ds_cli.instMeta[i]; set im_e2e := σ_e2e.instMeta[i]
    have hbi_opt : ds_cli.bhInsts[i]? = some bi := List.getElem?_eq_getElem hi_cli
    have hd_opt : σ_e2e.insts[i]? = some d := List.getElem?_eq_getElem hi_e2e
    have him_opt : ds_cli.instMeta[i]? = some im := List.getElem?_eq_getElem hi_mb
    have hime_opt : σ_e2e.instMeta[i]? = some im_e2e := List.getElem?_eq_getElem hi_me
    have hClean_e2e := (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean
    have hgs := hInstRel.gs_rel
    cases hgs_cli : bi.gs with
    | none =>
      rw [hgs_cli] at hgs
      exact False.elim hgs
    | some gs_cli =>
    cases hgs_m : d.gs with
    | none =>
      rw [hgs_cli, hgs_m] at hgs
      exact False.elim hgs
    | some gs_m =>
    rw [hgs_cli, hgs_m] at hgs
    rcases hgs with ⟨hb_eq, hrest⟩
    simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨_, h_win, h_ep, h_idx, h_max, h_ch, h_comp, h_tL, h_lk, h_cr, _, _, _, _, _, h_epA0,
      h_epB0, _, h_cpA0, h_tL0, _⟩
    have h_sendOK : (bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK gs_cli p =
        (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).sendOK gs_m p := by
      dsimp [bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1, SM.noBobSendInEpoch0]
      rw [h_ep]
    have hds_same : { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli }, instMeta := ds_cli.instMeta.set i im } = ds_cli :=
      bhDrvState_set_same_gs ds_cli i hi_cli hi_mb gs_cli hgs_cli
    have he2e_same :
      { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some gs_m }, instMeta := σ_e2e.instMeta.set i im_e2e } =
      σ_e2e :=
      bhE2EDrvState_set_same_gs σ_e2e i hi_e2e hi_me gs_m hgs_m
    let sch_cli := cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB
    let sch_m := sessionSchemeSpkWithSpqr P_v1 ℓ d.spkCoins
    let cfg_cli := bhConfigSpkS (Msg := Plain ℓ) decT encT
    let cfg_m := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    let cliStep : ProbComp ((Option Bytes × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) :=
      if isChall then
        ((SM.oracleImplR sch_cli (2 + 1) qep cfg_cli (.inl (.inl (.inl (.inr (p, m0, m1,
          r)))))).run gs_cli) >>= fun (r0, gsOut) =>
          pure ((r0,
            { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gsOut }, instMeta := ds_cli.instMeta.set i im }), st_cli)
      else
        ((SM.oracleImplR sch_cli (2 + 1) qep cfg_cli (.inl (.inl (.inl (.inl (p, m0, r)))))).run gs_cli) >>= fun (r0,
          gsOut) =>
          pure ((r0,
            { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gsOut }, instMeta := ds_cli.instMeta.set i im }), st_cli)
    let adStep : ProbComp ((Option Bytes × CliAdapterState S) × BHE2EDrvState S ℓ) :=
      (if isChall then bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inl (.inl (.inr (p, m0, m1, r)))))
       else bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inl (.inl (.inl (p, m0, r)))))) >>= fun (sr,
         σ_e2e') =>
        match sr.1 with | none => pure ((none, σ_ad), σ_e2e') | some ct => pure ((some (cliWrapAdapterSend inst (σ_ad.2.1 i) p ct), σ_ad), σ_e2e')
    have h_step : (if isChall then (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inr (p, m0,
      m1, r))))⟩).run ds_cli).run st_cli)
        else (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inl (p, m0,
          r))))⟩).run ds_cli).run st_cli)) = cliStep := by
      cases isChall <;>
        exact cliDrvSM_clean_std_run run W qep decT encT ext ds_cli st_cli i bi im gs_cli _ hClean hbi_opt
        him_opt hgs_cli rfl trivial
    have h_ad_step :
      (if isChall then (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
      .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩)).run σ_ad).run σ_e2e)
        else (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
          .inl (.inl (.inl (.inl (p, m0, r))))⟩)).run σ_ad).run σ_e2e)) = adStep := by
      cases isChall
      · simp only [adStep, Bool.false_eq_true, ↓reduceIte]
        rw [cliComposedAdapterImplWith_tr_run, hinst_ad]
        rfl
      · simp only [adStep, ↓reduceIte]
        rw [cliComposedAdapterImplWith_ch_run, hinst_ad]
        rfl
    rw [h_step, h_ad_step]
    by_cases hrun_ok : cfg_m.sendOK gs_m p = true ∧ gs_m.win = false
    · obtain ⟨h_sendOK_m, h_win_m⟩ := hrun_ok
      have h_sendOK_cli := h_sendOK.trans h_sendOK_m
      have h_win_cli := h_win.trans h_win_m
      have hbob_of_B : p = .B → im.bobAccepted = true := fun hpB => by
        subst hpB
        by_cases hbob : im.bobAccepted = true
        · exact hbob
        simp only [Bool.not_eq_true] at hbob
        have hepB0 := h_epB0 (by simp [hbob])
        dsimp [cfg_m, configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1, SM.noBobSendInEpoch0] at h_sendOK_m
        simp [hepB0] at h_sendOK_m
      let f_cli : BitVec 512 × Bool → (Option Bytes × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S := fun ⟨cns,
        bad⟩ =>
        match gs_cli.epMgmt (2 + 1) qep p bad with
        | none => ((none, ds_cli), st_cli)
        | some s_cli =>
          if isChall && (!(s_cli.safeCh (2 + 1) p) || !(cfg_cli.base.challAllowedIn (s_cli.epoch p))) then ((none,
            ds_cli), st_cli)
          else
            let m_send :=
              if isChall then (cfg_cli.base.challMsg (s_cli.epoch p)).getD (if gs_cli.b then m1 else m0) else m0
            let out_cli := sch_cli.sendPart.send (s_cli.st p) m_send cns
            let gs_cli' := s_cli.record (2 + 1) p out_cli.1 ⟨⟨p, s_cli.epoch p, s_cli.idx p + 1⟩, m_send,
              out_cli.2⟩ isChall
            ((some out_cli.2,
              { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli' }, instMeta := ds_cli.instMeta.set i im }), st_cli)
      let f_ad : BitVec 512 × Bool → (Option Bytes × CliAdapterState S) × BHE2EDrvState S ℓ := fun ⟨cns, bad⟩ =>
        match gs_m.epMgmt (2 + 1) qep p bad with
        | none => ((none, σ_ad), σ_e2e)
        | some s_m =>
          if isChall && (!(s_m.safeCh (2 + 1) p) || !(cfg_m.base.challAllowedIn (s_m.epoch p))) then ((none,
            σ_ad), σ_e2e)
          else
            let m_send := if isChall then (cfg_m.base.challMsg (s_m.epoch p)).getD (if gs_m.b then m1 else m0) else m0
            let out_m := sch_m.sendPart.send (s_m.st p) m_send cns
            let gs_m' := s_m.record (2 + 1) p out_m.1 ⟨⟨p, s_m.epoch p, s_m.idx p + 1⟩, m_send, out_m.2⟩ isChall
            ((some (cliWrapAdapterSend inst (σ_ad.2.1 i) p out_m.2), σ_ad),
              { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some gs_m' }, instMeta := σ_e2e.instMeta.set i im_e2e })
      have h_cli_eq : cliStep = (SM.samIfNec r >>= fun x => pure (f_cli x)) := by
        cases isChall
        · simp only [cliStep, Bool.false_eq_true, ↓reduceIte]
          dsimp [SM.oracleImplR, SM.transmitR, SM.transmitImpl]
          simp only [cfg_cli, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
            monadLift_self, pure_bind, bind_assoc, h_sendOK_cli, h_win_cli, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          congr 1
          funext ⟨cns, bad⟩
          rcases hep : gs_cli.epMgmt 3 qep p bad with _ | s_cli <;> simp [f_cli, hep, sch_cli, hds_same]
        · simp only [cliStep, ↓reduceIte]
          dsimp [SM.oracleImplR, SM.challR, SM.challImpl]
          simp only [cfg_cli, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
            monadLift_self, pure_bind, bind_assoc, h_sendOK_cli, h_win_cli, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          congr 1
          funext ⟨cns, bad⟩
          rcases hep : gs_cli.epMgmt 3 qep p bad with _ | s_cli
          · simp [f_cli, hep, hds_same]
          · dsimp only [f_cli]
            rw [hep]
            dsimp only
            simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
            split_ifs <;> simp [sch_cli, cfg_cli, hds_same]
      have h_ad_eq : adStep = (SM.samIfNec r >>= fun x => pure (f_ad x)) := by
        cases isChall
        · dsimp [adStep, bhE2EStepLocalSm, SM.oracleImplR, SM.transmitR, SM.transmitImpl, configRefuseEarlyBobCorr,
            configR1OnCurve]
          dsimp only [cfg_m, configRefuseEarlyBobCorr, configR1OnCurve] at h_sendOK_m
          simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery, bhIsBobAcceptSMResp, StateT.run_bind,
            StateT.run_get, StateT.run_set, StateT.run_pure,
            StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc, bhPackSmResp, h_sendOK_m, h_win_m,
              Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
          congr 1
          funext ⟨cns, bad⟩
          rcases hep : gs_m.epMgmt 3 qep p bad with _
            | s_m <;> simp [f_ad, hep, sch_m, sessionSchemeFixedSpk, sessionSchemeSpkWithSpqr, P_v1, he2e_same]
        · dsimp [adStep, bhE2EStepLocalSm, SM.oracleImplR, SM.challR, SM.challImpl, configRefuseEarlyBobCorr,
            configR1OnCurve]
          dsimp only [cfg_m, configRefuseEarlyBobCorr, configR1OnCurve] at h_sendOK_m
          simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery, bhIsBobAcceptSMResp, StateT.run_bind,
            StateT.run_get, StateT.run_set, StateT.run_pure,
            StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc, bhPackSmResp, h_sendOK_m, h_win_m,
              Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
          congr 1
          funext ⟨cns, bad⟩
          rcases hep : gs_m.epMgmt 3 qep p bad with _ | s_m
          · simp [f_ad, hep, he2e_same]
          · dsimp only [f_ad, cfg_m, configRefuseEarlyBobCorr, configR1OnCurve, sch_m, sessionSchemeFixedSpk,
              P_v1, sessionSchemeSpkWithSpqr] at *
            rw [hep]
            dsimp only
            simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
            split_ifs <;> simp_all [he2e_same]
      rw [h_cli_eq, h_ad_eq]
      refine cliAdapterStepCoupledRem_bind_pure (SM.samIfNec r) f_cli f_ad fun ⟨cns, bad⟩ _ => ?_
      rcases epMgmt_rel_of_gs_rel qep p bad hb_eq h_win h_ep h_idx h_max h_ch h_comp h_tL h_lk h_cr h_epA0
        h_epB0 h_cpA0 h_tL0 hbob_of_B with
        ⟨hep_cli, hep_m⟩
          | ⟨s_cli, s_m, hep_cli, hep_m, hs_st_cli, hs_st_m, hs_tr_cli, hs_tr_m, hs_b, hs_win, hs_ep, hs_idx,
          hs_max, hs_ch, hs_comp, hs_tL, hs_lk, hs_cr, hs_epA0, hs_epB0, hs_cpA0, hs_tL0⟩
      · dsimp only [f_cli, f_ad]
        rw [hep_cli, hep_m]
        exact ⟨rfl, cliAdapterDrvRel_decrement_i hRel i, hRem⟩
      · dsimp only [f_cli, f_ad]
        rw [hep_cli, hep_m]
        dsimp only
        have h_safeCh_s : s_cli.safeCh (2 + 1) p = s_m.safeCh (2 + 1) p := by
          unfold SM.GameState.safeCh SM.healedBy
          rw [hs_tL, hs_ep]
        have h_challOK_s : cfg_cli.base.challAllowedIn (s_cli.epoch p) = cfg_m.base.challAllowedIn (s_m.epoch p) := by
          dsimp [cfg_cli, cfg_m, bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve]
          rw [hs_ep]
          rfl
        have h_challMsg_s : cfg_cli.base.challMsg (s_cli.epoch p) = cfg_m.base.challMsg (s_m.epoch p) := by
          dsimp [cfg_cli, cfg_m, bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve]
          rw [hs_ep]
          rfl
        rw [h_safeCh_s, h_challOK_s, h_challMsg_s, hb_eq]
        cases (isChall && (!s_m.safeCh (2 + 1) p || !cfg_m.base.challAllowedIn (s_m.epoch p)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          let m_send := if isChall then (cfg_m.base.challMsg (s_m.epoch p)).getD (if gs_m.b then m1 else m0) else m0
          obtain ⟨hout2, hInstRel',
            hInstRem'⟩ :=
            cliAdapterInstRel_of_send_record hCli hℓ hq_pos hInstRel hInstRem hgs_cli hgs_m hCorr p m_send cns
            isChall hbob_of_B
            hs_st_cli hs_st_m hs_tr_cli hs_tr_m hs_b hs_win hs_ep hs_idx hs_max hs_ch hs_comp hs_tL hs_lk hs_cr
              hs_epA0 hs_epB0 hs_cpA0 hs_tL0
          exact ⟨congrArg some hout2,
            cliAdapterDrvRel_update_inst_ad hRel hi_cli _ _ im im_e2e inst (σ_ad.2.1 i) rfl hinst_ad rfl (fun _ _ =>
            rfl) (fun _ _ => rfl) hInstRel',
            cliAdapterDrvRemoteIdInv_update_inst hRem i _ _ _ _ hInstRem'⟩
        · simp only [↓reduceIte]
          exact ⟨trivial, cliAdapterDrvRel_decrement_i hRel i, hRem⟩
    · have hcase : cfg_m.sendOK gs_m p = false ∨ (cfg_m.sendOK gs_m p = true ∧ gs_m.win = true) := by
        cases h1 : cfg_m.sendOK gs_m p
        · exact Or.inl rfl
        cases h2 : gs_m.win <;> [exact False.elim (hrun_ok ⟨h1, h2⟩); exact Or.inr ⟨rfl, rfl⟩]
      have h_noop : cliStep = pure ((none, ds_cli), st_cli) ∧ adStep = pure ((none, σ_ad), σ_e2e) := by
        rcases hcase with h_sok | ⟨h_sok, h_wm⟩
        · have h_sok_cli := h_sendOK.trans h_sok
          cases isChall <;> constructor <;>
            (first
              | (simp only [cliStep, Bool.false_eq_true, ↓reduceIte]; dsimp [SM.oracleImplR, SM.transmitR, SM.transmitImpl, SM.challR, SM.challImpl]; simp only [cfg_cli, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h_sok_cli, Bool.not_false, ↓reduceIte, hds_same])
              | (simp only [adStep, Bool.false_eq_true, ↓reduceIte]; dsimp [bhE2EStepLocalSm, SM.oracleImplR, SM.transmitR, SM.transmitImpl, SM.challR, SM.challImpl, configRefuseEarlyBobCorr, configR1OnCurve]
                 dsimp only [cfg_m, configRefuseEarlyBobCorr, configR1OnCurve] at h_sok
                 simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery, bhIsBobAcceptSMResp, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, bhPackSmResp, h_sok, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte, he2e_same]))
        · have h_sok_cli := h_sendOK.trans h_sok
          have h_wm_cli := h_win.trans h_wm
          cases isChall <;> constructor <;>
            (first
              | (simp only [cliStep, Bool.false_eq_true, ↓reduceIte]; dsimp [SM.oracleImplR, SM.transmitR, SM.transmitImpl, SM.challR, SM.challImpl]; simp only [cfg_cli, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h_sok_cli, h_wm_cli, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hds_same])
              | (simp only [adStep, Bool.false_eq_true, ↓reduceIte]; dsimp [bhE2EStepLocalSm, SM.oracleImplR, SM.transmitR, SM.transmitImpl, SM.challR, SM.challImpl, configRefuseEarlyBobCorr, configR1OnCurve]
                 dsimp only [cfg_m, configRefuseEarlyBobCorr, configR1OnCurve] at h_sok
                 simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery, bhIsBobAcceptSMResp, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, bhPackSmResp, h_sok, h_wm, Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte, he2e_same]))
      rw [h_noop.1, h_noop.2]
      exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem

/-- SM transmit step coupling. -/
theorem cliDrvSM_adapter_couplingRem_tr (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p,
        m, r))))⟩)).run σ_ad).run σ_e2e) :=
  cliDrvSM_send_or_chall_core run X W qep decT encT ext ki hCli hℓ hRel hRem i p false m m r hq_pos

theorem cliDrvSM_adapter_coupling_tr (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p,
        m, r))))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_tr run X W qep decT encT ext ki hCli hℓ hRel hRem i p m r hq_pos).toStepCoupled

/-- SM challenge step coupling. -/
theorem cliDrvSM_adapter_couplingRem_ch (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p,
        m0, m1, r))))⟩)).run σ_ad).run σ_e2e) :=
  cliDrvSM_send_or_chall_core run X W qep decT encT ext ki hCli hℓ hRel hRem i p true m0 m1 r hq_pos

theorem cliDrvSM_adapter_coupling_ch (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p,
        m0, m1, r))))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_ch run X W qep decT encT ext ki hCli hℓ hRel hRem i p m0 m1 r hq_pos).toStepCoupled

end SendAndChallenge

/-! ## SM Alice deliver and inject coupling -/

section AliceDeliverAndInjectHelpers
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S}
  {hdr : SignalPqxdh.HandshakeHdr}

private theorem cliAdapterTrans_find?_B_whisper {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (body : Bytes)
      (hbody : body ≠ []) :
    (trans_cli.find? (fun r => r.pos.sender == .B && decide (r.ct = wireWhisper :: body))).map (fun r => (r.pos,
      r.msg)) =
      (trans_m.find? (fun r => r.pos.sender == .B && decide (r.ct = body))).map (fun r => (r.pos, r.msg)) := by
  induction h with
  | nil => rfl
  | @cons r_cli r_m _ _ hrel _ ih =>
    rcases hrel with ⟨hpos, hmsg, hct⟩
    have hpred : (r_cli.pos.sender == .B && decide (r_cli.ct = wireWhisper :: body)) =
      (r_m.pos.sender == .B && decide (r_m.ct = body)) := by
      rw [hpos]
      cases hs : r_m.pos.sender
      · rfl
      rcases hct with ⟨h1, h2⟩ | ⟨_, _, _, _, _, hB⟩ <;> [simp [h1, h2, Ne.symm hbody]; simp [hB (by rw [hpos, hs])]]
    simp only [List.find?_cons, hpred]
    cases r_m.pos.sender == .B && decide (r_m.ct = body) <;> [exact ih; simp [hpos, hmsg]]

private theorem cliAdapterTrans_find?_nil {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (p : Party) :
    (trans_cli.find? (fun r => r.pos.sender == p && decide (r.ct = []))).map (fun r => (r.pos, r.msg)) =
      (trans_m.find? (fun r => r.pos.sender == p && decide (r.ct = []))).map (fun r => (r.pos, r.msg)) := by
  induction h with
  | nil => rfl
  | @cons r_cli r_m _ _ hrel _ ih =>
    rcases hrel with ⟨hpos, hmsg, hct⟩
    have hct_eq : decide (r_cli.ct = []) = decide (r_m.ct = []) := by
      rcases hct with ⟨h1, h2⟩ | ⟨hne, _, _, _, hA, hB⟩
      · simp [h1, h2]
      have hcli_ne : r_cli.ct ≠ [] := by
        cases hs : r_cli.pos.sender
        · intro h0
          have hw := (hA hs).1
          rw [h0] at hw
          unfold bhWireInnerBytes bhDecodePreKeyMsgE at hw
          cases hw
        · rw [hB hs]
          simp
      simp [hne, hcli_ne]
    simp only [List.find?_cons, hpos, hct_eq]
    cases r_m.pos.sender == p && decide (r_m.ct = []) <;> [exact ih; simp [hpos, hmsg]]

private theorem cliAdapterTrans_filter_pos {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (pos : SM.Pos) :
    List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) (trans_cli.filter (·.pos !=
      pos)) (trans_m.filter (·.pos != pos)) := by
  induction h with
  | nil => exact .nil
  | @cons _ r_m _ _ hrel _ ih =>
    simp only [List.filter_cons, hrel.1]
    cases r_m.pos != pos <;> [exact ih; exact .cons hrel ih]

private theorem cliAdapterTrans_find?_B_none {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (c : Bytes) (hc : c ≠ [])
    (hbad : ∀ body, c = wireWhisper :: body → body = [] ∨ (bhDecodePreKeyMsgE body).isSome) :
    trans_cli.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = none := by
  induction h with
  | nil => rfl
  | @cons r_cli r_m _ _ hrel _ ih =>
    have hp : (r_cli.pos.sender == .B && decide (r_cli.ct = c)) = false := Bool.eq_false_iff.mpr fun hm => by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      rcases hrel.2.2 with ⟨h1, _⟩ | ⟨hne, hdec, _, _, _, hB⟩
      · exact hc (hm.2 ▸ h1)
      · rcases hbad r_m.ct (by rw [← hm.2, hB hm.1]) with h0 | h0
        · exact hne h0
        · rw [hdec] at h0
          cases h0
    simp only [List.find?_cons, hp]
    exact ih

private theorem cliAdapterTrans_m_ct_len {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    (r : SM.Record (Plain ℓ) Bytes) (hr : r ∈ trans_m) (hne : r.ct ≠ []) :
    r.ct.length ≤ 1_000_300 ∧ r.ct.length + 2048 < 2 ^ 32 := by
  induction h with
  | nil => simp at hr
  | @cons _ _ _ _ hrel _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hrel.2.2.elim (fun ⟨_, h2⟩ => absurd h2 hne) (fun ⟨_, _, _, hlen, _, _⟩ => hlen)
    · exact ih hr'

private theorem cliAdapterTrans_find?_m_ww_none {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (p : Party) (rest : Bytes) :
    trans_m.find? (fun r => r.pos.sender == p && decide (r.ct = wireWhisper :: rest)) = none := by
  induction h with
  | nil => rfl
  | @cons _ r_m _ _ hrel _ ih =>
    have hp : (r_m.pos.sender == p && decide (r_m.ct = wireWhisper :: rest)) = false :=
      hrel.2.2.elim (fun ⟨_, h2⟩ => by simp [h2]) (fun ⟨_, _, hww, _⟩ => by simp [hww rest])
    simp only [List.find?_cons, hp]
    exact ih

end AliceDeliverAndInjectHelpers

private theorem cliOracleImplR_deliver_run {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (P : Party) (c : C)
      (s : SM.GameState St Msg C) :
    (SM.oracleImplR sm Δ qep cfg (.inl (.inl (.inr (P, c))))).run s =
      if s.win || (s.inTransit P.other c).isNone then pure (none, s)
      else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc => pure (deliverRPure sm cfg P c rc s) :=
  stepR_deliver_eq sm Δ qep cfg P c s

open CryptoVerification.E2E.BhAdapterIjHelpersV1 in
private theorem cliOracleImplR_inject_run {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (P : Party) (c : C)
      (s : SM.GameState St Msg C) :
    (SM.oracleImplR sm Δ qep cfg (.inl (.inr (P, c)))).run s =
      if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c) then pure (none, s)
      else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc => pure (injectPost sm Δ qep cfg s P c rc) :=
  injectR_run sm Δ qep cfg s P c

private theorem cliDeliverRPure_reject {Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : SM.ConfigR St Msg C) (P : Party) (c : C) (rc : RCoins)
      (s : SM.GameState St Msg C) (r : SM.Record Msg C)
    (hwin : s.win = false) (htr : s.inTransit P.other c = some r) (hmust : cfg.must s P r =
      false) (hrcv : sm.receive (s.st P) c rc = none) :
    deliverRPure sm cfg P c rc s = (some .rejected, s) := by
      unfold deliverRPure
      simp [hwin, htr, hmust, hrcv]

private theorem cliDeliverRPure_accept {Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : SM.ConfigR St Msg C) (P : Party) (c : C) (rc : RCoins)
      (s : SM.GameState St Msg C) (r : SM.Record Msg C)
    (st' : St) (t' i' : ℕ) (m' : Msg) (hwin : s.win = false) (htr : s.inTransit P.other c =
      some r) (hmust : cfg.must s P r = false)
    (hrcv : sm.receive (s.st P) c rc = some (st', t', i', m')) :
    deliverRPure sm cfg P c rc s = (some (.accepted t' i' (if s.chall.contains r.pos then none else some m')),
      s.accept P st' r.pos) := by
  unfold deliverRPure
  simp [hwin, htr, hmust, hrcv]

private theorem cliAdapterStepCoupledRem_deliver {S : SignalPqxdh.Setup} {ℓ : ℕ} {GB GM : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (m_cli : ProbComp (Option (SM.RecvResult (Plain ℓ)) × GB)) (m_m : ProbComp (Option (SM.RecvResult (Plain ℓ)) × GM))
    (c_cli c_m : Bool) (s_cli : GB) (s_m : GM)
    (D_cli : BitVec 256 → Option (SM.RecvResult (Plain ℓ)) × GB) (D_m : BitVec 256 → Option (SM.RecvResult (Plain ℓ)) ×
      GM)
    (hm_cli : m_cli = if c_cli then pure (none,
      s_cli) else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (D_cli rc))
    (hm_m : m_m = if c_m then pure (none, s_m) else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (D_m rc))
    (hc : c_cli = c_m)
    (F_cli : Option (SM.RecvResult (Plain ℓ)) × GB → (Option (SM.RecvResult (Plain ℓ)) × ModelDriverState S ℓ) ×
      SignalPqxdh.KeyIndState S)
    (F_m : Option (SM.RecvResult (Plain ℓ)) × GM → (Option (SM.RecvResult (Plain ℓ)) × CliAdapterState S) ×
      BHE2EDrvState S ℓ)
    (h0 : c_m = true → (F_cli (none, s_cli)).1.1 = (F_m (none, s_m)).1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' (F_cli (none, s_cli)).2 (F_cli (none, s_cli)).1.2 (F_m (none,
        s_m)).1.2 (F_m (none, s_m)).2 ∧
      CliAdapterDrvRemoteIdInv S ℓ (F_cli (none, s_cli)).1.2 (F_m (none, s_m)).2)
    (h1 : c_m = false → ∀ rc, (F_cli (D_cli rc)).1.1 = (F_m (D_m rc)).1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' (F_cli (D_cli rc)).2 (F_cli (D_cli rc)).1.2 (F_m (D_m rc)).1.2
        (F_m (D_m rc)).2 ∧
      CliAdapterDrvRemoteIdInv S ℓ (F_cli (D_cli rc)).1.2 (F_m (D_m rc)).2) :
    cliAdapterStepCoupledRem X W b qStart' qs_rem' (m_cli >>= fun x => pure (F_cli x)) (m_m >>= fun x =>
      pure (F_m x)) := by
  subst hm_cli hm_m hc
  cases hcm : c_cli
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    exact cliAdapterStepCoupledRem_bind_pure _ (fun rc => F_cli (D_cli rc)) (fun rc => F_m (D_m rc)) (fun rc _ =>
      h1 hcm rc)
  · simp only [↓reduceIte, pure_bind]
    have h := h0 hcm
    rcases hF : F_cli (none, s_cli) with ⟨⟨r1, ds1⟩, st1⟩
    rcases hG : F_m (none, s_m) with ⟨⟨r2, sa2⟩, se2⟩
    rw [hF, hG] at h
    obtain ⟨h_eq, h_rel, h_rem⟩ := h
    dsimp only at h_eq h_rel h_rem
    subst h_eq
    exact cliAdapterStepCoupledRem_ret _ _ _ _ _ h_rel h_rem

private theorem cliAdapterInstRel_set_win {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
      (hInstRem : CliAdapterInstRemoteIdInv d im)
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : bi.gs = some gs_cli) (hgs_m : d.gs = some gs_m) :
    CliAdapterInstRel X W q_rem st_cli ds_cli { bi with gs := some { gs_cli with win := true } }
      { d with gs := some { gs_m with win := true } } im im_e2e inst ack ∧
    CliAdapterInstRemoteIdInv { d with gs := some { gs_m with win := true } } im :=
  ⟨{ hInstRel with
     handshake_rel := by obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, h4⟩ := hInstRel.handshake_rel
                         exact ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3,
                           fun _ _ h5 h6 h7 h8 => by cases h5; cases h6; exact h4 gs_cli gs_m hgs_cli hgs_m h7 h8⟩,
     gs_rel := by have hgs := hInstRel.gs_rel; rw [hgs_cli, hgs_m] at hgs; rcases hgs with ⟨hb, hrest⟩; refine ⟨hb, ?_⟩
                  split_ifs at hrest ⊢ <;> [rfl; exact ⟨hrest.1, rfl, hrest.2.2⟩] },
   fun _ hgs₁ hnc => by cases hgs₁; exact hInstRem gs_m hgs_m hnc⟩

private theorem cliAdapterInstRel_of_alice_accept {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
      (hInstRem : CliAdapterInstRemoteIdInv d im)
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : bi.gs = some gs_cli) (hgs_m : d.gs = some gs_m) (hCorr : im.ikACorrAtAccept =
      false) (hBacc : im.bobAccepted = true)
    (g' : GhostState Bytes) (pos : SM.Pos) (hg'_party : g'.party = .A) (hg'_ppk : g'.session.pendingPreKey = false)
    (hg'_id : g'.session.localIdentity = (gs_m.st .A).session.localIdentity) (hg'_rem : g'.session.remoteIdentity =
      some d.idB)
    (hg'_act : CliPartyActiveInv W (cliPqDirA bi) (bhInstExtrasA inst) g' (q_rem - 1)) :
    let gs_cli' := gs_cli.accept .A (binStateOfUnderExtras (fun _ => bhInstExtrasA inst) g') pos
    let gs_m' := gs_m.accept .A g' pos
    CliAdapterInstRel X W (q_rem - 1) st_cli ds_cli { bi with gs := some gs_cli' }
      { d with gs := some gs_m' } im im_e2e inst true ∧
    CliAdapterInstRemoteIdInv { d with gs := some gs_m' } im := by
  intro gs_cli' gs_m'
  have hgs := hInstRel.gs_rel
  rw [hgs_cli, hgs_m] at hgs
  rcases hgs with ⟨hb_eq, hrest⟩
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨h_acc, h_win, h_ep, h_idx, h_max, h_ch, h_comp, h_tL, h_lk, h_cr, h_tr, _, h_ppkB, h_idA,
    _, _, _, _, _, _, h_epB1, _, _, h_stB1, _, h_pB, _, h_actB⟩
  have hRem_m := hInstRem gs_m hgs_m (by simp [hCorr])
  have hneBA : Party.B ≠ Party.A := by decide
  have hna : ∀ {P : Prop}, !im.bobAccepted → P := fun h => by
    rw [hBacc] at h
    cases h
  refine ⟨{ hInstRel with
      handshake_rel := by obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, _⟩ := hInstRel.handshake_rel
                          exact ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, fun _ _ _ _ _ h => hna h⟩,
      gs_rel := by
        dsimp only
        refine ⟨hb_eq, ?_⟩
        simp only [hCorr, Bool.false_eq_true, ↓reduceIte, gs_cli', gs_m', SM.GameState.accept, SM.GameState.delete]
        exact ⟨h_acc, h_win, by rw [h_ep], h_idx, by rw [h_max], by rw [h_ch], by rw [h_comp], h_tL, h_lk, h_cr,
          cliAdapterTrans_filter_pos h_tr pos, by simp [Function.update, hg'_ppk], by simp [Function.update, hneBA, h_ppkB],
          by simp [Function.update, hg'_id.trans h_idA], fun h => hna h, fun h => hna h, fun h => hna h, fun h => hna h, fun h => hna h, fun h => hna h,
          fun hacc => by
            simp [Function.update, hneBA, h_epB1 hacc], by simp [Function.update, bhBinStateOfParty, hg'_party],
          fun h => hna h, fun hacc => by simp [Function.update, hneBA, h_stB1 hacc],
          by simp [Function.update, hg'_party], by simp [Function.update, hneBA, h_pB],
          by rw [Function.update_self]; exact hg'_act, fun hacc => by rw [Function.update_of_ne hneBA]; exact cliPartyActiveInv_mono (h_actB hacc) (Nat.sub_le _ _)⟩ },
    fun _ hgs₁ _ => by cases hgs₁; dsimp only [gs_m', SM.GameState.accept, SM.GameState.delete]; exact ⟨by rw [Function.update_self]; exact hg'_rem, fun hacc => by rw [Function.update_of_ne hneBA]; exact hRem_m.2 hacc⟩⟩

private theorem cliDrvSM_clean_A_dl_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S) (gs : SM.GameState BinState (Plain ℓ) Bytes)
    (c : Bytes) (hClean : bhDrvInstClean ds i = true) (hbi_opt : ds.bhInsts[i]? = some bi)
    (him_opt : ds.instMeta[i]? = some im) (hgs : bi.gs = some gs) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds).run st) =
      if (bhDecodePreKeyMsgE c).isSome then pure ((none, ds), st)
      else (((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st bi) bi.stA0 bi.stB0) (2 +
        1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT) (.inl (.inl (.inr (.A, c))))).run gs) >>= fun x =>
          pure ((x.1,
            { ds with bhInsts := ds.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds.instMeta.set i im }),
            st)) := by
  by_cases hpk : (bhDecodePreKeyMsgE c).isSome = true
  · unfold cliDrvSM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hbi_opt, him_opt, bhIsBobRecvSMQuery, Bool.and_false, Bool.false_and, hgs, cliStepLocalSM, hpk, StateT.run_pure]
  · have hpkf := Bool.eq_false_iff.mpr hpk
    simp only [hpkf, Bool.false_eq_true, ↓reduceIte]
    exact cliDrvSM_clean_std_run run W qep decT encT ext ds st i bi im gs _ hClean hbi_opt him_opt hgs rfl hpkf

private theorem cliDrvSM_clean_A_ij_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S) (gs : SM.GameState BinState (Plain ℓ) Bytes)
    (c : Bytes) (hClean : bhDrvInstClean ds i = true) (hbi_opt : ds.bhInsts[i]? = some bi)
    (him_opt : ds.instMeta[i]? = some im) (hgs : bi.gs = some gs) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.A, c))⟩).run ds).run st) =
      if c.head? == some wirePrekey then pure ((none, ds), st)
      else
        (((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st bi) bi.stA0 bi.stB0)
            (2 + 1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT)
            (.inl (.inr (.A, c)))).run gs) >>= fun x =>
          pure ((x.1, { ds with bhInsts := ds.bhInsts.set i { bi with gs := some x.2 },
                                instMeta := ds.instMeta.set i im }), st)) := by
  by_cases hpk : (c.head? == some wirePrekey) = true
  · unfold cliDrvSM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hClean, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hbi_opt, him_opt, bhIsBobRecvSMQuery, Bool.and_false,
      Bool.false_and, hgs, cliStepLocalSM, hpk, StateT.run_pure]
  · have hpkf : (c.head? == some wirePrekey) = false := Bool.eq_false_iff.mpr hpk
    simp only [hpkf, Bool.false_eq_true, ↓reduceIte]
    exact cliDrvSM_clean_std_run run W qep decT encT ext ds st i bi im gs _ hClean hbi_opt him_opt hgs rfl hpkf

private theorem bhE2EStepLocalSm_clean_A_dl_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ_e2e : BHE2EDrvState S ℓ) (i : ℕ) (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hClean_e2e : bhE2EDrvInstClean σ_e2e i = true) (hd_opt : σ_e2e.insts[i]? = some d)
    (hime_opt : σ_e2e.instMeta[i]? = some im) (hgs_m : d.gs = some gs_m) (c : Bytes) :
    bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.A, c)))) =
      if (bhDecodePreKeyMsgE c).isSome then pure ((none, none, none), σ_e2e)
      else (SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr C
        (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins) (2 +
        1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inr (.A, c))))).run gs_m >>= fun x =>
          pure ((none, x.1, none),
            { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im }) := by
  unfold bhE2EStepLocalSm
  simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery, Bool.not_true, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, ↓reduceIte, bhIsBobAcceptSMResp, bhPackSmResp, pure_bind]

private theorem bhE2EStepLocalSm_clean_A_ij_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ_e2e : BHE2EDrvState S ℓ) (i : ℕ) (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hClean_e2e : bhE2EDrvInstClean σ_e2e i = true) (hd_opt : σ_e2e.insts[i]? = some d)
    (hime_opt : σ_e2e.instMeta[i]? = some im) (hgs_m : d.gs = some gs_m) (c : Bytes) :
    bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.A, c))) =
      if (bhDecodePreKeyMsgE c).isSome then pure ((none, none, none), σ_e2e)
      else (SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr C
        (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins) (2 +
        1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inr (.A, c)))).run gs_m >>= fun x =>
          pure ((none, x.1, none),
            { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im }) := by
  unfold bhE2EStepLocalSm
  simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, bhIsBobRecvSMQuery, Bool.not_true, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, ↓reduceIte, bhIsBobAcceptSMResp, bhPackSmResp, pure_bind]

section AliceRecvAndInject
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

open CryptoVerification.E2E.BhAdapterIjHelpersV1 in
/-- SM Alice deliver step coupling. -/
theorem cliDrvSM_adapter_couplingRem_dl_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A,
        c)))⟩)).run σ_ad).run σ_e2e) := by
  cases hClean : bhDrvInstClean ds_cli i
  · exact cliDrvSM_adapter_couplingRem_not_clean run X W qep decT encT ext ki hRel hRem i _ hClean
  · by_cases hi_cli : i < ds_cli.bhInsts.length
    swap
    · exact cliDrvSM_adapter_couplingRem_oob run X W qep decT encT ext ki hRel hRem i _ (Nat.le_of_not_lt hi_cli)
    have hq_i := hq_pos hi_cli
    have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
    obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    have hInstRem := hRem i hi_e2e hi_mb
    set bi := ds_cli.bhInsts[i]; set d := σ_e2e.insts[i]; set im := ds_cli.instMeta[i]; set im_e2e := σ_e2e.instMeta[i]
    have hbi_opt : ds_cli.bhInsts[i]? = some bi := List.getElem?_eq_getElem hi_cli
    have hd_opt : σ_e2e.insts[i]? = some d := List.getElem?_eq_getElem hi_e2e
    have him_opt : ds_cli.instMeta[i]? = some im := List.getElem?_eq_getElem hi_mb
    have hime_opt : σ_e2e.instMeta[i]? = some im_e2e := List.getElem?_eq_getElem hi_me
    have hClean_e2e := (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean
    have hgs := hInstRel.gs_rel
    cases hgs_cli : bi.gs with
    | none =>
      rw [hgs_cli] at hgs
      exact False.elim hgs
    | some gs_cli =>
    cases hgs_m : d.gs with
    | none =>
      rw [hgs_cli, hgs_m] at hgs
      exact False.elim hgs
    | some gs_m =>
    rw [hgs_cli, hgs_m] at hgs
    rcases hgs with ⟨_, hrest⟩
    simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨_, h_win, _, _, _, h_ch, _, _, _, _, h_tr, _, _, _, _, _, _, h_trA0, _, _, _, h_stA, _,
      _, h_pA, _, h_actA, _⟩
    have hRem_m := hInstRem gs_m hgs_m (by simp [hCorr])
    have hR := cliAdapterDrvRel_decrement_i hRel i
    have hds_same : { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli }, instMeta := ds_cli.instMeta.set i im } = ds_cli := bhDrvState_set_same_gs ds_cli i hi_cli hi_mb gs_cli hgs_cli
    have he2e_same :
      { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some gs_m }, instMeta := σ_e2e.instMeta.set i im_e2e } =
      σ_e2e := bhE2EDrvState_set_same_gs σ_e2e i hi_e2e hi_me gs_m hgs_m
    have hbinA : gs_cli.st .A = binStateOfUnderExtras (fun _ => bhInstExtrasA inst) (gs_m.st .A) := by
      rw [h_stA]
      simp only [bhBinStateOfParty, h_pA]
    have hdec_nil : bhDecodePreKeyMsgE ([] : Bytes) = none := by
      unfold bhDecodePreKeyMsgE
      rfl
    have hcli_run : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds_cli).run st_cli) =
        if (bhDecodePreKeyMsgE c).isSome then pure ((none, ds_cli), st_cli)
        else (((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
          1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT) (.inl (.inl (.inr (.A, c))))).run gs_cli) >>= fun x =>
          pure ((x.1,
            { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli)) :=
      cliDrvSM_clean_A_dl_run run W qep decT encT ext ds_cli st_cli i bi im gs_cli c hClean hbi_opt him_opt hgs_cli
    have he2e_run : ∀ c', bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inl (.inr (.A, c')))) =
        if (bhDecodePreKeyMsgE c').isSome then pure ((none, none, none), σ_e2e)
        else (SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
          1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inr (.A, c'))))).run gs_m >>= fun x =>
          pure ((none, x.1, none),
            { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im_e2e }) :=
      fun c' => bhE2EStepLocalSm_clean_A_dl_run W.C W.Q.K qep decT encT σ_e2e i d im_e2e gs_m hClean_e2e hd_opt
        hime_opt hgs_m c'
    rw [hcli_run, cliComposedAdapterImplWith_dl_A_run]
    rcases c with _ | ⟨t, body⟩
    · dsimp only
      rw [he2e_run []]
      simp only [hdec_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      have hcond : (gs_cli.win || (gs_cli.inTransit Party.A.other []).isNone) =
        (gs_m.win || (gs_m.inTransit Party.A.other []).isNone) := by
        have hnil := congrArg Option.isNone (cliAdapterTrans_find?_nil h_tr Party.B)
        simp only [Option.isNone_map] at hnil
        simp only [SM.GameState.inTransit, Party.other, h_win, hnil]
      refine cliAdapterStepCoupledRem_deliver _ _ _ _ gs_cli gs_m
        (fun rc => deliverRPure (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0)
          (bhConfigSpkS decT encT) .A [] rc gs_cli)
        (fun rc => deliverRPure (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (configRefuseEarlyBobCorr decT encT) .A
          [] rc gs_m)
        (cliOracleImplR_deliver_run _ _ _ _ _ _ _) (cliOracleImplR_deliver_run _ _ _ _ _ _ _) hcond _ _
        (fun _ => by dsimp only; rw [hds_same, he2e_same]; exact ⟨rfl, hR, hRem⟩) (fun hf rc => ?_)
      have hf_cli := hcond.trans hf
      rcases hr_m : gs_m.inTransit Party.A.other [] with _ | r_m
      · rw [hr_m] at hf
        simp at hf
      rcases hr_cli : gs_cli.inTransit Party.A.other [] with _ | r_cli
      · rw [hr_cli] at hf_cli
        simp at hf_cli
      have hrcv_cli : (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .A) [] rc =
        none := by
        dsimp only [cliPqScheme]
        rw [hbinA]
        exact cliPqReceive_A_nil_eq_none hCli bi _ _ _ rc h_pA h_actA
      rw [cliDeliverRPure_reject _ _ _ _ _ _ r_cli (Bool.or_eq_false_iff.mp hf_cli).1 hr_cli rfl hrcv_cli,
        cliDeliverRPure_reject _ _ _ _ _ _ r_m
          (Bool.or_eq_false_iff.mp hf).1 hr_m rfl (by simp [sessionSchemeFixedSpk, params_receive_nil])]
      dsimp only
      rw [hds_same, he2e_same]
      exact ⟨rfl, hR, hRem⟩
    · dsimp only
      by_cases hgood : t = wireWhisper ∧ body ≠ [] ∧ (bhDecodePreKeyMsgE body).isSome = false
      · obtain ⟨rfl, hbne, hdb⟩ := hgood
        obtain ⟨b0, bs, rfl⟩ := List.exists_cons_of_ne_nil hbne
        have hdc : (bhDecodePreKeyMsgE (wireWhisper :: b0 :: bs)).isSome = false := by
          rw [bhDecodePreKeyMsgE_head_ne _ _ (by decide)]
          rfl
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [he2e_run (b0 :: bs)]
        simp only [hdc, hdb, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        have hfind := cliAdapterTrans_find?_B_whisper h_tr (b0 :: bs) (List.cons_ne_nil _ _)
        have hcond : (gs_cli.win || (gs_cli.inTransit Party.A.other (wireWhisper :: b0 :: bs)).isNone) =
          (gs_m.win || (gs_m.inTransit Party.A.other (b0 :: bs)).isNone) := by
          have hn := congrArg Option.isNone hfind
          simp only [Option.isNone_map] at hn
          simp only [SM.GameState.inTransit, Party.other, h_win, hn]
        refine cliAdapterStepCoupledRem_deliver _ _ _ _ gs_cli gs_m
          (fun rc =>
            deliverRPure (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (bhConfigSpkS decT encT) .A
            (wireWhisper :: b0 :: bs) rc gs_cli)
          (fun rc =>
            deliverRPure
            (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
            (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (configRefuseEarlyBobCorr decT encT) .A
            (b0 :: bs) rc gs_m)
          (cliOracleImplR_deliver_run _ _ _ _ _ _ _) (cliOracleImplR_deliver_run _ _ _ _ _ _ _) hcond _ _
          (fun _ => by dsimp only [cliAliceAdapterUpdate]; rw [hds_same, he2e_same]; exact ⟨rfl, hR, hRem⟩)
            (fun hf rc => ?_)
        have hf_cli := hcond.trans hf
        rcases hr_m : gs_m.inTransit Party.A.other (b0 :: bs) with _ | r_m
        · rw [hr_m] at hf
          simp at hf
        rcases hr_cli : gs_cli.inTransit Party.A.other (wireWhisper :: b0 :: bs) with _ | r_cli
        · rw [hr_cli] at hf_cli
          simp at hf_cli
        have hr_m' : gs_m.trans.find? (fun r => r.pos.sender == .B && decide (r.ct = b0 :: bs)) = some r_m := hr_m
        have hr_cli' : gs_cli.trans.find? (fun r => r.pos.sender == .B && decide (r.ct = wireWhisper :: b0 :: bs)) =
          some r_cli := hr_cli
        have hpos : r_cli.pos = r_m.pos := by
          have hpm := hfind
          rw [hr_m', hr_cli'] at hpm
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpm
          exact hpm.1
        have hmem := List.mem_of_find?_eq_some hr_m'
        have hsat := List.find?_some hr_m'
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsat
        have hlenm := cliAdapterTrans_m_ct_len h_tr r_m hmem (by rw [hsat.2]; exact List.cons_ne_nil _ _)
        rw [hsat.2] at hlenm
        obtain ⟨hrw,
          hpost⟩ := cliPqReceive_A_whisper_props hCli hq_i hInstRel (gs_m.st .A) (b0 :: bs) rc h_pA hRem_m.1 h_actA
          (by simp only [List.length_cons] at hlenm ⊢; omega)
            (by unfold stdinCapBytes; simp only [List.length_cons] at hlenm ⊢; omega)
        dsimp only at hrw hpost
        rcases hP : (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB).receive
          (gs_m.st .A) (b0 :: bs) rc with _ | ⟨g', t', i', m'⟩
        · rw [cliDeliverRPure_reject _ _ _ _ _ _ r_cli
            (Bool.or_eq_false_iff.mp
            hf_cli).1 hr_cli rfl (by show cliPqReceive _ _ _ _ _ _ _ _ = none; rw [hbinA, hrw, hP]; rfl),
            cliDeliverRPure_reject _ _ _ _ _ _ r_m
              (Bool.or_eq_false_iff.mp hf).1 hr_m rfl (by show Option.map _ _ = _; rw [hP]; rfl)]
          dsimp only [cliAliceAdapterUpdate]
          rw [hds_same, he2e_same]
          exact ⟨rfl, hR, hRem⟩
        · rw [cliDeliverRPure_accept _ _ _ _ _ _ r_cli _ _ _ _
            (Bool.or_eq_false_iff.mp
            hf_cli).1 hr_cli rfl (by show cliPqReceive _ _ _ _ _ _ _ _ = _; rw [hbinA, hrw, hP]; rfl),
            cliDeliverRPure_accept _ _ _ _ _ _ r_m _ _ _ _
              (Bool.or_eq_false_iff.mp hf).1 hr_m rfl (by show Option.map _ _ = _; rw [hP]; rfl)]
          have hBacc : im.bobAccepted = true := by
            by_contra hn
            have := h_trA0 (by simpa using hn) r_m hmem
            rw [hsat.1] at this
            cases this
          obtain ⟨hgp, hgppk, hgid, hgrem, hgact⟩ := hpost g' t' i' m' hP
          obtain ⟨hInstRel',
            hInstRem'⟩ :=
            cliAdapterInstRel_of_alice_accept hInstRel hInstRem hgs_cli hgs_m hCorr hBacc g' r_m.pos hgp hgppk
            hgid hgrem hgact
          dsimp only [cliAliceAdapterUpdate]
          rw [hpos]
          exact ⟨by simp only [h_ch], cliAdapterDrvRel_update_inst_ad hRel hi_cli _ _ im im_e2e inst true rfl hinst_ad (by simp) (fun _ _ => rfl) (fun k hk => by simp [hk]) hInstRel',
            cliAdapterDrvRemoteIdInv_update_inst hRem i _ _ _ _ hInstRem'⟩
      · have hbad : ∀ body', t :: body = wireWhisper :: body' → body' = [] ∨ (bhDecodePreKeyMsgE body').isSome :=
          fun body' h => by
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          by_cases h0 : body = []
          · exact Or.inl h0
          right
          by_contra h1
          exact hgood ⟨rfl, h0, by simpa using h1⟩
        have hcli_eq : (if (bhDecodePreKeyMsgE (t :: body)).isSome = true then pure ((none, ds_cli), st_cli)
            else (SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
              1) qep (bhConfigSpkS decT encT) (.inl (.inl (.inr (.A, t :: body))))).run gs_cli >>= fun x =>
              pure ((x.1,
                { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli)) = pure ((none, ds_cli), st_cli) := by
          have hin : (gs_cli.win || (gs_cli.inTransit Party.A.other (t :: body)).isNone) = true := by
            simp only [SM.GameState.inTransit, Party.other,
              cliAdapterTrans_find?_B_none h_tr _ (List.cons_ne_nil _ _) hbad, Option.isNone_none, Bool.or_true]
          split_ifs <;> [rfl; (rw [cliOracleImplR_deliver_run]; simp only [hin, ↓reduceIte, pure_bind, hds_same])]
        rw [hcli_eq]
        by_cases ht : t = wireWhisper
        · subst ht
          rcases body with _ | ⟨b0, bs⟩
          · simp only [beq_self_eq_true, ↓reduceIte]
            exact cliAdapterStepCoupledRem_ret _ _ _ _ _ hR hRem
          · have hdb : (bhDecodePreKeyMsgE (b0 :: bs)).isSome = true :=
              (hbad (b0 :: bs) rfl).resolve_left (List.cons_ne_nil _ _)
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [he2e_run (b0 :: bs)]
            simp only [hdb, ↓reduceIte, pure_bind, cliAliceAdapterUpdate]
            exact cliAdapterStepCoupledRem_ret _ _ _ _ _ hR hRem
        · simp only [show (t == wireWhisper) = false by simpa using ht, Bool.false_eq_true, ↓reduceIte]
          exact cliAdapterStepCoupledRem_ret _ _ _ _ _ hR hRem

theorem cliDrvSM_adapter_coupling_dl_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A,
        c)))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_dl_A run X W qep decT encT ext ki hCli hRel hRem i c hq_pos).toStepCoupled

open CryptoVerification.E2E.BhAdapterIjHelpersV1 in
/-- SM Alice inject step coupling. -/
theorem cliDrvSM_adapter_couplingRem_ij_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.A, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inr (.A,
        c))⟩)).run σ_ad).run σ_e2e) := by
  cases hClean : bhDrvInstClean ds_cli i
  · exact cliDrvSM_adapter_couplingRem_not_clean run X W qep decT encT ext ki hRel hRem i _ hClean
  · by_cases hi_cli : i < ds_cli.bhInsts.length
    swap
    · exact cliDrvSM_adapter_couplingRem_oob run X W qep decT encT ext ki hRel hRem i _ (Nat.le_of_not_lt hi_cli)
    have hq_i := hq_pos hi_cli
    have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
    obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    have hInstRem := hRem i hi_e2e hi_mb
    set bi := ds_cli.bhInsts[i]; set d := σ_e2e.insts[i]; set im := ds_cli.instMeta[i]; set im_e2e := σ_e2e.instMeta[i]
    have hbi_opt : ds_cli.bhInsts[i]? = some bi := List.getElem?_eq_getElem hi_cli
    have hd_opt : σ_e2e.insts[i]? = some d := List.getElem?_eq_getElem hi_e2e
    have him_opt : ds_cli.instMeta[i]? = some im := List.getElem?_eq_getElem hi_mb
    have hime_opt : σ_e2e.instMeta[i]? = some im_e2e := List.getElem?_eq_getElem hi_me
    have hClean_e2e := (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean
    have hgs := hInstRel.gs_rel
    cases hgs_cli : bi.gs with
    | none =>
      rw [hgs_cli] at hgs
      exact False.elim hgs
    | some gs_cli =>
    cases hgs_m : d.gs with
    | none =>
      rw [hgs_cli, hgs_m] at hgs
      exact False.elim hgs
    | some gs_m =>
    rw [hgs_cli, hgs_m] at hgs
    rcases hgs with ⟨_, hrest⟩
    simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨_, h_win, h_ep, _, _, _, h_comp, h_tL, _, _, h_tr, -, -, -, -, -, -, -, h_cpA0, h_tL0,
      -, h_stA, -, -, h_pA, -, h_actA, -⟩
    have hRem_m := hInstRem gs_m hgs_m (by simp [hCorr])
    have hR := cliAdapterDrvRel_decrement_i hRel i
    have hds_same : { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli }, instMeta := ds_cli.instMeta.set i im } = ds_cli := bhDrvState_set_same_gs ds_cli i hi_cli hi_mb gs_cli hgs_cli
    have he2e_same :
      { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some gs_m }, instMeta := σ_e2e.instMeta.set i im_e2e } =
      σ_e2e := bhE2EDrvState_set_same_gs σ_e2e i hi_e2e hi_me gs_m hgs_m
    have hbinA : gs_cli.st .A = binStateOfUnderExtras (fun _ => bhInstExtrasA inst) (gs_m.st .A) := by
      rw [h_stA]
      simp only [bhBinStateOfParty, h_pA]
    have hsafe : gs_cli.safeInj (2 + 1) = gs_m.safeInj (2 + 1) := by
      simp only [SM.GameState.safeInj, h_tL, h_ep]
    have hrcv_cli_eq : ∀ (body' : Bytes) (rc : BitVec 256), (wireWhisper :: body').length < 2 ^ 32 →
      (wireWhisper :: body').length ≤ stdinCapBytes →
        (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .A)
          (wireWhisper :: body') rc =
          ((paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB).receive
            (gs_m.st .A) body' rc).map
            (fun (g', t', idx', pt') => (binStateOfUnderExtras (fun _ => bhInstExtrasA inst) g', t', idx',
              padOrTruncatePlain ℓ pt')) := fun body' rc hc32 hcap => by
      show cliPqReceive _ _ _ _ _ _ _ _ = _
      rw [hbinA]
      exact (cliPqReceive_A_whisper_props hCli hq_i hInstRel (gs_m.st .A) body' rc h_pA hRem_m.1 h_actA hc32 hcap).1
    have hcli_noop : ∀ c_cli : Bytes, (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c_cli = false →
        ((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
          1) qep (bhConfigSpkS decT encT) (.inl (.inr (.A, c_cli)))).run gs_cli >>= fun x =>
          pure ((x.1,
            { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli)) = pure ((none, ds_cli), st_cli) :=
      fun _ hinj => by
        rw [cliOracleImplR_inject_run]
        simp only [hinj, Bool.not_false, Bool.or_true, ↓reduceIte, pure_bind, hds_same]
    have hboth_rej : ∀ (c_cli c_m : Bytes) (upd : Option (SM.RecvResult (Plain ℓ)) → CliAdapterState S),
        upd none = σ_ad → upd (some .rejected) = σ_ad →
        ((gs_cli.win || (gs_cli.inTransit Party.A.other c_cli).isSome || !(gs_cli.safeInj (2 +
          1)) || !((bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c_cli)) =
          (gs_m.win || (gs_m.inTransit Party.A.other c_m).isSome || !(gs_m.safeInj (2 +
            1)) || !((configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK c_m))) →
        (∀ rc, (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .A) c_cli rc =
          none) →
        (∀ rc, (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive (gs_m.st .A) c_m rc = none) →
        cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
          ((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
            1) qep (bhConfigSpkS decT encT) (.inl (.inr (.A, c_cli)))).run gs_cli >>= fun x =>
            pure ((x.1,
              { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli))
          ((SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
            (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
            1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inr (.A, c_m)))).run gs_m >>= fun x =>
            pure ((x.1, upd x.1),
              { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im_e2e })) := fun c_cli c_m upd hu0 hu1 hg hrb hrm =>
      cliAdapterStepCoupledRem_deliver _ _ _ _ gs_cli gs_m
        (fun rc => injectPost (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
          1) qep (bhConfigSpkS decT encT) gs_cli .A c_cli rc)
        (fun rc => injectPost (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
          1) qep (configRefuseEarlyBobCorr decT encT) gs_m .A c_m rc)
        (cliOracleImplR_inject_run _ _ _ _ _ _ _) (cliOracleImplR_inject_run _ _ _ _ _ _ _) hg _ _
        (fun _ => by dsimp only; rw [hu0, hds_same, he2e_same]; exact ⟨rfl, hR, hRem⟩)
        (fun _ rc => by simp only [injectPost, hrb rc, hrm rc]; rw [hu1, hds_same, he2e_same]; exact ⟨trivial, hR, hRem⟩)
    have hcli_run : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.A, c))⟩).run ds_cli).run st_cli) =
        if c.head? == some wirePrekey then pure ((none, ds_cli), st_cli)
        else (((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
          1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT) (.inl (.inr (.A, c)))).run gs_cli) >>= fun x =>
          pure ((x.1,
            { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli)) :=
      cliDrvSM_clean_A_ij_run run W qep decT encT ext ds_cli st_cli i bi im gs_cli c hClean hbi_opt him_opt hgs_cli
    have he2e_run : ∀ c', (bhDecodePreKeyMsgE c').isSome = false →
      bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inr (.A, c'))) =
        (SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
          1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inr (.A, c')))).run gs_m >>= fun x =>
          pure ((none, x.1, none),
            { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im_e2e }) := fun c' hdc => by
      have h1 := bhE2EStepLocalSm_clean_A_ij_run W.C W.Q.K qep decT encT σ_e2e i d im_e2e gs_m hClean_e2e hd_opt
        hime_opt hgs_m c'
      simpa only [hdc, Bool.false_eq_true, ↓reduceIte] using h1
    rw [cliComposedAdapterImplWith_ij_A_run, hcli_run]
    rcases c with _ | ⟨t, body⟩
    · have hdec : bhDecodePreKeyMsgE ([] : Bytes) = none := by unfold bhDecodePreKeyMsgE; rfl
      dsimp only
      simp only [List.head?_nil, reduceCtorEq, beq_iff_eq, ↓reduceIte]
      rw [hcli_noop [] (by simp [bhConfigSpkS, bhInjOK, hdec])]
      exact cliAdapterStepCoupledRem_ret _ _ _ _ _ hR hRem
    · by_cases ht : t = wireWhisper
      · subst ht
        have hdc : bhDecodePreKeyMsgE (wireWhisper :: body) = none := bhDecodePreKeyMsgE_head_ne _ _ (by decide)
        have hne_pk : ((wireWhisper :: body).head? == some wirePrekey) = false := by
          simp [wireWhisper, wirePrekey]
        dsimp only
        simp only [beq_self_eq_true, ↓reduceIte, hne_pk, Bool.false_eq_true]
        by_cases hcs : (decide ((wireWhisper :: body).length ≤
          stdinCapBytes) && shortCiphertext (wireWhisper :: body)) = true
        · simp only [hcs, ↓reduceIte]
          have hcap := of_decide_eq_true (Bool.and_eq_true_iff.mp hcs).1
          have hshort := (Bool.and_eq_true_iff.mp hcs).2
          have hc32 := of_decide_eq_true hshort
          rcases hdb : bhDecodePreKeyMsgE body with _ | mb
          · rcases body with _ | ⟨b0, bs⟩
            · simp only [List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true]
              rw [he2e_run _ (by rw [bhDecodePreKeyMsgE_head_ne _ _ (by decide)]; rfl)]
              simp only [bind_assoc, pure_bind]
              refine hboth_rej _ _ (fun _ =>
                σ_ad) rfl rfl ?_ (fun rc => by rw [hrcv_cli_eq [] rc hc32 hcap, params_receive_nil]; rfl)
                (fun _ => by simp only [sessionSchemeFixedSpk, params_receive_wireWhisper_cons, Option.map_none])
              rw [show gs_cli.inTransit Party.A.other [wireWhisper] =
                none from cliAdapterTrans_find?_B_none h_tr _ (List.cons_ne_nil _ _) (fun _ h =>
                Or.inl (List.cons.inj h).2.symm),
                show gs_m.inTransit Party.A.other [wireWhisper,
                  wireWhisper] = none from cliAdapterTrans_find?_m_ww_none h_tr _ _, hsafe, h_win,
                show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK [wireWhisper] =
                  true by simp [bhConfigSpkS, bhInjOK, stdinCapBytes, hdc, shortCiphertext, ratchetKeyAdmissible],
                show (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK [wireWhisper, wireWhisper] = true by simp [configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyAdmissible]]
            · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              rw [he2e_run _ (by rw [hdb]; rfl)]
              simp only [bind_assoc, pure_bind]
              have hfind := cliAdapterTrans_find?_B_whisper h_tr (b0 :: bs) (List.cons_ne_nil _ _)
              have hcond :
                (gs_cli.win || (gs_cli.inTransit Party.A.other (wireWhisper :: b0 :: bs)).isSome || !(gs_cli.safeInj
                (2 + 1)) || !((bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: b0 :: bs))) =
                  (gs_m.win || (gs_m.inTransit Party.A.other (b0 :: bs)).isSome || !(gs_m.safeInj (2 +
                    1)) || !((configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
                    Plain ℓ) decT encT).injOK (b0 :: bs))) := by
                have hs := congrArg Option.isSome hfind
                simp only [Option.isSome_map] at hs
                rw [h_win,
                  show (gs_cli.inTransit Party.A.other (wireWhisper :: b0 :: bs)).isSome =
                  (gs_m.inTransit Party.A.other (b0 :: bs)).isSome from hs, hsafe,
                  show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: b0 :: bs) =
                    (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
                    Plain ℓ) decT encT).injOK
                    (b0 :: bs) by simp only [bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort, Bool.true_and, beq_self_eq_true, ↓reduceIte, configRefuseEarlyBobCorr, configR1OnCurve]]
              refine cliAdapterStepCoupledRem_deliver _ _ _ _ gs_cli gs_m
                (fun rc => injectPost (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
                  1) qep (bhConfigSpkS decT encT) gs_cli .A (wireWhisper :: b0 :: bs) rc)
                (fun rc =>
                  injectPost
                  (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
                  (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
                  1) qep (configRefuseEarlyBobCorr decT encT) gs_m .A (b0 :: bs) rc)
                (cliOracleImplR_inject_run _ _ _ _ _ _ _) (cliOracleImplR_inject_run _ _ _ _ _ _ _) hcond _ _
                (fun _ => by dsimp only [cliAliceAdapterUpdate]; rw [hds_same, he2e_same]; exact ⟨rfl, hR, hRem⟩)
                  (fun _ rc => ?_)
              obtain ⟨-,
                hpost⟩ :=
                cliPqReceive_A_whisper_props hCli hq_i hInstRel (gs_m.st .A)
                (b0 :: bs) rc h_pA hRem_m.1 h_actA hc32 hcap
              rcases hP : (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB).receive
                (gs_m.st .A) (b0 :: bs) rc with _ | ⟨g', t', i', m'⟩
              · simp only [injectPost, show (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .A) (wireWhisper :: b0 :: bs) rc = none by rw [hrcv_cli_eq _ rc hc32 hcap, hP]; rfl,
                  show (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive (gs_m.st .A) (b0 :: bs) rc = none by show Option.map _ _ = _; rw [hP]; rfl]
                dsimp only [cliAliceAdapterUpdate]
                rw [hds_same, he2e_same]
                exact ⟨trivial, hR, hRem⟩
              · have htriv : gs_cli.trivial (2 + 1) ⟨Party.A.other, t', i'⟩ = gs_m.trivial (2 + 1) ⟨Party.A.other,
                  t', i'⟩ := by
                  simp only [SM.GameState.trivial, h_comp, h_tL,
                    cliAdapterTrans_any_pos h_tr (fun p => p == ⟨Party.A.other, t', i'⟩)]
                simp only [injectPost, show (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .A) (wireWhisper :: b0 :: bs) rc = some (binStateOfUnderExtras (fun _ => bhInstExtrasA inst) g', t', i', padOrTruncatePlain ℓ m') by rw [hrcv_cli_eq _ rc hc32 hcap, hP]; rfl,
                  show (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive (gs_m.st .A) (b0 :: bs) rc = some (g', t', i', padOrTruncatePlain ℓ m') by show Option.map _ _ = _; rw [hP]; rfl,
                  htriv, show (bhConfigSpkS (Msg := Plain ℓ) decT encT).base.injectFull t' = (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).base.injectFull t' from rfl]
                by_cases hq : qep + 1 < t'
                · simp only [hq, ↓reduceIte]
                  dsimp only [cliAliceAdapterUpdate]
                  rw [hds_same, he2e_same]
                  exact ⟨trivial, hR, hRem⟩
                · simp only [hq, ↓reduceIte]
                  by_cases htr : gs_m.trivial (2 + 1) ⟨Party.A.other, t', i'⟩ = true
                  · simp only [htr, ↓reduceIte]
                    have hBacc : im.bobAccepted = true := by
                      by_contra hn
                      have hn' : (!im.bobAccepted) = true := by simpa using hn
                      have h' := htr
                      simp [SM.GameState.trivial, h_tL0 hn', SM.healedBy] at h'
                      have := h_cpA0 hn' _ h'
                      simp [Party.other] at this
                    obtain ⟨hgp, hgppk, hgid, hgrem, hgact⟩ := hpost g' t' i' m' hP
                    obtain ⟨hInstRel',
                      hInstRem'⟩ :=
                      cliAdapterInstRel_of_alice_accept hInstRel hInstRem hgs_cli hgs_m hCorr hBacc g' ⟨Party.A.other,
                      t', i'⟩ hgp hgppk hgid hgrem hgact
                    dsimp only [cliAliceAdapterUpdate]
                    exact ⟨trivial,
                      cliAdapterDrvRel_update_inst_ad hRel hi_cli _ _ im im_e2e inst true rfl hinst_ad (by simp)
                      (fun _ _ => rfl) (fun k hk => by simp [hk]) hInstRel',
                      cliAdapterDrvRemoteIdInv_update_inst hRem i _ _ _ _ hInstRem'⟩
                  · simp only [htr, Bool.false_eq_true, ↓reduceIte]
                    by_cases hfull : (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
                      Plain ℓ) decT encT).base.injectFull t' = true
                    · simp only [hfull, ↓reduceIte]
                      dsimp only [cliAliceAdapterUpdate]
                      obtain ⟨hInstRel',
                        hInstRem'⟩ :=
                        cliAdapterInstRel_set_win
                        (cliAdapterInstRel_mono_q_rem hInstRel (Nat.sub_le _ _)) hInstRem hgs_cli hgs_m
                      exact ⟨trivial,
                        cliAdapterDrvRel_update_inst_ad hRel hi_cli _ _ im im_e2e inst
                        (σ_ad.2.1 i) rfl hinst_ad rfl (fun _ _ => rfl) (fun _ _ => rfl) hInstRel',
                        cliAdapterDrvRemoteIdInv_update_inst hRem i _ _ _ _ hInstRem'⟩
                    · simp only [hfull, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [cliAliceAdapterUpdate]
                      rw [hds_same, he2e_same]
                      exact ⟨trivial, hR, hRem⟩
          · rcases body with _ | ⟨b0, bs⟩
            · rw [show bhDecodePreKeyMsgE ([] : Bytes) = none by unfold bhDecodePreKeyMsgE; rfl] at hdb
              cases hdb
            by_cases hb0 : b0 = wirePrekey
            swap
            · rw [bhDecodePreKeyMsgE_head_ne _ _ hb0] at hdb
              cases hdb
            subst hb0
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [he2e_run _ (by rw [bhDecodePreKeyMsgE_head_ne _ _ (by decide)]; rfl)]
            simp only [bind_assoc, pure_bind]
            refine hboth_rej _ _ (cliAliceAdapterUpdate σ_ad i) rfl rfl ?_
              (fun rc => by rw [hrcv_cli_eq _ rc hc32 hcap, params_receive_wirePrekey_cons]; rfl)
              (fun _ => by simp only [sessionSchemeFixedSpk, params_receive_wireWhisper_cons, Option.map_none])
            rw [show gs_cli.inTransit Party.A.other (wireWhisper :: wirePrekey :: bs) =
              none from cliAdapterTrans_find?_B_none h_tr _ (List.cons_ne_nil _ _) (fun _ h =>
              Or.inr (by obtain ⟨-, rfl⟩ := List.cons.inj h; rw [hdb]; rfl)),
              show gs_m.inTransit Party.A.other (wireWhisper :: wirePrekey :: bs) =
                none from cliAdapterTrans_find?_m_ww_none h_tr _ _, hsafe, h_win,
              show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: wirePrekey :: bs) =
                true by simp only [bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort, Bool.true_and, beq_self_eq_true, ↓reduceIte, ratchetKeyOnCurve_wirePrekey_cons],
              show (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: wirePrekey :: bs) = true by simp only [configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyOnCurve_wireWhisper_cons]]
        · have hinj : (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: body) = false :=
            Bool.eq_false_iff.mpr fun h =>
              hcs (by unfold bhConfigSpkS bhInjOK at h; dsimp only at h; simp only [Bool.and_eq_true] at h ⊢; exact h.1)
          simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ↓reduceIte]
          rw [hcli_noop _ hinj]
          exact cliAdapterStepCoupledRem_ret _ _ _ _ _ hR hRem
      · have htb : (t == wireWhisper) = false := by simpa using ht
        dsimp only
        simp only [htb, Bool.false_eq_true, ↓reduceIte]
        by_cases htp : (t == wirePrekey) = true
        · have hhd : ((t :: body).head? == some wirePrekey) = true := by
            simp [beq_iff_eq.mp htp]
          simp only [hhd, ↓reduceIte]
          exact cliAdapterStepCoupledRem_ret _ _ _ _ _ hR hRem
        · have htpf : (t == wirePrekey) = false := by simpa using htp
          have hhd : ((t :: body).head? == some wirePrekey) = false := by
            simpa using htpf
          simp only [hhd, Bool.false_eq_true, ↓reduceIte]
          have hdn : bhDecodePreKeyMsgE (t :: body) = none :=
            bhDecodePreKeyMsgE_head_ne t body (by simpa using htpf)
          rw [hcli_noop _ (by simp [bhConfigSpkS, bhInjOK, hdn, htb, htpf])]
          exact cliAdapterStepCoupledRem_ret _ _ _ _ _ hR hRem

theorem cliDrvSM_adapter_coupling_ij_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.A, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inr (.A,
        c))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_ij_A run X W qep decT encT ext ki hCli hRel hRem i c hq_pos).toStepCoupled

end AliceRecvAndInject

end CryptoVerification.E2E
