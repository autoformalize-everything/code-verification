/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.CliPqAdapterCoupling -- proof-setup: allow-public-import
import Computational.Proofs.E2E.BhKindCouplingV1
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.CliPqKeyIndStepCore
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.E2E.ComposedKeyIndHop
import LibsignalBinary.UntrustedSpecs.E2E.Pqxdh

public section

/-!
# The `startDR` step of the CLI-to-model adapter coupling

Proves `cliStartStepBridgeProp_holds`, coupling `cliDrvStart` and `cliComposedAdapterImplWith` on a
`.startDR sid` control query and establishing `CliAdapterInstRel` for newly promoted instances.
-/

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
  CryptoVerification.LibsignalCli.Entry

private def adapterStartDRRun {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (sid : SignalPqxdh.SessionId S)
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    ProbComp ((Option ℕ × CliAdapterState S) × BHE2EDrvState S ℓ) := do
  let (idx?, σ_e2e') ← compositionLocalStart ki C K (some σ_e2e.b) σ_e2e sid
  match idx? with
  | none => return ((none, σ_ad), σ_e2e')
  | some idx =>
    match (bhShallowStepMirrorGuard (.inr (σ_ad.2.2, sid))).2 with
    | none => return ((some idx, σ_ad), σ_e2e')
    | some inst => return ((some idx, ((fun j => if j = idx then some inst else σ_ad.1 j), σ_ad.2)), σ_e2e')

private theorem cliComposedAdapterImplWith_startDR_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (sid : SignalPqxdh.SessionId S)
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inl (.inr (.startDR sid)))).run σ_ad).run σ_e2e) =
      adapterStartDRRun (ℓ := ℓ) ki C K sid σ_ad σ_e2e := by
  unfold adapterStartDRRun
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr
    (.inl (.inr (.startDR sid))))).run σ_ad)).run σ_e2e = _
  have hAd : ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inl (.inr (.startDR sid))))).run σ_ad) =
      ((liftM ((unifSpec +
        bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inr (.startDR sid))))) : OracleComp _ (Option ℕ)) >>=
        fun idx? =>
        match idx? with | none => pure (none, σ_ad) | some idx => match (bhShallowStepMirrorGuard (.inr (σ_ad.2.2, sid))).2 with | none => pure (some idx, σ_ad) | some inst => pure (some idx, ((fun j => if j = idx then some inst else σ_ad.1 j), σ_ad.2))) := by
    dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget]
    congr 1
    funext idx?
    cases idx? with
    | none => rfl
    | some idx =>
      dsimp only
      rcases (bhShallowStepMirrorGuard (.inr (σ_ad.2.2, sid))).2 with _ | inst <;> rfl
  rw [hAd]
  simp only [simulateQ_bind, StateT.run_bind]
  congr 1
  · simp only [simulateQ_query, OracleSpec.query_def]
    dsimp [OracleQuery.cont, OracleQuery.input]
    rw [id_map]
    unfold cliE2EDrvImplWith
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, StateT.run_monadLift,
      monadLift_self, bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
  · funext ⟨idx?, σ_e2e'⟩
    cases idx? with
    | none => simp [simulateQ_pure, StateT.run_pure]
    | some idx =>
      dsimp only
      rcases (bhShallowStepMirrorGuard (.inr (σ_ad.2.2,
        sid))).2 with _ | inst <;> simp [simulateQ_pure, StateT.run_pure]

/-- Under `CliAdapterDrvRel`, the CLI promotion guard `bhDrvGuard` agrees with `bhE2EGuard`. -/
theorem bhDrvGuard_eq_bhE2EGuard_of_cliRel {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (sid : SignalPqxdh.SessionId S) : bhDrvGuard ds_cli sid = bhE2EGuard σ_e2e sid := by
  unfold bhDrvGuard bhE2EGuard
  have hElem : ∀ (i : ℕ) bi d, ds_cli.bhInsts[i]? = some bi → σ_e2e.insts[i]? = some d → bi.sid = d.sid ∧
    bi.hdr = d.hdr := fun i bi d hbi hd => by
    have hi_cli : i < ds_cli.bhInsts.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hbi
      cases hbi
    have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    obtain ⟨_, _, hInst⟩ :=
      hRel.insts_rel i hi_cli hi_e2e (hRel.meta_cli_len_eq.symm ▸ hi_cli) (hRel.meta_e2e_len_eq.symm ▸ hi_e2e)
    exact ⟨(Option.some.inj ((List.getElem?_eq_getElem hi_cli).symm.trans hbi)) ▸ (Option.some.inj
      ((List.getElem?_eq_getElem hi_e2e).symm.trans hd)) ▸ hInst.sid_eq.1,
      (Option.some.inj ((List.getElem?_eq_getElem hi_cli).symm.trans hbi)) ▸
        (Option.some.inj ((List.getElem?_eq_getElem hi_e2e).symm.trans hd)) ▸ hInst.hdr_eq.1⟩
  rw [cli_list_any_eq_of_getElem?_rel ds_cli.bhInsts σ_e2e.insts hRel.insts_len_eq
    (fun i bi d hbi hd => by rw [(hElem i bi d hbi hd).1]),
      congrArg ModelDriverBase.sends hRel.base_e2e_eq]
  cases σ_e2e.insts.any (fun d => d.sid == sid)
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    cases σ_e2e.sends.find? (fun (s, _, _) => s == sid) with
    | none => rfl
    | some x =>
      rcases x with ⟨s0, bnd, hdr⟩
      dsimp only
      rw [cli_list_any_eq_of_getElem?_rel ds_cli.bhInsts σ_e2e.insts hRel.insts_len_eq
        (fun i bi d hbi hd => by rw [(hElem i bi d hbi hd).2]),
        congrArg ModelDriverBase.bundles hRel.base_e2e_eq, congrArg ModelDriverBase.prins hRel.base_e2e_eq,
        hRel.base_e2e_eq, hRel.corrPrins_eq, hRel.instMeta_eq, hRel.consumedOpks_eq]
      rfl
  · rfl

theorem stepMirrorGuard_of_bhDrvGuard_eq_some {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (_decT : PublicKey → Option Pt) (_encT : Pt → PublicKey)
    (ds_cli : ModelDriverState S ℓ) (drv : ModelDriverBase S) (sid : SignalPqxdh.SessionId S)
    (hdr : SignalPqxdh.HandshakeHdr) (bnd : SignalPqxdh.PreKeyBundleInput)
    (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv) (hDrv : drv = ds_cli.toModelDriverBase)
    (hGuard : bhDrvGuard ds_cli sid = some (hdr, bnd, (u_resp, j_resp))) :
    (bhShallowStepMirrorGuard (.inr (drv, sid))).2 =
      some { sid := sid, u_resp := u_resp, hdr := hdr, idB := bnd.ikB, bobRemoteRegId := bhInitRegId sid } := by
  subst hDrv
  unfold bhDrvGuard at hGuard
  dsimp only [bhShallowStepMirrorGuard]
  split_ifs at hGuard with hSid
  cases hSends : ds_cli.sends.find? (fun (s, _, _) => s == sid) with
  | none => simp [hSends] at hGuard
  | some x =>
    rcases x with ⟨s0, bnd0, hdr0⟩
    rw [hSends] at hGuard
    dsimp only at hGuard ⊢
    split_ifs at hGuard with hEk
    cases hBnd : ds_cli.bundles.find? (fun ((_, j), (spkB,
      pqspkB)) => spkB == bnd0.spkB && pqspkB == bnd0.pqspkB && hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId ==
      UInt32.ofNat j.val) with
    | none => simp [hBnd] at hGuard
    | some y =>
      rcases y with ⟨⟨u0, j0⟩, pkPair⟩
      rw [hBnd] at hGuard
      dsimp only at hGuard ⊢
      split_ifs at hGuard with hOk
      simp only [Option.some.injEq, Prod.mk.injEq] at hGuard
      rcases hGuard with ⟨rfl, rfl, rfl, rfl⟩
      simp [((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hOk).1).1]

theorem bhDrvGuard_eq_some_facts {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds : ModelDriverState S ℓ} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {bnd : SignalPqxdh.PreKeyBundleInput} {u_resp : Fin S.N_id} {j_resp : Fin S.N_recv}
    (hGuard : bhDrvGuard ds sid = some (hdr, bnd, (u_resp, j_resp))) :
    (sid, bnd, hdr) ∈ ds.sends ∧ ((u_resp, j_resp), (bnd.spkB, bnd.pqspkB)) ∈ ds.bundles ∧
    hdr.spkId = UInt32.ofNat j_resp.val ∧ hdr.pqspkId = UInt32.ofNat j_resp.val ∧
    (u_resp, bnd.ikB) ∈ ds.prins ∧ bhBaseOpkOk ds.toModelDriverBase u_resp j_resp bnd = true ∧
    bhOpkAvailable ds.instMeta ds.consumedOpks u_resp j_resp bnd = true := by
  unfold bhDrvGuard at hGuard
  split_ifs at hGuard with hSid
  cases hSends : ds.sends.find? (fun (s, _, _) => s == sid) with
  | none => simp [hSends] at hGuard
  | some x =>
    rcases x with ⟨s0, bnd0, hdr0⟩
    rw [hSends] at hGuard
    dsimp only at hGuard
    split_ifs at hGuard with hEk
    cases hBnd : ds.bundles.find? (fun ((_, j), (spkB,
      pqspkB)) => spkB == bnd0.spkB && pqspkB == bnd0.pqspkB && hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId ==
      UInt32.ofNat j.val) with
    | none => simp [hBnd] at hGuard
    | some y =>
      rcases y with ⟨⟨u0, j0⟩, ⟨spk0, pqspk0⟩⟩
      rw [hBnd] at hGuard
      dsimp only at hGuard
      split_ifs at hGuard with hOk
      simp only [Option.some.injEq, Prod.mk.injEq] at hGuard
      rcases hGuard with ⟨rfl, rfl, rfl, rfl⟩
      have hs_eq : s0 = sid := by simpa using List.find?_some hSends
      subst s0
      have hb_pred := List.find?_some hBnd
      simp only [Bool.and_eq_true, beq_iff_eq] at hb_pred
      rcases hb_pred with ⟨⟨⟨rfl, rfl⟩, hspkId⟩, hpqspkId⟩
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨u', pk'⟩, hprin_mem, rfl, rfl⟩, hopkOk⟩, hopkAvail⟩, _⟩
      exact ⟨List.mem_of_find?_eq_some hSends, List.mem_of_find?_eq_some hBnd, hspkId, hpqspkId, hprin_mem,
        hopkOk, hopkAvail⟩

theorem forall2_cliSpkBundles_map_reveal_right
    {spks₁ spks₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    (h : List.Forall₂ CliSpkBundleRel spks₁ spks₂) (target : ℕ × ℕ) :
    List.Forall₂ CliSpkBundleRel spks₁
      (spks₂.map (fun (idx, b) => if idx == target then (idx, { b with revealed := true }) else (idx, b))) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hhead _ ih =>
    rcases hhead with ⟨hidx, h1, h2, h3, h4, h5, h6⟩
    exact List.Forall₂.cons (by dsimp only; split_ifs <;> exact ⟨hidx, h1, h2, h3, h4, h5, h6⟩) ih

theorem revealSpkSk_unilateral_rel {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    {st_cli st_e2e : SignalPqxdh.KeyIndState S} (hSt : CliKeyIndStateRel P st_cli st_e2e)
    (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv) :
    ∃ (kr2 : SignalPqxdh.KeyIndResponse) (st2_e2e : SignalPqxdh.KeyIndState S),
      ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.revealSpkSk u_resp j_resp)).run st_e2e) =
        pure (kr2, st2_e2e) ∧ CliKeyIndStateRel P st_cli st2_e2e := by
  change ∃ kr2 st2_e2e, ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st_e2e) = pure (kr2,
    st2_e2e) ∧ CliKeyIndStateRel P st_cli st2_e2e
  unfold SignalPqxdh.pqxdhKeyIndImpl
  dsimp only
  cases hFind : st_e2e.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
  | none => exact ⟨.noneResp, st_e2e, by simp [hFind], hSt⟩
  | some x =>
    rcases x with ⟨_, bEntry⟩
    exact ⟨.spkSkResp bEntry.spkSk,
      { st_e2e with spkBundles := st_e2e.spkBundles.map (fun (idx, b) => if idx == (u_resp.val, j_resp.val) then (idx, { b with revealed := true }) else (idx, b)) },
      by simp [hFind, StateT.run_bind, StateT.run_set, StateT.run_pure],
      { hSt with
        spkBundles_rel := forall2_cliSpkBundles_map_reveal_right hSt.spkBundles_rel (u_resp.val, j_resp.val)
        tested_spkRevealed := fun s hs htest => let ⟨h1, h2⟩ := hSt.tested_spkRevealed s hs htest; ⟨h1, isSpkRevealed_map_reveal_of_true_cli P st_e2e.spkBundles (u_resp.val, j_resp.val) s.peerSpkPk h2⟩ }⟩

/-- Preservation of `CliAdapterKeyIndInv` across `testSession sid` + `revealSpkSk u_resp j_resp`
and appending a promoted instance (leaving `toModelDriverBase` and `initTapes` unchanged). -/
theorem cliAdapterKeyIndInv_of_test_and_revealSpk {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {W : PEParams} {st_cli : SignalPqxdh.KeyIndState S}
    {ds_cli ds_cli' : ModelDriverState S ℓ} (hInv : CliAdapterKeyIndInv S P W st_cli ds_cli)
    (sid : SignalPqxdh.SessionId S) (target : ℕ × ℕ)
    (hBase : ds_cli'.toModelDriverBase = ds_cli.toModelDriverBase)
    (hTapes : ds_cli'.initTapes = ds_cli.initTapes) (hCons : ds_cli'.consumedOpks = ds_cli.consumedOpks)
    (hMeta : ∀ im ∈ ds_cli.instMeta, im ∈ ds_cli'.instMeta) :
    let st2_cli : SignalPqxdh.KeyIndState S :=
      { st_cli with
        sessions := st_cli.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s),
        spkBundles := st_cli.spkBundles.map (fun (idx, b) => if idx == target then (idx,
          { b with revealed := true }) else (idx, b)) }
    CliAdapterKeyIndInv S P W st2_cli ds_cli' := by
  intro st2_cli
  have hPrins := congrArg ModelDriverBase.prins hBase
  have hBundles := congrArg ModelDriverBase.bundles hBase
  have hOpks := congrArg ModelDriverBase.opks hBase
  have hSends := congrArg ModelDriverBase.sends hBase
  have hSpkBwd : ∀ idx b', (idx, b') ∈ st2_cli.spkBundles → ∃ b, (idx,
    b) ∈ st_cli.spkBundles ∧ b'.spkSk = b.spkSk ∧ b'.spkPk = b.spkPk ∧ b'.pqspkPk = b.pqspkPk ∧ b'.pqspkSk =
    b.pqspkSk ∧ b'.spkSig = b.spkSig ∧ b'.pqspkSig = b.pqspkSig := fun idx b' hm => by
    rcases List.mem_map.mp hm with ⟨⟨idx0, b⟩, hb, heq⟩
    dsimp only at heq
    split_ifs at heq <;> (rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨b, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hSpkFwd : ∀ idx b, (idx, b) ∈ st_cli.spkBundles → ∃ b', (idx,
    b') ∈ st2_cli.spkBundles ∧ b.spkPk = b'.spkPk ∧ b.pqspkPk = b'.pqspkPk := fun idx b hb =>
    ⟨if idx == target then
      { b with revealed := true } else
      b, by have hm := List.mem_map_of_mem (f := fun (i, x) => if i == target then (i, { x with revealed := true }) else (i, x)) hb; dsimp only at hm; split_ifs at hm ⊢ <;> exact hm, by split_ifs <;> exact ⟨rfl, rfl⟩⟩
  have hSessBwd : ∀ s' ∈ st2_cli.sessions, ∃ s ∈ st_cli.sessions, s'.sid = s.sid ∧ s'.peerSpkPk = s.peerSpkPk ∧
    s'.drKeyReal = s.drKeyReal ∧ s'.drKeyRand = s.drKeyRand ∧ s'.hdr = s.hdr := fun s' hm => by
    rcases List.mem_map.mp hm with ⟨s, hs, heq⟩
    split_ifs at heq <;> (subst heq; exact ⟨s, hs, rfl, rfl, rfl, rfl, rfl⟩)
  have hSessFwd : ∀ s ∈ st_cli.sessions, ∃ s' ∈ st2_cli.sessions, s'.sid = s.sid ∧ s'.peerSpkPk = s.peerSpkPk ∧
    s'.hdr = s.hdr := fun s hs =>
    ⟨if s.sid == sid then { s with tested := true } else s,
      List.mem_map_of_mem hs, by split_ifs <;> exact ⟨rfl, rfl, rfl⟩⟩
  exact {
    prins_wf := hInv.prins_wf, prins_uniq := hInv.prins_uniq, opk_wf := hInv.opk_wf, opk_uniq := hInv.opk_uniq
    roCache_nil := hInv.roCache_nil, respSessions_wf := hInv.respSessions_wf
    spk_wf := fun idx b' hm => by
      obtain ⟨b, hb, h1, h2, h3, h4, h5, h6⟩ := hSpkBwd idx b' hm
      have hw := hInv.spk_wf idx b hb
      rw [h1, h2, h3, h4, h5, h6]
      exact hw
    spk_uniq := fun i₁ i₂ b₁' b₂' hm1 hm2 hi => by
      obtain ⟨b₁, hb1, e11, e12, e13, e14, e15, e16⟩ := hSpkBwd i₁ b₁' hm1
      obtain ⟨b₂, hb2, e21, e22, e23, e24, e25, e26⟩ := hSpkBwd i₂ b₂' hm2
      obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hInv.spk_uniq i₁ i₂ b₁ b₂ hb1 hb2 hi
      exact ⟨e11.trans (u1.trans e21.symm), e12.trans (u2.trans e22.symm), e13.trans (u3.trans e23.symm), e14.trans (u4.trans e24.symm), e15.trans (u5.trans e25.symm), e16.trans (u6.trans e26.symm)⟩
    opk_consumed_tracked := fun idx oe hm hc => (hInv.opk_consumed_tracked idx oe hm hc).imp (fun hL => hCons.symm ▸ hL) fun ⟨im, him, r⟩ => ⟨im, hMeta im him, r⟩
    ds_prins := fun u ik hm => hInv.ds_prins u ik (hPrins ▸ hm)
    prins_ds := fun idx e hm => let ⟨u, hu⟩ := hInv.prins_ds idx e hm; ⟨u, hPrins.symm ▸ hu⟩
    ds_bundles := fun slot spkB pqspkB hm => by
      obtain ⟨e, b, he, hb, h1, h2⟩ := hInv.ds_bundles slot spkB pqspkB (hBundles ▸ hm)
      obtain ⟨b', hb', h1', h2'⟩ := hSpkFwd _ b hb
      exact ⟨e, b', he, hb', h1.trans h1', h2.trans h2'⟩
    ds_opks := fun slot opkPk hm => hInv.ds_opks slot opkPk (hOpks ▸ hm)
    sessions_wf := fun s' hm => by
      obtain ⟨s, hs, _, _, h1, h2, _⟩ := hSessBwd s' hm
      have hw := hInv.sessions_wf s hs
      rw [h1, h2]
      exact hw
    sessions_uniq := fun s₁' s₂' hm1 hm2 hs => by
      obtain ⟨s₁, hs1, id1, sp1, dr1, _, hd1⟩ := hSessBwd s₁' hm1
      obtain ⟨s₂, hs2, id2, sp2, dr2, _, hd2⟩ := hSessBwd s₂' hm2
      obtain ⟨u1, u2, u3⟩ := hInv.sessions_uniq s₁ s₂ hs1 hs2 (id1.symm.trans (hs.trans id2))
      exact ⟨sp1.trans (u1.trans sp2.symm), dr1.trans (u2.trans dr2.symm), hd1.trans (u3.trans hd2.symm)⟩
    initTapes_wf := fun sid0 u_init bnd0 t_init hm => by
      obtain ⟨⟨s, hs, hsid0⟩, h1, h2, h3, h4⟩ := hInv.initTapes_wf sid0 u_init bnd0 t_init (hTapes ▸ hm)
      obtain ⟨s', hs', hsid', _, _⟩ := hSessFwd s hs
      exact ⟨⟨s', hs', hsid'.trans hsid0⟩, h1, h2, h3, h4⟩
    initTapes_uniq := fun sid0 u₁ b₁ t₁ u₂ b₂ t₂ hm1 hm2 => hInv.initTapes_uniq sid0 u₁ b₁ t₁ u₂ b₂ t₂ (hTapes ▸ hm1) (hTapes ▸ hm2)
    sends_wf := fun sid0 bnd0 hdr0 hm => by
      obtain ⟨⟨s, hs, hsid0, hpspk, hhdr0⟩, ⟨u_init, t_init, uEntry, ht_mem, hu_mem, hik_eq⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, hDer⟩ := hInv.sends_wf sid0 bnd0 hdr0 (hSends ▸ hm)
      obtain ⟨s', hs', hsid', hpspk', hhdr'⟩ := hSessFwd s hs
      exact ⟨⟨s', hs', hsid'.trans hsid0, hpspk'.trans hpspk, hhdr'.trans hhdr0⟩, ⟨u_init, t_init, uEntry, hTapes.symm ▸ ht_mem, hu_mem, hik_eq⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        fun sid' u_i bnd' t_i sEntry' uIdx uE htm hs_eq hs'm hs's hum hu_eq => by
          obtain ⟨sE, hsm, hse_sid, _, hse_dr, _, _⟩ := hSessBwd sEntry' hs'm
          obtain ⟨ss, henc, hek, hdr_eq⟩ := hDer sid' u_i bnd' t_i sE uIdx uE (hTapes ▸ htm) hs_eq hsm (hse_sid.symm.trans hs's) hum hu_eq
          exact ⟨ss, henc, hek, hse_dr.trans hdr_eq⟩⟩ }

private theorem cliAdapterKeyIndInv_of_consume_opk_start {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {W : PEParams} {st : SignalPqxdh.KeyIndState S}
    {ds : ModelDriverState S ℓ} (hInv : CliAdapterKeyIndInv S P W st ds)
    (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv) (opkId : SignalPqxdh.KeyId)
    {im0 : ModelDriverInstanceMeta S} (him0 : im0 ∈ ds.instMeta)
    (h1 : im0.respPrin = some u_resp) (h2 : im0.respSpkIdx = some j_resp) (h3 : im0.instOpkId? = some opkId) :
    CliAdapterKeyIndInv S P W
      { st with opkEntries := st.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
          if idx == (u_resp.val, j_resp.val, opkId.toNat) then (idx, { e with consumed := true }) else (idx, e)) } ds :=
  { hInv with
    opk_wf := fun idx o' hm => by
      rcases List.mem_map.mp hm with ⟨⟨i, o⟩, ho, heq⟩
      dsimp only at heq
      split_ifs at heq <;> (rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hInv.opk_wf i o ho)
    opk_uniq := fun i₁ i₂ o₁' o₂' hm1 hm2 hi => by
      rcases List.mem_map.mp hm1 with ⟨⟨j₁, o₁⟩, ho1, heq1⟩
      rcases List.mem_map.mp hm2 with ⟨⟨j₂, o₂⟩, ho2, heq2⟩
      dsimp only at heq1 heq2
      have h1' : j₁ = i₁ ∧ o₁'.opkSk = o₁.opkSk ∧ o₁'.opkPk = o₁.opkPk := by
        split_ifs at heq1 <;> (rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩)
      have h2' : j₂ = i₂ ∧ o₂'.opkSk = o₂.opkSk ∧ o₂'.opkPk = o₂.opkPk := by
        split_ifs at heq2 <;> (rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩)
      obtain ⟨hs, hp⟩ := hInv.opk_uniq j₁ j₂ o₁ o₂ ho1 ho2 (h1'.1.trans (hi.trans h2'.1.symm))
      exact ⟨h1'.2.1.trans (hs.trans h2'.2.1.symm), h1'.2.2.trans (hp.trans h2'.2.2.symm)⟩
    opk_consumed_tracked := fun idx oe hm hc => by
      rcases List.mem_map.mp hm with ⟨⟨i, o⟩, ho, heq⟩
      dsimp only at heq
      split_ifs at heq with hi
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨im0, him0, u_resp, j_resp, opkId, h1, h2, h3, beq_iff_eq.mp hi⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hInv.opk_consumed_tracked i o ho hc
    ds_opks := fun slot opkPk hm => by
      obtain ⟨o, ho, hpk⟩ := hInv.ds_opks slot opkPk hm
      exact ⟨if (slot.1.val, slot.2.1.val, slot.2.2.val) == (u_resp.val, j_resp.val,
        opkId.toNat) then { o with consumed := true } else o,
        by have hm := List.mem_map_of_mem (f := fun ((i,
          e) : (ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry) => if i == (u_resp.val, j_resp.val, opkId.toNat) then (i,
          { e with consumed := true }) else (i, e)) ho; dsimp only at hm; split_ifs at hm ⊢ <;> exact hm,
        by split_ifs <;> exact hpk⟩ }

theorem testSession_and_revealSpk_of_guard_some {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {W : PEParams} {st_cli st_e2e : SignalPqxdh.KeyIndState S}
    {ds_cli : ModelDriverState S ℓ} (hSt : CliKeyIndStateRel P st_cli st_e2e)
    (hInv : CliAdapterKeyIndInv S P W st_cli ds_cli) {sid : SignalPqxdh.SessionId S}
    {hdr : SignalPqxdh.HandshakeHdr} {bnd : SignalPqxdh.PreKeyBundleInput}
    {u_resp : Fin S.N_id} {j_resp : Fin S.N_recv}
    (hGuard : bhDrvGuard ds_cli sid = some (hdr, bnd, (u_resp, j_resp)))
    (hFresh : SignalPqxdh.isKeyIndSessionTestable st_cli sid = true) :
    ∃ (sFound : SignalPqxdh.KeyIndInitiatorEntry S) (respSpk0 : SignalPqxdh.SpkBundleEntry),
      let st1_cli : SignalPqxdh.KeyIndState S :=
        { st_cli with sessions := st_cli.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) }
      let st1_e2e : SignalPqxdh.KeyIndState S :=
        { st_e2e with sessions := st_e2e.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) }
      let st2_cli : SignalPqxdh.KeyIndState S :=
        { st1_cli with spkBundles := st_cli.spkBundles.map (fun (idx, b) => if idx == (u_resp.val, j_resp.val) then (idx, { b with revealed := true }) else (idx, b)) }
      let st2_e2e : SignalPqxdh.KeyIndState S :=
        { st1_e2e with spkBundles := st_e2e.spkBundles.map (fun (idx, b) => if idx == (u_resp.val, j_resp.val) then (idx, { b with revealed := true }) else (idx, b)) }
      sFound ∈ st_cli.sessions ∧ sFound.sid = sid ∧ sFound.peerSpkPk = bnd.spkB ∧ sFound.hdr = hdr ∧
      ((u_resp.val, j_resp.val), respSpk0) ∈ st_cli.spkBundles ∧
      st_cli.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) = some ((u_resp.val, j_resp.val),
        respSpk0) ∧
      respSpk0.spkPk = bnd.spkB ∧ respSpk0.pqspkPk = bnd.pqspkB ∧
      ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st_cli) = pure (.drKeyResp sFound.drKeyReal,
        st1_cli) ∧
      ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.testSession sid)).run st_e2e) = pure (.drKeyResp sFound.drKeyReal,
        st1_e2e) ∧
      ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st1_cli) =
        pure (.spkSkResp respSpk0.spkSk, st2_cli) ∧
      ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.revealSpkSk u_resp j_resp)).run st1_e2e) =
        pure (.spkSkResp respSpk0.spkSk, st2_e2e) ∧
      CliKeyIndStateRel P st2_cli st2_e2e := by
  obtain ⟨hSendsMem, hBundlesMem, _, _, _, _, _⟩ := bhDrvGuard_eq_some_facts hGuard
  obtain ⟨⟨sEntry, hsEntry_mem, hsEntry_sid, hsEntry_spk, hsEntry_hdr⟩, _⟩ := hInv.sends_wf sid bnd hdr hSendsMem
  obtain ⟨_, bResp, _, hbResp_mem, hbResp_spk, hbResp_pqspk⟩ := hInv.ds_bundles (u_resp,
    j_resp) bnd.spkB bnd.pqspkB hBundlesMem
  cases hFindS : st_cli.sessions.find? (fun e => e.sid == sid) with
  | none => exact absurd ((List.find?_eq_none.mp hFindS) sEntry hsEntry_mem) (by simp [hsEntry_sid])
  | some sFound =>
    have hsFound_mem := List.mem_of_find?_eq_some hFindS
    have hsFound_sid : sFound.sid = sid := by simpa using List.find?_some hFindS
    obtain ⟨hsFound_spk_eq, _,
      hsFound_hdr_eq⟩ := hInv.sessions_uniq sFound sEntry hsFound_mem hsEntry_mem (hsFound_sid.trans hsEntry_sid.symm)
    cases hFindB : st_cli.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
    | none => exact absurd ((List.find?_eq_none.mp hFindB) ((u_resp.val, j_resp.val), bResp) hbResp_mem) (by simp)
    | some x =>
      rcases x with ⟨idxFound, respSpk0⟩
      have hresp_mem0 := List.mem_of_find?_eq_some hFindB
      have hidx_eq : idxFound = (u_resp.val, j_resp.val) := by simpa using List.find?_some hFindB
      subst hidx_eq
      obtain ⟨_, hresp_spk_eq, hresp_pqspk_eq, _, _, _⟩ := hInv.spk_uniq _ _ respSpk0 bResp hresp_mem0 hbResp_mem rfl
      refine ⟨sFound, respSpk0, ?_⟩
      dsimp only
      have hFresh_e2e : SignalPqxdh.isKeyIndSessionTestable st_e2e sid = true := by
        rw [eq_cliReplaceSpkBundles_of_cliKeyIndStateRel hSt, isFreshKeyIndSession_cliReplaceSpkBundles]
        exact hFresh
      have hFindS_e2e : st_e2e.sessions.find? (fun e => e.sid == sid) = some sFound := by
        rw [← hSt.sessions_eq, hFindS]
      obtain ⟨respSpk_e2e, hFindB_e2e, hRelB⟩ : ∃ respSpk_e2e, st_e2e.spkBundles.find? (fun (idx,
        _) => idx == (u_resp.val, j_resp.val)) = some ((u_resp.val, j_resp.val),
        respSpk_e2e) ∧ CliSpkBundleRel ((u_resp.val, j_resp.val), respSpk0) ((u_resp.val, j_resp.val),
        respSpk_e2e) := by
        rcases find_cliSpkBundles_rel_of_forall2 hSt.spkBundles_rel (u_resp.val, j_resp.val) with ⟨hnone1,
          _⟩ | ⟨⟨idx₁, b₁⟩, ⟨idx₂, respSpk_e2e⟩, hsome1, hsome2, hRelB⟩
        · have h1 : st_cli.spkBundles.find? (fun x => x.1 == (u_resp.val, j_resp.val)) = some ((u_resp.val,
            j_resp.val), respSpk0) := hFindB
          rw [hnone1] at h1
          cases h1
        · have h1 : st_cli.spkBundles.find? (fun x => x.1 == (u_resp.val, j_resp.val)) = some ((u_resp.val,
            j_resp.val), respSpk0) := hFindB
          rw [hsome1] at h1
          rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, rfl⟩
          obtain rfl := hRelB.1.symm
          exact ⟨respSpk_e2e, hsome2, hRelB⟩
      refine ⟨hsFound_mem, hsFound_sid, hsFound_spk_eq.trans hsEntry_spk, hsFound_hdr_eq.trans hsEntry_hdr,
        hresp_mem0, rfl,
        hresp_spk_eq.trans hbResp_spk.symm, hresp_pqspk_eq.trans hbResp_pqspk.symm,
        by unfold SignalPqxdh.pqxdhKeyIndImpl; simp [hFresh, hFindS, hSt.secb_cli, StateT.run_bind, StateT.run_set,
          StateT.run_pure],
        by change ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st_e2e) = _; unfold SignalPqxdh.pqxdhKeyIndImpl; simp [hFresh_e2e, hFindS_e2e, hSt.secb_e2e, StateT.run_bind, StateT.run_set, StateT.run_pure],
        by unfold SignalPqxdh.pqxdhKeyIndImpl; simp [hFindB, StateT.run_bind, StateT.run_set, StateT.run_pure],
        by change ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run _) = _; unfold SignalPqxdh.pqxdhKeyIndImpl; rw [hRelB.2.1]; simp [hFindB_e2e, StateT.run_bind, StateT.run_set, StateT.run_pure],
        { hSt with
          spkBundles_rel := forall2_cliSpkBundles_map_reveal hSt.spkBundles_rel (u_resp.val, j_resp.val)
          sessions_eq := by
            dsimp only
            rw [hSt.sessions_eq]
          tested_spkRevealed := fun s' hs' htest' => ?_ }⟩
      rcases List.mem_map.mp hs' with ⟨s, hs_mem, hs_eq⟩
      by_cases hsid_b : (s.sid == sid) = true
      · simp only [hsid_b, ↓reduceIte] at hs_eq
        subst hs_eq
        obtain ⟨hs_spk, _,
          _⟩ := hInv.sessions_uniq s sFound hs_mem hsFound_mem ((beq_iff_eq.mp hsid_b).trans hsFound_sid.symm)
        have hpk_eq : s.peerSpkPk = respSpk0.spkPk :=
          hs_spk.trans ((hsFound_spk_eq.trans hsEntry_spk).trans (hresp_spk_eq.trans hbResp_spk.symm).symm)
        exact ⟨List.any_eq_true.mpr ⟨((u_resp.val, j_resp.val), { respSpk0 with revealed := true }),
          List.mem_map.mpr ⟨((u_resp.val, j_resp.val), respSpk0), hresp_mem0, by simp⟩, by simp [hpk_eq]⟩,
          List.any_eq_true.mpr ⟨((u_resp.val, j_resp.val), { respSpk_e2e with revealed := true }),
            List.mem_map.mpr ⟨((u_resp.val, j_resp.val), respSpk_e2e),
            List.mem_of_find?_eq_some
            hFindB_e2e, by simp⟩, by simp [hpk_eq, CliSpkBundleRel] at hRelB ⊢; simp [hpk_eq, hRelB]⟩⟩
      · simp only [Bool.eq_false_iff.mpr hsid_b, Bool.false_eq_true, ↓reduceIte] at hs_eq
        subst hs_eq
        obtain ⟨h1, h2⟩ := hSt.tested_spkRevealed s hs_mem htest'
        exact ⟨isSpkRevealed_map_reveal_of_true_cli P st_cli.spkBundles (u_resp.val, j_resp.val) s.peerSpkPk h1,
          isSpkRevealed_map_reveal_of_true_cli P st_e2e.spkBundles (u_resp.val, j_resp.val) s.peerSpkPk h2⟩

private theorem find?_map_update_key_cli {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (target : α) (f : β →
    β) :
    (l.map (fun (idx, b) => if idx == target then (idx, f b) else (idx, b))).find? (fun (idx, _) => idx == target) =
    (l.find? (fun (idx, _) => idx == target)).map (fun (idx, b) => (idx, f b)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, b⟩
    simp only [List.map_cons, List.find?_cons]
    cases h : (idx == target) <;> simp [h, ih]

private theorem mkKeysEStrict_of_lengths_cli (j : ℕ) (bEntry : SignalPqxdh.SpkBundleEntry) (opk? : Option (ℕ ×
    SignalPqxdh.Bytes))
    (hspk : bEntry.spkSk.length = 32) (hpqpk : bEntry.pqspkPk.length = 1568) (hpqsk : bEntry.pqspkSk.length = 3168)
    (hopk : ∀ o sk, opk? = some (o, sk) → sk.length = 32) :
    mkKeysEStrict j bEntry opk? =
      some { spkId := BitVec.ofNat 32 j, spkPriv := u8Vec 32 bEntry.spkSk, opk := opk?.map (fun (o, sk) => (BitVec.ofNat 32 o, u8Vec 32 sk)), kpkId := BitVec.ofNat 32 j, kpkPub := u8Vec 1568 bEntry.pqspkPk, kpkSec := u8Vec 3168 bEntry.pqspkSk } := by
  unfold mkKeysEStrict
  rw [fitU8VecStrict_some_iff.mpr ⟨hspk, rfl⟩, fitU8VecStrict_some_iff.mpr ⟨hpqpk, rfl⟩,
    fitU8VecStrict_some_iff.mpr ⟨hpqsk, rfl⟩]
  dsimp only [bind, Option.bind]
  cases hopk? : opk? with
  | none => rfl
  | some x =>
    rcases x with ⟨o, sk⟩
    dsimp only [Option.map]
    rw [fitU8VecStrict_some_iff.mpr ⟨hopk o sk hopk?, rfl⟩]

private theorem mkBundleEStrict_of_lengths_cli (u : ℕ) (bnd : SignalPqxdh.PreKeyBundleInput)
    (hspk : bnd.spkB.length = 32) (hspksig : bnd.spkSig.length = 64) (hpqpk : bnd.pqspkB.length = 1568)
    (hpqsig : bnd.pqspkSig.length = 64) (hik : bnd.ikB.length = 32) (hopk : ∀ id pk, bnd.opkB? = some (id,
      pk) → pk.length = 32) :
    mkBundleEStrict u bnd =
      some { regId := BitVec.ofNat 32 u, opk := bnd.opkB?.map (fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk)), spkId := BitVec.ofNat 32 bnd.spkId.toNat, spkPub := u8Vec 32 bnd.spkB, spkSig := u8Vec 64 bnd.spkSig, kpkId := BitVec.ofNat 32 bnd.pqspkId.toNat, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSig := u8Vec 64 bnd.pqspkSig, idPub := u8Vec 32 bnd.ikB } := by
  unfold mkBundleEStrict
  rw [fitU8VecStrict_some_iff.mpr ⟨hspk, rfl⟩, fitU8VecStrict_some_iff.mpr ⟨hspksig, rfl⟩,
    fitU8VecStrict_some_iff.mpr ⟨hpqpk, rfl⟩, fitU8VecStrict_some_iff.mpr ⟨hpqsig,
    rfl⟩, fitU8VecStrict_some_iff.mpr ⟨hik, rfl⟩]
  dsimp only [bind, Option.bind]
  cases hopk? : bnd.opkB? with
  | none => rfl
  | some x =>
    rcases x with ⟨id, pk⟩
    dsimp only [Option.map]
    rw [fitU8VecStrict_some_iff.mpr ⟨hopk id pk hopk?, rfl⟩]

private theorem x25519_base_ne_zero_any (P : SignalPqxdh.Primitives) (hWF : SignalPqxdh.WellFormedPrimitivesδ P)
    (a b : SignalPqxdh.Bytes) :
    P.x25519 a (P.x25519Base b) ≠ List.replicate 32 0 := by
  rw [← hWF.x25519_clamp, ← hWF.x25519Base_clamp]
  exact hWF.x25519_base_ne_zero _ _ (LibsignalBinary.UntrustedSpecs.E2E.Pqxdh.clampScalar25519_length a) (LibsignalBinary.UntrustedSpecs.E2E.Pqxdh.clampScalar25519_length b)

private theorem cliDrvStart_step_succ {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run X W) (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {b : Bool} {n : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b n qs_rem st_cli ds_cli σ_ad σ_e2e) (sid : SignalPqxdh.SessionId S) :
    cliAdapterStepCoupled X W b (n + 1) qs_rem
      (((cliDrvStart S ℓ (modelPrims X W) run W (fun _ _ _ _ _ => some b) sid).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S (modelPrims X W))
          W.C W.Q.K qep decT encT (.inl (.inr (.startDR sid)))).run σ_ad).run σ_e2e) := by
  set P := modelPrims X W; rw [cliComposedAdapterImplWith_startDR_run]
  have hGuardEq := bhDrvGuard_eq_bhE2EGuard_of_cliRel hRel sid
  rcases hG : bhDrvGuard ds_cli sid with _ | ⟨hdr, bnd, ⟨u_resp, j_resp⟩⟩
  · have hG_e2e : bhE2EGuard σ_e2e sid = none := hGuardEq.symm.trans hG
    rw [show (((cliDrvStart S ℓ P run W (fun _ _ _ _ _ => some b) sid).run ds_cli).run st_cli) = pure ((none, ds_cli), st_cli) by unfold cliDrvStart; rw [stateT_run_get_bind_cli]; simp [hG]]
    unfold adapterStartDRRun compositionLocalStart
    simp only [hG_e2e, pure_bind]
    exact cliAdapterStepCoupled_ret none st_cli ds_cli σ_ad σ_e2e (hRel.mono_qStart (Nat.le_succ n))
  · have hG_e2e : bhE2EGuard σ_e2e sid = some (hdr, bnd, (u_resp, j_resp)) := hGuardEq.symm.trans hG
    have hMirror := stepMirrorGuard_of_bhDrvGuard_eq_some (ℓ :=
      ℓ) decT encT ds_cli σ_ad.2.2 sid hdr bnd u_resp j_resp hRel.base_ad_eq hG
    by_cases hFresh : SignalPqxdh.isKeyIndSessionTestable st_cli sid = true
    · obtain ⟨hsends, hbundles, hspkid_j, hpqspkid_j, hprins, hopk_ok, hopk_avail⟩ := bhDrvGuard_eq_some_facts hG
      obtain ⟨sFound, respSpk0, hsFound_mem, hsFound_sid, hsFound_spk, hsFound_hdr, hresp0_mem, hFindB,
        hresp0_spk, hresp0_pqspk, htest_cli, htest_e2e, hrev_cli, hrev_e2e, hSt2⟩ :=
        testSession_and_revealSpk_of_guard_some hRel.st_rel hRel.ki_inv hG hFresh
      have hsFound_wf := hRel.ki_inv.sessions_wf sFound hsFound_mem
      have hresp0_wf := hRel.ki_inv.spk_wf (u_resp.val, j_resp.val) respSpk0 hresp0_mem
      obtain ⟨_, ⟨u_init₀, t_init₀, uEntry₀, hinit_mem₀, huEntry₀_mem, hhdr_ikA₀⟩, hspkid_bnd, hpqspkid_bnd,
        hopkid_bnd, hspksig_len, hpqsig_len, hikA_len, hekA_len, hkemCt_len, hsig_both, hDer⟩ :=
        hRel.ki_inv.sends_wf sid bnd hdr hsends
      simp only [Bool.and_eq_true] at hsig_both
      rcases hsig_both with ⟨hsig_spk, hsig_kem⟩
      rcases hfind_initTape : ds_cli.initTapes.find? (fun (s, _, _,
        _) => s == sid) with _ | ⟨sid_t, u_init, bnd_t, t_init⟩
      · exact absurd hinit_mem₀ fun hm => by
          simpa using (List.find?_eq_none.mp hfind_initTape) (sid, u_init₀, bnd, t_init₀) hm
      have htape_mem := List.mem_of_find?_eq_some hfind_initTape
      have hsid_t : sid_t = sid := by simpa using List.find?_some hfind_initTape
      subst sid_t
      obtain ⟨hu_eq, hb_eq,
        ht_eq⟩ := hRel.ki_inv.initTapes_uniq sid u_init bnd_t t_init u_init₀ bnd t_init₀ htape_mem hinit_mem₀
      subst bnd_t
      subst u_init₀
      subst t_init₀
      have htape_wf := hRel.ki_inv.initTapes_wf sid u_init bnd t_init htape_mem
      rcases hfind_initPrin : st_cli.principals.find? (fun (idx,
        _) => idx == u_init.val) with _ | ⟨idx_i, initPrinEntry⟩
      · exact absurd ((List.find?_eq_none.mp hfind_initPrin) (u_init.val, uEntry₀) huEntry₀_mem) (by simp)
      have hinitPrin_mem := List.mem_of_find?_eq_some hfind_initPrin
      have hidx_i : idx_i = u_init.val := by simpa using List.find?_some hfind_initPrin
      subst idx_i
      have hinitPrin_wf := hRel.ki_inv.prins_wf u_init.val initPrinEntry hinitPrin_mem
      have hinitPrin_uniq := hRel.ki_inv.prins_uniq _ _ initPrinEntry uEntry₀ hinitPrin_mem huEntry₀_mem rfl
      have hikA_base : hdr.ikAPk = P.x25519Base initPrinEntry.secIKA0 := by
        rw [hhdr_ikA₀, ← hinitPrin_uniq.2.1, hinitPrin_wf.2.1]
      have hikA_pub : hdr.ikAPk = vecU8 (keyPairOf W.C (u8Vec 32 initPrinEntry.secIKA0)).publicKey.bytes := by
        rw [hhdr_ikA₀, ← hinitPrin_uniq.2.1, hinitPrin_wf.2.2.1]
      obtain ⟨e_resp, he_resp_mem, hikB_eq⟩ := hRel.ki_inv.ds_prins u_resp bnd.ikB hprins
      rcases hfind_respPrin : st_cli.principals.find? (fun (idx,
        _) => idx == u_resp.val) with _ | ⟨idx_r, respPrinEntry⟩
      · exact absurd ((List.find?_eq_none.mp hfind_respPrin) (u_resp.val, e_resp) he_resp_mem) (by simp)
      have hrespPrin_mem := List.mem_of_find?_eq_some hfind_respPrin
      have hidx_r : idx_r = u_resp.val := by simpa using List.find?_some hfind_respPrin
      subst idx_r
      have hrespPrin_wf := hRel.ki_inv.prins_wf u_resp.val respPrinEntry hrespPrin_mem
      have hrespPrin_uniq := hRel.ki_inv.prins_uniq _ _ respPrinEntry e_resp hrespPrin_mem he_resp_mem rfl
      have hikB_base : bnd.ikB = P.x25519Base respPrinEntry.secIKA0 := by
        rw [hikB_eq, ← hrespPrin_uniq.2.1, hrespPrin_wf.2.1]
      have hikB_pub : bnd.ikB = vecU8 (keyPairOf W.C (u8Vec 32 respPrinEntry.secIKA0)).publicKey.bytes := by
        rw [hikB_eq, ← hrespPrin_uniq.2.1, hrespPrin_wf.2.2.1]
      have hikB_len : bnd.ikB.length = 32 := by
        rw [hikB_eq, ← hrespPrin_uniq.2.1]
        exact hrespPrin_wf.2.2.2.1
      have hspkB_len : bnd.spkB.length = 32 := hresp0_spk ▸ hresp0_wf.2.2.2.1
      have hpqspkB_len : bnd.pqspkB.length = 1568 := hresp0_pqspk ▸ hresp0_wf.2.2.2.2.1
      have hspkB_base : bnd.spkB = P.x25519Base respSpk0.spkSk := hresp0_spk.symm.trans hresp0_wf.2.1
      obtain ⟨ss, henc, hekA_base,
        hdk_eq⟩ := hDer sid u_init bnd t_init sFound u_init.val initPrinEntry htape_mem rfl hsFound_mem
        hsFound_sid hinitPrin_mem rfl
      have hopk_lookup : ∃ opkOpt : Option (ℕ × SignalPqxdh.Bytes),
          (match hdr.opkId? with | none => some none | some opkId => match st_cli.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) with | some (_, oe) => if !oe.consumed then some (some (opkId.toNat, oe.opkSk)) else none | none => none) = some opkOpt ∧
          (∀ o sk, opkOpt = some (o, sk) → sk.length = 32) ∧ (∀ id pk, bnd.opkB? = some (id, pk) → pk.length = 32) ∧
          ((bnd.opkB? = none ∧ opkOpt = none) ∨ (∃ opkId opkPk opkSk, bnd.opkB? = some (opkId,
            opkPk) ∧ opkOpt = some (opkId.toNat, opkSk) ∧ opkPk = P.x25519Base opkSk)) := by
        rw [hopkid_bnd]
        unfold bhBaseOpkOk at hopk_ok
        unfold bhOpkAvailable at hopk_avail
        rcases hopk? : bnd.opkB? with _ | ⟨opkId, opkPk⟩
        · exact ⟨none, rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h), Or.inl ⟨rfl, rfl⟩⟩
        · rw [hopk?, List.any_eq_true] at hopk_ok
          rw [hopk?] at hopk_avail
          rcases hopk_ok with ⟨⟨⟨u', j', o⟩, pk⟩, hopk_mem, hopk_pred⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hopk_pred
          rcases hopk_pred with ⟨⟨⟨⟨hu_eq, hj_eq⟩, _⟩, ho_val⟩, hpk_eq0⟩
          subst u'
          subst j'
          subst pk
          obtain ⟨oe₀, hoe₀_mem, hpk_eq⟩ := hRel.ki_inv.ds_opks (u_resp, j_resp, o) opkPk hopk_mem
          rw [ho_val] at hoe₀_mem
          rcases hfind_oe : st_cli.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val,
            opkId.toNat)) with _ | ⟨idx_o, oe⟩
          · exact absurd ((List.find?_eq_none.mp hfind_oe) ((u_resp.val, j_resp.val, opkId.toNat),
              oe₀) hoe₀_mem) (by simp)
          have hoe_mem := List.mem_of_find?_eq_some hfind_oe
          have hidx_o : idx_o = (u_resp.val, j_resp.val, opkId.toNat) := by
            simpa using List.find?_some hfind_oe
          subst idx_o
          have hoe_not_cons : oe.consumed = false := by
            by_contra hcon
            simp only [Bool.not_eq_false] at hcon
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hopk_avail
            rcases hRel.ki_inv.opk_consumed_tracked _ oe hoe_mem hcon with ⟨u₁, j₁, o₁, hidx₁,
              hmem₁⟩ | ⟨im₁, him₁, u₁, j₁, opkId₁, h1', h2', h3', hidx₁⟩
            · rcases Prod.mk.inj hidx₁ with ⟨hu₁, hj_o₁⟩
              rcases Prod.mk.inj hj_o₁ with ⟨hj₁, ho₁⟩
              have hu' : u₁ = u_resp := Fin.ext hu₁.symm
              have hj' : j₁ = j_resp := Fin.ext hj₁.symm
              subst u₁
              subst j₁
              have := hopk_avail.2 (u_resp, j_resp, o₁) hmem₁
              simp [ho₁] at this
            · rcases Prod.mk.inj hidx₁ with ⟨hu₁, hj_o₁⟩
              rcases Prod.mk.inj hj_o₁ with ⟨hj₁, ho₁⟩
              have hu' : u₁ = u_resp := Fin.ext hu₁.symm
              have hj' : j₁ = j_resp := Fin.ext hj₁.symm
              have ho' : opkId₁ = opkId := UInt32.toNat_inj.mp ho₁.symm
              subst u₁
              subst j₁
              subst opkId₁
              have := hopk_avail.1 im₁ him₁
              simp [h1', h2', h3'] at this
          have hoe_wf := hRel.ki_inv.opk_wf _ oe hoe_mem
          have hoe₀_wf := hRel.ki_inv.opk_wf _ oe₀ hoe₀_mem
          have hoe_uniq := hRel.ki_inv.opk_uniq _ _ oe oe₀ hoe_mem hoe₀_mem rfl
          dsimp only [Option.map]
          rw [hfind_oe]
          simp only [hoe_not_cons, Bool.not_false, ↓reduceIte]
          exact ⟨some (opkId.toNat, oe.opkSk), rfl, fun _ _ h => (by cases h; exact hoe_wf.1),
            fun _ _ h => (by cases h; rw [hpk_eq]; exact hoe₀_wf.2.2.2),
            Or.inr ⟨opkId, opkPk, oe.opkSk, rfl, rfl, by rw [hpk_eq, ← hoe_uniq.2, hoe_wf.2.1]⟩⟩
      rcases hopk_lookup with ⟨opkOpt, hopk_eq, hopk_sk_len, hopk_pk_len, hopk_match⟩
      let target := (u_resp.val, j_resp.val)
      let st1_cli : SignalPqxdh.KeyIndState S :=
        { st_cli with sessions := st_cli.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) }
      let st1_e2e : SignalPqxdh.KeyIndState S :=
        { σ_e2e.st with sessions := σ_e2e.st.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) }
      let st2_cli : SignalPqxdh.KeyIndState S :=
        { st1_cli with spkBundles := st_cli.spkBundles.map (fun (idx, b0) => if idx == target then (idx, { b0 with revealed := true }) else (idx, b0)) }
      let st3_cli : SignalPqxdh.KeyIndState S :=
        match hdr.opkId? with | none => st2_cli | some opkId => { st2_cli with opkEntries := st_cli.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) => if idx == (u_resp.val, j_resp.val, opkId.toNat) then (idx, { e with consumed := true }) else (idx, e)) }
      let st2_e2e : SignalPqxdh.KeyIndState S :=
        { st1_e2e with spkBundles := σ_e2e.st.spkBundles.map (fun (idx, b0) => if idx == target then (idx, { b0 with revealed := true }) else (idx, b0)) }
      have hst3_spk : st3_cli.spkBundles = st2_cli.spkBundles := by
        dsimp only [st3_cli]
        cases hdr.opkId? <;> rfl
      have hfind_spk2 : st2_cli.spkBundles.find? (fun (idx, _) => idx == target) = some (target,
        { respSpk0 with revealed := true }) := by
        change (st_cli.spkBundles.map _).find? _ = _
        rw [find?_map_update_key_cli st_cli.spkBundles target (fun b0 => { b0 with revealed := true }), hFindB]
        rfl
      let meA : LocalIdentity := { regId := BitVec.ofNat 32 u_init.val, idPriv := u8Vec 32 initPrinEntry.secIKA0 }
      let meB : LocalIdentity := { regId := BitVec.ofNat 32 u_resp.val, idPriv := u8Vec 32 respPrinEntry.secIKA0 }
      let keysB : ResponderPreKeySecrets :=
        { spkId := BitVec.ofNat 32 j_resp.val, spkPriv := u8Vec 32 respSpk0.spkSk, opk := opkOpt.map (fun (o, sk) => (BitVec.ofNat 32 o, u8Vec 32 sk)), kpkId := BitVec.ofNat 32 j_resp.val, kpkPub := u8Vec 1568 respSpk0.pqspkPk, kpkSec := u8Vec 3168 respSpk0.pqspkSk }
      let bundleE : PreKeyBundleFields :=
        { regId := BitVec.ofNat 32 u_resp.val, opk := bnd.opkB?.map (fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk)), spkId := BitVec.ofNat 32 bnd.spkId.toNat, spkPub := u8Vec 32 bnd.spkB, spkSig := u8Vec 64 bnd.spkSig, kpkId := BitVec.ofNat 32 bnd.pqspkId.toNat, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSig := u8Vec 64 bnd.pqspkSig, idPub := u8Vec 32 bnd.ikB }
      let inst : BHAdapterInstMeta S :=
        { sid := sid, u_resp := u_resp, hdr := hdr, idB := bnd.ikB, bobRemoteRegId := bhInitRegId sid }
      let s := bhBytesWord respSpk0.spkSk
      let idA := bhIdKeyOf hdr.ikAPk
      let idB := bhIdKeyOf bnd.ikB
      let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
      let sch_m := sessionSchemeFixedSpk P_v1 ℓ s
      let gs_m (ac : BitVec 256) := SM.initState sch_m.sendPart (bhKeySOf sFound.drKeyReal ac) b
      let stA0 (t_dr : List.Vector (BitVec 8) 32) :=
        binStateOfUnderExtras (fun _ => bhInstExtrasA inst) ((gs_m (cliTape32AliceCoins t_dr)).st .A)
      let stB0 : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
      let bi0 (t_dr : List.Vector (BitVec 8) 32) : ModelDriverInstance S ℓ :=
        { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp), meA := meA, meB := meB, keysB := keysB, stA0 := stA0 t_dr, stB0 := stB0, gs := none }
      let bi (t_dr : List.Vector (BitVec 8) 32) : ModelDriverInstance S ℓ :=
        { bi0 t_dr with gs := some (SM.initState (cliPqScheme run W ℓ (bi0 t_dr) (cliPqSigsOf st2_cli (bi0 t_dr)) (stA0 t_dr) stB0).sendPart () b) }
      let im0 : ModelDriverInstanceMeta S :=
        { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
      let im_e2e : ModelDriverInstanceMeta S :=
        { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := hdr.opkId? }
      let ds_cli' (t_dr : List.Vector (BitVec 8) 32) : ModelDriverState S ℓ :=
        { ds_cli with bhInsts := ds_cli.bhInsts ++ [bi t_dr], instMeta := ds_cli.instMeta ++ [im0] }
      let d (ac : BitVec 256) : BHModelInst S ℓ :=
        { sid := sid, hdr := hdr, idA := idA, idB := idB, spkCoins := s, gs := some (gs_m ac) }
      let σ_e2e' (ac : BitVec 256) : BHE2EDrvState S ℓ :=
        { σ_e2e with st := st2_e2e, insts := σ_e2e.insts ++ [d ac], instMeta := σ_e2e.instMeta ++ [im_e2e] }
      let σ_ad' : CliAdapterState S := ((fun j => if j = σ_e2e.insts.length then some inst else σ_ad.1 j), σ_ad.2)
      have hInv2 : ∀ t_dr, CliAdapterKeyIndInv S P W st2_cli (ds_cli' t_dr) := fun _ =>
        cliAdapterKeyIndInv_of_test_and_revealSpk hRel.ki_inv sid target rfl rfl rfl (fun _ hm =>
        List.mem_append_left _ hm)
      have hInv3 : ∀ t_dr, CliAdapterKeyIndInv S P W st3_cli (ds_cli' t_dr) := fun t_dr => by
        dsimp only [st3_cli]
        cases hopk_h : hdr.opkId? with
        | none => exact hInv2 t_dr
        | some opkId =>
          exact cliAdapterKeyIndInv_of_consume_opk_start (hInv2 t_dr) u_resp j_resp opkId (im0 :=
            im0) (List.mem_append_right _ List.mem_cons_self) rfl rfl (by dsimp only [im0]; rw [← hopkid_bnd, hopk_h])
      have hSt3 : CliKeyIndStateRel P st3_cli st2_e2e := by
        dsimp only [st3_cli]
        cases hopk_h : hdr.opkId? with
        | none => exact hSt2
        | some opkId =>
          refine { hSt2 with opkEntries_rel := ?_ }
          have hAux : ∀ (xs ys : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)),
              List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₁.2.opkSk = p₂.2.opkSk ∧ p₁.2.opkPk = p₂.2.opkPk) xs ys →
              List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₁.2.opkSk = p₂.2.opkSk ∧ p₁.2.opkPk = p₂.2.opkPk)
                (xs.map (fun (idx, (e : SignalPqxdh.OpkEntry)) => if idx == (u_resp.val, j_resp.val,
                  opkId.toNat) then (idx, { e with consumed := true }) else (idx, e))) ys := by
            intro xs ys h
            induction h with
            | nil => exact List.Forall₂.nil
            | cons hh _ ih =>
              rcases hh with ⟨h1, h2, h3⟩
              exact List.Forall₂.cons (by dsimp only; split_ifs <;> exact ⟨h1, h2, h3⟩) ih
          exact hAux _ _ hSt2.opkEntries_rel
      have hOpkAgree3 : List.Forall₂ (fun p₁ p₂ => p₁.2.consumed ≠ p₂.2.consumed → ∃ im ∈ ds_cli.instMeta ++ [im0],
        ∃ u j oid, im.respPrin = some u ∧ im.respSpkIdx = some j ∧ im.instOpkId? = some oid ∧ p₁.1 = (u.val,
        j.val, oid.toNat)) st3_cli.opkEntries st2_e2e.opkEntries := by
        dsimp only [st3_cli, st2_cli, st1_cli, st2_e2e, st1_e2e]
        cases hopk_h : hdr.opkId? with
        | none =>
          exact hRel.opk_consumed_agree.imp fun _ _ h hne =>
            let ⟨im, him, r⟩ := h hne; ⟨im, List.mem_append_left _ him, r⟩
        | some opkId =>
          have him0_opk : im0.instOpkId? = some opkId := by
            dsimp only [im0]
            rw [← hopkid_bnd, hopk_h]
          have hAux : ∀ (xs ys : List ((ℕ × ℕ × ℕ) × SignalPqxdh.OpkEntry)),
              List.Forall₂ (fun p₁ p₂ => p₁.2.consumed ≠ p₂.2.consumed → ∃ im ∈ ds_cli.instMeta, ∃ u j oid,
                im.respPrin = some u ∧ im.respSpkIdx = some j ∧ im.instOpkId? = some oid ∧ p₁.1 = (u.val, j.val,
                oid.toNat)) xs ys →
              List.Forall₂ (fun p₁ p₂ => p₁.2.consumed ≠ p₂.2.consumed → ∃ im ∈ ds_cli.instMeta ++ [im0],
                ∃ u j oid, im.respPrin = some u ∧ im.respSpkIdx = some j ∧ im.instOpkId? = some oid ∧ p₁.1 = (u.val,
                j.val, oid.toNat))
                (xs.map (fun (idx, (e : SignalPqxdh.OpkEntry)) => if idx == (u_resp.val, j_resp.val,
                  opkId.toNat) then (idx, { e with consumed := true }) else (idx, e))) ys := by
            intro xs ys h
            induction h with
            | nil => exact List.Forall₂.nil
            | cons hh _ ih =>
              refine List.Forall₂.cons (by
                dsimp only
                split_ifs with hi
                · intro _
                  exact ⟨im0, List.mem_append_right _ List.mem_cons_self, u_resp, j_resp, opkId, rfl, rfl, him0_opk, beq_iff_eq.mp hi⟩
                · intro hne; obtain ⟨im, him, r⟩ := hh hne; exact ⟨im, List.mem_append_left _ him, r⟩) ih
          exact hAux _ _ hRel.opk_consumed_agree
      have hmeA_eq : mkMeEStrict u_init.val initPrinEntry.secIKA0 = some meA := by
        unfold mkMeEStrict
        rw [fitU8VecStrict_some_iff.mpr ⟨hinitPrin_wf.1, rfl⟩]
        rfl
      have hmeB_eq : mkMeEStrict u_resp.val respPrinEntry.secIKA0 = some meB := by
        unfold mkMeEStrict
        rw [fitU8VecStrict_some_iff.mpr ⟨hrespPrin_wf.1, rfl⟩]
        rfl
      have hkeysB_eq :=
        mkKeysEStrict_of_lengths_cli j_resp.val
        { respSpk0 with revealed := true } opkOpt hresp0_wf.1 hresp0_wf.2.2.2.2.1 hresp0_wf.2.2.2.2.2.1 hopk_sk_len
      have hbundleE_eq :=
        mkBundleEStrict_of_lengths_cli u_resp.val bnd hspkB_len hspksig_len hpqspkB_len hpqsig_len hikB_len hopk_pk_len
      have hRegIdA : bhInitRegId sid = BitVec.ofNat 32 u_init.val := by
        unfold bhInitRegId
        rw [htape_wf.2.2.1]
      have hidA_pub : idA = ⟨(keyPairOf W.C meA.idPriv).publicKey⟩ := by
        dsimp only [idA, meA]
        rw [hikA_pub]
        unfold bhIdKeyOf
        simp [u8Vec_vecU8_eq]
      have hidB_pub : idB = ⟨(keyPairOf W.C meB.idPriv).publicKey⟩ := by
        dsimp only [idB, meB]
        rw [hikB_pub]
        unfold bhIdKeyOf
        simp [u8Vec_vecU8_eq]
      have hdh1_noz :=
        hspkB_base ▸ x25519_base_ne_zero_any P hP.toWellFormedPrimitivesδ initPrinEntry.secIKA0 respSpk0.spkSk
      have hdh2_noz :=
        hikB_base ▸ x25519_base_ne_zero_any P hP.toWellFormedPrimitivesδ (tapeEkASk t_init) respPrinEntry.secIKA0
      have hdh3_noz :=
        hspkB_base ▸ x25519_base_ne_zero_any P hP.toWellFormedPrimitivesδ (tapeEkASk t_init) respSpk0.spkSk
      have hdh4_noz : SignalPqxdh.dhOptNonZero (bnd.opkB?.map (fun (_,
        opkPk) => P.x25519 (tapeEkASk t_init) opkPk)) = true := by
        rcases hopk_match with ⟨hnone_b, _⟩ | ⟨opkId, opkPk, opkSk, hsome_b, _, hopk_base⟩
        · simp [hnone_b, SignalPqxdh.dhOptNonZero]
        · rw [hsome_b, hopk_base]
          exact bne_iff_ne.mpr (x25519_base_ne_zero_any P hP.toWellFormedPrimitivesδ _ _)
      have hhdr_struct : inst.hdr =
        { ikAPk := P.x25519Base initPrinEntry.secIKA0, ekAPk := P.x25519Base (tapeEkASk t_init), spkId := bnd.spkId, opkId? := bnd.opkB?.map Prod.fst, pqspkId := bnd.pqspkId, kemCt := hdr.kemCt } := by
        dsimp only [inst]
        cases hdr
        dsimp only at hikA_base hekA_base hspkid_bnd hopkid_bnd hpqspkid_bnd ⊢
        rw [hikA_base, hekA_base, hspkid_bnd, hopkid_bnd, hpqspkid_bnd]
      have hClampNoz : ∀ a b : List.Vector (BitVec 8) 32,
        W.C.X (Ratchet.clampScalar a) (W.C.pubKey (Ratchet.clampScalar b)) ≠ List.Vector.replicate 32 0#8 :=
        fun a b heq => by
        have hne := x25519_base_ne_zero_any P hP.toWellFormedPrimitivesδ (vecU8 a) (vecU8 b)
        dsimp only [P, modelPrims, blockLevelPrims] at hne
        rw [u8Vec_vecU8_eq, u8Vec_vecU8_eq, u8Vec_vecU8_eq, heq] at hne
        exact hne (by simp [vecU8, toU8, List.Vector.replicate, List.Vector.toList])
      have hInitRel : ∀ t_dr : List.Vector (BitVec 8) 32,
          cliPqInit run W
            { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB), session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] } bundleE (appendInitiateTape t_init t_dr) = some (stA0 t_dr) ∧
          CliAdapterInstRel X W (qs_rem ds_cli.bhInsts.length) st2_cli (ds_cli' t_dr) (bi t_dr)
            (d (cliTape32AliceCoins t_dr)) im0 im_e2e inst false := fun t_dr => by
        let dA : PqParty :=
          { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB), session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
        have hInit :=
          cliPqInit_eq_some_binStateOfX hCli dA
          (wfPq_cliPqDirA W
          (bi t_dr)) u_init u_resp initPrinEntry.secIKA0 respSpk0.spkSk bnd meA bundleE t_init t_dr ss hdr.kemCt
          inst rfl rfl rfl rfl hmeA_eq hbundleE_eq hRegIdA rfl hsig_spk hsig_kem henc hkemCt_len hresp0_wf.1
          hspkB_base hdh1_noz hdh2_noz hdh3_noz hdh4_noz hClampNoz hhdr_struct
        have hTapeAc : SignalSession.tapeAliceCoins (appendInitiateTape t_init t_dr) = cliTape32AliceCoins t_dr := by
          rcases t_init with ⟨l1, h1⟩
          rcases t_dr with ⟨l2, h2⟩
          change HKDF.bytesToKey32 (((l1 ++ l2).drop 160).take 32) = HKDF.bytesToKey32 l2
          rw [← h1, List.drop_left, List.take_of_length_le (by omega)]
        have hgA0_eq :
          (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) ⟨(keyPairOf W.C meA.idPriv).publicKey⟩
          ⟨⟨bundleE.idPub⟩⟩).initA
          (initKeysOfSampled (bhBytesWord respSpk0.spkSk) (bhKeySOf (P.hkdfDerive96 (SignalPqxdh.buildSecrets
          (P.x25519 initPrinEntry.secIKA0 bnd.spkB) (P.x25519 (tapeEkASk t_init) bnd.ikB)
          (P.x25519 (tapeEkASk t_init) bnd.spkB) (bnd.opkB?.map (fun (_,
          opkPk) => P.x25519 (tapeEkASk t_init) opkPk)) ss))
          (SignalSession.tapeAliceCoins (appendInitiateTape t_init t_dr)))) =
          (gs_m (cliTape32AliceCoins t_dr)).st .A := by
          rw [← hdk_eq, hTapeAc, ← hidA_pub]
          rfl
        dsimp only at hInit
        rw [hgA0_eq] at hInit
        obtain ⟨his, hcli, _, hsteps⟩ := hInit
        refine ⟨hcli, ?_⟩
        have hresp2_mem := List.mem_of_find?_eq_some hfind_spk2
        have hpartyA := (initiateState_aligned_and_epochs his).2.2.1
        have halA := (initiateState_aligned_and_epochs his).1
        have hpqA := initiateState_pqLength_le his
        have hsteps_bi : PqSteps X W 1 (cliPqDirA (bi t_dr))
          { cliPqDirA (bi t_dr) with session := some (bhInstExtrasA inst, (gs_m (cliTape32AliceCoins t_dr)).st .A) } :=
          hsteps
        have hwfA := wfPq_of_pqSteps_cliPqDirA hsteps_bi (by omega)
        have ⟨hpendA,
          hlocA⟩ : ((gs_m (cliTape32AliceCoins t_dr)).st .A).session.pendingPreKey = true ∧
          ((gs_m (cliTape32AliceCoins t_dr)).st .A).session.localIdentity = (d (cliTape32AliceCoins t_dr)).idA := by
          dsimp only [gs_m, sch_m, SM.initState, SMSchemeR.sendPart, sessionSchemeFixedSpk, Params.initA, P_v1,
            paramsIdsWithSpqr, d]
          unfold initializeInitiatorSession
          dsimp only [bind, Except.bind, pure, Except.pure]
          rcases rootCreateChain W.C _ _ _ with _ | ⟨_, _⟩ <;> exact ⟨rfl, rfl⟩
        have hkp_eq : keyPairOf W.C (u8Vec 32 respSpk0.spkSk) = KeyPair.generate W.C s := by
          have hlen : (ofU8 respSpk0.spkSk).length = 32 := by simp [ofU8, hresp0_wf.1]
          have hkv : Ratchet.keyToBytesVec32 s = u8Vec 32 respSpk0.spkSk :=
            Subtype.ext ((keyToBytes32_bytesToKey32 (ofU8 respSpk0.spkSk) hlen).trans (by simp [u8Vec, fitVec, hlen]))
          dsimp only [keyPairOf, KeyPair.generate]
          rw [hkv]
        refine {
          im_eq := by
            dsimp [im0, im_e2e]
            rw [hopkid_bnd]
          sid_eq := ⟨rfl, rfl⟩, hdr_eq := ⟨rfl, rfl⟩, idB_eq := ⟨rfl, rfl, rfl⟩, respSlot_eq := rfl, respMeta_eq := ⟨rfl, rfl⟩
          regIdA_eq := ⟨hRegIdA.symm, rfl⟩, regIdB_eq := rfl, aliceAcked_false := rfl, idA_pub_eq := hidA_pub, idB_pub_eq := hidB_pub
          extrasB_eq := by
            unfold bhInstExtrasB bhRecvExtrasOfHdr
            dsimp only [inst, meA, meB, PublicKey.serialize, djbKey, djbType]
            rw [hRegIdA]
            rfl
          stB0_empty := rfl, resp_bundle_rel := ⟨{ respSpk0 with revealed := true }, hresp2_mem, rfl, hkp_eq, rfl, by unfold cliPqSigsOf; dsimp only [bi, bi0]; rw [hfind_spk2]⟩
          handshake_rel := ?_, gs_rel := ?_ }
        · refine ⟨bundleE, sFound.drKeyReal, cliTape32AliceCoins t_dr, u_init, bnd, t_init, ss, ?_, htape_mem,
            ?_, fun _ _ _ hgm _ _ => by cases hgm; rfl⟩
          · unfold bhInstExtrasA initiatorRecordExtras
            dsimp only [inst, meA, bundleE]
            have hopk_map : hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = (bnd.opkB?.map (fun (id,
              pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk))).map Prod.fst := by
              rw [hopkid_bnd]
              cases bnd.opkB? <;> rfl
            rw [hRegIdA, hspkid_bnd, hpqspkid_bnd, hopk_map]
            rfl
          · intro bEntry hbEntry_mem
            obtain ⟨hsk_u, _, hpqpk_u, hpqsk_u, _,
              _⟩ := (hInv2 t_dr).spk_uniq _ _ bEntry { respSpk0 with revealed := true } hbEntry_mem hresp2_mem rfl
            dsimp only at hsk_u hpqpk_u hpqsk_u
            have hpqB_b : bnd.pqspkB = bEntry.pqspkPk := hresp0_pqspk.symm.trans hpqpk_u.symm
            refine ⟨hpqB_b, hpqB_b ▸ henc, fun hdec_ss inner => ?_⟩
            dsimp only
            set m := bhExpectedPreKeyMsg (bi t_dr).meA.regId (bi t_dr).hdr inner
            have hbv : ∀ k : ℕ, BitVec.ofNat 32 (UInt32.ofNat k).toNat = BitVec.ofNat 32 k := fun k =>
              BitVec.eq_of_toNat_eq (by simp [UInt32.toNat_ofNat])
            refine ⟨by dsimp only [m, bhExpectedPreKeyMsg, bi, bi0, keysB]; rw [hspkid_j, hbv], by dsimp only [m, bhExpectedPreKeyMsg, bi, bi0, keysB]; rw [hpqspkid_j, hbv], ?_⟩
            have hkeysB_b : mkKeysEStrict j_resp.val bEntry opkOpt = some (bi t_dr).keysB := by
              rw [mkKeysEStrict_of_lengths_cli j_resp.val bEntry opkOpt (hsk_u ▸ hresp0_wf.1)
                (hpqpk_u ▸ hresp0_wf.2.2.2.2.1) (hpqsk_u ▸ hresp0_wf.2.2.2.2.2.1) hopk_sk_len]
              dsimp only [bi, bi0, keysB]
              rw [hsk_u, hpqpk_u, hpqsk_u]
            have hm_opkId : m.opkId = (bi t_dr).keysB.opk.map Prod.fst := by
              dsimp only [m, bhExpectedPreKeyMsg, bi, bi0, keysB]
              rw [hopkid_bnd]
              rcases hopk_match with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, _⟩ <;> simp [h1, h2]
            have hm_base : vecU8 m.baseKey = hdr.ekAPk := vecU8_u8Vec_of_len hekA_len
            have hm_idA : vecU8 m.idPub = hdr.ikAPk := vecU8_u8Vec_of_len hikA_len
            have hm_kyber : vecU8 m.kyberCt = hdr.kemCt := vecU8_u8Vec_of_len hkemCt_len
            have hdh1_eq : P.x25519 bEntry.spkSk (vecU8 m.idPub) = P.x25519 initPrinEntry.secIKA0 bnd.spkB := by
              rw [hsk_u, hm_idA, hikA_base, hspkB_base, hP.x25519_comm]
            have hdh2_eq : P.x25519 respPrinEntry.secIKA0 (vecU8 m.baseKey) = P.x25519 (tapeEkASk t_init) bnd.ikB := by
              rw [hm_base, hekA_base, hikB_base, hP.x25519_comm]
            have hdh3_eq : P.x25519 bEntry.spkSk (vecU8 m.baseKey) = P.x25519 (tapeEkASk t_init) bnd.spkB := by
              rw [hsk_u, hm_base, hekA_base, hspkB_base, hP.x25519_comm]
            have hdh4_eq : opkOpt.map (fun (_, opkSk) => P.x25519 opkSk (vecU8 m.baseKey)) = bnd.opkB?.map (fun (_,
              opkPk) => P.x25519 (tapeEkASk t_init) opkPk) := by
              rcases hopk_match with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, hb⟩
              · simp [h1, h2]
              · simp only [h1, h2, Option.map]
                rw [hm_base, hekA_base, hb, hP.x25519_comm]
            have hacc :=
              (acceptKeys_of_mkKeysEStrict X W u_resp.val j_resp.val respPrinEntry.secIKA0 bEntry opkOpt
              (bi t_dr).meB (bi t_dr).keysB m ss hmeB_eq hkeysB_b hm_opkId
              (by rw [hm_base, hekA_base]; exact hP.canon_base (tapeEkASk t_init)) (hdh1_eq ▸ hdh1_noz)
              (hdh2_eq ▸ hdh2_noz) (hdh3_eq ▸ hdh3_noz) (hdh4_eq ▸ hdh4_noz) (hm_kyber.symm ▸ hdec_ss)).1
            dsimp only at hacc
            rw [hdh1_eq, hdh2_eq, hdh3_eq, hdh4_eq, ← hdk_eq] at hacc
            exact hacc
        · dsimp only [bi, bi0, d, im0]
          rw [ite_eq_right_iff.mpr (fun h => False.elim (Bool.noConfusion h))]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Forall₂.nil, hpendA, rfl, hlocA,
            fun _ => rfl, fun _ => Nat.zero_le 1, fun _ => rfl, fun _ _ hm =>
            False.elim (List.not_mem_nil hm), fun _ _ hm => False.elim (List.not_mem_nil hm), fun _ =>
            rfl, fun h =>
            False.elim
            (Bool.noConfusion
            h), by unfold bhBinStateOfParty; rw [hpartyA]; rfl, fun _ => rfl, fun h => False.elim (Bool.noConfusion h), hpartyA, rfl, ⟨hwfA.1, by change 0 < 2 ^ 25; decide, halA, by omega⟩, fun h => False.elim (Bool.noConfusion h)⟩
      have h_cli_eval : (((cliDrvStart S ℓ P run W (fun _ _ _ _ _ => some b) sid).run ds_cli).run st_cli) =
        (do let t_dr ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)); return ((some ds_cli.bhInsts.length, ds_cli' t_dr), st3_cli)) := by
        unfold cliDrvStart
        rw [stateT_run_get_bind_cli, hG]
        dsimp only
        simp only [StateT.run_bind, stateT_lift_run_cli, stateT_monadLift_run_cli, StateT.run_get, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
        rw [htest_cli]
        simp only [StateT.run_bind, stateT_lift_run_cli, stateT_monadLift_run_cli, pure_bind, bind_assoc]
        rw [hrev_cli]
        simp only [StateT.run_bind, stateT_lift_run_cli, stateT_monadLift_run_cli, pure_bind, bind_assoc]
        congr 1
        funext t_dr
        rw [hfind_initTape]
        dsimp only
        rw [hfind_initPrin]
        dsimp only
        rw [hfind_respPrin]
        dsimp only
        rw [find?_map_update_key_cli st_cli.spkBundles target (fun b0 => { b0 with revealed := true }), hFindB]
        dsimp only [Option.map]
        have hcli_init := (hInitRel t_dr).1
        rcases hopk_hdr : hdr.opkId? with _ | opkId
        · rw [hopk_hdr] at hopk_eq
          cases hopk_eq
          dsimp only
          rw [hmeA_eq]
          dsimp only
          rw [hmeB_eq]
          dsimp only
          rw [hkeysB_eq]
          dsimp only
          rw [hbundleE_eq]
          dsimp only
          rw [hcli_init]
          dsimp only [Option.map]
          simp only [StateT.run_bind, stateT_lift_run_cli, StateT.run_set, StateT.run_pure, bind_assoc,
            pure_bind, st3_cli, hopk_hdr]
          rfl
        · rw [hopk_hdr] at hopk_eq
          dsimp only at hopk_eq ⊢
          rcases hfind_oe : st_cli.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val,
            opkId.toNat)) with _ | ⟨_, oe⟩
          · rw [hfind_oe] at hopk_eq
            cases hopk_eq
          · rw [hfind_oe] at hopk_eq ⊢
            cases hcon_oe : oe.consumed
            · simp only [hcon_oe, Bool.not_false, ↓reduceIte, Option.some.injEq] at hopk_eq ⊢
              subst hopk_eq
              rw [hmeA_eq]
              dsimp only
              rw [hmeB_eq]
              dsimp only
              rw [hkeysB_eq]
              dsimp only
              rw [hbundleE_eq]
              dsimp only
              rw [hcli_init]
              dsimp only [Option.map]
              simp only [StateT.run_bind, stateT_lift_run_cli, StateT.run_set, StateT.run_pure, bind_assoc,
                pure_bind, st3_cli, hopk_hdr]
              rfl
            · simp only [hcon_oe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopk_eq
              cases hopk_eq
      have h_ad_eval : adapterStartDRRun (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K sid σ_ad σ_e2e =
        (do let ac ← ($ᵗ BitVec 256 : ProbComp (BitVec 256)); return ((some σ_e2e.insts.length, σ_ad'), σ_e2e' ac)) := by
        unfold adapterStartDRRun compositionLocalStart
        rw [hMirror, hG_e2e]
        dsimp only
        rw [htest_e2e]
        simp only [pure_bind, bind_assoc]
        rw [hrev_e2e]
        simp only [pure_bind, bind_assoc]
        congr 1
        funext ac
        unfold bhE2EFinishStartSpk
        rw [bhE2EGuard_with_st, hG_e2e, hRel.b_eq]
        simp [hsFound_wf.1, hsFound_wf.2.1, hsFound_wf.2.2.1, hresp0_wf.1, hRel.b_eq, σ_ad', σ_e2e', st2_e2e,
          st1_e2e, target, d, im_e2e, gs_m, sch_m, P_v1, idA, idB, s, inst]
      refine ⟨($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>= fun t_dr =>
        pure (((some ds_cli.bhInsts.length, ds_cli' t_dr), st3_cli), ((some σ_e2e.insts.length, σ_ad'),
        σ_e2e' (cliTape32AliceCoins t_dr))),
        by rw [h_cli_eval]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]; rfl,
        by rw [h_ad_eval]; simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] using deq_cliTape32_aliceCoins.bind_left fun ac => pure ((some σ_e2e.insts.length, σ_ad'), σ_e2e' ac),
        fun x y hmem => ?_⟩
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨t_dr, _, rfl, rfl⟩
      dsimp only
      refine ⟨congrArg some hRel.insts_len_eq, ?_⟩
      refine {
        b_eq := hRel.b_eq, st_rel := hSt3, ki_inv := hInv3 t_dr, base_e2e_eq := hRel.base_e2e_eq, base_ad_eq := hRel.base_ad_eq
        corrPrins_eq := hRel.corrPrins_eq, revealedSpks_eq := hRel.revealedSpks_eq, consumedOpks_eq := hRel.consumedOpks_eq, opk_consumed_agree := hOpkAgree3
        insts_len_le := by
          simp [ds_cli']
          have := hRel.insts_len_le
          omega
        insts_len_eq := by simp [ds_cli', σ_e2e', hRel.insts_len_eq]
        meta_cli_len_eq := by simp [ds_cli', hRel.meta_cli_len_eq]
        meta_e2e_len_eq := by simp [σ_e2e', hRel.meta_e2e_len_eq]
        ad_none_of_ge := fun i hi => by
          simp only [σ_e2e', List.length_append, List.length_singleton] at hi
          have hne : i ≠ σ_e2e.insts.length := by omega
          simpa [σ_ad', hne] using hRel.ad_none_of_ge i (by omega)
        insts_rel := fun i h_cli h_e2e h_mb h_me => ?_ }
      by_cases hi : i < ds_cli.bhInsts.length
      · have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi
        have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi
        have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
        obtain ⟨inst_i, h_ad_i, hInst_i⟩ := hRel.insts_rel i hi hi_e2e hi_mb hi_me
        refine ⟨inst_i, by simp [σ_ad', ne_of_lt hi_e2e, h_ad_i], ?_⟩
        dsimp only [ds_cli', σ_e2e', σ_ad']
        rw [List.getElem_append_left hi, List.getElem_append_left hi_e2e, List.getElem_append_left hi_mb,
          List.getElem_append_left hi_me]
        exact cliAdapterInstRel_of_map_reveal_spk hInst_i (fun _ hm => hm) (fun _ _ => rfl) hst3_spk
      · simp only [ds_cli', List.length_append, List.length_singleton] at h_cli
        have hi_eq : i = ds_cli.bhInsts.length := by omega
        subst hi_eq
        have hlen_e2e := hRel.insts_len_eq
        have hmc := hRel.meta_cli_len_eq
        have hme := hRel.meta_e2e_len_eq
        refine ⟨inst, by simp [σ_ad', hlen_e2e], ?_⟩
        dsimp only [ds_cli', σ_e2e', σ_ad']
        rw [(hRel.ad_none_of_ge _ (by omega)).2, List.getElem_append_right (le_refl _),
          List.getElem_append_right (by omega : σ_e2e.insts.length ≤ ds_cli.bhInsts.length),
          List.getElem_append_right (by omega : ds_cli.instMeta.length ≤ ds_cli.bhInsts.length),
          List.getElem_append_right (by omega : σ_e2e.instMeta.length ≤ ds_cli.bhInsts.length)]
        simp only [hlen_e2e, hmc, hme, Nat.sub_self, List.getElem_cons_zero]
        rw [← hlen_e2e]
        exact cliAdapterInstRel_of_st_ds_unchanged (hInitRel t_dr).2 (fun _ hm => hm) hst3_spk
    · have hFreshF := Bool.eq_false_iff.mpr hFresh
      have hFreshF_e2e : SignalPqxdh.isKeyIndSessionTestable σ_e2e.st sid = false := by
        rw [eq_cliReplaceSpkBundles_of_cliKeyIndStateRel hRel.st_rel, isFreshKeyIndSession_cliReplaceSpkBundles]
        exact hFreshF
      have htest_cliF : ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st_cli) = pure (.noneResp,
        st_cli) := by
        unfold SignalPqxdh.pqxdhKeyIndImpl
        simp [hFreshF, StateT.run_bind, StateT.run_get, StateT.run_pure]
      have htest_e2eF : ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.testSession sid)).run σ_e2e.st) = pure (.noneResp,
        σ_e2e.st) := by
        change ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run σ_e2e.st) = _
        unfold SignalPqxdh.pqxdhKeyIndImpl
        simp [hFreshF_e2e, StateT.run_bind, StateT.run_get, StateT.run_pure]
      rw [show (((cliDrvStart S ℓ P run W (fun _ _ _ _ _ => some b) sid).run ds_cli).run st_cli) = pure (((none : Option ℕ), ds_cli), st_cli) by unfold cliDrvStart; rw [stateT_run_get_bind_cli, hG]; dsimp only; simp only [StateT.run_bind, stateT_lift_run_cli, stateT_monadLift_run_cli, StateT.run_get, bind_assoc, pure_bind]; rw [htest_cliF]; simp [StateT.run_pure],
        show adapterStartDRRun (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K sid σ_ad σ_e2e = pure (((none : Option ℕ), σ_ad), σ_e2e) by unfold adapterStartDRRun compositionLocalStart; rw [hG_e2e]; dsimp only; rw [htest_e2eF]; simp only [pure_bind, bind_assoc]]
      exact cliAdapterStepCoupled_ret (none : Option ℕ) st_cli ds_cli σ_ad σ_e2e (hRel.mono_qStart (Nat.le_succ n))

set_option linter.unusedVariables false in
theorem cliStartStepBridgeProp_holds
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run X W) (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x) :
    CliStartStepBridgeProp S ℓ run X W qep decT encT :=
  cliStartStepBridgeProp_of_succ fun hRel _hRem _hGood sid =>
    cliDrvStart_step_succ S ℓ run X W hCli hP qep decT encT hRel sid

end CryptoVerification.E2E
