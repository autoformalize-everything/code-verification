/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv

/-!
# Deliver step of the C coupling: base lemmas

Reduction of `stepSimCEager` on non-stopping `deliver` calls to `simRecvStepC`, plus shared
new-chain ghost and forward-guard helpers used by `EvictedMismatch.Base` and `Deliver`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

local notation "BV256" => BitVec 256
local notation "Bytes" => List (BitVec 8)

section DeliverBaseExternal

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]
variable (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)

private theorem stepSimCEager_deliver_of_not_stops_core (k : Option ℕ) (Q : Party) (w : Bytes)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256)
    (huse' : (simRecvUsesCoin P encT decT k Q w true x.sim && !recvPanicsW P Q w x.1.base) = false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim = false)
    (hev : evictStopsC P encT decT k Q w true x = false) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec =
      (let res := simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true x
       updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' =>
         pure (res.1, (res.2, ec'))) := by
  change stepSimCEagerDeliver P ℓ Dh encPt encT decT idOf lam qep k Q w x ec = _
  unfold stepSimCEagerDeliver; simp only [huse', hev, Bool.false_eq_true, ↓reduceIte]
  change (if simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim then _
    else stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inl (.inr (Q, w)))) x) >>= _ = _
  simp only [hstops, Bool.false_eq_true, ↓reduceIte]; rw [stepSimCNone_deliver_eq, pure_bind]

theorem stepSimCEager_deliver_of_not_stops (k : Option ℕ) (Q : Party) (w : Bytes)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256)
    (huse : simRecvUsesCoin P encT decT k Q w true x.sim = false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim = false)
    (hev : evictStopsC P encT decT k Q w true x = false := by evict_stops_tac) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec =
      (let res := simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true x
       updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' =>
         pure (res.1, (res.2, ec'))) :=
  stepSimCEager_deliver_of_not_stops_core P ℓ Dh encPt encT decT idOf lam qep k Q w x ec
    (by rw [huse, Bool.false_and]) hstops hev

end DeliverBaseExternal

section DeliverBaseIntra

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]
variable {P : Params PQ PQC} {ℓ : ℕ} {Dh : DHFun BV256 Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep : ℕ}

local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "F8GS" => SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)

theorem stepSimCEager_deliver_of_not_stops_same_epoch {k : Option ℕ} {Q : Party} {w : Bytes}
    {x : JointC PQ Pt ℓ} {ec : Party → BV256} (hec : ValidEagerCoins x.1.base.mir ec)
    (huse : simRecvUsesCoin P encT decT k Q w true x.sim = false)
    (hstops : (p9 simRecvStops) k Q w true x.sim = false)
    {res : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ}
    (hres : (p9 simRecvStepC) Q w true x = res)
    (hep : res.2.1.base.mir.epoch = x.1.base.mir.epoch)
    (hev : evictStopsC P encT decT k Q w true x = false := by evict_stops_tac) :
    (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) x ec = pure (res.1, (res.2, ec)) := by
  rw [stepSimCEager_deliver_of_not_stops P ℓ Dh encPt encT decT idOf lam qep k Q w x ec huse hstops hev]
  dsimp only; rw [hres]
  have hA : inReceiveOnlyEpoch res.2.1.base.mir .A = inReceiveOnlyEpoch x.1.base.mir .A := by simp [inReceiveOnlyEpoch, hep]
  have hB : inReceiveOnlyEpoch res.2.1.base.mir .B = inReceiveOnlyEpoch x.1.base.mir .B := by simp [inReceiveOnlyEpoch, hep]
  rw [updateAllEagerCoins_same_inWin x.1.base.mir res.2.1.base.mir ec hA hB hec, pure_bind]

theorem stepSimCEager_deliver_of_recvPanics {k : Option ℕ} {Q : Party} {w : Bytes}
    {x : JointC PQ Pt ℓ} {ec : Party → BV256} (hec : ValidEagerCoins x.1.base.mir ec)
    (hpanW : recvPanicsW P Q w x.1.base = true)
    (hres : (p9 simRecvStepC) Q w true x = (some .rejected, x)) :
    (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) x ec = pure (some .rejected, (x, ec)) := by
  rw [stepSimCEager_deliver_of_not_stops_core P ℓ Dh encPt encT decT idOf lam qep k Q w x ec
    (by rw [hpanW, Bool.not_true, Bool.and_false])
    (simRecvStops_of_recvPanicsW hpanW) (evictStopsC_of_recvPanicsW hpanW)]
  dsimp only; rw [hres, updateAllEagerCoins_same_inWin x.1.base.mir x.1.base.mir ec rfl rfl hec, pure_bind]

theorem deliver_srk_ne_spkKey {Inv : PQ → Prop} (hinj : Function.Injective encT)
    {q r : ℕ} {x₀ : BV256} {s_R : GGS} {s : SimState PQ Pt ℓ} {s_fig8 : F8GS}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hsim : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    {t : ℕ} (ht1 : 1 ≤ t) (ht_le : t ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B)) :
    encT (Dh.dh (epExp t) Dh.base) ≠ encT (Dh.dh x₀ Dh.base) := fun heq => by
  have ht0 := hsim.hcoll t 0 ht_le (Nat.zero_le _) (by rw [hsim.hepExp0]; exact hinj heq); omega

theorem deliver_newChain_toGhost_none_and_pos {Inv : PQ → Prop} (lam : Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    {q r : ℕ} {x₀ : BV256} {s_R : GGS} {s : SimState PQ Pt ℓ} {s_fig8 : F8GS}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hsim : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (w : Bytes) (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false)
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hinw : inReceiveOnlyEpoch s.mir Q = false) (hQ_recv : Q.sendsIn (s.mir.epoch Q + 1) = false)
    {t_hon : ℕ} (ht1 : 1 ≤ t_hon)
    (ht_le : t_hon ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B))
    (hsrk : h.senderRatchetKey = encT (Dh.dh (epExp t_hon) Dh.base)) :
    let T := Dh.dh (epExp t_hon) Dh.base
    let c' : Fig8C Pt := ((s.mir.epoch Q + 1, some T),
      (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))),
        effectiveHkdfSalt32 salt)))
    ((25000 < h.counter.toNat + 1 - 1 ∨ 2 ^ 32 ≤ h.counter.toNat + 1) →
      ∀ rc, P.receive (s_R.st Q) w rc = none) ∧
    (¬ 25000 < h.counter.toNat + 1 - 1 → h.counter.toNat + 1 < 2 ^ 32 →
      ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c' = none →
        ∀ rc, P.receive (s_R.st Q) w rc = none) ∧
      (∀ st' t' i' pub m,
        (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c' =
          some (st', t', i', pub, m) →
        t' = s.mir.epoch Q + 1 ∧ i' = h.counter.toNat + 1)) := by
  intro T c'
  letI : DecidableEq PQ := Classical.decEq PQ
  let spkKey := encT (Dh.dh x₀ Dh.base); let i := h.counter.toNat + 1; let t := s.mir.epoch Q + 1
  have hM := libX25519Rel_model hX
  have hT_ne0 : T ≠ 0 := hM.dh_ne_zero (epExp t_hon) Dh.base hM.base_ne_zero
  have hst_R_Q : s_R.st Q = toGhost P (resolveSim spkKey s) Q (s_fig8.st Q) := by
    rw [hsim.hst_R Q]; simp [expectedGhost, hinw, spkKey]
  rcases hsim.hspur Q with ⟨_, _, _, hspur_notinw, _⟩
  rcases hspur_notinw hinw with ⟨hγ_Q, _, v_prev, hvS_Q, _⟩
  have hsrk_ne_spk : h.senderRatchetKey ≠ spkKey := hsrk ▸ deliver_srk_ne_spkKey hinj hsim ht1 ht_le
  have hfind_res : ((resolveSim spkKey s).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none := by
    rw [resolveSim_findIdx_eq_of_ne spkKey s Q h.senderRatchetKey hsrk_ne_spk]; exact hfind
  have hchains_ep_res : ∀ g' ∈ (resolveSim spkKey s).chains Q, g'.epoch ≠ (s_fig8.st Q).tcur + 1 := by
    intro g' hg'
    have hmem_ep : g'.epoch ∈ (s.chains Q).map (·.epoch) := by
      rw [← resolveSim_chains_map_epoch spkKey s Q]; exact List.mem_map_of_mem hg'
    rcases List.mem_map.mp hmem_ep with ⟨g₀, hg₀, hgep⟩
    have := (hsim.hchains_sync Q g₀ hg₀).1; rw [hsim.htcur Q, ← hgep]; omega
  let mir' := s.mir.accept Q () ⟨Q.other, (s_fig8.st Q).tcur + 1, i⟩
  have hmir'_ep_tcur : mir'.epoch Q = (s_fig8.st Q).tcur + 1 := by
    dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_self, hsim.htcur Q, Nat.max_eq_right (Nat.le_succ _)]
  have hnew := receive_newChain_toGhost_eq (ℓ := ℓ) P Dh encPt encT idOf lam hX hid
    (resolveSim spkKey s) Q (s_fig8.st Q) (hsim.hst_id Q) (hsim.htcur Q).symm
    (by rw [hsim.htcur Q]; exact hQ_recv) (epExp (s.mir.epoch Q)) hγ_Q v_prev hvS_Q
    w hlen h body hparse haddrs pq' salt hspqr hpan hfind_res (fun _ _ _ => hsrk ▸ hdum _)
    hchains_ep_res T hT_ne0 hsrk.symm mir' hmir'_ep_tcur
  dsimp only at hnew
  rw [show (((s_fig8.st Q).tcur + 1, some T), i,
      ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)) = c' by
    dsimp only [c']; rw [hsim.htcur Q], hsim.htcur Q] at hnew
  refine ⟨fun hbound rc => ?_, fun hjump hi32 => ?_⟩
  · rw [hst_R_Q]; refine (hnew rc).1 ?_; unfold GhostChain.rejects; dsimp only
    simp only [show ¬ h.counter.toNat + 1 ≤ 0 by omega, ↓reduceIte, Nat.sub_zero, Bool.or_eq_true, decide_eq_true_eq]
    exact hbound
  · have hrej_false : (⟨some h.senderRatchetKey, t, 0, []⟩ : GhostChain).rejects i = false := by
      rw [g_init_rejects_eq (some h.senderRatchetKey) t i (by dsimp only [i]; omega) (by dsimp only [i]; omega)]
      exact decide_eq_false hjump
    refine ⟨fun hfig rc => ?_, fun st' t' i' pub m hfig => ?_⟩
    · rw [hst_R_Q]; have h2 := (hnew rc).2 hrej_false; rw [hfig] at h2; exact h2
    · have h2 := (hnew 0).2 hrej_false; rw [hfig] at h2; exact ⟨h2.1, h2.2.1⟩

theorem deliver_fwdPure_eq_injectPure_and_guard (idOf : Party → IdentityKey) (lam : Pt)
    {Inv : PQ → Prop} {q r : ℕ} {x₀ : BV256} {s_R : GGS} {s : SimState PQ Pt ℓ} {s_fig8 : F8GS}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hsim : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (c' : Fig8C Pt) (hsafe : s.mir.safeInj 3 = true)
    (hc'_not_hon : ∀ wc ∈ s.honest, wc.2 ≠ c') :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    (∀ s₁ : SimState PQ Pt ℓ, s₁.honest = s.honest →
      fwdPure sm 3 (qep + 1) SM.Config.h1 s₁ Q c' s_fig8 =
        injectPure sm 3 (qep + 1) SM.Config.h1 Q c' s_fig8) ∧
    ((s_fig8.win || (s_fig8.inTransit Q.other c').isSome || !s_fig8.safeInj 3) = false) := by
  intro sm; refine ⟨fun s₁ hs₁ => ?_, ?_⟩
  · unfold fwdPure
    have hany : s₁.honest.any (fun wc => decide (wc.2 = c') && (s₁.mir.inTransit Q.other wc.1).isSome) = false := by
      rw [hs₁, List.any_eq_false]; intro wc hwc; simp [hc'_not_hon wc hwc]
    rw [hany]; rfl
  · have htr : (s_fig8.inTransit Q.other c').isSome = false := by
      rw [Bool.eq_false_iff]; intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨r_f, hr_f⟩
      have hpred_f := List.find?_some hr_f
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred_f
      exact hc'_not_hon (LibsignalSim.toWire r_f.ct, r_f.ct)
        (hsim.htrans_hon r_f (List.mem_of_find?_eq_some hr_f)).1 hpred_f.2
    rw [hsim.hmeta.hwin_fig8, htr, hsim.hmeta.safeInj_fig8 3, hsafe]; rfl

end DeliverBaseIntra

end CryptoGames.LibsignalSM.Proofs.Refinement
