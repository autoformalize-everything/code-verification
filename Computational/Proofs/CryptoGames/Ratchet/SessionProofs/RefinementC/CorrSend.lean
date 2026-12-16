/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepCorrSend -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.SteerCoupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Sync
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Eager

/-!
# Refinement under decision C: transmit, challenge, and corruption steps

Proves `CloseByStateC` step preservation for `transmit`, `chall`, and `corr` queries under the
decision-C invariant `SimInvCX` (`closeByStateC_send_step`, `closeByStateCK_corr_step`).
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

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

local macro "BV256" : term => `(BitVec 256)
local macro "Bytes" : term => `(List (BitVec 8))
local macro "GhostGS" pq:term:max l:term:max : term =>
  `(SM.GameState (GhostState $pq) (Plain $l) Bytes)
local macro "Fig8GS" pt:term:max l:term:max : term =>
  `(SM.GameState (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (Fig8C $pt))
local macro "MirGS" l:term:max : term => `(SM.GameState Unit (Plain $l) Bytes)
local macro "SimCSt" pq:term:max pt:term:max l:term:max : term =>
  `(LibsignalToModularSchemeSimState $pq $pt $l)
local macro "SMSpec" pq:term:max l:term:max pqc:term:max : term =>
  `(SM.spec (GhostState $pq) (Plain $l) $pqc Bytes)
local macro "SMAdv" pq:term:max l:term:max pqc:term:max a:term:max : term =>
  `(SM.AdversaryComp (GhostState $pq) (Plain $l) $pqc Bytes $a)
local macro "cfgD0" P:term:max decT:term:max encT:term:max : term =>
  `(configEpoch0Distinguisher (ratchetKeyAdmissible ($P).codec $decT $encT))
local macro "cfgR1" P:term:max decT:term:max encT:term:max : term =>
  `(configR1OnCurve (ratchetKeyAdmissible ($P).codec $decT $encT))
local macro "sessSch" P:term:max l:term:max encPt:term:max lam:term:max : term =>
  `(libsignalSessionScheme $P $l $encPt $lam)
local macro "unif256" : term => `(($ᵗ BV256 : ProbComp BV256))
set_option hygiene false in
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)
set_option hygiene false in
local macro "p12" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep q δ)

abbrev c7_expectedGhost_congr := @expectedGhost_congr
abbrev c8_expectedGhost_congr := @expectedGhost_congr
abbrev c7_sendsIn_of_inWin_false := @sendsIn_of_inWin_false
abbrev c7_sendsIn_succ_of_inWin_true := @sendsIn_succ_of_inWin_true
abbrev c7_sendsIn_other_false_of_sendsIn := @sendsIn_other_false_of_sendsIn
abbrev c8_map_epoch_resolve_list := @map_epoch_resolve_list
abbrev c7_epMgmt_of_sendsIn_succ_false := @epMgmt_of_sendsIn_succ_false
abbrev c7_epMgmt_of_sendsIn_succ_true := @epMgmt_of_sendsIn_succ_true
abbrev c7_lFig8_send_step_not_inWinC := @lFig8_send_step_not_inWinC
abbrev c7_lFig8_send_step_inWinC := @lFig8_send_step_inWinC

section PrivateC
variable {α γ β : Type} {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ}
  {Dh : DHFun BV256 Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
  {qep q r r' : ℕ} {δ : ℝ≥0∞} {post : α → Bool} {x₀ : BV256}
  {s_R s_R' : GhostGS PQ ℓ} {sC sC' : SimCSt PQ Pt ℓ} {s_fig8 s_fig8' : Fig8GS Pt ℓ}
  {fl fl' : Bool} {ec ec' : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}

private theorem c7_simInvCX_mono_r
    (h : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hr : r' ≤ r) :
    SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R sC s_fig8 ec winBefore epExp :=
  ⟨{ h.hsim with
     hamb := by have := h.hsim.hamb; omega
     hamb_strict := fun hpos => by have := h.hsim.hamb_strict hpos; omega
     hidx_le := fun Q => by have := h.hsim.hidx_le Q; omega
     hhon_len := by have := h.hsim.hhon_len; omega
     hpqInv := fun Q => InvB.mono hr (h.hsim.hpqInv Q) }, h.huniq, h.hkept, h.hidx, h.hsync⟩

private theorem c7_closeByStateC_inr_same_amb_bind_const {γR γS : Type}
    {q_sm : (SMSpec PQ ℓ PQC).Domain} {cont : (SMSpec PQ ℓ PQC).Range q_sm → SMAdv PQ ℓ PQC α}
    (N : ProbComp γ) (MR : ProbComp γR) (MS : ProbComp γS)
    {fR : γ → (SMSpec PQ ℓ PQC).Range q_sm × GhostGS PQ ℓ}
    {fS : γ → (SMSpec PQ ℓ PQC).Range q_sm × (JointC PQ Pt ℓ × (Party → BV256))}
    (hans : ∀ x, (fR x).1 = (fS x).1)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      N >>= fun x => MR >>= fun _ => pure (fR x))
    (hstepSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      N >>= fun x => MS >>= fun _ => pure (fS x))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      (p9 stepSimCEager) (some idx) q_sm (sC, s_fig8, fl) ec =
        N >>= fun x => MS >>= fun _ => pure (fS x))
    (hamb : ∀ x, (fS x).2.1.1.base.amb = sC.base.amb)
    (hrem : ∀ x, remWin qep (fS x).2.1.1.base.mir ≤ remWin qep sC.base.mir)
    (hcont : ∀ x, (p12 CloseByStateC) post (cont (fS x).1) (fR x).2 (fS x).2.1.1
      (fS x).2.1.2.1 (fS x).2.1.2.2 (fS x).2.2 winBefore) :
    (p12 CloseByStateC) post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q_sm)) >>= cont)
      s_R sC s_fig8 fl ec winBefore := by
  unfold CloseByStateC
  have hdrop : ∀ {δ' : Type} (M : ProbComp δ') (g : γ → ProbComp Bool),
      𝒟[N >>= fun x => M >>= fun _ => g x] = 𝒟[N >>= g] := fun M g =>
    evalDist_bind_congr N _ _ fun _ => OracleComp.evalDist_bind_const M _
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_bind (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir)) N
      (fun x => closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ (hrem x)) (hcont x)))
  · simp only [runRCont_inr_bind, hstepR, bind_assoc, pure_bind, hans]; exact hdrop MR _
  · simp only [runSimCEager_inr_bind, hstepSim, bind_assoc, pure_bind]; exact hdrop MS _
  · intro idx _; unfold runWinAtC
    cases idx with
    | zero =>
      rw [runSimCEager_inr_bind, hstepSim]; simp only [bind_assoc, pure_bind]; exact hdrop MS _
    | succ j =>
      dsimp only; simp only [hamb]; split
      · exact (OracleComp.evalDist_bind_const _ _).symm
      · rename_i hnot
        rw [runSimCEager_inr_bind, hstepWin j hnot]; simp only [bind_assoc, pure_bind]
        exact hdrop MS _
  · simp only [runRCont_inr_bind, hD0, hstepR, bind_assoc, pure_bind, hans]; exact hdrop MR _
  · simp only [runHidC, runSimCEager_inr_bind, hstepSim, bind_assoc, pure_bind]; exact hdrop MS _

private theorem c7_send_kept_sync {s s' : SimState PQ Pt ℓ} {Q : Party}
    {pub : LibsignalMsgPublicPart} {m_enc : Plain ℓ} {w : Bytes}
    (hDh : Dh.Commutes) (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hinv : SimInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hsC : sC.base = s) (hkept : KeptInv P Dh encPt encT idOf lam sC s_fig8)
    (hsync : EpochSync P Dh encPt encT idOf sC.base.honest sC.sent sC.snaps s_fig8 epExp)
    (hhon_eq : s'.honest = (w, ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send
      (s_fig8.st Q) (pub, m_enc) (ec Q)).2) :: s.honest)
    (hst_f' : s_fig8'.st = Function.update s_fig8.st Q
      ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send
        (s_fig8.st Q) (pub, m_enc) (ec Q)).1)
    (hpub_pq : RoundTrip.SentPq P pub.pqmsg) (hpub_addr : RoundTrip.SentAddrs P pub.addrs) :
    let sC' := cxSend P Dh encPt encT idOf lam Q sC s' (some w)
    KeptInv P Dh encPt encT idOf lam sC' s_fig8' ∧
    EpochSync P Dh encPt encT idOf sC'.base.honest sC'.sent sC'.snaps s_fig8' epExp := by
  intro sC'
  have hhonEp : ∀ wc ∈ s.honest, wc.2.1.1 ≤ (s_fig8.st (Party.senderOf wc.2.1.1)).tcur :=
    fun wc hwc => by rw [hinv.htcur]; exact (hinv.hhon wc hwc).2.2.2
  refine ⟨keptInv_send hkept Q (hinv.hst_id Q) (pub, m_enc) (ec Q) hst_f' rfl, ?_⟩
  have hrc : (s_fig8.st Q).id.sendsIn ((s_fig8.st Q).tcur + 1) = true →
      epExp ((s_fig8.st Q).tcur + 1) = ec Q := by
    intro hsends_next
    rw [hinv.hst_id Q, hinv.htcur Q] at hsends_next
    rw [hinv.htcur Q]
    have hinw : inReceiveOnlyEpoch s.mir Q = true := by
      unfold inReceiveOnlyEpoch
      cases hs : Q.sendsIn (s.mir.epoch Q)
      · rfl
      · rw [sendsIn_succ_of_sendsIn Q (s.mir.epoch Q) hs] at hsends_next; cases hsends_next
    rcases hinv.hspur Q with ⟨_, _, hinw_t, _, _⟩
    exact (hinw_t hinw).2.2.2
  rw [hsC] at hsync
  refine epochSync_send P Dh hDh encPt encT idOf lam hD hrt s.honest s'.honest
    sC.sent sC'.sent s_fig8 s_fig8' hsync hkept.hvR hinv.hst_id hhonEp Q (pub, m_enc) (ec Q)
    hrc hst_f' (fun _ => hinv.hmeta.hwin_fig8) ?_ ?_ hpub_pq hpub_addr
  · intro wc hwc; rw [hhon_eq] at hwc
    rcases List.mem_cons.mp hwc with rfl | hwc
    · exact Or.inr rfl
    · exact Or.inl hwc
  · intro e he; dsimp only [sC', cxSend] at he; rw [hhon_eq, List.head?_cons] at he
    cases hkf : (sC.kept Q).full with
    | none => rw [hkf] at he; exact Or.inl he
    | some st₀ =>
      rw [hkf] at he; dsimp only at he
      have hst₀ : st₀ = s_fig8.st Q := hkept.hfull Q st₀ hkf; subst hst₀
      by_cases hsends_next : (s_fig8.st Q).id.sendsIn ((s_fig8.st Q).tcur + 1) = true
      · rw [hsends_next, ite_eq_left rfl] at he; exact Or.inl he
      · have hnf : (s_fig8.st Q).id.sendsIn ((s_fig8.st Q).tcur + 1) = false :=
          Bool.eq_false_iff.mpr hsends_next
        rw [hnf, ite_eq_right Bool.false_ne_true] at he
        cases hvS : (s_fig8.st Q).vS with
        | none => rw [hvS] at he; exact Or.inl he
        | some v =>
          rw [hvS] at he
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr ⟨hnf, rfl, rfl⟩
          · exact Or.inl he

end PrivateC

theorem c7_simSendStep_preserves_simInvC
    (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ) (Dh : DHFun BV256 Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hD : ∀ k x, P.C.D k (P.C.E k x) = x)
    (hrt : RoundTrip.RtHyp P ℓ) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (hr : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : MirGS ℓ) (rq : PQC) (x₀ : BV256)
    (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BV256) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hnoBob_mir : SM.noBobSendInEpoch0 s.mir Q = true)
    (hep_mir : s.mir.epMgmt 3 qep Q bad = some s₁)
    (hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true) :
    let fR := chal.elim
      (transmitPure (sessSch P ℓ encPt lam).sendPart 3 qep Q m₀ rq bad s_R)
      (fun m₁ => challPure (sessSch P ℓ encPt lam).sendPart 3 qep SM.Config.h1 Q m₀ m₁ rq bad s_R)
    let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq (ec Q) (s, s_fig8)
    let ec' := if inReceiveOnlyEpoch s.mir Q then Function.update ec Q 0 else ec
    fR.1 = res.1 ∧
    res.2.1.amb = s.amb ∧
    remWin qep res.2.1.mir ≤ remWin qep s.mir ∧
    (inReceiveOnlyEpoch s.mir Q = true → updateAllEagerCoins s.mir res.2.1.mir (· == Q) ec = pure ec') ∧
    (inReceiveOnlyEpoch s.mir Q = false →
      updateAllEagerCoins s.mir res.2.1.mir (fun _ => false) ec = pure ec' ∧
      ∀ (c_cka : BV256), simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka (s, s_fig8) = res) ∧
    SimInvC P (InvB Inv q (r - 1)) ℓ Dh encPt encT qep q (r - 1) x₀ fR.2 res.2.1 res.2.2 ec' winBefore epExp ∧
    (PosUniq s → HonestIdxLe s → PosUniq res.2.1 ∧ HonestIdxLe res.2.1) ∧
    (∀ (sC : SimCSt PQ Pt ℓ), sC.base = s →
      KeptInv P Dh encPt encT idOf lam sC s_fig8 →
      EpochSync P Dh encPt encT idOf sC.base.honest sC.sent sC.snaps s_fig8 epExp →
      let sC' := cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1
      KeptInv P Dh encPt encT idOf lam sC' res.2.2 ∧
      EpochSync P Dh encPt encT idOf sC'.base.honest sC'.sent sC'.snaps res.2.2 epExp) := by
  intro fR res ec'
  rcases simSendStep_preserves_simInvC_core P (InvB Inv q r) (InvB Inv q (r - 1)) ℓ Dh encPt encT
      decT idOf hX hrt hid lam qep q r hq32 hr Q m₀ chal bad s₁ rq x₀ s_R s s_fig8 ec winBefore
      epExp hinv (spqrCLocal_total hS hr (s.pq Q) rq (hinv.hpqInv Q))
      (spqrCLocal_noSendPanic hS hr (s.pq Q) rq (hinv.hpqInv Q))
      (fun pq' _ _ hspqr R => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [Function.update_self]; exact InvB.send hS hr (hinv.hpqInv R) hspqr
        · rw [Function.update_of_ne hRQ]; exact InvB.mono (Nat.sub_le r 1) (hinv.hpqInv R))
      hnoBob_mir hep_mir hsafeCh with
    ⟨h1, h2, h3, h4, h5, hsimC, huniq, _, pub, m_enc, w, hres1, hhon_eq, hst_f', hpub_pq,
      hpub_addr⟩
  exact ⟨h1, h2, h3, h4, h5, hsimC, huniq, fun sC hsC hkept hsync => by
    dsimp only; rw [hres1]
    exact c7_send_kept_sync hDh hD hrt hinv hsC hkept hsync hhon_eq hst_f' hpub_pq hpub_addr⟩

theorem c7_cxSend_base (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Q : Party) (sC : SimCSt PQ Pt ℓ) (s' : SimState PQ Pt ℓ) (res : Option Bytes) :
    (cxSend P Dh encPt encT idOf lam Q sC s' res).base = s' := by
  cases res <;> rfl

section ClusterSendC
variable {α : Type} {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ}
  {Dh : DHFun BV256 Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
  {qep q r : ℕ} {δ : ℝ≥0∞} {post : α → Bool} {x₀ : BV256}
  {s_R : GhostGS PQ ℓ} {sC : SimCSt PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
  {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}

private abbrev stepSimCEager_send (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rc : Option PQC)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) :=
  chal.elim ((p9 stepSimCEagerTransmit) k Q m₀ rc x ec)
    (fun m₁ => (p9 stepSimCEagerChall) k Q m₀ m₁ rc x ec)

/-- One-step `CloseByStateC` reduction for `transmit` (`chal = none`) and `chall` (`some m₁`). -/
theorem closeByStateC_send_step
    {Q : Party} {m₀ : Plain ℓ} {chal : Option (Plain ℓ)} {rc : Option PQC}
    {cont : Option Bytes → SMAdv PQ ℓ PQC α}
    (hDh : Dh.Commutes) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (hS : SpqrCLocal P.spqr q Inv)
    (hq32 : q < 2 ^ 32) (hr : 0 < r)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec'
        winBefore' epExp' →
      (p12 CloseByStateC) post (cont ans) s_R' sC' s_fig8' fl' ec' winBefore') :
    match chal with
    | none => (p12 CloseByStateC) post
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC)
          (.inr (.inl (.inl (.inl (.inl (Q, m₀, rc))))))) >>= cont)
        s_R sC s_fig8 false ec winBefore
    | some m₁ => (p12 CloseByStateC) post
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC)
          (.inr (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))))) >>= cont)
        s_R sC s_fig8 false ec winBefore := by
  set s := sC.base
  have hD0 := stepR_send_D0_eq (decT := decT) (lam := lam) (Q := Q) (m₀ := m₀) (chal := chal)
    (rc := rc) hinv.hsim
  have hW0 := spqrCLocal_total hS hr
  have hsend_eq : ∀ k,
      (p9 stepSimCEager_send) k Q m₀ chal rc (sC, s_fig8, false) ec =
        (p9 stepSimEager_send) k Q m₀ chal rc (s, s_fig8) ec >>= fun res =>
          pure (res.1, ((cxSend P Dh encPt encT idOf lam Q sC res.2.1.1 res.1,
            res.2.1.2, false), res.2.2)) := fun k => by cases chal <;> rfl
  have hlift_none : ∀ (hE : ∀ k, (p9 stepSimEager_send) k Q m₀ chal rc (s, s_fig8) ec =
      pure (none, ((s, s_fig8), ec))),
      ∀ k, (p9 stepSimCEager_send) k Q m₀ chal rc (sC, s_fig8, false) ec =
        pure (none, ((sC, s_fig8, false), ec)) := fun hE k => by
    rw [hsend_eq, hE k, pure_bind]; rfl
  refine send_step_dispatch (decT := decT) (idOf := idOf) (lam := lam) (Q := Q) (m₀ := m₀)
    (chal := chal) (rc := rc) hinv.hsim ?_ ?_ ?_ ?_
  · intro k; cases chal with
    | none =>
      dsimp only [stepSim_send, Option.elim, Option.isSome, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact stepSim_transmit_eqW hinv.hsim.hmeta.hwin_fig8 hinv.hsim.hpqInv hW0
    | some m₁ =>
      dsimp only [stepSim_send, Option.elim, Option.isSome, Bool.true_and]
      exact stepSim_chall_eqW hinv.hsim.hmeta.hwin_fig8 hinv.hsim.hpqInv hW0
  · intro hstepR hE
    have hstepSim := hlift_none hE
    cases chal <;>
      exact closeByStateC_inr_same_amb_pure hD0 hstepR (hstepSim none)
        (fun idx _ => hstepSim (some idx)) rfl le_rfl
        (ih none s_R sC s_fig8 false ec winBefore epExp (c7_simInvCX_mono_r hinv (Nat.sub_le r 1)))
  · intro hstepR hE
    have hstepSim := hlift_none hE
    cases chal <;>
      exact c7_closeByStateC_inr_same_amb_bind_const (pure ()) _ (pure ())
        (fR := fun _ => (none, s_R)) (fS := fun _ => (none, ((sC, s_fig8, false), ec)))
        (fun _ => rfl) hD0 (by rw [pure_bind]; exact hstepR)
        (by simp only [pure_bind]; exact hstepSim none)
        (fun idx _ => by simp only [pure_bind]; exact hstepSim (some idx))
        (fun _ => rfl) (fun _ => le_rfl)
        (fun _ => ih none s_R sC s_fig8 false ec winBefore epExp
          (c7_simInvCX_mono_r hinv (Nat.sub_le r 1)))
  · intro s₁ hnoBob_mir hep_mir hsafeCh hstepR hEagerT hEagerF
    let fR := fun rq => sendPureR P ℓ encPt lam qep Q m₀ chal rq rc.isSome s_R
    let res := fun rq =>
      simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
    let ec' := if inReceiveOnlyEpoch s.mir Q then Function.update ec Q 0 else ec
    let sC' := fun rq => cxSend P Dh encPt encT idOf lam Q sC (res rq).2.1 (res rq).1
    let fS := fun rq => ((res rq).1, ((sC' rq, (res rq).2.2, false), ec'))
    have hpres := fun rq => c7_simSendStep_preserves_simInvC P Inv ℓ Dh hDh encPt encT decT idOf
      hX hD hrt hid lam qep q r hS hq32 hr Q m₀ chal rc.isSome s₁ rq x₀ s_R s s_fig8 ec winBefore
      epExp hinv.hsim hnoBob_mir hep_mir hsafeCh
    have hinvCX' : ∀ rq, SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀
        (fR rq).2 (sC' rq) (res rq).2.2 ec' winBefore epExp := fun rq => by
      have hbase : (sC' rq).base = (res rq).2.1 := c7_cxSend_base P Dh encPt encT idOf lam Q sC _ _
      rcases (hpres rq).2.2.2.2.2.2.1 hinv.huniq hinv.hidx with ⟨huniq', hidx'⟩
      rcases (hpres rq).2.2.2.2.2.2.2 sC rfl hinv.hkept hinv.hsync with ⟨hkept', hsync'⟩
      exact ⟨hbase ▸ (hpres rq).2.2.2.2.2.1, hbase ▸ huniq', hkept', hbase ▸ hidx', hsync'⟩
    cases hinw : inReceiveOnlyEpoch s.mir Q with
    | true =>
      have hstepSim : ∀ k, (p9 stepSimCEager_send) k Q m₀ chal rc (sC, s_fig8, false) ec =
          samCoin rc >>= fun rq => pure (fS rq) := fun k => by
        rw [hsend_eq, hEagerT hinw
          (fun rq => by have h := (hpres rq).2.2.2.1 hinw; simpa only [hinw, ite_true] using h) k,
          bind_assoc]
        simp only [fS, sC', res, ec', hinw, ite_true, pure_bind]; rfl
      cases chal <;>
        exact closeByStateC_inr_same_amb_bind (samCoin rc) fR fS
          (fun rq => (hpres rq).1) hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx))
          (fun rq => by rw [c7_cxSend_base]; exact (hpres rq).2.1)
          (fun rq => by rw [c7_cxSend_base]; exact (hpres rq).2.2.1)
          (fun rq => ih (fS rq).1 (fR rq).2 (sC' rq) (res rq).2.2 false ec' winBefore epExp
            (hinvCX' rq))
    | false =>
      have hstepSim : ∀ k, (p9 stepSimCEager_send) k Q m₀ chal rc (sC, s_fig8, false) ec =
          samCoin rc >>= fun rq => unif256 >>= fun _ => pure (fS rq) := fun k => by
        rw [hsend_eq, hEagerF hinw
          (fun rq => by
            have h := (hpres rq).2.2.2.2.1 hinw
            simpa only [hinw, Bool.false_eq_true, ite_false] using h) k]
        simp only [fS, sC', res, ec', hinw, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
        rfl
      cases chal <;>
        exact c7_closeByStateC_inr_same_amb_bind_const (samCoin rc) (pure ()) unif256
          (fun rq => (hpres rq).1) hD0 (by simp only [pure_bind]; exact hstepR)
          (hstepSim none) (fun idx _ => hstepSim (some idx))
          (fun rq => by rw [c7_cxSend_base]; exact (hpres rq).2.1)
          (fun rq => by rw [c7_cxSend_base]; exact (hpres rq).2.2.1)
          (fun rq => ih (fS rq).1 (fR rq).2 (sC' rq) (res rq).2.2 false ec' winBefore epExp
            (hinvCX' rq))

end ClusterSendC

@[expose] def c8_simCorrPureC (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun BV256 Pt)
    (encT : Pt → PublicKey) (Q : Party) (x : JointC PQ Pt ℓ) :
    Option (GhostState PQ) × JointC PQ Pt ℓ :=
  let sC := x.1
  let s := sC.base
  let s_fig8 := x.2.1
  let fl := x.2.2
  if s.stopped then (none, x)
  else if s.mir.win || !(s.mir.corrAllowed Q) || inReceiveOnlyEpoch s.mir Q ||
      !(SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q) then (none, x)
  else
    let z := corrPure Q s_fig8
    match z.1 with
    | none => (none, (sC, z.2, fl))
    | some figSt =>
      let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
          match figSt.γ with
          | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
              if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => s.chains
        else s.chains
      let g := LibsignalSim.toGhost (P := P) { s with chains } Q figSt
      (some g,
       ({ sC with base := { s with mir := s.mir.afterCorr Q, chains },
                  kept := Function.update sC.kept Q (Kept.ofSt figSt),
                  snaps := (Q, s.mir.epoch Q, g) :: sC.snaps }, z.2, fl))

theorem c8_stepSimCNone_corr_eq (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (Q : Party) (x : JointC PQ Pt ℓ) :
    (p9 stepSimCNone) (.inr Q) x = pure (c8_simCorrPureC P Dh encT Q x) :=
  stepSimCNone_corr_eq_steer P ℓ Dh encPt encT decT idOf lam qep Q x

theorem c8_keptInv_corr (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Q : Party) (sC : SimCSt PQ Pt ℓ) (s' : SimState PQ Pt ℓ)
    (snaps' : List (Party × ℕ × GhostState PQ)) (s_fig8 : Fig8GS Pt ℓ)
    (hkept : KeptInv P Dh encPt encT idOf lam sC s_fig8)
    (hhon : s'.honest = sC.base.honest)
    (htrans : ∀ R w, s'.mir.inTransit R w = sC.base.mir.inTransit R w) :
    let sC' : SimCSt PQ Pt ℓ :=
      { sC with base := s', kept := Function.update sC.kept Q (Kept.ofSt (s_fig8.st Q)),
                snaps := snaps' }
    KeptInv P Dh encPt encT idOf lam sC' (s_fig8.afterCorr Q) := by
  intro sC'
  refine ⟨fun R st hfull => ?_, fun R t v hfull hrs => ?_, fun R t => hkept.hvR R t⟩
  · by_cases hRQ : R = Q
    · subst hRQ; simp only [sC', Function.update_self, Kept.ofSt, Option.some.injEq] at hfull
      exact hfull.symm
    · simp only [sC', Function.update_of_ne hRQ] at hfull; exact hkept.hfull R st hfull
  · by_cases hRQ : R = Q
    · subst hRQ; simp only [sC', Function.update_self, Kept.ofSt, reduceCtorEq] at hfull
    · simp only [sC', Function.update_of_ne hRQ] at hfull hrs; exact hkept.hrs R t v hfull hrs

theorem c8_mem_of_lookup {α β : Type*} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => nomatch h
  | (k', v') :: xs, h => by
    rw [List.lookup_cons] at h; split at h
    · rename_i heq; rw [beq_iff_eq] at heq; rw [Option.some.injEq] at h; subst heq h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (c8_mem_of_lookup h)

theorem c8_epListA_getLast (n : ℕ) : (epListA n).getLast? = some (2 * n) := by
  unfold epListA
  have hraw : rawEpListA n = (List.range n).map (2 * ·) ++ [2 * n] := by
    unfold rawEpListA; rw [List.range_succ, List.map_append, List.map_singleton]
  rw [hraw, List.drop_append_of_le_length (by simp)]; simp

theorem c8_epListB_getLast {n : ℕ} (hn : 1 ≤ n) :
    (epListB n).getLast? = some (2 * (n - 1) + 1) := by
  unfold epListB
  have hraw : rawEpListB n = (List.range (n - 1)).map (2 * · + 1) ++ [2 * (n - 1) + 1] := by
    unfold rawEpListB
    conv_lhs =>
      rw [show n = (n - 1) + 1 by omega, List.range_succ, List.map_append, List.map_singleton]
  rw [hraw, List.drop_append_of_le_length (by simp; omega)]; simp

private theorem c8_corr_snap_sync
    {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ} {Dh : DHFun BV256 Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {qep q r : ℕ} {Q : Party} {x₀ : BV256}
    {s_R : GhostGS PQ ℓ} {sC : SimCSt PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}
    (hq32 : q < 2 ^ 32)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hinw_mir : inReceiveOnlyEpoch sC.base.mir Q = false)
    (hnospk_mir : SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q = true) :
    let s := sC.base
    let figSt := s_fig8.st Q
    let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    let g_snap := toGhost (P := P) { s with chains } Q figSt
    EpochSync P Dh encPt encT idOf s.honest sC.sent ((Q, s.mir.epoch Q, g_snap) :: sC.snaps)
      (s_fig8.afterCorr Q) epExp := by
  intro s figSt chains g_snap hwin'
  rcases hinv.hsync hwin' with ⟨K, rk, hK⟩
  refine ⟨K, rk, { hK with hsnaps := fun snap hsnap => ?_ }⟩
  rcases List.mem_cons.mp hsnap with rfl | hsnap
  · have hsends_Q : Q.sendsIn (s.mir.epoch Q) = true := by
      simpa [inReceiveOnlyEpoch] using hinw_mir
    have hchains_Q : chains Q = s.chains Q := by
      cases Q with
      | A => dsimp [chains]
      | B =>
        dsimp [chains]; split
        · cases figSt.γ <;> simp [Function.update_of_ne (by decide : Party.B ≠ Party.A)]
        · rfl
    have hno_none_Q : ∀ g ∈ s.chains Q, g.key.isNone = false := by
      cases Q with
      | B => exact hinv.hsim.hchainsB_none
      | A =>
        exact chainsEpochInvA_no_none hinv.hsim.hchainsA
          (by simpa [SM.noAliceCorrWhileAliceBelowEpoch10] using hnospk_mir)
    rcases hinv.hsim.hspur Q with ⟨_, _, _, hnot_inw, _⟩
    rcases hnot_inw hinw_mir with ⟨hγ_Q, _, vS, hvS, hvS_last⟩
    have hidx_Q_lt : vS.lastIndex < 2 ^ 32 := by have := hinv.hsim.hidx_le Q; omega
    have hsend_Q : vS.chainKey = lChainAt P.C.F (K (s.mir.epoch Q)) vS.lastIndex := by
      have h := hK.hsend Q vS hvS (by rw [hinv.hsim.htcur Q]; exact hsends_Q)
      rwa [hinv.hsim.htcur Q] at h
    refine ⟨hsends_Q, ?_, ?_,
      ⟨vS.lastIndex, hidx_Q_lt,
        (by dsimp only [g_snap, toGhost, figSt, s]; rw [hγ_Q, hvS]; dsimp only; rw [hsend_Q])⟩,
      ?_, ?_⟩
    · change s.mir.epoch Q ≤ max (s_fig8.st .A).tcur (s_fig8.st .B).tcur
      rw [hinv.hsim.htcur .A, hinv.hsim.htcur .B]
      cases Q with | A => exact Nat.le_max_left _ _ | B => exact Nat.le_max_right _ _
    · change figSt.root = rk (s.mir.epoch Q); rw [← hinv.hsim.htcur Q]; exact hK.hroot Q
    · intro rc_ch hrc_ch; dsimp only [g_snap, toGhost] at hrc_ch
      rw [hchains_Q, List.mem_map] at hrc_ch
      rcases hrc_ch with ⟨g, hg, rfl⟩
      rcases hinv.hsim.hchains_sync Q g hg with ⟨hgep, _, hgkey, v, hvR, hsync_g⟩
      rw [hno_none_Q g hg, ite_eq_right Bool.false_ne_true] at hgkey
      rcases hK.hrecv Q g.epoch v hvR with ⟨hv_ck, hv_sk⟩
      refine ⟨g.epoch, hgep, (by dsimp only [figSt]; rw [hvR, hgkey]; rfl),
        ⟨v.lastIndex, hsync_g.last_lt, (by dsimp only [figSt]; rw [hvR]; dsimp only; rw [hv_ck])⟩,
        fun mk hmk => ?_⟩
      dsimp only [figSt] at hmk; rw [hvR] at hmk; dsimp only at hmk
      rw [List.mem_filterMap] at hmk
      rcases hmk with ⟨j, hj, hmap_j⟩
      cases hlk : v.skippedKeys.lookup j with
      | none => rw [hlk] at hmap_j; cases hmap_j
      | some seed =>
        rw [hlk, Option.map_some, Option.some.injEq] at hmap_j; subst hmap_j; dsimp only
        rcases hsync_g.mem_skipped j hj with ⟨hj1, hj_le, _⟩
        have hj_lt : j - 1 < 2 ^ 32 := by have := hsync_g.last_lt; omega
        have hctr : (BitVec.ofNat 32 (j - 1)).toNat + 1 = j := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt]; omega
        have hsk := hv_sk (j, seed) (c8_mem_of_lookup hlk)
        dsimp only at hsk; rw [hctr, hsk]
    · intro h2
      have h2' : 2 ≤ s.mir.epoch Q := h2
      have hlast_ep : ((s.chains Q).map (·.epoch)).getLast? = some (s.mir.epoch Q - 1) := by
        cases Q with
        | A =>
          have hmod : s.mir.epoch .A % 2 = 1 := by simpa [Party.sendsIn] using hsends_Q
          rw [hinv.hsim.hchainsA_ep, c8_epListA_getLast]; congr 1
          change 2 * (s.mir.epoch .A / 2) = s.mir.epoch .A - 1; omega
        | B =>
          have hmod : s.mir.epoch .B % 2 = 0 := by simpa [Party.sendsIn] using hsends_Q
          rw [hinv.hsim.hchainsB_ep, c8_epListB_getLast (n := (s.mir.epoch .B + 1) / 2) (by omega)]
          congr 1; change 2 * ((s.mir.epoch .B + 1) / 2 - 1) + 1 = s.mir.epoch .B - 1; omega
      rw [List.getLast?_map, Option.map_eq_some_iff] at hlast_ep
      rcases hlast_ep with ⟨g_last, hglast, hg_ep⟩
      have hmem_last := List.mem_of_getLast? hglast
      rcases hinv.hsim.hchains_sync Q g_last hmem_last with ⟨_, _, hgkey_last, v_last, hvR_last, _⟩
      rw [hno_none_Q g_last hmem_last, ite_eq_right Bool.false_ne_true, hg_ep] at hgkey_last
      dsimp only [g_snap, toGhost, figSt]; rw [hchains_Q, List.getLast?_map, hglast, Option.map_some]
      exact ⟨_, rfl, by rw [hvR_last]; dsimp only; rw [hgkey_last]; rfl⟩
  · exact hK.hsnaps snap hsnap

/-- One-step `CloseByStateCK` reduction for `corr` queries. -/
theorem closeByStateCK_corr_step (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun BV256 Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hr : 0 < r) (Q : Party) (E : StepEnvC PQ Pt ℓ (Option (GhostState PQ)))
    (x₀ : BV256) (s_R : GhostGS PQ ℓ) (sC : SimCSt PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BV256) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec'
        winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    (p12 CloseByStateCK) (.inr Q) E s_R sC s_fig8 false ec winBefore := by
  set s := sC.base
  have hD0 := stepR_D0_eq_of_simInvC P (InvB Inv q r) ℓ Dh encPt encT decT lam qep q r x₀
    (.inr Q) s_R s s_fig8 ec winBefore epExp hinv.hsim (by rintro ⟨_, _⟩ ⟨⟩)
  have hstepR_base := stepR_corr_eq_of_simInvC (decT := decT) (lam := lam) (Q := Q) hinv.hsim
  have hwin_mir := hinv.hsim.hmeta.hwin_mir; have hwin_fig8 := hinv.hsim.hmeta.hwin_fig8
  have hstop := hinv.hsim.hmeta.hstop; have hcorr_fig8 := hinv.hsim.hmeta.corrAllowed_fig8 Q
  by_cases hguard : (!(s.mir.corrAllowed Q) || inReceiveOnlyEpoch s.mir Q ||
      !(SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q)) = true
  · have hstepSim : ∀ k, (p9 stepSimCEager) k (.inr Q) (sC, s_fig8, false) ec =
        pure (none, ((sC, s_fig8, false), ec)) := fun k => by
      change (p9 stepSimCEagerCorr) k Q (sC, s_fig8, false) ec = _
      unfold stepSimCEagerCorr
      change (p9 stepSimCNone) (.inr Q) (sC, s_fig8, false) >>= _ = _
      rw [c8_stepSimCNone_corr_eq]; unfold c8_simCorrPureC; dsimp only [s] at *
      rw [hstop, ite_eq_right Bool.false_ne_true, hwin_mir, Bool.false_or, hguard, ite_eq_left rfl,
          pure_bind, updateAllEagerCoins_self_unused sC.base.mir ec hinv.hsim.hec, pure_bind]
    exact closeByStateCK_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ (.inr Q) E
      s_R s_R sC sC s_fig8 s_fig8 false false ec ec winBefore none hD0
      (by rw [hstepR_base, hguard, ite_eq_left rfl]) (hstepSim none)
      (fun idx _ => hstepSim (some idx)) rfl le_rfl
      (ih none s_R sC s_fig8 false ec winBefore epExp (c7_simInvCX_mono_r hinv (Nat.sub_le r 1)))
  · have hguard_f : (!(s.mir.corrAllowed Q) || inReceiveOnlyEpoch s.mir Q ||
        !(SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q)) = false := Bool.eq_false_iff.mpr hguard
    have hcorr_mir : s.mir.corrAllowed Q = true := by
      revert hguard_f; cases s.mir.corrAllowed Q <;> simp
    have hinw_mir : inReceiveOnlyEpoch s.mir Q = false := by
      revert hguard_f; cases inReceiveOnlyEpoch s.mir Q <;> simp
    have hnospk_mir : SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q = true := by
      revert hguard_f; cases SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q <;> simp
    set figSt := s_fig8.st Q
    set chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    set g_snap := toGhost (P := P) { s with chains } Q figSt
    set s' : SimState PQ Pt ℓ := { s with mir := s.mir.afterCorr Q, chains }
    set sC' : SimCSt PQ Pt ℓ :=
      { sC with base := s', kept := Function.update sC.kept Q (Kept.ofSt figSt),
                snaps := (Q, s.mir.epoch Q, g_snap) :: sC.snaps }
    rcases simCorr_preserves_simInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r Q x₀ s_R s s_fig8
      ec winBefore epExp hinv.hsim hcorr_mir hinw_mir hnospk_mir with ⟨hans_eq, hsimC⟩
    have hstepSim : ∀ k, (p9 stepSimCEager) k (.inr Q) (sC, s_fig8, false) ec =
        pure (some (s_R.st Q), ((sC', s_fig8.afterCorr Q, false), ec)) := fun k => by
      change (p9 stepSimCEagerCorr) k Q (sC, s_fig8, false) ec = _
      unfold stepSimCEagerCorr
      change (p9 stepSimCNone) (.inr Q) (sC, s_fig8, false) >>= _ = _
      rw [c8_stepSimCNone_corr_eq]
      have hcorrP : corrPure Q s_fig8 = (some figSt, s_fig8.afterCorr Q) := by
        unfold corrPure; rw [hwin_fig8, hcorr_fig8, hcorr_mir]; rfl
      have hsimCorr : c8_simCorrPureC P Dh encT Q (sC, s_fig8, false) =
          (some (s_R.st Q), (sC', s_fig8.afterCorr Q, false)) := by
        unfold c8_simCorrPureC; dsimp only
        rw [show (sC, s_fig8, false).1.base = s from rfl, ite_eq_right (by rw [hstop]; decide),
            hwin_mir, Bool.false_or, hguard_f, ite_eq_right Bool.false_ne_true, hcorrP]
        dsimp only; rw [hans_eq]; rfl
      rw [hsimCorr, pure_bind,
        updateAllEagerCoins_same_inWin s.mir (s.mir.afterCorr Q) ec rfl rfl hinv.hsim.hec,
        pure_bind]
    exact closeByStateCK_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ
      (.inr Q) E s_R (s_R.afterCorr Q) sC sC' s_fig8 (s_fig8.afterCorr Q) false false ec ec
      winBefore (some (s_R.st Q)) hD0 (by rw [hstepR_base, hguard_f, ite_eq_right Bool.false_ne_true])
      (hstepSim none) (fun idx _ => hstepSim (some idx)) rfl
      (by simp [remWin, sC', s', s, winCount_afterCorr_eq])
      (ih (some (s_R.st Q)) (s_R.afterCorr Q) sC' (s_fig8.afterCorr Q) false ec winBefore epExp
        ⟨hsimC.mono (fun R => InvB.mono (Nat.sub_le r 1) (hinv.hsim.hpqInv R)), hinv.huniq,
         c8_keptInv_corr P Dh encPt encT idOf lam Q sC s' ((Q, s.mir.epoch Q, g_snap) :: sC.snaps)
           s_fig8 hinv.hkept rfl (fun _ _ => rfl), hinv.hidx,
         c8_corr_snap_sync hq32 hinv hinw_mir hnospk_mir⟩)

end CryptoGames.LibsignalSM.Proofs.Refinement
