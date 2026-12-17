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
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.EvictedMismatch.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Amb
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.HelpersC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Sync
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Inject
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# Inject step of the C refinement

Proves `closeByStateCK_inject_step` across early-reject, known-chain, evicted-epoch
(including `DEV-LS36` salt mismatch), zero-agreement, and new-chain sub-hops.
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
local notation:max "fUpd" => Function.update

section InjectInternals

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
  [Inhabited PQ] [SampleableType PQC]
variable {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ}
  {Dh : DHFun BV256 Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
  {qep q r : ℕ} {δ : ℝ≥0∞} {x₀ : BV256}
  {Q : Party} {w : Bytes} {E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ)))}
  {s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes}
  {sC : LibsignalToModularSchemeSimState PQ Pt ℓ}
  {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
  {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}

local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "F8GS" => SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
local notation "SStC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation "lF8" => lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
local notation "sms" => libsignalSessionScheme P ℓ encPt lam
local notation "adm" => ratchetKeyAdmissible P.codec decT encT
local notation "SInvX" =>
  SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp
set_option quotPrecheck false in
local notation "CBK" =>
  CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inr (Q, w))) E
    s_R sC s_fig8 false ec winBefore
set_option quotPrecheck false in
local notation "InjIH" =>
  ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
    SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀
      s_R' sC' s_fig8' ec' winBefore' epExp' →
    CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore'
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)
local macro "inj_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true, $xs,*])

private theorem fwdCPure_false_honest_irrel (isDel : Bool) (ci? : Option ℕ)
    (T : PublicKey) (pq' : PQ) (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt)
    (x : JointC PQ Pt ℓ) :
    fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w isDel ci? T pq' honestC c' x =
      fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w isDel ci? T pq' none c' x := by
  unfold fwdCPure
  cases honestC <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem fwdCPure_false_rejected (isDel : Bool) (ci? : Option ℕ)
    (T : PublicKey) (pq' : PQ) (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt)
    (sC' : SStC) (g g' : F8GS) (fl : Bool)
    (hfwd : fwdPure lF8 3 (qep + 1) SM.Config.h1 sC'.base Q c' g = (some .rejected, g')) :
    fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w isDel ci? T pq' honestC c' (sC', g, fl) =
      (some .rejected, (sC', g', fl)) := by
  rw [fwdCPure_false_honest_irrel]; unfold fwdCPure; dsimp only; rw [hfwd]; rfl

private theorem inject_guard_unpack {s : SimState PQ Pt ℓ}
    (hmeta : SameMeta s_R s s_fig8)
    (hguard : ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3) || !(adm w)) = false) :
    (s.mir.inTransit Q.other w).isSome = false ∧ s.mir.safeInj 3 = true ∧ adm w = true ∧
    (s_R.win || (s_R.inTransit Q.other w).isSome || !(s_R.safeInj 3) ||
      !((configR1OnCurve (St := GhostState PQ) (Msg := Plain ℓ) adm).injOK w)) = false := by
  refine ⟨by revert hguard; cases (s.mir.inTransit Q.other w).isSome <;> simp,
    by revert hguard; cases (s.mir.inTransit Q.other w).isSome <;> cases s.mir.safeInj 3 <;> simp,
    by revert hguard; cases (s.mir.inTransit Q.other w).isSome <;>
         cases s.mir.safeInj 3 <;> cases adm w <;> simp,
    by rw [hmeta.hwin_R, hmeta.inTransit_R_isSome, hmeta.safeInj_R]
       simpa [configR1OnCurve] using hguard⟩

private theorem inject_fwd_and_guard (idOf : Party → IdentityKey) (lam : Pt) {s₁ : SimState PQ Pt ℓ}
    (hsim : SimInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R sC.base s_fig8 ec winBefore epExp)
    (htr : (sC.base.mir.inTransit Q.other w).isSome = false) (hsafe : sC.base.mir.safeInj 3 = true)
    (hhon : s₁.honest = sC.base.honest) (hmir : s₁.mir = sC.base.mir)
    (c : Fig8C Pt) (htoWire : LibsignalSim.toWire c = w) :
    fwdPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 s₁ Q c s_fig8 =
      injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q c s_fig8 ∧
    (s_fig8.win || (s_fig8.inTransit Q.other c).isSome || !s_fig8.safeInj 3) = false :=
  ⟨fwdPure_of_inTransit_false (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1)
      SM.Config.h1 s₁ Q w c s_fig8
      (hhon ▸ fun wc hwc => (hsim.hhon wc hwc).1.1) htoWire (hmir ▸ htr),
   by rw [hsim.hmeta.hwin_fig8,
        inTransit_fig8_isSome_of_toWire hsim.hmeta Q w c htoWire htr,
        hsim.hmeta.safeInj_fig8 3, hsafe]; rfl⟩

private theorem injectPure_win_of {c : Fig8C Pt} {st' : Fig8St Pt} {t' i' : ℕ}
    {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hg : (s_fig8.win || (s_fig8.inTransit Q.other c).isSome || !s_fig8.safeInj 3) = false)
    (hfig : (lF8).receive (s_fig8.st Q) c = some (st', t', i', pm))
    (hgt : ¬ ((qep + 1) + 1 < t')) (htriv : s_fig8.trivial 3 ⟨Q.other, t', i'⟩ = false) :
    injectPure lF8 3 (qep + 1) SM.Config.h1 Q c s_fig8 =
      (some .rejected, { s_fig8 with win := true }) := by
  unfold injectPure SM.Config.h1; simp only [hg, Bool.false_eq_true, ↓reduceIte, hfig, hgt, htriv]

private theorem stepR_inject_const (P : Params PQ PQC) (encPt : Pt → Bytes) (lam : Pt) (qep : ℕ)
    {cfg : ConfigR (GhostState PQ) (Plain ℓ) Bytes}
    {ans : Option (RecvResult (Plain ℓ))} {s_R' : GGS}
    (hg : (s_R.win || (s_R.inTransit Q.other w).isSome || !s_R.safeInj 3 || !cfg.injOK w) = false)
    (hstep : ∀ rc, injectRPure (libsignalSessionScheme P ℓ encPt lam) 3 qep cfg Q w rc s_R = (ans, s_R')) :
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep cfg (.inl (.inr (Q, w))) s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (ans, s_R')) := by
  rw [stepR_inject_eq]; simp only [hg, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext rc; rw [hstep rc]

private theorem close_amb_rej_eager (hr : 0 < r) (hinv : SInvX)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = false)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (hstop0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w false (sC.base, s_fig8) ec).2.1.stopped = true)
    (hnone_eager : (p9 stepSimCEager) none (.inl (.inr (Q, w))) (sC, s_fig8, false) ec =
      pure (some .rejected, (({ sC with base := { sC.base with amb := sC.base.amb + 1 } }, s_fig8, false), ec)))
    (ih : InjIH) : CBK :=
  closeByStateCK_inject_amb_reject
    (hnpW := recvPanicsW_eq_false_of P Q w sC.base hlen hparse hpan)
    P Inv ℓ Dh encPt encT decT idOf lam qep q r hr δ x₀ Q w E s_R sC s_fig8 ec winBefore
    epExp hinv hguard
    (fun rc => by unfold libsignalSessionScheme; dsimp only; rw [hrcv rc]; rfl)
    hstop0 hnone_eager (ih (some .rejected))

private theorem close_amb_rej (hr : 0 < r) (hinv : SInvX)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = false)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (hstop0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w false (sC.base, s_fig8) ec).2.1.stopped = true)
    (hstep_none : (p9 simRecvStep) none Q w false 0 (sC.base, s_fig8) =
      (some .rejected, ({ sC.base with amb := sC.base.amb + 1 }, s_fig8)))
    (hstepC_none : (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) =
      (some .rejected, ({ sC with base := { sC.base with amb := sC.base.amb + 1 } }, s_fig8, false)))
    (ih : InjIH) : CBK :=
  close_amb_rej_eager hr hinv hguard hlen hparse hpan hrcv hstop0
    (stepSimCEager_inject_of_not_stops hinv.hsim.hec (simRecvUsesCoin_none P encT decT Q w false _)
      (simRecvStops_eq_false_of (by dsimp only [JointC.sim]; rw [hstep_none]; exact hinv.hsim.hmeta.hstop)) hstepC_none rfl)
    ih

private theorem inject_mkC_newChain_eq {s : SimState PQ Pt ℓ}
    (hinv : SimInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hdec : ∀ T, decT (encT T) = some T) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (salt : Salt)
    (hevict : ((((s.honest.find? fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
      fun c => decide (c.1.1 ≠ s.mir.epoch Q + 1)) == some true) = false)
    (T : Pt) (hencT : encT T = h.senderRatchetKey) :
    let raw := ((s.mir.epoch Q + 1, some T), (h.counter.toNat + 1,
      ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))),
        effectiveHkdfSalt32 salt)))
    (match (s.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with
     | some c => if c.2.2.2 = effectiveHkdfSalt32 salt then c else raw
     | none => raw) = raw := by
  intro raw
  have hinj := encT_injective hdec
  cases hfind_hon : s.honest.find? (fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
  | none => rfl
  | some wc =>
    have hmem := List.mem_of_find?_eq_some hfind_hon
    have hpred := List.find?_some hfind_hon
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases wc with ⟨w_c, c_h⟩; rcases hpred with ⟨hw_eq, _⟩
    dsimp only at hw_eq; rw [hw_eq] at hmem
    simp only [hfind_hon, Option.map_some, beq_eq_false_iff_ne, Ne,
      Option.some.injEq, decide_eq_true_eq] at hevict
    have hc_ep : c_h.1.1 = s.mir.epoch Q + 1 := Decidable.of_not_not hevict
    dsimp only [Option.map]; split
    · rename_i hsalt
      rcases (hinv.hhon (w, c_h) hmem).1 with
        ⟨_, _, _, hraw, _, _, hT_c, h₀, body₀, hparse₀, _, hsrk, hctr, _⟩
      rcases Prod.mk.inj (Option.some.inj (hparse.symm.trans hparse₀)) with ⟨rfl, rfl⟩
      have hT_eq : T = Dh.dh (epExp c_h.1.1) Dh.base := hinj (hencT.trans hsrk)
      rcases c_h with ⟨⟨t_c, T_c⟩, ⟨i_c, ⟨raw_c, salt_c⟩⟩⟩
      dsimp only [raw] at hc_ep hT_c hT_eq hctr hraw hsalt ⊢
      rw [hc_ep, hT_c, ← hT_eq, ← hctr, hraw, hsalt]
    · rfl

private theorem closeByStateCK_inject_knownChain
    (hinj : Function.Injective encT) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hS : SpqrCLocal P.spqr q Inv) (hinv : SInvX)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = false)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt}
    (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    {ci : ℕ}
    (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci)
    (ih : InjIH) : CBK := by
  have hsim := hinv.hsim; have hmeta := hsim.hmeta
  have hpq' : InvB Inv q r pq' := InvB.recv hS (hsim.hpqInv Q) hspqr
  obtain ⟨htr_mir, hsafe_mir, himg, hguard_R⟩ := inject_guard_unpack hmeta hguard
  rcases lOnImage_some_of_parse P decT encT w h body himg hlen hparse with ⟨T, hdecT, hencT⟩
  have hT : ((decT h.senderRatchetKey).map encT).getD dummyKey = h.senderRatchetKey := by
    rw [hdecT, Option.map_some, Option.getD_some, hencT]
  let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
  rcases getElem?_of_findIdx_ghost (sC.base.chains Q) h.senderRatchetKey ci hfind with ⟨g', hg_elem', hg_key'⟩
  have hg_eq : g = g' := by simp [g, List.getD, hg_elem']
  have hg_elem : (sC.base.chains Q)[ci]? = some g := by rw [hg_eq, hg_elem']
  have hg_key : g.key = some h.senderRatchetKey := by rw [hg_eq, hg_key']
  rcases hsim.hchains_sync Q g (List.mem_of_getElem? hg_elem) with ⟨hg_ep_le, _, hg_key_sync, v, hvR, _⟩
  have hg_none : g.key.isNone = false := by rw [hg_key]; rfl
  simp only [hg_none, Bool.false_eq_true, ↓reduceIte, hg_key] at hg_key_sync
  have hsrk_eq : h.senderRatchetKey = encT (Dh.dh (epExp g.epoch) Dh.base) := Option.some.inj hg_key_sync
  let i := h.counter.toNat + 1
  let c : Fig8C Pt :=
    ((g.epoch, decT h.senderRatchetKey),
      (i, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))
  let c_mk : Fig8C Pt :=
    match (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with
    | some c₀ => if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else c
    | none => c
  have hmkC : c_mk = c := by
    refine mkC_eq_raw_of_honest_epochC P (InvB Inv q r) Dh encT decT hinj epExp sC.base Q w
      h body (sC.base.pq Q) pq' salt g.epoch hdecT hencT
      (fun wc hwc => (hsim.hhon wc hwc).1) hparse hspqr hpan ?_ (hsim.hpqInv Q)
    intro wc hwc hwc_w _; rcases wc with ⟨w₀, c₀⟩; dsimp only at hwc_w ⊢; subst w₀
    rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp (hsim.hhon (w, c₀) hwc).1 hparse with
      ⟨_, hsrk₀, _, _⟩
    have hle_g : g.epoch ≤ max (maxActiveEp sC.base.mir .A) (maxActiveEp sC.base.mir .B) := by
      have h1 : g.epoch ≤ maxActiveEp sC.base.mir Q := le_trans hg_ep_le (by unfold maxActiveEp; omega)
      cases Q <;> [exact le_trans h1 (le_max_left _ _); exact le_trans h1 (le_max_right _ _)]
    exact hsim.hcoll c₀.1.1 g.epoch (hsim.hhon (w, c₀) hwc).2.1 hle_g (hinj (hsrk₀.symm.trans hsrk_eq))
  obtain ⟨hfwd, hguard_fig8⟩ := inject_fwd_and_guard idOf lam hsim htr_mir hsafe_mir rfl rfl c
    (toWire_raw_eq w hlen g.epoch (decT h.senderRatchetKey) i (effectiveHkdfSalt32 salt))
  have huse : ∀ k, simRecvUsesCoin P encT decT k Q w false (sC.base, s_fig8) = false := fun k => by
    unfold simRecvUsesCoin
    simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind]
  let pos : SM.Pos := ⟨Q.other, g.epoch, i⟩
  let mir' := sC.base.mir.accept Q () pos
  have hmir_ep : mir'.epoch = sC.base.mir.epoch := WP2A.I3.accept_epoch_eq_of_le sC.base.mir Q () pos hg_ep_le
  have hstep_all := fun rc => receive_knownChain_expectedGhost_eqC hinj lam hid hsim Q w hlen
    hparse haddrs hspqr hpan hfind (decT h.senderRatchetKey) hT mir' hmir_ep rfl rc
  have hgen : g.rejects i = false →
      (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) =
        fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w false (some ci) h.senderRatchetKey
          pq' none c (sC, s_fig8, false) := fun hrej_f => by
    unfold simRecvStepCGen
    inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
      show ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false from hrej_f]
    rw [fwdCPure_false_honest_irrel]
    change fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w false (some ci)
      h.senderRatchetKey pq' none c_mk (sC, s_fig8, false) = _
    rw [hmkC]
  have hsim_gen : g.rejects i = false → ∀ k,
      (p9 simRecvStep) k Q w false 0 (sC.base, s_fig8) =
        (let z := injectPure lF8 3 (qep + 1) SM.Config.h1 Q c s_fig8
         let a := onAnswerPure qep Q w false (some ci) h.senderRatchetKey pq' z.1 sC.base
         (a.1, (a.2, z.2))) := fun hrej_f k => by
    unfold simRecvStep
    inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
      show ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false from hrej_f]
    change (let z := fwdPure lF8 3 (qep + 1) SM.Config.h1 sC.base Q c_mk s_fig8
            let a := onAnswerPure qep Q w false (some ci) h.senderRatchetKey pq' z.1 sC.base
            (a.1, (a.2, z.2))) = _
    rw [hmkC, hfwd]
  by_cases hrej : g.rejects i = true
  · refine closeByStateCK_inject_reject_same hinv hguard (fun rc => (hstep_all rc).1 hrej) huse (fun k => ?_) ?_ ih
    · unfold simRecvStep
      inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
        show ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = true from hrej]
    · unfold simRecvStepCGen
      inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
        show ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = true from hrej]
  · have hrej_f : g.rejects i = false := Bool.eq_false_iff.mpr hrej
    cases hfig : (lF8).receive (s_fig8.st Q) c with
    | none =>
      have hinj_fig8 : injectPure lF8 3 (qep + 1) SM.Config.h1 Q c s_fig8 = (some .rejected, s_fig8) := by
        unfold injectPure; simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig]
      refine closeByStateCK_inject_reject_same hinv hguard
        (fun rc => by have h2 := (hstep_all rc).2 hrej_f; dsimp only at h2; rw [hfig] at h2; exact h2)
        huse (fun k => by rw [hsim_gen hrej_f k, hinj_fig8]; rfl)
        (by rw [hgen hrej_f]; unfold fwdCPure; dsimp only; rw [hfwd, hinj_fig8]; rfl) ih
    | some res_fig =>
      rcases res_fig with ⟨st', t', i', pub, m⟩
      have h2_0 := (hstep_all 0).2 hrej_f; dsimp only at h2_0; rw [hfig] at h2_0
      rcases h2_0 with ⟨ht', hi', _, ⟨v', hst', hsync'⟩, _⟩; subst ht' hi'
      have hnot_gt : ¬ (qep + 1 < g.epoch) := by have := hsim.hep_le Q; omega
      have hnot_gt_fig8 : ¬ ((qep + 1) + 1 < g.epoch) := by omega
      by_cases htriv : sC.base.mir.trivial 3 pos = true
      · let s' : SimState PQ Pt ℓ :=
          { sC.base with
            mir := mir', pq := fUpd sC.base.pq Q pq', unackA := sC.base.unackA && Q != Party.A,
            chains := fUpd sC.base.chains Q ((sC.base.chains Q).modify ci (·.accept i)) }
        let kept' := fUpd sC.kept Q
          (Kept.recv (fig := lF8) (fs := lFS P.C P.codec ℓ encT idOf 25000) c (sC.kept Q))
        let sC' : SStC := { sC with base := s', kept := kept' }
        let s_fig8' := s_fig8.accept Q st' pos
        let st_R' := expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q)
        let s_R' := s_R.accept Q st_R' pos
        have htriv_R : s_R.trivial 3 pos = true := by rw [hmeta.trivial_R, htriv]
        have htriv_fig8 : s_fig8.trivial 3 pos = true := by rw [hmeta.trivial_fig8, htriv]
        have hinj_fig8 : injectPure lF8 3 (qep + 1) SM.Config.h1 Q c s_fig8 =
            (some (.accepted g.epoch i (some (pub, m))), s_fig8') := by
          unfold injectPure
          simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig,
            show ¬ (qep + 1 + 1 < ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch) from hnot_gt_fig8,
            show s_fig8.trivial 3
              ⟨Q.other, ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch, h.counter.toNat + 1⟩ = true
              from htriv_fig8]
          rfl
        have hresC : (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) =
            (some (.accepted g.epoch i (some m)), (sC', s_fig8', false)) := by
          rw [hgen hrej_f]; unfold fwdCPure; dsimp only; rw [hfwd, hinj_fig8]
          unfold onAnswerPure onAcceptPure
          simp only [hnot_gt, show sC.base.mir.trivial 3 ⟨Q.other, g.epoch, i⟩ = true from htriv, ↓reduceIte]
          rfl
        have hstepC : ∀ k, (p9 stepSimCEager) k (.inl (.inr (Q, w))) (sC, s_fig8, false) ec =
            pure (some (.accepted g.epoch i (some m)), ((sC', s_fig8', false), ec)) := fun k =>
          stepSimCEager_inject_of_not_stops hsim.hec (huse k)
            (simRecvStops_eq_false_of
              (by dsimp only [JointC.sim]; rw [hsim_gen hrej_f k, hinj_fig8]; unfold onAnswerPure onAcceptPure
                  simp only [hnot_gt, show sC.base.mir.trivial 3 ⟨Q.other, g.epoch, i⟩ = true from htriv,
                    ↓reduceIte]; exact hmeta.hstop))
            hresC hmir_ep
        have hstepR := stepR_inject_const P encPt lam qep (ans := some (.accepted g.epoch i (some m))) (s_R' := s_R')
          hguard_R fun rc => by
            have h2_rc := (hstep_all rc).2 hrej_f; dsimp only at h2_rc; rw [hfig] at h2_rc
            rcases h2_rc with ⟨_, _, _, _, m_raw, hm_raw, hrec_rc⟩; unfold injectRPure
            have hrcv_R : (sms).receive (s_R.st Q) w rc = some (st_R', g.epoch, i, m) := by
              unfold libsignalSessionScheme; dsimp only; rw [hrec_rc]; simp [hm_raw, st_R', s', g, i]
            simp only [hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R, hnot_gt,
              show s_R.trivial 3 ⟨Q.other, g.epoch, i⟩ = true from htriv_R]; rfl
        have hD0 : stepR sms 3 qep (configEpoch0Distinguisher adm) (.inl (.inr (Q, w))) s_R =
            stepR sms 3 qep (configR1OnCurve adm) (.inl (.inr (Q, w))) s_R := by
          refine stepR_inject_configD0_eq_configR1OnCurve P ℓ encPt lam adm qep Q w s_R
            (Or.inr fun rc _ _ _ _ hrcv => ?_)
          have h2_rc := (hstep_all rc).2 hrej_f; dsimp only at h2_rc; rw [hfig] at h2_rc
          rcases h2_rc with ⟨_, _, _, _, _, _, hrec_rc⟩
          unfold libsignalSessionScheme at hrcv; dsimp only at hrcv; rw [hrec_rc] at hrcv
          cases hrcv; exact Or.inr (Or.inl htriv_R)
        have hold : g.epoch ≤ (s_fig8.st Q).tcur := ((hinv.hkept.hvR Q g.epoch).mp (by simp [hvR])).1
        subst hst'
        exact (p9 closeByStateCK_inr_const_rc_same_amb) q δ (.inl (.inr (Q, w))) E s_R s_R' sC sC'
          s_fig8 s_fig8' false false ec ec winBefore (some (.accepted g.epoch i (some m)))
          hD0 hstepR (hstepC none) (fun idx _ => hstepC (some idx)) rfl
          (by unfold remWin; rw [winCount_accept_of_le sC.base.mir Q () pos hg_ep_le])
          (ih _ s_R' sC' s_fig8' false ec winBefore epExp
            (simInvCX_inject_known_accept hinv Q ci g i pq' hg_elem v' hsync' pos rfl hpq' s' rfl
              s_fig8' rfl s_R' rfl kept'
              (keptInv_recv_accept hinv.hkept Q (hsim.hst_id Q) c _ _ hfig rfl rfl)
              (epochSync_recv_old P Dh encPt encT idOf lam _ _ _ _ _ hinv.hsync Q c _ _ hfig
                hold rfl (fun hw => hw) (fun _ hwc => hwc))))
      · have htriv_f : sC.base.mir.trivial 3 pos = false := Bool.eq_false_iff.mpr htriv
        have htriv_R : s_R.trivial 3 pos = false := by rw [hmeta.trivial_R, htriv_f]
        have htriv_fig8 : s_fig8.trivial 3 pos = false := by rw [hmeta.trivial_fig8, htriv_f]
        have hinj_fig8 := injectPure_win_of hguard_fig8 hfig hnot_gt_fig8 htriv_fig8
        have hresC : (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) =
            (some .rejected, (sC, { s_fig8 with win := true }, false)) := by
          rw [hgen hrej_f]; unfold fwdCPure; dsimp only; rw [hfwd, hinj_fig8]; rfl
        have hSim := stepSimCEager_inject_of_not_stops hsim.hec (huse none)
          (simRecvStops_eq_false_of (by dsimp only [JointC.sim]; rw [hsim_gen hrej_f none, hinj_fig8]; exact hmeta.hstop))
          hresC rfl
        have hstepR := stepR_inject_const P encPt lam qep (ans := some .rejected) (s_R' := { s_R with win := true })
          hguard_R fun rc => by
            have h2_rc := (hstep_all rc).2 hrej_f; dsimp only at h2_rc; rw [hfig] at h2_rc
            rcases h2_rc with ⟨_, _, _, _, m_raw, hm_raw, hrec_rc⟩; unfold injectRPure
            have ⟨st_R', hrcv_R⟩ : ∃ st_R', (sms).receive (s_R.st Q) w rc = some (st_R', g.epoch, i, m) :=
              ⟨_, by unfold libsignalSessionScheme; dsimp only; rw [hrec_rc]; simp [hm_raw, g, i]; rfl⟩
            simp only [hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R, hnot_gt,
              show s_R.trivial 3 ⟨Q.other, g.epoch, i⟩ = false from htriv_R]; rfl
        exact (p9 closeByStateCK_inr_both_win_const_rc) q δ (.inl (.inr (Q, w))) E
          s_R { s_R with win := true } sC sC s_fig8 { s_fig8 with win := true }
          false false ec ec winBefore (some .rejected) hstepR hSim rfl rfl

private theorem closeByStateCK_inject_newChain_inWin_false
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (hr : 0 < r) (hinv : SInvX)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = false)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt}
    (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((sC.base.honest.find? fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
      fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = false)
    (hzero : (decT h.senderRatchetKey == some 0) = false)
    (hinw : inReceiveOnlyEpoch sC.base.mir Q = false)
    (hfind_res : ((resolveSim (encT (Dh.dh x₀ Dh.base)) sC.base).chains Q).findIdx?
      (fun g => g.key == some h.senderRatchetKey) = none)
    (ih : InjIH) : CBK := by
  letI : DecidableEq PQ := Classical.decEq PQ
  have hsim := hinv.hsim; have hmeta := hsim.hmeta
  let spkKey := encT (Dh.dh x₀ Dh.base); let s_res := resolveSim spkKey sC.base
  obtain ⟨htr_mir, hsafe_mir, hon_img, hguard_R⟩ := inject_guard_unpack hmeta hguard
  rcases lOnImage_some_of_parse P decT encT w h body hon_img hlen hparse with ⟨T, hdecT, hencT⟩
  have hT_ne0 : T ≠ 0 := fun h0 => by subst h0; simp [hdecT] at hzero
  have hst_R_eq : s_R.st Q = toGhost P s_res Q (s_fig8.st Q) := by
    rw [hsim.hst_R Q, expectedGhost_of_inWin_false P Dh encPt spkKey sC.base Q (s_fig8.st Q) (ec Q) hinw]
  rcases hsim.hspur Q with ⟨_, _, _, hninw, _⟩; rcases hninw hinw with ⟨hγ, _, ⟨vS, hvS, _⟩⟩
  have hrecv : Q.sendsIn ((s_fig8.st Q).tcur + 1) = false := by
    rw [hsim.htcur Q]; exact sendsIn_succ_false_of_inWin_false sC.base.mir Q hinw
  have hdummy : ∀ g ∈ s_res.chains Q, g.key = none → h.senderRatchetKey ≠ dummyKey := fun g hg hgn => by
    have := resolveSim_chains_no_none' spkKey sC.base Q hsim.hchainsB_none g hg; simp [hgn] at this
  have hchains_ep : ∀ g ∈ s_res.chains Q, g.epoch ≠ (s_fig8.st Q).tcur + 1 := fun g hg => by
    have hmem_ep : g.epoch ∈ (resolveSpkChains spkKey sC.base.chains Q).map (·.epoch) := List.mem_map_of_mem hg
    rw [resolveSpkChains_map_epoch, List.mem_map] at hmem_ep
    rcases hmem_ep with ⟨g₀, hg₀, hgep⟩; have := (hsim.hchains_sync Q g₀ hg₀).1; have := hsim.htcur Q; omega
  let i := h.counter.toNat + 1; let t := (s_fig8.st Q).tcur + 1
  let pos : SM.Pos := ⟨Q.other, t, i⟩; let mir' := sC.base.mir.accept Q () pos
  have hmir'_ep : mir'.epoch Q = (s_fig8.st Q).tcur + 1 := by
    unfold mir' SM.GameState.accept SM.GameState.delete; dsimp only [pos, t]
    rw [Function.update_self, ← hsim.htcur Q]; exact Nat.max_eq_right (Nat.le_succ _)
  have hstep_all := fun rc => receive_newChain_toGhost_eq P Dh encPt encT idOf lam hX hid
    s_res Q (s_fig8.st Q) (hsim.hst_id Q) (hsim.htcur Q).symm hrecv (epExp (sC.base.mir.epoch Q)) hγ vS hvS
    w hlen h body hparse haddrs pq' salt hspqr hpan hfind_res hdummy hchains_ep T hT_ne0 hencT mir' hmir'_ep rc
  let g_init : GhostChain := ⟨some h.senderRatchetKey, t, 0, []⟩
  let spkAmb := Q == Party.A && (sC.base.chains Q).any (·.key.isNone)
  let s₁ : SimState PQ Pt ℓ := if spkAmb then { sC.base with amb := sC.base.amb + 1 } else sC.base
  have hs₁_stop : ({ sC.base with amb := sC.base.amb + 1, stopped := false } : SimState PQ Pt ℓ) =
      { sC.base with amb := sC.base.amb + 1 } := congrArg (SimState.mk _ _ _ _ _ _ _) hmeta.hstop.symm
  have hs₁_stop' : s₁.stopped = false := by dsimp only [s₁]; split <;> exact hmeta.hstop
  have hclose_rej :
      ∀ (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
        (hsim_eq : ∀ k, (spkAmb && k == some sC.base.amb) = false →
          (p9 simRecvStep) k Q w false 0 (sC.base, s_fig8) = (some .rejected, (s₁, s_fig8)))
        (hC_eq : (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) =
          (some .rejected, ({ sC with base := s₁ }, s_fig8, false))),
        CBK := by
    intro hrcv hsim_eq hC_eq
    cases hspk : spkAmb with
    | false =>
      have hs₁_eq : s₁ = sC.base := by simp [s₁, hspk]
      rw [hs₁_eq] at hsim_eq hC_eq
      exact closeByStateCK_inject_reject_same hinv hguard hrcv
        (fun k => by unfold simRecvUsesCoin
                     simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan,
                       hfind, hevict, hzero, hinw, show _ = spkAmb from rfl, hspk])
        (fun k => hsim_eq k (by simp [hspk])) hC_eq ih
    | true =>
      have hs₁_eq : s₁ = { sC.base with amb := sC.base.amb + 1 } := by simp [s₁, hspk]
      rw [hs₁_eq] at hsim_eq hC_eq
      have hstop0 := (simRecvStepEager_inject_ambC P (InvB Inv q r) ℓ Dh encPt encT decT idOf
        lam qep q r x₀ Q w s_R sC.base s_fig8 ec winBefore epExp hsim hguard hlen hparse
        haddrs hspqr hpan hfind hevict hzero (by rw [hinw, Bool.false_or]; exact hspk)).1
      exact close_amb_rej hr hinv hguard hlen hparse hpan hrcv hstop0 (hsim_eq none (by simp)) hC_eq ih
  by_cases hjump : (25000 < i - 1 || 2 ^ 32 ≤ i) = true
  · have hrej_init : g_init.rejects i = true := by
      unfold GhostChain.rejects; dsimp only [g_init]
      simp only [show ¬ i ≤ 0 by dsimp only [i]; omega, ↓reduceIte, Nat.sub_zero]; exact hjump
    refine hclose_rej (fun rc => by rw [hst_R_eq]; exact (hstep_all rc).1 hrej_init) (fun k hk => ?_) ?_
    · unfold simRecvStep
      inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
        hevict, hzero, hinw, show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl,
        hk, show (decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true
          from hjump]
      dsimp only [s₁]; split
      · rw [hs₁_stop]
      · rfl
    · unfold simRecvStepCGen
      inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
        hevict, hzero, hinw, show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl,
        show (decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true
          from hjump]
      dsimp only [s₁]; split
      · rw [hs₁_stop]
      · rfl
  · have hjump_f : (25000 < i - 1 || 2 ^ 32 ≤ i) = false := Bool.eq_false_iff.mpr hjump
    have hrej_init_f : g_init.rejects i = false := by
      unfold GhostChain.rejects; dsimp only [g_init]
      simp only [show ¬ i ≤ 0 by dsimp only [i]; omega, ↓reduceIte, Nat.sub_zero]; exact hjump_f
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8))
    let c : Fig8C Pt := ((sC.base.mir.epoch Q + 1, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
    let honestC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    let c_mk : Fig8C Pt :=
      match honestC with | some c₀ => if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else c | none => c
    have hc_eq : ((t, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt))) = c := by
      dsimp only [t, c]; rw [hsim.htcur Q]
    have hmkC : c_mk = c := inject_mkC_newChain_eq hsim hdec hparse salt hevict T hencT
    obtain ⟨hfwd, hguard_fig8⟩ := inject_fwd_and_guard idOf lam (s₁ := s₁) hsim htr_mir hsafe_mir
      (by dsimp only [s₁]; split <;> rfl) (by dsimp only [s₁]; split <;> rfl) c
      (toWire_raw_eq w hlen (sC.base.mir.epoch Q + 1) (some T) i (effectiveHkdfSalt32 salt))
    have hstep_of_inj : ∀ g', injectPure lF8 3 (qep + 1) SM.Config.h1 Q c s_fig8 = (some .rejected, g') →
        (∀ k, (spkAmb && k == some sC.base.amb) = false →
          (p9 simRecvStep) k Q w false 0 (sC.base, s_fig8) = (some .rejected, (s₁, g'))) ∧
        (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) =
          (some .rejected, ({ sC with base := s₁ }, g', false)) := by
      intro g' hinj_g'; refine ⟨fun k hk => ?_, ?_⟩
      · unfold simRecvStep
        inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
          hevict, hzero, hinw, show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl,
          hk, show (decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = false
            from hjump_f]
        simp only [hdecT]
        have hs₁_if : (if spkAmb = true then { sC.base with amb := sC.base.amb + 1, stopped := false }
            else sC.base) = s₁ := by dsimp only [s₁]; split <;> [exact hs₁_stop; rfl]
        simp only [hs₁_if]
        change (let z := fwdPure lF8 3 (qep + 1) SM.Config.h1 s₁ Q c_mk s_fig8
                let a := onAnswerPure qep Q w false none h.senderRatchetKey pq' z.1 s₁
                (a.1, (a.2, z.2))) = _
        rw [hmkC, hfwd, hinj_g']; rfl
      · unfold simRecvStepCGen
        inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
          hevict, hzero, hinw, show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl,
          show (decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = false
            from hjump_f]
        simp only [hdecT]
        have hx₁ : (if spkAmb = true then
              ({ sC with base := { sC.base with amb := sC.base.amb + 1, stopped := false } }, (s_fig8, false))
            else (sC, (s_fig8, false)) : JointC PQ Pt ℓ) = ({ sC with base := s₁ }, (s_fig8, false)) := by
          dsimp only [s₁]; split <;> [rw [hs₁_stop]; rfl]
        rw [hx₁]
        exact fwdCPure_false_rejected false none h.senderRatchetKey pq' honestC c_mk
          { sC with base := s₁ } s_fig8 g' false (by dsimp only; rw [hmkC, hfwd, hinj_g'])
    cases hfig : (lF8).receive (s_fig8.st Q) c with
    | none =>
      obtain ⟨hsim_eq, hC_eq⟩ := hstep_of_inj s_fig8 (by unfold injectPure; simp [hguard_fig8, hfig])
      refine hclose_rej (fun rc => ?_) hsim_eq hC_eq
      have h2_rc := (hstep_all rc).2 hrej_init_f; dsimp only at h2_rc
      rw [show (lF8).receive (s_fig8.st Q) ((t, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt))) = none
            from hc_eq ▸ hfig] at h2_rc
      rw [hst_R_eq, h2_rc]
    | some val =>
      rcases val with ⟨st', t', i', ⟨pub, m⟩⟩
      have hfig_t : (lF8).receive (s_fig8.st Q)
          ((t, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt))) = some (st', t', i', (pub, m)) := hc_eq ▸ hfig
      have h2_0 := (hstep_all 0).2 hrej_init_f; dsimp only at h2_0; rw [hfig_t] at h2_0
      rcases h2_0 with ⟨ht', hi', _⟩; subst ht' hi'
      have ht_eq : t = sC.base.mir.epoch Q + 1 := by dsimp only [t]; rw [hsim.htcur Q]
      have hnot_gt : ¬ (qep + 1 < t) := by have := hsim.hep_le Q; omega
      have hnot_gt_fig8 : ¬ ((qep + 1) + 1 < t) := by omega
      have htriv_f : sC.base.mir.trivial 3 ⟨Q.other, t, i⟩ = false :=
        trivial_false_of_newChain_inject hsafe_mir hsim.hcomp Q ⟨Q.other, t, i⟩ (by dsimp only; omega)
      have htriv_R : s_R.trivial 3 ⟨Q.other, t, i⟩ = false := by rw [hmeta.trivial_R, htriv_f]
      have htriv_fig8 : s_fig8.trivial 3 ⟨Q.other, t, i⟩ = false := by rw [hmeta.trivial_fig8, htriv_f]
      have hinj_fig8 := injectPure_win_of hguard_fig8 hfig hnot_gt_fig8 htriv_fig8
      obtain ⟨hsim_eq, hC_eq⟩ := hstep_of_inj { s_fig8 with win := true } hinj_fig8
      have hnone_eager := stepSimCEager_inject_of_not_stops hsim.hec
        (simRecvUsesCoin_none P encT decT Q w false _)
        (simRecvStops_eq_false_of (by dsimp only [JointC.sim]; rw [hsim_eq none (by simp)]; exact hs₁_stop'))
        hC_eq (by dsimp only [s₁]; split <;> rfl)
      have hstepR := stepR_inject_const P encPt lam qep (ans := some .rejected) (s_R' := { s_R with win := true })
        hguard_R fun rc => by
          have h2_rc := (hstep_all rc).2 hrej_init_f; dsimp only at h2_rc; rw [hfig_t] at h2_rc
          rcases h2_rc with ⟨_, _, _, _, m_raw, hm_raw, hrec_rc, _⟩
          unfold injectRPure; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]
          unfold libsignalSessionScheme; dsimp only; rw [hst_R_eq, hrec_rc, Option.map_some]
          simp only [show ¬ (qep + 1 < (s_fig8.st Q).tcur + 1) from hnot_gt,
            show s_R.trivial 3 ⟨Q.other, (s_fig8.st Q).tcur + 1, h.counter.toNat + 1⟩ = false from htriv_R,
            Bool.false_eq_true, ↓reduceIte]; rfl
      exact (p9 closeByStateCK_inr_both_win_const_rc) q δ (.inl (.inr (Q, w))) E
        s_R { s_R with win := true } sC { sC with base := s₁ } s_fig8 { s_fig8 with win := true }
        false false ec ec winBefore (some .rejected) hstepR hnone_eager rfl rfl

private theorem closeByStateCK_inject_newChain_amb_find_some
    (hdec : ∀ T, decT (encT T) = some T) (hinj : Function.Injective encT)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (hr : 0 < r) (hinv : SInvX)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = false)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt}
    (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((sC.base.honest.find? fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
      fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = false)
    (hzero : (decT h.senderRatchetKey == some 0) = false)
    (hamb_b : (inReceiveOnlyEpoch sC.base.mir Q ||
      (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))) = true)
    {ci : ℕ}
    (hfind_res : ((resolveSim (encT (Dh.dh x₀ Dh.base)) sC.base).chains Q).findIdx?
      (fun g => g.key == some h.senderRatchetKey) = some ci)
    (ih : InjIH) : CBK := by
  letI : DecidableEq PQ := Classical.decEq PQ
  have hsim := hinv.hsim; have hmeta := hsim.hmeta
  let spkKey := encT (Dh.dh x₀ Dh.base); let s_res := resolveSim spkKey sC.base
  cases Q with
  | B => change (sC.base.chains .B).findIdx? _ = some ci at hfind_res; rw [hfind] at hfind_res; cases hfind_res
  | A =>
    have hstop0 := (simRecvStepEager_inject_ambC P (InvB Inv q r) ℓ Dh encPt encT decT idOf lam
      qep q r x₀ .A w s_R sC.base s_fig8 ec winBefore epExp hsim hguard hlen hparse haddrs
      hspqr hpan hfind hevict hzero hamb_b).1
    rcases getElem?_of_findIdx_ghost (s_res.chains .A) h.senderRatchetKey ci hfind_res with
      ⟨g_res, helem_res, hg_res_key⟩
    have helem_map :
        ((sC.base.chains .A).map (fun g₀ => if g₀.key.isNone then { g₀ with key := some spkKey } else g₀))[ci]? =
        some g_res := helem_res
    rw [List.getElem?_map] at helem_map
    rcases Option.map_eq_some_iff.mp helem_map with ⟨g₀, hg₀_elem, hg_res_def⟩
    have hg₀_mem : g₀ ∈ sC.base.chains .A := List.mem_of_getElem? hg₀_elem
    have hg₀_none : g₀.key.isNone = true := by
      cases hnone : g₀.key.isNone with
      | true => rfl
      | false =>
        exfalso; rw [hnone, ite_eq_right Bool.false_ne_true] at hg_res_def; subst hg_res_def
        have := List.findIdx?_eq_none_iff.mp hfind g₀ hg₀_mem
        rw [hg_res_key, beq_self_eq_true] at this; exact Bool.noConfusion this
    rw [hg₀_none, ite_eq_left rfl] at hg_res_def
    have hsrk_eq : h.senderRatchetKey = spkKey :=
      Option.some.inj (hg_res_key.symm.trans (by rw [← hg_res_def]))
    have hdecT : decT h.senderRatchetKey = some (Dh.dh x₀ Dh.base) := by rw [hsrk_eq]; exact hdec _
    have hT_map : ((decT h.senderRatchetKey).map encT).getD dummyKey = h.senderRatchetKey := by
      rw [hdecT, Option.map_some, Option.getD_some, hsrk_eq]
    have hg₀_ep0 : g₀.epoch = 0 := hsim.hchainsA.1 g₀ hg₀_mem hg₀_none
    have hg_res_ep0 : g_res.epoch = 0 := by rw [← hg_res_def, hg₀_ep0]
    rcases hsim.hchains_sync .A g₀ hg₀_mem with ⟨_, _, _, v, hvR₀, hsync₀⟩
    have hsync_res : ChainSync g_res v := by
      rw [← hg_res_def]; rcases hsync₀ with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
    have hdummy_res : ∀ g ∈ s_res.chains .A, g.key = none → h.senderRatchetKey ≠ dummyKey := fun g hg hgn => by
      have := resolveSim_chains_no_none' spkKey sC.base .A hsim.hchainsB_none g hg; simp [hgn] at this
    have hnodup_res : ((s_res.chains .A).map (·.epoch)).Nodup := by
      dsimp only [s_res, resolveSim]; rw [resolveSpkChains_map_epoch, hsim.hchainsA_ep]
      exact epListA_nodup (sC.base.mir.epoch .A / 2)
    let st := s_fig8.st .A; let g_ghost := toGhost P s_res .A st
    let rk := if inReceiveOnlyEpoch sC.base.mir .A then
      match st.γ with | .pub T => ((rootPRNG P.C.F encPt).up st.root (Dh.dh (ec .A) T)).1 | _ => g_ghost.session.rootKey
      else g_ghost.session.rootKey
    let sc := if inReceiveOnlyEpoch sC.base.mir .A then
      match st.γ with
      | .pub T => some ⟨KeyPair.generate P.C (ec .A), ⟨((rootPRNG P.C.F encPt).up st.root (Dh.dh (ec .A) T)).2, 0⟩⟩
      | _ => g_ghost.session.senderChain
      else g_ghost.session.senderChain
    let pn := if inReceiveOnlyEpoch sC.base.mir .A then
      match st.γ with | .pub _ => BitVec.ofNat 32 (sC.base.mir.idx .A - 1) | _ => g_ghost.session.previousCounter
      else g_ghost.session.previousCounter
    have hst_R_eq : s_R.st .A = withEager g_ghost rk sc pn := by
      rw [hsim.hst_R .A]; exact expectedGhost_eq_withEager P Dh encPt spkKey sC.base .A st (ec .A)
    let i := h.counter.toNat + 1
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8))
    let c₀ : Fig8C Pt := ((g_res.epoch, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
    let pos₀ : SM.Pos := ⟨.B, g_res.epoch, i⟩; let mir'₀ := sC.base.mir.accept .A () pos₀
    have hmir'₀_ep : mir'₀.epoch .A = sC.base.mir.epoch .A :=
      congrFun (accept_epoch_eq_of_le sC.base.mir .A () pos₀
        (by dsimp only [pos₀]; rw [hg_res_ep0]; exact Nat.zero_le _)) .A
    have hstep_res := fun rc => receive_knownChain_withEager_toGhost_eq P Dh encPt encT idOf lam
      hid s_res .A st (hsim.hst_id .A) w hlen h body hparse haddrs pq' salt hspqr hpan
      ci hfind_res hdummy_res g_res helem_res
      (by rw [hsim.htcur .A, hg_res_ep0]; exact Nat.zero_le _) (by rw [hg_res_ep0]; rfl)
      v (by rw [hg_res_ep0, ← hg₀_ep0]; exact hvR₀) hsync_res (decT h.senderRatchetKey) hT_map
      (fun j hj_lt hj_ne g_j hg_j => nodup_distinct_epoch hnodup_res helem_res j hj_lt hj_ne g_j hg_j)
      mir'₀ hmir'₀_ep rk sc pn rc
    obtain ⟨htr_mir, hsafe_mir, _, hguard_R⟩ := inject_guard_unpack hmeta hguard
    have hrcv_none_or_some : (∀ rc, P.receive (s_R.st .A) w rc = none) ∨
        (g_res.rejects i = false ∧
          ∃ st' t' i' pub m, (lF8).receive st c₀ = some (st', t', i', (pub, m))) := by
      by_cases hrej : g_res.rejects i = true
      · exact Or.inl fun rc => by rw [hst_R_eq]; exact (hstep_res rc).1 hrej
      · have hrej_f : g_res.rejects i = false := Bool.eq_false_iff.mpr hrej
        cases hfig0 : (lF8).receive st c₀ with
        | none =>
          refine Or.inl fun rc => ?_
          have h2 := (hstep_res rc).2 hrej_f; dsimp only at h2
          rw [show _ = none from hfig0] at h2; rw [hst_R_eq]; exact h2
        | some val => rcases val with ⟨st', t', i', ⟨pub, m⟩⟩; exact Or.inr ⟨hrej_f, st', t', i', pub, m, rfl⟩
    have hfind_hon : sC.base.honest.find?
        (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Party.A.other) = none := by
      cases hf : sC.base.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Party.A.other) with
      | none => rfl
      | some wc =>
        exfalso; have hmem_wc := List.mem_of_find?_eq_some hf; have hpred_wc := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred_wc; rcases wc with ⟨w_wc, c_wc⟩
        dsimp only at hpred_wc; rcases hpred_wc with ⟨rfl, _⟩
        have hinv_wc := hsim.hhon (w_wc, c_wc) hmem_wc
        rcases hinv_wc.1 with ⟨_, _, hge1, _, _, _, _, h_wc, body_wc, hparse_wc, _, hsrk_wc, _, _⟩
        rcases Prod.mk.inj (Option.some.inj (hparse_wc.symm.trans hparse)) with ⟨rfl, rfl⟩
        have ht_eq0 := hsim.hcoll c_wc.1.1 0 hinv_wc.2.1 (Nat.zero_le _)
          (by rw [hsim.hepExp0]; exact hinj (hsrk_wc.symm.trans hsrk_eq))
        dsimp only at hge1; omega
    let s₁ : SimState PQ Pt ℓ := { sC.base with amb := sC.base.amb + 1 }
    let sC₁ : SStC := { sC with base := s₁ }
    have hs₁_stop : ({ sC.base with amb := sC.base.amb + 1, stopped := false } : SimState PQ Pt ℓ) = s₁ :=
      congrArg (SimState.mk _ _ _ _ _ _ _) hmeta.hstop.symm
    rcases hrcv_none_or_some with hrcv_none | ⟨hrej_f, st', t', i', pub, m, hfig0⟩
    · have hnone_div : ((none : Option ℕ) == some sC.base.amb) = false := rfl
      by_cases hinw_j : (inReceiveOnlyEpoch sC.base.mir .A || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true
      · refine close_amb_rej hr hinv hguard hlen hparse hpan hrcv_none hstop0 ?_ ?_ ih
        · unfold simRecvStep
          inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
            hevict, hzero, hamb_b, hnone_div,
            show (inReceiveOnlyEpoch sC.base.mir .A || decide (25000 < h.counter.toNat + 1 - 1) ||
              decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true from hinw_j]
        · unfold simRecvStepCGen
          inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
            hevict, hzero, hamb_b,
            show (inReceiveOnlyEpoch sC.base.mir .A || decide (25000 < h.counter.toNat + 1 - 1) ||
              decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true from hinw_j]
      · have hinw_j_f :
            (inReceiveOnlyEpoch sC.base.mir .A || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = false :=
          Bool.eq_false_iff.mpr hinw_j
        let c_new : Fig8C Pt :=
          ((sC.base.mir.epoch .A + 1, some (Dh.dh x₀ Dh.base)), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
        obtain ⟨hfwd_new, hguard_fig8_new⟩ := inject_fwd_and_guard idOf lam (s₁ := s₁) hsim htr_mir hsafe_mir
          rfl rfl c_new (toWire_raw_eq w hlen (sC.base.mir.epoch .A + 1) (some (Dh.dh x₀ Dh.base)) i
            (effectiveHkdfSalt32 salt))
        have hstep_new : ∀ g', injectPure lF8 3 (qep + 1) SM.Config.h1 .A c_new s_fig8 = (some .rejected, g') →
            (p9 stepSimCEager) none (.inl (.inr (.A, w))) (sC, s_fig8, false) ec =
              pure (some .rejected, ((sC₁, g', false), ec)) := by
          intro g' hinj_g'
          have hstep_none : (p9 simRecvStep) none .A w false 0 (sC.base, s_fig8) = (some .rejected, (s₁, g')) := by
            unfold simRecvStep
            inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
              hevict, hzero, hamb_b, hnone_div, hfind_hon, Option.map_none,
              show (inReceiveOnlyEpoch sC.base.mir .A || decide (25000 < h.counter.toNat + 1 - 1) ||
                decide (2 ^ 32 ≤ h.counter.toNat + 1)) = false from hinw_j_f]
            simp only [hdecT]; rw [hs₁_stop]
            change (let z := fwdPure lF8 3 (qep + 1) SM.Config.h1 s₁ .A c_new s_fig8
                    let a := onAnswerPure qep .A w false none h.senderRatchetKey pq' z.1 s₁
                    (a.1, (a.2, z.2))) = _
            rw [hfwd_new, hinj_g']; rfl
          have hstepC_none : (p9 simRecvStepCGen) false .A w false (sC, s_fig8, false) =
              (some .rejected, (sC₁, g', false)) := by
            unfold simRecvStepCGen
            inj_simp [hmeta.hstop, hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind,
              hevict, hzero, hamb_b,
              show (inReceiveOnlyEpoch sC.base.mir .A || decide (25000 < h.counter.toNat + 1 - 1) ||
                decide (2 ^ 32 ≤ h.counter.toNat + 1)) = false from hinw_j_f]
            simp only [hdecT, hfind_hon, Option.map_none]; rw [hs₁_stop]
            exact fwdCPure_false_rejected false none h.senderRatchetKey pq' none c_new sC₁
              s_fig8 g' false (by dsimp only [sC₁]; rw [hfwd_new, hinj_g'])
          exact stepSimCEager_inject_of_not_stops hsim.hec (simRecvUsesCoin_none P encT decT .A w false _)
            (simRecvStops_eq_false_of (by dsimp only [JointC.sim]; rw [hstep_none]; exact hmeta.hstop)) hstepC_none rfl
        cases hfig_new : (lF8).receive (s_fig8.st .A) c_new with
        | none =>
          exact close_amb_rej_eager hr hinv hguard hlen hparse hpan hrcv_none hstop0
            (hstep_new s_fig8 (by unfold injectPure; simp only [hguard_fig8_new, Bool.false_eq_true, ↓reduceIte, hfig_new])) ih
        | some val_new =>
          rcases val_new with ⟨st_new, t_new, i_new, ⟨pub_new, m_new⟩⟩
          rcases lFig8_receive_epoch_idx_eq Dh encPt P.C P.codec ℓ encT idOf lam
              (s_fig8.st .A) c_new hfig_new with ⟨ht_new, hi_new⟩
          dsimp only [c_new] at ht_new hi_new; subst ht_new hi_new
          have htriv_new : s_fig8.trivial 3 ⟨.B, sC.base.mir.epoch .A + 1, i⟩ = false := by
            rw [hmeta.trivial_fig8]
            exact trivial_false_of_newChain_inject hsafe_mir hsim.hcomp .A
              ⟨.B, sC.base.mir.epoch .A + 1, i⟩ (by dsimp only; omega)
          have hnot_gt_new : ¬ ((qep + 1) + 1 < sC.base.mir.epoch .A + 1) := by have := hsim.hep_le .A; omega
          exact (p9 closeByStateCK_inr_fig8_win) q δ (.inl (.inr (.A, w))) E
            s_R sC sC₁ s_fig8 { s_fig8 with win := true } false false ec ec winBefore (some .rejected)
            (hstep_new { s_fig8 with win := true }
              (injectPure_win_of hguard_fig8_new hfig_new hnot_gt_new htriv_new)) rfl
    · let st_R' := withEager (toGhost P
          { s_res with
            mir := mir'₀, pq := fUpd s_res.pq .A pq', unackA := s_res.unackA && Party.A != Party.A,
            chains := fUpd s_res.chains .A ((s_res.chains .A).set ci (g_res.accept i)) }
          .A st') rk sc pn
      have hrcv_R : ∀ rc, (sms).receive (s_R.st .A) w rc = some (st_R', 0, i, m) := fun rc => by
        have h2_rc := (hstep_res rc).2 hrej_f; dsimp only at h2_rc
        rw [show _ = some (st', t', i', (pub, m)) from hfig0] at h2_rc
        rcases h2_rc with ⟨_, _, _, _, m_raw_rc, hm_raw_rc, hrec_rc⟩
        unfold libsignalSessionScheme; dsimp only
        rw [hst_R_eq, hrec_rc]; dsimp only [Option.map]; rw [← hm_raw_rc, hg_res_ep0]
      have hnot_gt0' : ¬ (qep + 1 < 0) := by omega
      have hcorr_R : (.B, 0) ∉ s_R.corrs := by
        rw [hmeta.hcorrs_R]
        exact hspk_corr_of_simInvC P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R sC.base
          s_fig8 ec winBefore epExp hsim hg₀_mem hg₀_none
      have hguard_D0 : (s_R.win || (s_R.inTransit Party.A.other w).isSome || !s_R.safeInj 3 ||
          !((configEpoch0Distinguisher (PQ := PQ) (ℓ := ℓ) adm).injOK w)) = false := hguard_R
      by_cases htriv0 : sC.base.mir.trivial 3 ⟨.B, 0, i⟩ = true
      · have htriv_R0 : s_R.trivial 3 ⟨.B, 0, i⟩ = true := by rw [hmeta.trivial_R, htriv0]
        refine (p9 closeByStateCK_inr_eps0_const_rc) q δ (.inl (.inr (.A, w))) E s_R
          (s_R.accept .A st_R' ⟨.B, 0, i⟩) sC s_fig8 false ec winBefore (some (.accepted 0 i (some m)))
          (stepR_inject_const P encPt lam qep hguard_D0 fun rc => by
            unfold injectRPure configEpoch0Distinguisher
            simp only [hguard_D0, hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R rc, hnot_gt0',
              show s_R.trivial 3 ⟨Party.A.other, 0, i⟩ = true from htriv_R0, beq_self_eq_true]; rfl)
          (eps0Cond_of_inject_epoch0' (by rw [hmeta.safeInj_R, hsafe_mir]) htriv_R0
            (by rw [hmeta.hcomp_R, hmeta.htL_R]; exact hsim.hcomp) hcorr_R (by dsimp only [i]; omega))
      · have htriv_R0 : s_R.trivial 3 ⟨.B, 0, i⟩ = false := by
          rw [hmeta.trivial_R, Bool.eq_false_iff.mpr htriv0]
        exact (p9 closeByStateCK_inr_eps0_const_rc) q δ (.inl (.inr (.A, w))) E s_R
          { s_R with win := true } sC s_fig8 false ec winBefore (some .rejected)
          (stepR_inject_const P encPt lam qep hguard_D0 fun rc => by
            unfold injectRPure configEpoch0Distinguisher
            simp only [hguard_D0, hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R rc, hnot_gt0',
              show s_R.trivial 3 ⟨Party.A.other, 0, i⟩ = false from htriv_R0, beq_self_eq_true])
          (Or.inr ⟨rfl, hcorr_R⟩)

private theorem closeByStateCK_inject_dispatch
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hS : SpqrCLocal P.spqr q Inv) (hr : 0 < r)
    (hinv : SInvX) (ih : InjIH) : CBK := by
  set s := sC.base with hs_def
  by_cases hguard_b : ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3) || !(adm w)) = true
  · exact closeByStateCK_inject_guard_fail hinv hguard_b ih
  have hguard : ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3) || !(adm w)) = false :=
    Bool.eq_false_iff.mpr hguard_b
  have hsim := hinv.hsim; have hmeta := hsim.hmeta
  have hstop := hmeta.hstop; rw [← hs_def] at hstop
  have hwin := hmeta.hwin_mir; rw [← hs_def] at hwin
  by_cases hlen : w.length < 9
  · exact closeByStateCK_inject_reject_same hinv hguard
      (fun rc => receive_eq_none_of_parse_fail P (s_R.st Q) w (Or.inl hlen) rc)
      (fun k => by unfold simRecvUsesCoin; simp [← hs_def, hstop, hwin, hguard, hlen])
      (fun k => by unfold simRecvStep; simp [← hs_def, hstop, hwin, hguard, hlen])
      (by unfold simRecvStepCGen; simp [← hs_def, hstop, hwin, hguard, hlen]) ih
  cases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
  | none =>
    exact closeByStateCK_inject_reject_same hinv hguard
      (fun rc => receive_eq_none_of_parse_fail P (s_R.st Q) w (Or.inr hparse) rc)
      (fun k => by unfold simRecvUsesCoin; simp [← hs_def, hstop, hwin, hguard, hlen, hparse])
      (fun k => by unfold simRecvStep; simp [← hs_def, hstop, hwin, hguard, hlen, hparse])
      (by unfold simRecvStepCGen; simp [← hs_def, hstop, hwin, hguard, hlen, hparse]) ih
  | some hb =>
    rcases hb with ⟨h, body⟩
    have hparty : (s_R.st Q).party = Q := by
      rw [hsim.hst_R Q]; exact expectedGhost_party P Dh encPt (encT (Dh.dh x₀ Dh.base)) s Q (s_fig8.st Q) (ec Q)
    by_cases haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true
    swap
    · have haddrs_f := Bool.eq_false_iff.mpr haddrs
      exact closeByStateCK_inject_reject_same hinv hguard
        (fun rc => receive_eq_none_of_addrsOk_false P Q (s_R.st Q) hparty w hlen h body hparse haddrs_f rc)
        (fun k => by unfold simRecvUsesCoin; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs_f])
        (fun k => by unfold simRecvStep; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs_f])
        (by unfold simRecvStepCGen; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs_f]) ih
    have hpq : (s_R.st Q).session.pqRatchetState = s.pq Q := by
      rw [hsim.hst_R Q]
      exact expectedGhost_pqRatchetState P Dh encPt (encT (Dh.dh x₀ Dh.base)) s Q (s_fig8.st Q) (ec Q)
    cases hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet with
    | true =>
      exact closeByStateCK_inject_reject_of_step hinv hguard
        (fun rc => receive_eq_none_of_spqr_panic hparty hlen hparse (hpq ▸ hpan) rc)
        (fun k => stepSimCEager_inject_of_recvPanics hsim.hec (recvPanicsW_eq_true_of hlen hparse haddrs hpan)
          (by unfold simRecvStepCGen; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hpan])) ih
    | false =>
    cases hspqr : P.spqr.recv (s.pq Q) h.pqRatchet with
    | error e =>
      exact closeByStateCK_inject_reject_same hinv hguard
        (fun rc => receive_eq_none_of_spqr_error P Q (s_R.st Q) hparty w hlen h body hparse e (hpq ▸ hspqr) rc)
        (fun k => by unfold simRecvUsesCoin; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan])
        (fun k => by unfold simRecvStep; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan])
        (by unfold simRecvStepCGen; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan]) ih
    | ok ps =>
      rcases ps with ⟨pq', salt⟩
      cases hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
      | some ci =>
        exact closeByStateCK_inject_knownChain hinj hid hS hinv hguard hlen hparse haddrs hspqr hpan hfind ih
      | none =>
        by_cases hevict : ((((s.honest.find? fun wc =>
            wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
            fun c => decide (c.1.1 ≠ s.mir.epoch Q + 1)) == some true) = true
        · cases hfind_hon : s.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
          | none => simp [hfind_hon] at hevict
          | some wc =>
            rcases wc with ⟨w_c, c⟩
            have hmem_hon := List.mem_of_find?_eq_some hfind_hon
            have hpred_hon := List.find?_some hfind_hon; simp only [Bool.and_eq_true, beq_iff_eq] at hpred_hon
            rcases hpred_hon with ⟨hw_eq, hsender⟩; subst hw_eq
            have hhonC : (s.honest.find? fun wc =>
                wc.1 == w_c && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c := by rw [hfind_hon]; rfl
            have hepoch : c.1.1 ≠ s.mir.epoch Q + 1 := by
              simpa only [hfind_hon, Option.map_some, beq_iff_eq, Option.some.injEq, decide_eq_true_eq] using hevict
            by_cases hsm : c.2.2.2 = effectiveHkdfSalt32 salt
            · exact closeByStateCK_inject_reject_same hinv hguard
                (evicted_saltMatch_receive_none hX hinj hsim hmem_hon hsender hlen hparse haddrs
                  hspqr hfind hepoch hsm)
                (fun k => by unfold simRecvUsesCoin; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hfind_hon, hepoch])
                (fun k => by unfold simRecvStep; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hfind_hon, hepoch])
                (by unfold simRecvStepCGen; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hfind_hon, hepoch, hsm]) ih
            · exact closeByStateCK_evictedMismatch (isDel := false) hX hdec hinj hdum hid hr hinv
                hguard hmem_hon hhonC hlen hparse haddrs hspqr hpan hfind hepoch hsm ih
        replace hevict := Bool.eq_false_iff.mpr hevict
        by_cases hzero : (decT h.senderRatchetKey == some 0) = true
        · have hM := libX25519Rel_model hX
          obtain ⟨_, _, hon_img, _⟩ := inject_guard_unpack hmeta hguard
          rcases lOnImage_some_of_parse P decT encT w h body hon_img hlen hparse with ⟨T, hdecT, hencT⟩
          have hT_eq : T = 0 := Option.some.inj (hdecT.symm.trans (beq_iff_eq.mp hzero)); subst hT_eq
          have hsrk_ne_spk : h.senderRatchetKey ≠ encT (Dh.dh x₀ Dh.base) := fun heq =>
            hM.dh_ne_zero x₀ Dh.base hM.base_ne_zero (hinj (heq.symm.trans hencT.symm))
          have hsc_ex : ∃ x ck_prev idx_prev, (s_R.st Q).session.senderChain =
              some ⟨KeyPair.generate P.C x, ⟨ck_prev, idx_prev⟩⟩ := by
            rw [hsim.hst_R Q]; rcases hsim.hspur Q with ⟨_, T_base, hinw, hninw, _⟩
            cases hw : inReceiveOnlyEpoch s.mir Q
            · rcases hninw hw with ⟨hγ, _, ⟨vS, hvS, _⟩⟩
              rw [expectedGhost_of_inWin_false P Dh encPt _ s Q (s_fig8.st Q) (ec Q) hw]
              unfold toGhost; dsimp only; rw [hγ, hvS]; exact ⟨epExp (s.mir.epoch Q), _, _, rfl⟩
            · rcases hinw hw with ⟨_, hγ, _, _⟩
              rw [expectedGhost_of_inWin_true P Dh encPt _ s Q (s_fig8.st Q) (ec Q) T_base hw hγ]
              exact ⟨ec Q, _, 0, rfl⟩
          rcases hsc_ex with ⟨x_sc, ck_prev, idx_prev, hsc_R⟩
          have hf_R := expectedGhost_session_fields P Dh encPt (encT (Dh.dh x₀ Dh.base)) s Q (s_fig8.st Q) (ec Q)
          rw [← hsim.hst_R Q] at hf_R; rcases hf_R with ⟨hparty_R, hver_R, hloc_R, hrem_R, hpq_R, _⟩
          have hfind_R : (s_R.st Q).session.receiverChains.findIdx?
              (fun ch => ch.senderRatchetKey == h.senderRatchetKey) = none := by
            rw [hsim.hst_R Q]
            exact expectedGhost_findIdx_none_of_ne P Dh encPt (encT (Dh.dh x₀ Dh.base)) s Q
              (s_fig8.st Q) (ec Q) hsim.hchainsB_none h.senderRatchetKey hsrk_ne_spk hfind
          exact closeByStateCK_inject_reject_same hinv hguard
            (fun rc => receive_eq_none_of_encT_zero P Dh encPt encT hX hz Q (s_R.st Q) hparty_R
              hver_R hloc_R hrem_R x_sc ck_prev idx_prev hsc_R w hlen h body hparse haddrs
              pq' salt (hpq_R ▸ hspqr) hfind_R hencT rc)
            (fun k => by unfold simRecvUsesCoin; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hevict, hzero])
            (fun k => by unfold simRecvStep; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hevict, hzero])
            (by unfold simRecvStepCGen; simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan, hfind, hevict, hzero]) ih
        replace hzero := Bool.eq_false_iff.mpr hzero
        cases hfind_res : ((resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains Q).findIdx?
            (fun g => g.key == some h.senderRatchetKey) with
        | some ci =>
          have hamb_b : (inReceiveOnlyEpoch s.mir Q || (Q == Party.A && (s.chains Q).any (·.key.isNone))) = true := by
            by_contra hnb
            have hspk_f := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hnb)).2
            have hres_eq : (resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains Q = s.chains Q := by
              cases Q with
              | B => rfl
              | A =>
                simp only [beq_self_eq_true, Bool.true_and] at hspk_f
                have hno : ∀ g ∈ s.chains .A, g.key.isNone = false := fun g hg =>
                  Bool.eq_false_iff.mpr (List.any_eq_false.mp hspk_f g hg)
                change (s.chains .A).map _ = s.chains .A
                exact (List.map_congr_left fun g hg => by simp [hno g hg]).trans (List.map_id _)
            rw [hres_eq, hfind] at hfind_res; cases hfind_res
          exact closeByStateCK_inject_newChain_amb_find_some hdec hinj hid hr hinv hguard hlen
            hparse haddrs hspqr hpan hfind hevict hzero hamb_b hfind_res ih
        | none =>
          cases hinw : inReceiveOnlyEpoch s.mir Q with
          | false =>
            exact closeByStateCK_inject_newChain_inWin_false hX hdec hid hr hinv hguard hlen
              hparse haddrs hspqr hpan hfind hevict hzero hinw hfind_res ih
          | true =>
            letI : DecidableEq PQ := Classical.decEq PQ
            have hamb_b : (inReceiveOnlyEpoch s.mir Q || (Q == Party.A && (s.chains Q).any (·.key.isNone))) = true := by
              rw [hinw]; rfl
            rcases simRecvStepEager_inject_ambC P (InvB Inv q r) ℓ Dh encPt encT decT idOf lam
                qep q r x₀ Q w s_R s s_fig8 ec winBefore epExp hsim hguard hlen hparse haddrs
                hspqr hpan hfind hevict hzero hamb_b with ⟨hstop0, hw0_if⟩
            simp only [hinw, ↓reduceIte] at hw0_if
            cases hspur_pt : spurPtStep P Dh encPt decT Q w false (ec Q) (s, s_fig8) with
            | true =>
              rw [hspur_pt] at hw0_if
              exact (p9 closeByStateCK_inject_amb_win) q δ Q w E s_R sC s_fig8 ec winBefore
                (by have := hsim.hamb; omega) hstop0 (recvPanicsW_eq_false_of P Q w s hlen hparse hpan) hw0_if
            | false =>
              obtain ⟨_, _, hon_img, _⟩ := inject_guard_unpack hmeta hguard
              rcases lOnImage_some_of_parse P decT encT w h body hon_img hlen hparse with ⟨T, hdecT, hencT⟩
              have hT_ne0 : T ≠ 0 := fun h0 => by subst h0; simp [hdecT] at hzero
              have hdummy_res : ∀ g ∈ (resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains Q,
                  g.key = none → h.senderRatchetKey ≠ dummyKey := fun g hg hgn => by
                have := resolveSim_chains_no_none' (encT (Dh.dh x₀ Dh.base)) s Q hsim.hchainsB_none g hg
                simp [hgn] at this
              have hnone_div : ((none : Option ℕ) == some s.amb) = false := rfl
              refine close_amb_rej hr hinv hguard hlen hparse hpan
                (fun rc => receive_none_of_spurPtStep_false_inWin hX hsim hlen
                  (ratchetKeyAdmissible_length_lt P.codec decT encT w h body hon_img hlen hparse)
                  hparse haddrs hspqr hpan hinw hdecT hT_ne0 hencT hfind_res hdummy_res hspur_pt rc)
                hstop0 ?_ ?_ ih
              · unfold simRecvStep
                inj_simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan,
                  hfind, hevict, hzero, hamb_b, hnone_div, hinw, Bool.true_or]
              · unfold simRecvStepCGen
                inj_simp [← hs_def, hstop, hwin, hguard, hlen, hparse, haddrs, hspqr, hpan,
                  hfind, hevict, hzero, hamb_b, hinw, Bool.true_or]

end InjectInternals

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

/-- Closes `CloseByStateC` across an `inject` query under `SimInvCX`. -/
theorem closeByStateCK_inject_step (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun BV256 Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BV256 : ProbComp BV256)] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hr : 0 < r) (Q : Party) (w : Bytes)
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ)))) (x₀ : BV256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BV256) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inr (Q, w))) E
      s_R sC s_fig8 false ec winBefore :=
  closeByStateCK_inject_dispatch hX hdec hinj hdum hz hid hS hr hinv ih

end CryptoGames.LibsignalSM.Proofs.Refinement
