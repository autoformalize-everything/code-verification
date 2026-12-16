/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SanOracleCore -- proof-setup: allow-public-import

/-!
# Game-Side Invariants for the `simFig8` Sanitizer Coupling

Defines Fig. 8 party and `Kept` state invariants (`Fig8CkaInv`, `SkippedLenLe`, `Fig8PartyInv`,
`KeptInv`), read-time sanitizer identities, and the real-game invariant `GameSanInv` preserved by
`lFig8` oracle steps.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame

open OracleSpec OracleComp
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState skipKeys fromAEADPRG)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lPubOf lChainPRG lAead lFS lFig8)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C fig8Clamp fsClampSim)
open CryptoGames.Ratchet.LibsignalSimC (Kept sentEval predictReceive LibsignalToModularSchemeSimState)
open CryptoGames.SM (GameState RecvResult)
open CryptoGames.SM.Construction (Header initParty)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec Params)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (sanRS sanGamma sanAt fig8San fsSan figS fsS)

private abbrev RRS := RatchetReceiverState (BitVec 256) (BitVec 256)
private abbrev Fig8G (Pt : Type) (ℓ : ℕ) :=
  GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
private abbrev Fig8Scheme (Pt : Type) (ℓ : ℕ) :=
  CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
    (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
private abbrev FsScheme (Pt : Type) (ℓ : ℕ) :=
  CryptoGames.FSAEADScheme (BitVec 256) (RatchetSenderState (BitVec 256)) RRS (Header Pt)
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-! ## Party and `Kept` invariants -/

/-- Ping-pong CKA state invariant on `Fig8St Pt`: `.pub` before a sending epoch and `.exp` before a
receiving epoch. -/
@[expose] def Fig8CkaInv {Pt : Type} (st : Fig8St Pt) : Prop :=
  if st.id.sendsIn (st.tcur + 1) then ∃ h, st.γ = .pub h else ∃ x, st.γ = .exp x

@[expose] def SkippedLenLe (B0 : ℕ) (v : RatchetReceiverState (BitVec 256) (BitVec 256)) : Prop :=
  v.skippedKeys.length ≤ B0

theorem SkippedLenLe.mono {B0 B0' : ℕ} {v : RatchetReceiverState (BitVec 256) (BitVec 256)}
    (hle : B0 ≤ B0') (hv : SkippedLenLe B0 v) : SkippedLenLe B0' v := Nat.le_trans hv hle

@[expose] def Fig8PartyInv {Pt : Type} (B0 : ℕ) (st : Fig8St Pt) : Prop :=
  Fig8CkaInv st ∧ ∀ t v, st.vR t = some v → SkippedLenLe B0 v

theorem Fig8PartyInv.mono {Pt : Type} {B0 B0' : ℕ} {st : Fig8St Pt}
    (hle : B0 ≤ B0') (hst : Fig8PartyInv B0 st) : Fig8PartyInv B0' st :=
  ⟨hst.1, fun t v hv => (hst.2 t v hv).mono hle⟩

@[expose] def KeptInv {Pt : Type} (B0 : ℕ) (k : Kept Pt) : Prop :=
  (∀ st, k.full = some st → Fig8PartyInv B0 st) ∧ (∀ t v, k.rs t = some v → SkippedLenLe B0 v)

theorem KeptInv.mono {Pt : Type} {B0 B0' : ℕ} {k : Kept Pt}
    (hle : B0 ≤ B0') (hk : KeptInv B0 k) : KeptInv B0' k :=
  ⟨fun st hst => (hk.1 st hst).mono hle, fun t v hv => (hk.2 t v hv).mono hle⟩

private theorem sendsIn_succ_eq_not (p : Party) (t : ℕ) : p.sendsIn (t + 1) = !(p.sendsIn t) := by
  by_cases h : t % 2 = 1
  · have h1 : (t + 1) % 2 = 0 := by omega
    cases p <;> simp only [Party.sendsIn, h, h1] <;> rfl
  · have h0 : t % 2 = 0 := by omega
    have h1 : (t + 1) % 2 = 1 := by omega
    cases p <;> simp only [Party.sendsIn, h0, h1] <;> rfl

private theorem skipKeys_length {CK MK : Type}
    (G : ℕ → PRGScheme CK (CK × MK)) (n : ℕ) (w : CK) (p : ℕ) (acc : List (ℕ × MK)) :
    (skipKeys G n w p acc).2.length = acc.length + n := by
  induction n generalizing w p acc with
  | zero => simp only [skipKeys, Nat.add_zero]
  | succ n ih => simp only [skipKeys, ih, List.length_cons]; omega

private theorem lFS_receive_props {Pt : Type} {C : Crypto} {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {v v' : RRS}
    {a : Header Pt} {c : ℕ × LibsignalCiphertextWithSalt32}
    {i : ℕ} {m : LibsignalMsgPublicPart × Plain ℓ}
    (hrec : (lFS C codec ℓ encT idOf 25000).receive v a c = some (v', i, m)) :
    v'.skippedKeys.length ≤ v.skippedKeys.length + 25000 ∧ i = c.1 := by
  rcases c with ⟨idx, wsc⟩
  dsimp only [lFS, fromAEADPRG] at hrec
  rcases hlk : v.skippedKeys.lookup idx with _ | key <;> rw [hlk] at hrec
  · split_ifs at hrec with hbad
    have hnot : ¬ idx ≤ v.lastIndex ∧ ¬ 25000 < idx - v.lastIndex - 1 := not_or.mp hbad
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp hrec
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, _⟩
    dsimp only; rw [skipKeys_length]; exact ⟨by omega, rfl⟩
  · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp hrec
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, _⟩
    exact ⟨Nat.le_trans (List.length_filter_le _ _) (by omega), rfl⟩

theorem skippedLenLe_of_lFS_receive {Pt : Type} {C : Crypto} {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {B0 : ℕ}
    {v v' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {a : Header Pt} {c : ℕ × LibsignalCiphertextWithSalt32}
    {i : ℕ} {m : LibsignalMsgPublicPart × Plain ℓ} (hv : SkippedLenLe B0 v)
    (hrec : (lFS C codec ℓ encT idOf 25000).receive v a c = some (v', i, m)) :
    SkippedLenLe (B0 + 25000) v' :=
  Nat.le_trans (lFS_receive_props hrec).1 (Nat.add_le_add_right hv 25000)

theorem lFS_receive_idx_eq {Pt : Type} {C : Crypto} {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {v v' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {a : Header Pt} {c : ℕ × LibsignalCiphertextWithSalt32}
    {i : ℕ} {m : LibsignalMsgPublicPart × Plain ℓ}
    (hrec : (lFS C codec ℓ encT idOf 25000).receive v a c = some (v', i, m)) : i = c.1 :=
  (lFS_receive_props hrec).2

theorem fig8PartyInv_init {Pt : Type} [Zero Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (P : Party) (k : BitVec 256 × BitVec 256) :
    Fig8PartyInv 0
      (initParty (dhScheme Dh) (rootPRNG C.F encPt) (lFS C codec ℓ encT idOf 25000) lam P k) := by
  refine ⟨by cases P <;> simp [Fig8CkaInv, initParty, Party.sendsIn, dhScheme], fun t v hv => ?_⟩
  cases P
  · simp only [initParty] at hv; split_ifs at hv
    simp only [Option.some.injEq] at hv; subst hv; simp [SkippedLenLe, lFS, fromAEADPRG]
  · simp [initParty] at hv

theorem fig8PartyInv_send {Pt : Type} [Zero Pt]
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {B0 : ℕ} {st : Fig8St Pt} (hst : Fig8PartyInv B0 st)
    (m : LibsignalMsgPublicPart × Plain ℓ) (r : BitVec 256) :
    Fig8PartyInv B0 ((lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).send st m r).1 := by
  rcases hst with ⟨hcka, hvr⟩
  dsimp only [lFig8, CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.send]
  by_cases hs : st.id.sendsIn (st.tcur + 1) = true
  · unfold Fig8CkaInv at hcka; simp only [hs, ↓reduceIte] at hcka
    rcases hcka with ⟨h, hγ⟩; simp only [hs, ↓reduceIte, hγ, dhScheme]
    have hs2 : st.id.sendsIn (st.tcur + 1 + 1) = false := by rw [sendsIn_succ_eq_not, hs]; rfl
    exact ⟨by simp [Fig8CkaInv, hs2], hvr⟩
  · have hs0 : st.id.sendsIn (st.tcur + 1) = false := Bool.eq_false_iff.mpr hs
    simp only [hs0, Bool.false_eq_true, ↓reduceIte]; cases st.vS <;> exact ⟨hcka, hvr⟩

private theorem lFig8_receive_core {Pt : Type} [Zero Pt]
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {st st' : Fig8St Pt} {c : Fig8C Pt} {t i : ℕ} {m : LibsignalMsgPublicPart × Plain ℓ}
    (hrec : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive st c = some (st', t, i, m)) :
    st'.vS = st.vS ∧ i = c.2.1 ∧ ∀ B0, Fig8PartyInv B0 st → Fig8PartyInv (B0 + 25000) st' := by
  dsimp only [lFig8, CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.receive] at hrec
  by_cases hbad : (st.id.sendsIn c.1.1 || decide (st.tcur + 1 < c.1.1)) = true
  · simp [hbad] at hrec
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrec
    have hbad' : st.id.sendsIn c.1.1 = false ∧ ¬ st.tcur + 1 < c.1.1 := by
      simpa [Bool.or_eq_true] using hbad
    by_cases heq : c.1.1 = st.tcur + 1 <;> simp only [heq, ↓reduceIte] at hrec
    · rcases hc2 : c.1.2 with _ | Tn <;> rw [hc2] at hrec <;> dsimp only at hrec
      · cases hrec
      · simp only [Function.update_self] at hrec
        split at hrec
        · cases hrec
        · rename_i v' idx pm hfs
          simp only [Option.some.injEq, Prod.mk.injEq] at hrec
          rcases hrec with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, lFS_receive_idx_eq hfs, fun B0 ⟨hcka, hvr⟩ => ?_⟩
          have hs0 : st.id.sendsIn (st.tcur + 1) = false := heq ▸ hbad'.1
          unfold Fig8CkaInv at hcka; simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hcka
          rcases hcka with ⟨x, hγ⟩
          have hs2 : st.id.sendsIn (st.tcur + 1 + 1) = true := by rw [sendsIn_succ_eq_not, hs0]; rfl
          refine ⟨by simp [Fig8CkaInv, hs2, hγ, dhScheme], fun t' v0 hv0 => ?_⟩
          by_cases ht' : t' = st.tcur + 1
          · subst ht'; simp only [Function.update_self, Option.some.injEq] at hv0; subst hv0
            exact skippedLenLe_of_lFS_receive (by simp [SkippedLenLe, lFS, fromAEADPRG]) hfs
          · simp only [Function.update_of_ne ht'] at hv0; exact (hvr t' v0 hv0).mono (by omega)
    · rcases hvt : st.vR c.1.1 with _ | v <;> rw [hvt] at hrec <;> dsimp only at hrec
      · cases hrec
      · rcases hfs : (lFS C codec ℓ encT idOf 25000).receive v c.1 c.2 with _ | ⟨v', idx, pm⟩ <;>
          rw [hfs] at hrec
        · cases hrec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hrec
          rcases hrec with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, lFS_receive_idx_eq hfs, fun B0 ⟨hcka, hvr⟩ => ⟨hcka, fun t' v0 hv0 => ?_⟩⟩
          by_cases ht' : t' = c.1.1
          · subst ht'; simp only [Function.update_self, Option.some.injEq] at hv0; subst hv0
            exact skippedLenLe_of_lFS_receive (hvr c.1.1 v hvt) hfs
          · simp only [Function.update_of_ne ht'] at hv0; exact (hvr t' v0 hv0).mono (by omega)

theorem fig8PartyInv_receive {Pt : Type} [Zero Pt]
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {B0 : ℕ} {st st' : Fig8St Pt} {c : Fig8C Pt} {t i : ℕ}
    {m : LibsignalMsgPublicPart × Plain ℓ} (hst : Fig8PartyInv B0 st)
    (hrec : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive st c = some (st', t, i, m)) :
    Fig8PartyInv (B0 + 25000) st' := (lFig8_receive_core hrec).2.2 B0 hst

theorem keptInv_unknown {Pt : Type} (B0 : ℕ) : KeptInv B0 (Kept.unknown (Pt := Pt)) :=
  ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem keptInv_ofSt {Pt : Type} {B0 : ℕ} {st : Fig8St Pt} (hst : Fig8PartyInv B0 st) :
    KeptInv B0 (Kept.ofSt st) := ⟨fun _ h => Option.some.inj h ▸ hst, hst.2⟩

theorem keptInv_send {Pt : Type} [Zero Pt]
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {B0 : ℕ} {k : Kept Pt} (hk : KeptInv B0 k) :
    KeptInv B0 (Kept.send (ℓ := ℓ) (fig := lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) k) := by
  unfold Kept.send; rcases hfull : k.full with _ | st
  · exact hk
  · dsimp only; split_ifs
    · exact ⟨(fun _ h => nomatch h), (hk.1 st hfull).2⟩
    · exact ⟨fun _ h => Option.some.inj h ▸ fig8PartyInv_send (hk.1 st hfull) _ _, hk.2⟩

theorem keptInv_recv {Pt : Type} [Zero Pt]
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {B0 : ℕ} {c : Fig8C Pt} {k : Kept Pt} (hk : KeptInv B0 k) :
    KeptInv (B0 + 25000)
      (Kept.recv (fig := lFig8 Dh encPt C codec ℓ encT idOf 25000 lam)
        (fs := lFS C codec ℓ encT idOf 25000) c k) := by
  unfold Kept.recv; rcases hfull : k.full with _ | st <;> dsimp only
  · refine ⟨(fun _ h => nomatch h), fun t' v0 hv0 => ?_⟩
    by_cases ht' : t' = c.1.1
    · subst ht'; simp only [Function.update_self] at hv0
      rcases hrs : k.rs c.1.1 with _ | v <;> rw [hrs] at hv0
      · cases hv0
      · rcases hfs : (lFS C codec ℓ encT idOf 25000).receive v c.1 c.2 with _ | ⟨v', _, _⟩ <;>
          simp only [Option.bind, hfs] at hv0
        · cases hv0
        · simp only [Option.map_some, Option.some.injEq] at hv0; subst hv0
          exact skippedLenLe_of_lFS_receive (hk.2 c.1.1 v hrs) hfs
    · simp only [Function.update_of_ne ht'] at hv0; exact (hk.2 t' v0 hv0).mono (by omega)
  · have hst := hk.1 st hfull
    rcases hrec : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive st c with
      _ | ⟨st', t, i, pm⟩ <;> dsimp only
    · exact ⟨(fun _ h => nomatch h), fun t' v hv => (hst.2 t' v hv).mono (Nat.le_add_right B0 25000)⟩
    · exact ⟨fun _ h => Option.some.inj h ▸ fig8PartyInv_receive hst hrec,
        fun t' v hv => (hk.2 t' v hv).mono (Nat.le_add_right B0 25000)⟩

/-! ## Read-time sanitizer identities -/

private theorem sanRS_eq_self {B0 T : ℕ} {v : RRS} (hle : B0 ≤ T) (hv : SkippedLenLe B0 v) :
    sanRS T v = v := by
  cases v; simp only [sanRS, List.take_of_length_le (Nat.le_trans hv hle)]

private theorem sanAt_eq_self {Pt : Type} [Zero Pt] {B0 T : ℕ} (lam : Pt) (t : ℕ) {st : Fig8St Pt}
    (hle : B0 ≤ T) (hst : Fig8PartyInv B0 st) : sanAt T lam t st = st := by
  have hγ : sanGamma lam st = st.γ := by
    have hcka := hst.1; unfold Fig8CkaInv at hcka; unfold sanGamma
    by_cases hs : st.id.sendsIn (st.tcur + 1) = true <;>
      (simp only [hs, ↓reduceIte, Bool.false_eq_true] at hcka ⊢; rcases hcka with ⟨_, h⟩; simp [h])
  have hvR : (fun j => if j = t then (st.vR t).map (sanRS T) else st.vR j) = st.vR := by
    funext j; split_ifs with hj
    · subst hj; rcases hv : st.vR j with _ | v
      · rfl
      · simp [sanRS_eq_self hle (hst.2 j v hv)]
    · rfl
  cases st; dsimp only [sanAt] at hvR hγ ⊢; rw [hvR, hγ]

private theorem kept_congr_of_inv {Pt : Type} {ℓ B0 : ℕ}
    {fig₁ fig₂ : Fig8Scheme Pt ℓ} {fs₁ fs₂ : FsScheme Pt ℓ}
    (hfig : ∀ st c, Fig8PartyInv B0 st → fig₁.receive st c = fig₂.receive st c)
    (hfs : ∀ v h c, SkippedLenLe B0 v → fs₁.receive v h c = fs₂.receive v h c)
    (c : Fig8C Pt) {k : Kept Pt} (hk : KeptInv B0 k) :
    Kept.recv (ℓ := ℓ) (fig := fig₁) (fs := fs₁) c k =
      Kept.recv (ℓ := ℓ) (fig := fig₂) (fs := fs₂) c k ∧
    Kept.eval (ℓ := ℓ) (fig := fig₁) (fs := fs₁) c k =
      Kept.eval (ℓ := ℓ) (fig := fig₂) (fs := fs₂) c k := by
  constructor
  · unfold Kept.recv; rcases hfull : k.full with _ | st <;> dsimp only
    · congr 1; funext j; by_cases hj : j = c.1.1
      · subst hj; simp only [Function.update_self]; rcases hrs : k.rs c.1.1 with _ | v
        · rfl
        · simp only [Option.bind_some, hfs v c.1 c.2 (hk.2 c.1.1 v hrs)]
      · simp only [Function.update_of_ne hj]
    · rw [hfig st c (hk.1 st hfull)]
  · unfold Kept.eval; rcases hfull : k.full with _ | st <;> dsimp only
    · rcases hrs : k.rs c.1.1 with _ | v
      · rfl
      · simp only [Option.map_some, hfs v c.1 c.2 (hk.2 c.1.1 v hrs)]
    · rw [hfig st c (hk.1 st hfull)]

theorem kept_recv_figS_eq {PQ PQC Pt : Type} [Zero Pt] {ℓ B0 T : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (hle : B0 ≤ T) (c : Fig8C Pt) {k : Kept Pt} (hk : KeptInv B0 k) :
    Kept.recv (ℓ := ℓ) (fig := figS (ℓ := ℓ) P Dh encPt encT lam T)
        (fs := fsS (ℓ := ℓ) P encT T) c k =
      Kept.recv (ℓ := ℓ)
        (fig := lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam)
        (fs := lFS P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000) c k :=
  (kept_congr_of_inv (fun _ c₀ hst => by dsimp only [figS, fig8San]; rw [sanAt_eq_self lam c₀.1.1 hle hst])
    (fun _ _ _ hv => by dsimp only [fsS, fsSan]; rw [sanRS_eq_self hle hv]) c hk).1

theorem predictReceive_fig8Clamp_figS_eq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ B B0 T : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (hle : B0 ≤ T) {sC : LibsignalToModularSchemeSimState PQ Pt ℓ} {Q : Party}
    (hk : KeptInv B0 (sC.kept Q)) (c c' : Fig8C Pt) :
    predictReceive (fig := fig8Clamp B (figS (ℓ := ℓ) P Dh encPt encT lam T))
        (fs := fsClampSim B (fsS (ℓ := ℓ) P encT T)) sC Q c c' =
      predictReceive
        (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
        (fs := fsClampSim B (lFS P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000)) sC Q c c' := by
  unfold predictReceive
  have hke := (kept_congr_of_inv
    (fig₁ := fig8Clamp B (figS (ℓ := ℓ) P Dh encPt encT lam T))
    (fs₁ := fsClampSim B (fsS (ℓ := ℓ) P encT T))
    (fig₂ := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
    (fs₂ := fsClampSim B (lFS P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000))
    (fun _ c₀ hst => by dsimp only [fig8Clamp, figS, fig8San]; rw [sanAt_eq_self lam c₀.1.1 hle hst])
    (fun _ _ _ hv => by dsimp only [fsClampSim, fsS, fsSan]; rw [sanRS_eq_self hle hv]) c' hk).2
  rw [hke]
  rcases Kept.eval (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
    (fs := fsClampSim B (lFS P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000)) c' (sC.kept Q) with _ | _
  · dsimp only [sentEval]; congr 1; funext e
    dsimp only [fsClampSim, fsS, fsSan, sanRS]; simp only [List.take_nil]
  · rfl

/-! ## Real-game invariant `GameSanInv` -/

theorem lFig8_send_vS_and_idx {Pt : Type} [Zero Pt]
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Bvs : ℕ} {st : Fig8St Pt}
    (hvs : ∀ vs, st.vS = some vs → vs.lastIndex ≤ Bvs)
    (m : LibsignalMsgPublicPart × Plain ℓ) (r : BitVec 256) :
    let out := (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).send st m r
    (∀ vs', out.1.vS = some vs' → vs'.lastIndex ≤ Bvs + 1) ∧ out.2.2.1 ≤ Bvs + 1 := by
  dsimp only [lFig8, CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.send,
    lFS, fromAEADPRG]
  by_cases hs : st.id.sendsIn (st.tcur + 1) = true <;> simp only [hs, ↓reduceIte, Bool.false_eq_true]
  · refine ⟨fun vs' h => ?_, by omega⟩
    injection h with h; subst h; dsimp only; omega
  · rcases hst : st.vS with _ | v <;> dsimp only
    · exact ⟨(fun _ h => by rw [hst] at h; cases h), Nat.zero_le _⟩
    · have := hvs v hst
      refine ⟨fun vs' h => ?_, by omega⟩
      injection h with h; subst h; dsimp only; omega

theorem lFig8_receive_vS_and_idx {Pt : Type} [Zero Pt]
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {st st' : Fig8St Pt} {c : Fig8C Pt} {t i : ℕ} {m : LibsignalMsgPublicPart × Plain ℓ}
    (hrec : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive st c = some (st', t, i, m)) :
    st'.vS = st.vS ∧ i = c.2.1 :=
  ⟨(lFig8_receive_core hrec).1, (lFig8_receive_core hrec).2.1⟩

/-- Real-game state invariant at total query budget `q` with `m` remaining queries:
`m ≤ q`, each party satisfies `Fig8PartyInv (25000 * (q - m))`, and any active sender FS session
has `lastIndex ≤ q - m`. -/
structure GameSanInv {Pt : Type} {ℓ : ℕ} (q m : ℕ)
    (gs : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) : Prop where
  hm : m ≤ q
  hparty : ∀ Q : Party, Fig8PartyInv (25000 * (q - m)) (gs.st Q)
  hvs : ∀ Q : Party, ∀ vs, (gs.st Q).vS = some vs → vs.lastIndex ≤ q - m

theorem GameSanInv.mono {Pt : Type} {ℓ q m₁ m₂ : ℕ}
    {gs : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (hle : m₁ ≤ m₂) (h : GameSanInv q m₂ gs) : GameSanInv q m₁ gs where
  hm := Nat.le_trans hle h.hm
  hparty Q := (h.hparty Q).mono (Nat.mul_le_mul_left 25000 (by omega))
  hvs Q vs hv := Nat.le_trans (h.hvs Q vs hv) (by omega)

theorem gameSanInv_init {Pt : Type} [Zero Pt] {ℓ : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (q : ℕ) (k : BitVec 256 × BitVec 256) (b : Bool) :
    GameSanInv (Pt := Pt) (ℓ := ℓ) q q
      (CryptoGames.SM.initState (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) k b) where
  hm := le_rfl
  hparty Q := by
    simp only [Nat.sub_self, Nat.mul_zero, CryptoGames.SM.initState]
    cases Q <;> exact fig8PartyInv_init Dh encPt C codec ℓ encT idOf lam _ k
  hvs Q vs hv := by
    dsimp only [CryptoGames.SM.initState, lFig8, CryptoGames.SM.Construction.scheme,
      initParty, lFS, fromAEADPRG] at hv
    cases Q <;> cases hv; simp

private theorem epMgmt_st_eq {St Msg C : Type}
    {gs s₁ : GameState St Msg C} {Δ qep : ℕ} {Q : Party} {bad : Bool}
    (h : gs.epMgmt Δ qep Q bad = some s₁) : s₁.st = gs.st := by
  unfold GameState.epMgmt at h; split_ifs at h <;> injection h with h <;> subst h <;> rfl

private theorem stateT_liftProb_run {σ α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = (p >>= fun a => pure (a, s)) := rfl

private theorem mem_st_pure {α σ : Type} {a a' : α} {s s' : σ}
    (h : (a', s') ∈ support ((pure a : StateT σ ProbComp α).run s)) : a' = a ∧ s' = s := by
  simpa only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using h

private theorem mem_st_set_pure {α σ : Type} {a a' : α} {s₀ s₁ s' : σ}
    (h : (a', s') ∈ support (((set s₁ : StateT σ ProbComp PUnit) >>= fun _ => pure a).run s₀)) :
    a' = a ∧ s' = s₁ := by
  simpa only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using h

private theorem gameSanInv_record {Pt : Type} [Zero Pt] {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {q m qep : ℕ} {gs s₁ : Fig8G Pt ℓ} {Q : Party} {bad isChall : Bool}
    (msg : LibsignalMsgPublicPart × Plain ℓ) (coins : BitVec 256)
    (hInv : GameSanInv q (m + 1) gs) (hep : gs.epMgmt 3 (qep + 1) Q bad = some s₁) :
    let out := (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).send (s₁.st Q) msg coins
    GameSanInv q m
      (s₁.record 3 Q out.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, msg, out.2⟩ isChall) ∧
      out.2.2.1 ≤ q - m := by
  have hst := epMgmt_st_eq hep; have hm1 := hInv.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  have hsub : (q - (m + 1)) + 1 = q - m := by omega
  have hsend := lFig8_send_vS_and_idx (Dh := Dh) (encPt := encPt) (C := C) (codec := codec)
    (ℓ := ℓ) (encT := encT) (idOf := idOf) (lam := lam)
    (show ∀ vs, (s₁.st Q).vS = some vs → vs.lastIndex ≤ q - (m + 1) by rw [hst]; exact hInv.hvs Q)
    msg coins
  refine ⟨⟨hInv0.hm, fun R => ?_, fun R vs hv => ?_⟩, hsend.2.trans_eq hsub⟩
  · dsimp only [GameState.record]; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]
      exact (fig8PartyInv_send (by rw [hst]; exact hInv.hparty R) msg coins).mono
        (Nat.mul_le_mul_left 25000 (by omega))
    · simp only [Function.update_of_ne hR, hst]; exact hInv0.hparty R
  · dsimp only [GameState.record] at hv; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self] at hv; exact (hsend.1 vs hv).trans_eq hsub
    · simp only [Function.update_of_ne hR, hst] at hv; exact hInv0.hvs R vs hv

private theorem gameSanInv_accept {Pt : Type} [Zero Pt] {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {q m : ℕ} {gs : Fig8G Pt ℓ} {Q : Party} {c : Fig8C Pt} {st' : Fig8St Pt}
    {t i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ} (pos : CryptoGames.SM.Pos)
    (hInv : GameSanInv q (m + 1) gs)
    (hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c =
      some (st', t, i, pm)) :
    GameSanInv q m (gs.accept Q st' pos) ∧ i = c.2.1 := by
  have hm1 := hInv.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  obtain ⟨hvS_eq, hi_eq⟩ := lFig8_receive_vS_and_idx hrcv
  refine ⟨⟨hInv0.hm, fun R => ?_, fun R vs hv => ?_⟩, hi_eq⟩
  · dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]
      exact (fig8PartyInv_receive (hInv.hparty R) hrcv).mono (by omega)
    · simp only [Function.update_of_ne hR]; exact hInv0.hparty R
  · dsimp only [GameState.accept, GameState.delete] at hv; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self, hvS_eq] at hv; exact hInv0.hvs R vs hv
    · simp only [Function.update_of_ne hR] at hv; exact hInv0.hvs R vs hv

theorem gameSanInv_transmitImpl {Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {q m qep : ℕ}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)} {Q : Party}
    {msg : LibsignalMsgPublicPart × Plain ℓ} {rc : Option (BitVec 256)} {res : Option (Fig8C Pt)}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((CryptoGames.SM.transmitImpl
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) 3 (qep + 1) (Q, msg, rc)).run gs)) :
    GameSanInv q m gs' ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  unfold CryptoGames.SM.transmitImpl at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : gs.win = true <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at hmem
  · rcases mem_st_pure hmem with ⟨rfl, rfl⟩
    exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
  · simp only [StateT.run_bind, stateT_liftProb_run, pure_bind, bind_assoc,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
    rcases hep : gs.epMgmt 3 (qep + 1) Q bad with _ | s₁ <;> simp only [hep] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩
      exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
    · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
      have hrec := gameSanInv_record (Dh := Dh) (encPt := encPt) (C := C) (codec := codec)
        (encT := encT) (idOf := idOf) (lam := lam) (isChall := false) msg coins hInv hep
      exact ⟨hrec.1, fun _ hc => Option.some.inj hc ▸ hrec.2⟩

theorem gameSanInv_challImpl {Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {q m qep : ℕ} {cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)} {Q : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ}
    {rc : Option (BitVec 256)} {res : Option (Fig8C Pt)} (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((CryptoGames.SM.challImpl
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) 3 (qep + 1) cfg (Q, m₀, m₁, rc)).run gs)) :
    GameSanInv q m gs' ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  unfold CryptoGames.SM.challImpl at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : gs.win = true <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at hmem
  · rcases mem_st_pure hmem with ⟨rfl, rfl⟩
    exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
  · simp only [StateT.run_bind, stateT_liftProb_run, pure_bind, bind_assoc,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
    rcases hep : gs.epMgmt 3 (qep + 1) Q bad with _ | s₁ <;> simp only [hep] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩
      exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
    · by_cases hch : (!(s₁.safeCh 3 Q) || !(cfg.challAllowedIn (s₁.epoch Q))) = true <;>
        simp only [hch, ↓reduceIte, Bool.false_eq_true] at hmem
      · rcases mem_st_pure hmem with ⟨rfl, rfl⟩
        exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
      · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
        have hrec := gameSanInv_record (Dh := Dh) (encPt := encPt) (C := C) (codec := codec)
          (encT := encT) (idOf := idOf) (lam := lam) (isChall := true)
          ((cfg.challMsg (s₁.epoch Q)).getD (if gs.b then m₁ else m₀)) coins hInv hep
        exact ⟨hrec.1, fun _ hc => Option.some.inj hc ▸ hrec.2⟩

theorem gameSanInv_deliverImpl {Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {q m : ℕ} {cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)} {Q : Party} {c : Fig8C Pt}
    {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((CryptoGames.SM.deliverImpl
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) cfg (Q, c)).run gs)) :
    GameSanInv q m gs' ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold CryptoGames.SM.deliverImpl at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : gs.win = true <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at hmem
  · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
  · rcases htr : gs.inTransit Q.other c with _ | r <;> simp only [htr] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
    · rcases hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c with
        _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
      · split_ifs at hmem
        · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
          exact ⟨⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩, fun _ _ _ hc => nomatch hc⟩
        · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
      · obtain ⟨hacc, hi_eq⟩ := gameSanInv_accept r.pos hInv hrcv
        split_ifs at hmem <;>
          (rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
           exact ⟨⟨hacc.hm, hacc.hparty, hacc.hvs⟩, fun _ _ _ hc => by
             injection hc with hc; injection hc with _ hi _; exact hi.symm.trans hi_eq⟩)

theorem gameSanInv_injectImpl {Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {q m qep : ℕ} {cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)} {Q : Party} {c : Fig8C Pt}
    {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((CryptoGames.SM.injectImpl
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) 3 qep cfg (Q, c)).run gs)) :
    GameSanInv q m gs' ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold CryptoGames.SM.injectImpl at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3)) = true <;>
    simp only [href, ↓reduceIte, Bool.false_eq_true] at hmem
  · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
  · rcases hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c with
      _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
    · by_cases hcap : qep + 1 < t' <;> simp only [hcap, ↓reduceIte] at hmem
      · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
      · by_cases htriv : gs.trivial 3 ⟨Q.other, t', i'⟩ = true <;>
          simp only [htriv, ↓reduceIte, Bool.false_eq_true] at hmem
        · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
          obtain ⟨hacc, hi_eq⟩ := gameSanInv_accept ⟨Q.other, t', i'⟩ hInv hrcv
          exact ⟨hacc, fun _ _ _ hc => by
            injection hc with hc; injection hc with _ hi _; exact hi.symm.trans hi_eq⟩
        · split_ifs at hmem
          · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
            exact ⟨⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩, fun _ _ _ hc => nomatch hc⟩
          · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩

theorem gameSanInv_corrImpl {Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ} {q m : ℕ}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)} {Q : Party} {res : Option (Fig8St Pt)}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((CryptoGames.SM.corrImpl Q).run gs)) :
    GameSanInv q m gs' ∧ ∀ fig8st, res = some fig8st → fig8st = gs.st Q := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold CryptoGames.SM.corrImpl at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (gs.win || !(gs.corrAllowed Q)) = true <;>
    simp only [href, ↓reduceIte, Bool.false_eq_true] at hmem
  · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ hc => nomatch hc⟩
  · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
    exact ⟨⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩, fun _ hc => (Option.some.inj hc).symm⟩

end Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame
