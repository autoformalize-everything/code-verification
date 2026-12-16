/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RestrictedReds -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort.SimAndSM -- proof-setup: allow-public-import
import Std.Tactic.BVDecide.Normalize.Bool
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Short-message and short-wire preservation for FS-AEAD session reductions

**Checked by Lean.**

Proves that `redFSAuth`, `redFSPriv`, and `redFSPrivCoin` on `lFS` map `SendMsgsOk` to
`FSAEAD.EncMsgsOk` and preserve `GuardedFSInjectShort`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction
  SM.Engine CKA AEADScheme MACScheme WireAEAD FSAEAD CryptoGames.LibsignalSM.Proofs.RestrictedReds

section Defs

variable {St Msg Coins C : Type}

@[expose] def badSendMsg (ok : Msg → Bool) : (unifSpec + SM.spec St Msg Coins C).Domain → Bool
  | .inr (.inl (.inl (.inl (.inl ⟨_, m, _⟩)))) => !ok m
  | .inr (.inl (.inl (.inl (.inr ⟨_, m₀, m₁, _⟩)))) => !ok m₀ || !ok m₁
  | _ => false

@[expose] def SendMsgsOk (ok : Msg → Bool) (A : SM.Adversary St Msg Coins C) : Prop :=
  A.IsQueryBoundP (fun t => badSendMsg (St := St) (Coins := Coins) (C := C) ok t = true) 0

end Defs

section RedFS

open ReductionsQueries

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

abbrev ValidQ (Q : (RSpec SS RS T M E).Domain → Prop) (mo : Mode) (ok : M → Bool) : Prop :=
  ValidQGen (SS := SS) (RS := RS) (E := E) Q mo
    (fun m => ok m = true) (fun m₀ m₁ => ok m₀ = true ∧ ok m₁ = true)

export CryptoGames.LibsignalSM.Proofs.RestrictedReds
  (safePost_sampleT safeS_initFS safeS_reveal safeS_vRecv
   safeS_deliverE safeS_injectE safeS_coinsE)

variable {Q : (RSpec SS RS T M E).Domain → Prop} {mo : Mode} {ok : M → Bool}
  (hQ : ValidQ (SS := SS) (RS := RS) (E := E) Q mo ok)
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (j : ℕ)

include hQ in
theorem safeS_vSend (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS)) (hs : InvVP mo.tStar s)
    (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (hm : pair = none → ok m = true)
    (hpair : ∀ m₀ m₁, pair = some (m₀, m₁) → ok m₀ = true ∧ ok m₁ = true) :
    SafeS Q (InvFS (T := T) (Sig := Sig) (K := K) (I := I) (SS := SS) (RS := RS) (E := E) mo.tStar)
      (fun res s' => (∀ vp' c, res = some (vp', c) → InvVP mo.tStar vp') ∧ InvFS mo.tStar s')
      (vSend (hooksFS cka prng fs Δcka mo j) ctx P s m pair r) :=
  safeS_vSendGen hQ cka prng fs Δcka j ctx P s hs m pair r hm hpair

include hQ in
theorem safeS_transmitE (q : Party × M × Option CCoins) (hok : ok q.2.1 = true) :
    SafeS Q (InvE (Γ := Γ) (T := T) (Sig := Sig) (K := K) (I := I) (SS := SS) (RS := RS)
      (M := M) (E := E) mo.tStar) (fun _ es => InvE mo.tStar es)
      (transmitE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.policy q) :=
  safeS_transmitEGen hQ cka prng fs Δcka qep j q hok

include hQ in
theorem safeS_challE (q : Party × M × M × Option CCoins)
    (hok₀ : ok q.2.1 = true) (hok₁ : ok q.2.2.1 = true) :
    SafeS Q (InvE (Γ := Γ) (T := T) (Sig := Sig) (K := K) (I := I) (SS := SS) (RS := RS)
      (M := M) (E := E) mo.tStar) (fun _ es => InvE mo.tStar es)
      (challE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg mo.policy q) :=
  safeS_challEGen hQ cka prng fs Δcka qep j q ⟨hok₀, hok₁⟩

theorem validQ_encBadMsg (mo : Mode) (ok : M → Bool) :
    ValidQ (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
      (fun t => FSAEAD.encBadMsg (SS := SS) (RS := RS) (AD := Header T) (C := E) ok t = true)
      mo ok where
  u _ := by simp [FSAEAD.encBadMsg]
  cs := by simp [FSAEAD.encBadMsg]
  cr := by simp [FSAEAD.encBadMsg]
  t _ _ _ hok := by simp [FSAEAD.encBadMsg, hok]
  c _ _ _ _ hok := by simp [FSAEAD.encBadMsg, hok.1, hok.2]
  d _ _ _ := by simp [FSAEAD.encBadMsg]
  i _ _ _ := by simp [FSAEAD.encBadMsg]

end RedFS

/-! ## Guarded short-inject preservation -/

section GuardedShort

open GuardedSafe ReductionsQueries

@[expose] def FsSendShort {K SS RS T M : Type} (ok : M → Bool)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × LibsignalCiphertextWithSalt32)) : Prop :=
  ∀ ss h m, ok m = true → (fs.send ss h m).2.2.1.1.length + 8 < 2 ^ 32

theorem lFS_fsSendShort {Pt : Type} (C : Crypto) (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (maxSkip : ℕ) :
    FsSendShort (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB)
      (lFS C codec ℓ encT idOf maxSkip) := fun _ _ m hm =>
  ProstMsgAeadCorrect.lAeadK_enc_length_lt C codec hfit ℓ hℓ encT idOf _ _ m.2 hm

section RedFSGuarded

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq I]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

local notation "E₀" => ℕ × LibsignalCiphertextWithSalt32

abbrev FGSafeS {σ α : Type} (P : α → Prop)
    (x : StateT σ (OracleComp (RSpec SS RS T M E₀)) α) : Prop :=
  GuardedSafeS
    (fsRespShort (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
    (fsInjectLong (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
    (fun _ => True) (fun a _ => P a ∧ True) x

abbrev FGSafeSTrue {σ α : Type}
    (x : StateT σ (OracleComp (RSpec SS RS T M E₀)) α) : Prop :=
  GuardedSafeS
    (fsRespShort (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
    (fsInjectLong (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
    (fun _ => True) (fun _ _ => True) x

private theorem fsGuardedValidQ_true :
    GuardedValidQ (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀)
      (fsRespShort (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
      (fsInjectLong (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
      (fun _ => True) (fun _ => True) (fun _ _ => True)
      (fun _ e => e.2.1.1.length < 2 ^ 32) (fun e => e.2.1.1.length + 8 < 2 ^ 32) where
  u _ := not_false
  cs := not_false
  cr := not_false
  t _ _ _ _ := not_false
  c _ _ _ _ _ := not_false
  d _ _ _ _ := not_false
  i _ _ _ he hlong := hlong he
  rt _ _ e hr := hr e rfl
  rc _ _ _ e hr := hr e rfl

theorem guardedSafePost_sampleT (α : Type) [SampleableType α] :
    GuardedSafePost
      (fsRespShort (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
      (fsInjectLong (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
      (fun _ => True)
      (sampleT (tspec := FSpec SS RS T M E₀) α) :=
  gSafePost_sampleT fsGuardedValidQ_true α

theorem fgSafeS_initFS (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (lam : I) (mo : Mode) (j : ℕ) :
    FGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (initFS cka prng fs lam mo j) :=
  fun s _ =>
    (gSafeS_initFS (mo := mo) fsGuardedValidQ_true trivial cka prng fs lam j s (invFS'_true s)).mono
      fun _ _ => trivial

theorem fgSafeS_vSend {ok : M → Bool}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (hfs : FsSendShort ok fs)
    (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E₀) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS))
    (m : M) (pair : Option (M × M)) (r : Option CCoins) (hm : ok m = true) :
    FGSafeS (SS := SS) (RS := RS) (T := T) (M := M)
      (fun res => ∀ vp' (c : Header T × E₀), res = some (vp', c) → c.2.2.1.1.length + 8 < 2 ^ 32)
      (vSend (hooksFS cka prng fs Δcka mo j) ctx P s m pair r) :=
  fun st _ =>
    (gSafeS_vSend (mo := mo) fsGuardedValidQ_true trivial cka prng fs Δcka j ctx P s
      (invVP'_true s) m pair r (fun _ => trivial) (fun _ _ _ => trivial)
      (fun ss h' => hfs ss h' m hm) (by decide) st (invFS'_true st)).mono
      fun _ hp => ⟨fun vp' c h => (hp.1 vp' c h).2, trivial⟩

theorem fgSafeS_vRecv (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E₀) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS))
    (c : Header T × E₀) (rec : Option (SM.Record M (Header T × E₀)))
    (hc : c.2.2.1.1.length < 2 ^ 32) :
    FGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (vRecv (hooksFS cka prng fs Δcka mo j) ctx P s c rec) :=
  fun st _ =>
    (gSafeS_vRecv (mo := mo) fsGuardedValidQ_true trivial cka prng fs Δcka j ctx P s
      (invVP'_true s) c rec hc st (invFS'_true st)).mono fun _ _ => trivial

theorem fgSafeS_reveal (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E₀)
    (P : Party) (vp : PartyState Γ T Sig (Option SS) (Option RS)) :
    FGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      ((hooksFS cka prng fs Δcka mo j).reveal ctx P vp) :=
  fun st _ =>
    (gSafeS_reveal (mo := mo) fsGuardedValidQ_true cka prng fs Δcka j ctx P vp st
      (invFS'_true st)).mono fun _ _ => trivial

theorem fgSafeS_liftH_true {α : Type}
    {x : HM (FSpec SS RS T M E₀) (FSState T Sig K I SS RS E₀) α}
    (hx : FGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) x) :
    FGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (liftH x : EM (FSpec SS RS T M E₀) Γ T Sig (Option SS) (Option RS) M E₀
        (FSState T Sig K I SS RS E₀) α) := fun es _ =>
  (hx es.h trivial).bind fun _ _ => GuardedSafePost.pure trivial

theorem fgSafeS_liftH_and {α : Type} {C : α → Prop}
    {x : HM (FSpec SS RS T M E₀) (FSState T Sig K I SS RS E₀) α}
    (hx : FGSafeS (SS := SS) (RS := RS) (T := T) (M := M) C x) :
    FGSafeS (SS := SS) (RS := RS) (T := T) (M := M) C
      (liftH x : EM (FSpec SS RS T M E₀) Γ T Sig (Option SS) (Option RS) M E₀
        (FSState T Sig K I SS RS E₀) α) := fun es _ =>
  (hx es.h trivial).bind fun _ hp => GuardedSafePost.pure ⟨hp.1, trivial⟩

theorem fgSafeS_abortE :
    FGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (abortE : EM (FSpec SS RS T M E₀) Γ T Sig (Option SS) (Option RS) M E₀
        (FSState T Sig K I SS RS E₀) Unit) :=
  guardedSafeS_modify_true _ fun _ _ => trivial

theorem fgSafeS_commitE (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (s : Ctx Γ T Sig (Option SS) (Option RS) M E₀) (P : Party)
    (old new : VP Γ T Sig (Option SS) (Option RS)) (pos : SM.Pos) :
    FGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (commitE (hooksFS cka prng fs Δcka mo j) s P old new pos) :=
  fun es _ =>
    (gSafeS_commitE (epReq := fun _ => True) (mo := mo) cka prng fs Δcka j s
      (fun _ => invVP'_true _) P old new (invVP'_true _) pos es (invE'_true es)).mono
      fun _ _ => trivial

theorem fgSafeS_deliverE (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (q : Party × (Header T × E₀)) (hc : q.2.2.2.1.1.length < 2 ^ 32) :
    FGSafeS (SS := SS) (RS := RS) (T := T) (M := M) (fun _ => True)
      (deliverE (hooksFS cka prng fs Δcka mo j) fs.maxSkip mo.cfg q) :=
  fun es _ =>
    (gSafeS_deliverE (mo := mo) fsGuardedValidQ_true trivial cka prng fs Δcka j q hc es
      (invE'_true es)).mono fun _ _ => ⟨trivial, trivial⟩

theorem fgSafeS_injectE (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (q : Party × (Header T × E₀)) (hc : q.2.2.2.1.1.length < 2 ^ 32) :
    FGSafeS (SS := SS) (RS := RS) (T := T) (M := M) (fun _ => True)
      (injectE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg q) :=
  fun es _ =>
    (gSafeS_injectE (mo := mo) fsGuardedValidQ_true trivial cka prng fs Δcka qep j q hc es
      (invE'_true es)).mono fun _ _ => ⟨trivial, trivial⟩

theorem fgSafeS_coinsE (n : ℕ) :
    FGSafeS (SS := SS) (RS := RS) (T := T) (M := M) (fun _ => True)
      (coinsE n : EM (FSpec SS RS T M E₀) Γ T Sig (Option SS) (Option RS) M E₀
        (FSState T Sig K I SS RS E₀) (Fin (n + 1))) :=
  fun es _ =>
    (gSafeS_coinsE fsGuardedValidQ_true n es (invE'_true es)).mono fun _ _ => ⟨trivial, trivial⟩

end RedFSGuarded

end GuardedShort

end CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed
