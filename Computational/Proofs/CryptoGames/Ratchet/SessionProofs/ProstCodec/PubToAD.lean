/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.FSAEADProofDefs

/-!
# Pub-to-AD reduction for restricted public parts

**Checked by Lean.**

Proves `pubMsg_red_on`, extending `PubToAD.pubMsg_red` to codecs where public-part read-back holds
only on `ok` public parts (`EncMsgsOk`).
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.ProstPubToAD

open FSAEAD AEADScheme PubToAD

variable {MK CK AD Pub M C SS RS : Type}

theorem pubRed_encADsOk (ok : Pub → Bool) (pubOf : C → Option Pub)
    (A : Adversary SS RS AD (Pub × M) C) (hA : EncMsgsOk (fun m : Pub × M => ok m.1) A) :
    EncADsOk (fun ap : AD × Pub => ok ap.2) (pubRed pubOf A) :=
  pubRed_queryBound_transfer pubOf A hA
    (fun _ _ => by simp [encBadAD])
    (fun _ _ h => by simpa [encBadAD, encBadMsg] using h)
    (fun _ _ _ h => by
      simp only [encBadMsg, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
      simp [encBadAD, h.1])
    (fun _ _ => by simp [encBadAD])
    (fun _ _ => by simp [encBadAD])
    (fun _ _ _ _ _ => by simp [encBadAD])
    (fun _ _ _ _ _ => by simp [encBadAD])

theorem advantage_pubMsg_le_on [DecidableEq AD] [DecidableEq Pub] [DecidableEq M] [DecidableEq C]
    [SampleableType CK] (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) (pubOf : C → Option Pub)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) (ok : Pub → Bool)
    (hpub : ∀ k a p m, ok p = true → pubOf (ae.enc k (a, p) m) = some p)
    (A : RatchetAdversary CK MK AD (Pub × M) C) (heq : EqualPubChallenges A)
    (hA : EncMsgsOk (fun m : Pub × M => ok m.1) A) :
    advantage (fsPubMsg ae pubOf G maxSkip) A ≤
      advantage (fsReassoc ae G maxSkip) (pubRed (pubOfPair pubOf) A) := by
  have hgame := game_pubMsg_eq_on_gen ae pubOf G maxSkip ok hpub (ok_of_not_encBadMsg ok) A heq hA
  unfold advantage; rw [hgame]

/-- Pub-to-AD reduction under restricted public-part recovery `hpub` and `EncMsgsOk`. -/
theorem pubMsg_red_on [DecidableEq AD] [DecidableEq Pub] [DecidableEq M] [DecidableEq C]
    [SampleableType CK] (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) (pubOf : C → Option Pub)
    (ok : Pub → Bool) (hpub : ∀ k a p m, ok p = true → pubOf (ae.enc k (a, p) m) = some p)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) {κ : Type} [DecidableEq κ] (cls : AD → κ)
    (A : FSAEAD.RatchetAdversary CK MK AD (Pub × M) C) (q : ℕ)
    (hq : FSAEAD.MakesAtMostQueries A q) (heq : FSAEAD.EqualPubChallenges A)
    (hcls : FSAEAD.AllQueriesInOneADClass cls A) (hA : EncMsgsOk (fun m : Pub × M => ok m.1) A) :
    FSAEAD.MakesAtMostQueries (FSAEAD.pubRed (fun c : ℕ × C => pubOf c.2) A) q ∧
      FSAEAD.AllQueriesInOneADClass (fun ap : AD × Pub => cls ap.1)
        (FSAEAD.pubRed (fun c : ℕ × C => pubOf c.2) A) ∧
      EncADsOk (fun ap : AD × Pub => ok ap.2) (FSAEAD.pubRed (fun c : ℕ × C => pubOf c.2) A) ∧
      FSAEAD.advantage (FSAEAD.fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip) A ≤
        FSAEAD.advantage (FSAEAD.fromAEADPRG (reassoc ae) G maxSkip)
          (FSAEAD.pubRed (fun c : ℕ × C => pubOf c.2) A) :=
  ⟨pubRed_makesAtMostQueries (fun c : ℕ × C => pubOf c.2) A hq,
    pubRed_adClassConst cls (fun c : ℕ × C => pubOf c.2) A hcls,
    pubRed_encADsOk ok (fun c : ℕ × C => pubOf c.2) A hA,
    advantage_pubMsg_le_on ae pubOf G maxSkip ok hpub A heq hA⟩

end CryptoGames.LibsignalSM.Proofs.ProstPubToAD
