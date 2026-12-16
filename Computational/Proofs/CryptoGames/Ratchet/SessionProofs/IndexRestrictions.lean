/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSMInstance
public import Computational.Proofs.CryptoGames.SM.ReductionsQueries -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.FSAEAD.AeadRedBound
public import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD

/-!
# Query and AD-class preservation for `FSAEAD.pubRed`

**Checked by Lean.**

Proves decryption-query bounds (`pubRed_makesAtMostDecQueries`) and single-AD-class preservation
(`pubRed_adClassConst`) for `FSAEAD.pubRed`, along with single-query `IsQueryBoundP` helpers.
-/

public section

open OracleComp OracleSpec ENNReal

set_option linter.unusedSectionVars false

namespace CryptoGames.LibsignalSM.Proofs.IndexRestrictions

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD FSAEAD.Thm5

section Generic

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α β : Type}

theorem stateT_lift_run {m : Type → Type} [Monad m] (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

theorem query_eq_liftM (t : spec.Domain) :
    (query (spec := spec) t : OracleComp spec (spec.Range t)) = liftM (spec.query t) := rfl

theorem isQueryBoundP_query_bind_pure_one {Q : spec.Domain → Prop} [DecidablePred Q]
    (t : spec.Domain) (f : spec.Range t → α) :
    IsQueryBoundP ((query (spec := spec) t : OracleComp spec _) >>= fun r => pure (f r)) Q 1 := by
  rw [query_eq_liftM, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr Nat.zero_lt_one, fun _ => by simp⟩

theorem isQueryBoundP_query_bind_pure_zero {Q : spec.Domain → Prop} [DecidablePred Q]
    (t : spec.Domain) (ht : ¬ Q t) (f : spec.Range t → α) :
    IsQueryBoundP ((query (spec := spec) t : OracleComp spec _) >>= fun r => pure (f r)) Q 0 := by
  rw [query_eq_liftM, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl ht, fun _ => by simp⟩

end Generic

section PubRed

variable {SS RS AD Pub M C : Type}

theorem pubRed_makesAtMostDecQueries (pubOf : C → Option Pub)
    (A : FSAEAD.Adversary SS RS AD (Pub × M) C) {qd : ℕ}
    (hqd : FSAEAD.MakesAtMostDecQueries A qd) :
    FSAEAD.MakesAtMostDecQueries (FSAEAD.pubRed pubOf A) qd :=
  PubToAD.pubRed_queryBound_transfer pubOf A hqd
    (fun _ _ => by simp [FSAEAD.isDecQuery])
    (fun _ _ _ => by simp [FSAEAD.isDecQuery])
    (fun _ _ _ _ => by simp [FSAEAD.isDecQuery])
    (fun _ _ => by simp [FSAEAD.isDecQuery])
    (fun _ _ => by simp [FSAEAD.isDecQuery])
    (fun _ _ _ h _ => absurd rfl h) (fun _ _ _ h _ => absurd rfl h)

theorem pubRed_adClassConst {κ : Type} [DecidableEq κ] (cls : AD → κ)
    (pubOf : C → Option Pub) (A : FSAEAD.Adversary SS RS AD (Pub × M) C)
    (hcls : FSAEAD.AllQueriesInOneADClass cls A) :
    FSAEAD.AllQueriesInOneADClass (fun ap : AD × Pub => cls ap.1) (FSAEAD.pubRed pubOf A) :=
  PubToAD.pubRed_adClassConst cls pubOf A hcls

end PubRed

end CryptoGames.LibsignalSM.Proofs.IndexRestrictions
