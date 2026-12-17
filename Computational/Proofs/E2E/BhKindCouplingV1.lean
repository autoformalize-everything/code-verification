/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1
import Computational.Proofs.E2E.ComposedKeyIndHop
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.Theorem8And12Statements
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.LegacySpec.Game.StatementBinaryHarnessCore

/-!
# State-field independence lemmas for `bhKindRed`

**Checked by Lean.**

Proves independence of `BHE2EDrvState` predicates and local SM steps (`bhE2EFinishStartSpk`,
`bhE2EStepLocalSm`) from the external `KeyIndState` and challenge-bit fields used by `bhKindRed`.
-/

public section

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E ReductionDsl

namespace CryptoVerification.E2E

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}

abbrev bhKindDummySt (S : SignalPqxdh.Setup) : SignalPqxdh.KeyIndState S :=
  SignalPqxdh.KeyIndState.empty S false

@[simp]
theorem bhE2EDrvInstClean_with_st (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S)
    (i : ℕ) : bhE2EDrvInstClean { σ with st := st' } i = bhE2EDrvInstClean σ i := rfl

@[simp]
theorem bhE2EDrvWon_with_st (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S) (b : Bool) :
    bhE2EDrvWon { σ with st := st' } b = bhE2EDrvWon σ b := rfl

@[simp]
theorem bhE2EGuard_with_st (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S)
    (sid : SignalPqxdh.SessionId S) :
    bhE2EGuard { σ with st := st' } sid = bhE2EGuard σ sid := rfl

@[simp]
theorem bhE2EInstIkACorr_with_st (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S)
    (d : BHModelInst S ℓ) :
    bhE2EInstIkACorr { σ with st := st' } d = bhE2EInstIkACorr σ d := rfl

@[simp]
theorem bhE2EMirror_with_st (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    bhE2EMirror { σ with st := st' } q r = { bhE2EMirror σ q r with st := st' } := rfl

private theorem bhE2EFinishStartSpk_map (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (bMode? : Option Bool) (σ₁ σ₂ : BHE2EDrvState S ℓ) (f : BHE2EDrvState S ℓ → BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256)
    (hGuard : bhE2EGuard σ₁ sid = bhE2EGuard σ₂ sid)
    (hInsts : σ₁.insts = σ₂.insts) (hMeta : σ₁.instMeta = σ₂.instMeta)
    (hId : f σ₂ = σ₁)
    (hUpd : ∀ insts' meta',
      { σ₁ with insts := insts', instMeta := meta' } =
        f { σ₂ with insts := insts', instMeta := meta' }) :
    bhE2EFinishStartSpk C K bMode? σ₁ sid kr1 kr2 ac =
      let p := bhE2EFinishStartSpk C K bMode? σ₂ sid kr1 kr2 ac
      (p.1, f p.2) := by
  unfold bhE2EFinishStartSpk
  rw [hGuard]
  cases bhE2EGuard σ₂ sid with
  | none => simp [hId]
  | some val =>
    rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
    cases kr1 <;> cases kr2 <;> try simp [hId]
    split_ifs
    · rw [hInsts, hMeta]; exact Prod.ext rfl (hUpd _ _)
    · simp [hId]

@[simp]
theorem bhE2EFinishStartSpk_with_st (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256) :
    bhE2EFinishStartSpk C K bMode? { σ with st := st' } sid kr1 kr2 ac =
      let p := bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac
      (p.1, { p.2 with st := st' }) :=
  bhE2EFinishStartSpk_map C K bMode? { σ with st := st' } σ (fun s => { s with st := st' })
    sid kr1 kr2 ac rfl rfl rfl rfl (fun _ _ => rfl)

theorem bhE2EFinishStartSpk_st_eq (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256) :
    (bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac).2.st = σ.st :=
  congrArg (fun p => p.2.st)
    (bhE2EFinishStartSpk_map C K bMode? σ σ (fun s => { s with st := σ.st })
      sid kr1 kr2 ac rfl rfl rfl rfl (fun _ _ => rfl))

theorem bhE2EFinishStartSpk_b_eq (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ) (b0 : Bool) (hb : σ.b = b0)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256) :
    let p := bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac
    (p.1, { p.2 with b := b0 }) = p := by
  subst hb
  exact (bhE2EFinishStartSpk_map C K bMode? σ σ (fun s => { s with b := σ.b })
    sid kr1 kr2 ac rfl rfl rfl rfl (fun _ _ => rfl)).symm

private theorem bhE2EStepLocalSm_map_state (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ₁ σ₂ : BHE2EDrvState S ℓ) (f : BHE2EDrvState S ℓ → BHE2EDrvState S ℓ) (i : ℕ)
    (q : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hClean : bhE2EDrvInstClean σ₁ i = bhE2EDrvInstClean σ₂ i)
    (hInsts : σ₁.insts = σ₂.insts) (hMeta : σ₁.instMeta = σ₂.instMeta)
    (hIk : ∀ d, bhE2EInstIkACorr σ₁ d = bhE2EInstIkACorr σ₂ d)
    (hId : f σ₂ = σ₁)
    (hUpd : ∀ insts' meta',
      { σ₁ with insts := insts', instMeta := meta' } =
        f { σ₂ with insts := insts', instMeta := meta' }) :
    bhE2EStepLocalSm C K qep decT encT σ₁ i q =
      (fun p => (p.1, f p.2)) <$> bhE2EStepLocalSm C K qep decT encT σ₂ i q := by
  unfold bhE2EStepLocalSm
  rw [hClean]
  by_cases hC : (!bhE2EDrvInstClean σ₂ i) = true
  · simp [hC, hId]
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, hInsts, hMeta]
    cases σ₂.insts[i]? with
    | none => simp [hId]
    | some d =>
      cases σ₂.instMeta[i]? with
      | none => simp [hId]
      | some im =>
        simp only [hIk]
        by_cases hCorr : (!im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ₂ d) = true
        · let im' : ModelDriverInstanceMeta S :=
            { im with bobAccepted := true, ikACorrAtAccept := true }
          simp only [hCorr, ↓reduceIte, map_pure]
          exact congrArg pure (Prod.ext rfl (hUpd σ₂.insts (σ₂.instMeta.set i im')))
        · simp only [hCorr, Bool.false_eq_true, ↓reduceIte]
          cases d.gs with
          | none => simp [hId]
          | some gs =>
            dsimp only
            have hRun : ∀ q' : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain,
                let m := (SM.oracleImplR
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                      d.idA d.idB) ℓ d.spkCoins)
                  (2 + 1) qep
                  (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ)
                    decT encT) q').run gs
                (m >>= fun (r, gs') =>
                  let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
                      { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ₂ d }
                    else im
                  pure (bhPackSmResp q' r,
                    { σ₁ with insts := σ₂.insts.set i { d with gs := some gs' },
                              instMeta := σ₂.instMeta.set i im' })) =
                (fun p => (p.1, f p.2)) <$>
                  (m >>= fun (r, gs') =>
                    let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
                        { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ₂ d }
                      else im
                    pure (bhPackSmResp q' r,
                      { σ₂ with insts := σ₂.insts.set i { d with gs := some gs' },
                                instMeta := σ₂.instMeta.set i im' })) := fun q' => by
              simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, hUpd]
            rcases q with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _
            · exact hRun _
            · exact hRun _
            · cases p <;> dsimp only <;> split_ifs
              · simp [hId]
              · exact hRun _
              · cases bhDecodePreKeyMsgE c with
                | none => simp [hId]
                | some _ => dsimp only; split_ifs <;> first | exact hRun _ | simp [hId]
              · cases bhDecodePreKeyMsgE c with
                | none => exact hRun _
                | some _ => dsimp only; split_ifs <;> first | exact hRun _ | simp [hId]
            · cases p <;> dsimp only <;> split_ifs
              · simp [hId]
              · exact hRun _
              · simp [hId]
              · cases bhDecodePreKeyMsgE c with
                | none => exact hRun _
                | some _ => dsimp only; split_ifs <;> first | exact hRun _ | simp [hId]
            · exact hRun _

theorem bhE2EStepLocalSm_with_st (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S) (i : ℕ)
    (q : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    bhE2EStepLocalSm C K qep decT encT { σ with st := st' } i q =
      (fun p => (p.1, { p.2 with st := st' })) <$>
        bhE2EStepLocalSm C K qep decT encT σ i q :=
  bhE2EStepLocalSm_map_state C K qep decT encT { σ with st := st' } σ
    (fun s => { s with st := st' }) i q rfl rfl rfl (fun _ => rfl) rfl (fun _ _ => rfl)

theorem bhE2EStepLocalSm_preserves_b (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (fun p => (p.1, { p.2 with b := σ.b })) <$>
        bhE2EStepLocalSm C K qep decT encT σ i q =
      bhE2EStepLocalSm C K qep decT encT σ i q :=
  (bhE2EStepLocalSm_map_state C K qep decT encT σ σ
    (fun s => { s with b := σ.b }) i q rfl rfl rfl (fun _ => rfl) rfl (fun _ _ => rfl)).symm

end CryptoVerification.E2E
