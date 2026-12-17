/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf  -- proof-setup: allow-public-import
public import Computational.Specifications.Game.ModelIface
public import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1 -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.Soundness

/-!
# Codec and Support Helpers for Atomic Handshake Reductions

Provides atomic response codecs (`packAtomicSmRespEnc`, `atomicKindRespEnc`), lift/support helpers,
and `OneStageTargetBounded` used by the per-instance one-stage simulation engine.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Computational.Proofs.E2E.Dsl.KindRedHaltedEval

open OracleSpec OracleComp
open _root_.ReductionDsl (atomicSig e2eKeyIndTargetIface keyIndRenc keyIndRdec smRT smRdec
  recvResultEnc recvResultDec GhostStT)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes BHE2ESmResp BHTargetResp bhTargetGameSpec e2eTargetGameCodec
  bhTargetRdec bhUnpackSmResp bhLiftP bhClassifyTarget)

/-! ## Response codecs and lift helpers -/

@[simp] private theorem recvResultDec_recvResultEnc {ℓ : ℕ} {Pt : Type}
    (rr : CryptoGames.SM.RecvResult (Plain ℓ)) :
    recvResultDec (ℓ := ℓ) (Pt := Pt) (recvResultEnc rr) = rr := by
  cases rr <;> rfl

@[expose] def packAtomicSmRespEnc {ℓ : ℕ} {Pt : Type} (br : BHE2ESmResp ℓ) :
    (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote :=
  (br.1, (br.2.1.map recvResultEnc, br.2.2))

@[simp] theorem smRdec_id_packAtomicSmRespEnc {ℓ : ℕ} {Pt : Type}
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (br : BHE2ESmResp ℓ) :
    smRdec (ℓ := ℓ) (Pt := Pt) (stT := GhostStT) id sq (packAtomicSmRespEnc br) =
      bhUnpackSmResp sq br := by
  rcases br with ⟨w, rr?, st?⟩
  rcases sq with (((_ | _) | _) | _) | _
  · rfl
  · rfl
  · cases rr? <;> simp [packAtomicSmRespEnc, smRdec, bhUnpackSmResp]
  · cases rr? <;> simp [packAtomicSmRespEnc, smRdec, bhUnpackSmResp]
  · cases st? <;> rfl

@[simp] private theorem keyIndRdec_keyIndRenc {ℓ : ℕ} {Pt : Type}
    (kr : SignalPqxdh.KeyIndResponse) :
    keyIndRdec (ℓ := ℓ) (Pt := Pt) (keyIndRenc kr) = kr := by
  cases kr <;> rfl

@[expose] def atomicKindRespEnc {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} :
    BHTargetResp ℓ → (e2eTargetGameCodec S ℓ Pt).R.denote
  | .inl (.inl kr) => .inl (.inl (keyIndRenc kr))
  | .inl (.inr idx?) => .inl (.inr idx?)
  | .inr sr => .inr (packAtomicSmRespEnc sr)

@[simp] theorem e2eTargetGameCodec_rdec_atomicKindRespEnc {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type} (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (r : BHTargetResp ℓ) :
    (e2eTargetGameCodec S ℓ Pt).rdec t (atomicKindRespEnc (S := S) (Pt := Pt) r) =
      bhTargetRdec t r := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rcases r with (kr | idx?) | sr
    · exact keyIndRdec_keyIndRenc kr
    · rfl
    · rfl
  · rcases cq with ⟨sid⟩
    rcases r with (kr | idx?) | sr <;> rfl
  · rcases r with (kr | idx?) | sr
    · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
    · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
    · exact smRdec_id_packAtomicSmRespEnc sq sr

@[simp] theorem atomicKeyIndTargetIface_liftP_eq_bhLiftP {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {α : Type} (p : ProbComp α) :
    (e2eKeyIndTargetIface S ℓ Pt).liftP p = bhLiftP p := rfl

theorem mem_support_of_bhLiftP {κ α : Type} {G : OracleSpec κ} (p : ProbComp α) {x : α}
    (hx : x ∈ support (bhLiftP (G := G) p)) : x ∈ support p := by
  induction p using OracleComp.inductionOn generalizing x with
  | pure a => simpa [bhLiftP] using hx
  | query_bind n mx ih =>
    simp only [bhLiftP, simulateQ_query_bind, mem_support_bind_iff] at hx ⊢
    rcases hx with ⟨v, -, hxv⟩
    exact ⟨v, mem_support_query n v, ih v hxv⟩

structure OneStageTargetBounded (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ) : Prop where
  tot : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true)
    b.q_total
  start : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    qStart
  dr : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    qDR

end Computational.Proofs.E2E.Dsl.KindRedHaltedEval
