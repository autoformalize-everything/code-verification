/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1 -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.AtomicTablesHonest -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness

/-!
# Codec, Support, and Encodings for Atomic Prefix Reductions

Provides atomic response and prefix-context codecs, Stage-1 support transport helpers,
`TargetAdvBounded`, and `mapPreEnc`/`mapMidEnc`/`mapOut1Enc` used by the per-instance
two-stage simulation engine.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval

open OracleSpec OracleComp
open _root_.ReductionDsl (Iface Mid e2eSessionTargetIface prefixCtxT pqKeyIndRenc
  keyIndRdec_pqKeyIndRenc smRT smRdec recvResultEnc recvResultDec GhostStT)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes BHE2ESmResp BHTargetResp BHPrefixCtx
  bhTargetGameSpec e2eTargetGameCodec bhTargetRdec bhFwdU bhLiftP bhUnpackSmResp
  stageOneAsProbComp isSmTargetQuery bhClassifyTarget)

/-! ## Codec round-trips and support helpers -/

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

@[expose] def atomicGameRespEnc {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} :
    BHTargetResp ℓ → (e2eTargetGameCodec S ℓ Pt).R.denote
  | .inl (.inl kr) => .inl (.inl (pqKeyIndRenc kr))
  | .inl (.inr idx?) => .inl (.inr idx?)
  | .inr sr => .inr (packAtomicSmRespEnc sr)

@[simp] theorem e2eTargetGameCodec_rdec_atomicGameRespEnc {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type} (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (r : BHTargetResp ℓ) :
    (e2eTargetGameCodec S ℓ Pt).rdec t (atomicGameRespEnc (S := S) (Pt := Pt) r) =
      bhTargetRdec t r := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rcases r with (kr | idx?) | sr
    · exact keyIndRdec_pqKeyIndRenc kr
    · rfl
    · rfl
  · rcases cq with ⟨sid⟩
    rcases r with (kr | idx?) | sr <;> rfl
  · rcases r with (kr | idx?) | sr
    · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
    · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
    · exact smRdec_id_packAtomicSmRespEnc sq sr

@[expose] def atomicPrefixCtxEnc {ℓ : ℕ} {Pt : Type} (c : BHPrefixCtx) :
    (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote :=
  (c.idA, (c.idB, c.spkCoins))

@[simp] theorem atomicSessionTargetIface_fwdU_eq_bhFwdU {ℓ : ℕ} {Pt : Type}
    (n : unifSpec.Domain) :
    (e2eSessionTargetIface ℓ Pt).fwdU n = bhFwdU n := rfl

@[simp] theorem atomicSessionTargetIface_liftP_eq_bhLiftP {ℓ : ℕ} {Pt : Type}
    {α : Type} (p : ProbComp α) :
    (e2eSessionTargetIface ℓ Pt).liftP p = bhLiftP p := rfl

theorem mem_support_of_atomicSessionLiftP {ℓ : ℕ} {Pt α : Type} (p : ProbComp α) {x : α}
    (hx : x ∈ support ((e2eSessionTargetIface ℓ Pt).liftP p)) : x ∈ support p := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa [Iface.liftP] using hx
  | query_bind n mx ih =>
    simp only [Iface.liftP, simulateQ_query_bind, mem_support_bind_iff] at hx ⊢
    rcases hx with ⟨v, -, hxv⟩
    exact ⟨v, mem_support_query n v, ih v hxv⟩

theorem mem_support_of_mem_support_stageOneAsProbComp {ℓ : ℕ} {α : Type}
    (oa : OracleComp
      (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α)
    {x : α} (hx : x ∈ support (stageOneAsProbComp oa))
    (hq0 : oa.IsQueryBoundP (isSmTargetQuery ℓ) 0) :
    x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa [stageOneAsProbComp] using hx
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hq0
    cases q with
    | inl n =>
      unfold stageOneAsProbComp at hx
      rw [simulateQ_query_bind] at hx
      change x ∈ support (liftM (query (spec := unifSpec) n) >>=
        fun u => stageOneAsProbComp (mx u)) at hx
      rw [mem_support_bind_iff] at hx ⊢
      rcases hx with ⟨u, -, hxu⟩
      exact ⟨u, mem_support_query (spec := unifSpec +
          CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) (Sum.inl n) u,
        ih u hxu ((hq0.2 u).mono (by simp [isSmTargetQuery]))⟩
    | inr sq =>
      exfalso
      rcases hq0.1 with hfalse | hlt
      · simp [isSmTargetQuery] at hfalse
      · omega

/-- Per-category query bounds on an adversary `B_A` over `unifSpec + bhTargetGameSpec`. -/
structure TargetAdvBounded (S : SignalPqxdh.Setup) {ℓ : ℕ}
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

@[expose] def mapPreEnc {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt DrvSt π_ref σ_den π_den : Type}
    (drvEnc : DrvSt → σ_den) (πEnc : π_ref → π_den) :
    (BHTargetResp ℓ × DrvSt) ⊕ (BHPrefixCtx × π_ref × DrvSt) →
    ((e2eTargetGameCodec S ℓ Pt).R.denote × σ_den) ⊕
      ((prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote × π_den × σ_den)
  | .inl (r, σ1) => .inl (atomicGameRespEnc r, drvEnc σ1)
  | .inr (c, p, σ1) => .inr (atomicPrefixCtxEnc c, πEnc p, drvEnc σ1)

@[expose] def mapMidEnc {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt α DrvSt π_ref σ_den π_den : Type}
    (drvEnc : DrvSt → σ_den) (πEnc : π_ref → π_den) :
    Mid (bhTargetGameSpec S ℓ (BitVec 512)) α π_ref DrvSt BHPrefixCtx →
    Mid (bhTargetGameSpec S ℓ (BitVec 512)) α π_den σ_den
      (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote
  | .done a σ => .done a (drvEnc σ)
  | .paused t c p σ cont => .paused t (atomicPrefixCtxEnc c) (πEnc p) (drvEnc σ) cont

@[expose] def mapOut1Enc {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt α DrvSt π_ref σ_den π_den : Type}
    (drvEnc : DrvSt → σ_den) (πEnc : π_ref → π_den)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) α π_ref DrvSt BHPrefixCtx) :
    (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (bhTargetGameSpec S ℓ (BitVec 512)) α π_den σ_den
        (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote :=
  (atomicPrefixCtxEnc o.1, mapMidEnc drvEnc πEnc o.2)

end Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
