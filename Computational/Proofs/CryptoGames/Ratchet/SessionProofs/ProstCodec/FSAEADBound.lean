/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.WireHop -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.ReductionsQueries -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.WireHop.Helpers
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.SaltHop
import Std.Tactic.BVDecide.Normalize.BitVec
public import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalSMInstanceProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip -- proof-setup: allow-public-import
import ProofLib.Solvers

/-!
# Composed FS-AEAD bound for short public parts

**Checked by Lean.**

Proves `lFS_full_bound_short_proof` by composing the restricted pub-to-AD reduction, multi-slot
ACD19 Theorem 5 (`theorem5With_on_multi`), per-slot salt-PRF and wire OT-CCA hops, and one global
MAC-forgery hop per chain.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD FSAEAD.Thm5 GuardedSafe

variable {Pt : Type}

local notation "ADPub" => Header Pt × LibsignalMsgPublicPart
local notation "Cts" => LibsignalCiphertextWithSalt32
local notation "OTAdv(" ℓ ")" => OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) Cts
local notation "ShortAD" =>
  fun a : ℕ × (Header Pt × LibsignalMsgPublicPart) =>
    LibsignalMsgPublicPart.shortB (Prod.snd (Prod.snd a))
local notation "HStL(" ℓ ")" =>
  HSt (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) Cts

/-! ## Query-bound preservation -/

section SlotParams

variable [DecidableEq Pt] (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "sNF" => slotSaltImplNF C codec ℓ encT idOf false
local notation "sTr" => slotSaltImpl C codec ℓ encT idOf true
local notation "lId" => lIdeal C codec ℓ encT
local notation "lAe" => lAeadR C codec ℓ encT idOf

theorem isQueryBoundP_slotWireRed (k : ℕ) (B : OTAdv(ℓ))
    {Q : (IndexedOtccaSpec ADPub (Plain ℓ) Cts).Domain → Prop} [DecidablePred Q]
    (hQu : ∀ u, ¬ Q (.inl u)) {n : ℕ} (hn : B.IsQueryBoundP Q n) :
    (slotWireRed C codec ℓ encT idOf k B).IsQueryBoundP Q n :=
  (isQueryBoundP_map_iff _ _ _).mpr
    (slotRedImpl_isQueryBoundP sNF sTr k hQu B (fun _ => {}, fun _ => {}) hn)

theorem slotWireRed_adClassConst (k : ℕ) (B : OTAdv(ℓ))
    (hcls : OTAllQueriesInOneADClass lCls B) :
    OTAllQueriesInOneADClass lCls (slotWireRed C codec ℓ encT idOf k B) :=
  let ⟨k₀, hk₀⟩ := hcls
  ⟨k₀, isQueryBoundP_slotWireRed C codec ℓ encT idOf k B
    (fun _ => by simp [otQueryADOutsideClass]) hk₀⟩

theorem slotWireRed_encADsOk (k : ℕ) (B : OTAdv(ℓ)) (hshort : OTEncADsOk ShortAD B) :
    OTEncADsOk ShortAD (slotWireRed C codec ℓ encT idOf k B) :=
  isQueryBoundP_slotWireRed C codec ℓ encT idOf k B (fun _ => by simp [otEncBad]) hshort

theorem slotWireRed_badIdx {k : ℕ} (hk : k < 2 ^ 32) (B : OTAdv(ℓ)) :
    (slotWireRed C codec ℓ encT idOf k B).IsQueryBoundP
      (fun t => WireHop.otBadIdx (Pt := Pt) (ℓ := ℓ) t = true) 0 :=
  (isQueryBoundP_map_iff _ _ _).mpr <|
    slotRedImpl_zero_of_slot sNF sTr k (fun _ => by simp [WireHop.otBadIdx])
      (fun _ _ => by simp only [WireHop.otBadIdx, decide_eq_true_eq]; bound_solve)
      (fun _ _ => by simp only [WireHop.otBadIdx, decide_eq_true_eq]; bound_solve)
      B (fun _ => {}, fun _ => {})

/-! ## Multi-slot wire-OT-CCA hybrid -/

@[expose] def wireHyb (k : ℕ) (B : OTAdv(ℓ)) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (hybSlot sNF sTr k) B).run (fun _ => {}, fun _ => {})

theorem wireHyb_zero (B : OTAdv(ℓ)) :
    wireHyb C codec ℓ encT idOf 0 B =
      Prod.fst <$> (simulateQ (slotLift sNF) B).run (fun _ => {}) := by
  unfold wireHyb; rw [hybSlot_zero, Functor.map_map]

theorem evalDist_wireHyb_self (N : ℕ) (B : OTAdv(ℓ))
    (hoff : B.IsQueryBoundP (fun t => multiOffRange N t = true) 0) :
    𝒟[wireHyb C codec ℓ encT idOf N B] = 𝒟[multiOtBranch lId lAe true N B] := by
  rw [SaltHop.evalDist_multiOtBranch_true_eq_slotLift_slotSaltImpl_true C codec ℓ encT idOf N B]
  unfold wireHyb
  simpa only [Functor.map_map] using congrArg (fun x => 𝒟[Prod.fst <$> x])
    (hybSlot_eq_slotLift_of_offRange sNF sTr N B hoff (fun _ => {}) (fun _ => {}))

theorem wireHyb_step_left (k : ℕ) (B : OTAdv(ℓ)) :
    wireHyb C codec ℓ encT idOf k B =
      WireHop.saltRunNF C codec ℓ encT idOf false (slotWireRed C codec ℓ encT idOf k B) := by
  rw [← SaltHop.slotSaltImplNF_fst_eq_saltRunNF]; unfold wireHyb slotWireRed
  have hstep := congrArg (Prod.fst <$> ·) (hybSlot_step_left sNF sTr
    (fun _ _ => by simp [slotSaltImplNF]) k B (fun _ => {}) (fun _ => {}) {})
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Function.update_eq_self] using hstep.symm

theorem wireHyb_step_right (k : ℕ) (B : OTAdv(ℓ)) :
    wireHyb C codec ℓ encT idOf (k + 1) B =
      WireHop.saltRun C codec ℓ encT idOf true (slotWireRed C codec ℓ encT idOf k B) := by
  rw [← SaltHop.slotSaltImpl_fst_eq_saltRun]; unfold wireHyb slotWireRed
  have hstep := congrArg (Prod.fst <$> ·) (hybSlot_step_right sNF sTr
    (fun _ _ => by simp [slotSaltImpl]) k B (fun _ => {}) (fun _ => {}) {})
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Function.update_eq_self] using hstep.symm

end SlotParams

section MultiRedQueries

variable {CK MK AD M C : Type} [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]

theorem multiRedWith_otADClassConst {κ : Type} [DecidableEq κ] (cls : AD → κ)
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip N : ℕ) (la : Bool)
    (A : FSAEAD.RatchetAdversary CK MK AD M C) (hcls : FSAEAD.AllQueriesInOneADClass cls A) :
    OTAllQueriesInOneADClass (fun ia : ℕ × AD => cls ia.2)
      (multiSlotOtccaReduction ideal ae G maxSkip N la A) := by
  rcases hcls with ⟨k₀, hk₀⟩
  exact ⟨k₀, multiRedWith_zero_of_zero ideal ae G maxSkip
    (fun _ => by simp [otQueryADOutsideClass]) N la A hk₀
    (fun _ _ h _ _ _ => by simpa [otQueryADOutsideClass, FSAEAD.queryADOutsideClass] using h)
    (fun _ _ _ h _ _ _ _ => by simpa [otQueryADOutsideClass, FSAEAD.queryADOutsideClass] using h)
    (fun _ _ _ h _ _ => by simpa [otQueryADOutsideClass, FSAEAD.queryADOutsideClass] using h)⟩

theorem multiRedWith_otEncADsOk (ok : AD → Bool)
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip N : ℕ) (la : Bool)
    (A : FSAEAD.RatchetAdversary CK MK AD M C) (hA : FSAEAD.EncADsOk ok A) :
    OTEncADsOk (fun ia : ℕ × AD => ok ia.2)
      (multiSlotOtccaReduction ideal ae G maxSkip N la A) :=
  multiRedWith_zero_of_zero ideal ae G maxSkip (fun _ => by simp [otEncBad]) N la A hA
    (fun _ _ h _ _ _ => by simpa [otEncBad, FSAEAD.encBadAD] using h)
    (fun _ _ _ h _ _ _ _ => by simpa [otEncBad, FSAEAD.encBadAD] using h)
    (fun _ _ _ _ _ _ => by simp [otEncBad])

theorem multiRedWith_makesAtMostDecQueries (ideal : ℕ × AD → ProbComp C)
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip N : ℕ) (la : Bool)
    (A : FSAEAD.RatchetAdversary CK MK AD M C) {qd : ℕ}
    (hqd : FSAEAD.MakesAtMostDecQueries A qd) :
    MakesAtMostDecQueries (multiSlotOtccaReduction ideal ae G maxSkip N la A) qd := by
  simpa [MakesAtMostDecQueries] using
    multiRedWith_le_of_step ideal ae G maxSkip (Q := fun t => isDecQuery t = true)
      (fun _ => by simp [isDecQuery]) N la A qd hqd (fun _ _ _ _ _ => by simp [isDecQuery])
      (fun _ => by simp [FSAEAD.isDecQuery]) (fun _ _ => by simp [FSAEAD.isDecQuery])
      (fun _ _ _ => by simp [FSAEAD.isDecQuery]) (fun _ => by simp [FSAEAD.isDecQuery])
      (fun _ => by simp [FSAEAD.isDecQuery]) (fun _ _ => by simp [FSAEAD.isDecQuery])
      (fun _ _ => by simp [FSAEAD.isDecQuery])

end MultiRedQueries

theorem pubRed_guardedFSInjectShort {SS RS AD Pub M : Type}
    (pubOf : ℕ × Cts → Option Pub) (A : FSAEAD.Adversary SS RS AD (Pub × M) (ℕ × Cts))
    (hA : GuardedFSInjectShort A) : GuardedFSInjectShort (FSAEAD.pubRed pubOf A) := by
  unfold FSAEAD.pubRed GuardedFSInjectShort; rw [StateT.run'_eq]
  refine GuardedSafePost.map (P := fun _ => True) Prod.fst ?_ (fun _ _ => trivial)
  refine GuardedSafePost.simulateQ_run (I := fun _ : Bool => True) hA ?_ trivial
  intro t ht
  rcases t with n | (((((⟨a, pm⟩ | ⟨a, pm₀, pm₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, i, e⟩)
  · intro _ _; dsimp only [FSAEAD.pubRedImpl]; rw [StateT.run_lift]
    exact (GuardedSafePost.query (by simp [fsInjectLong])).bind fun _ ha => GuardedSafePost.pure ⟨ha, trivial⟩
  · intro _ _; dsimp only [FSAEAD.pubRedImpl, FSAEAD.transmitQuery]; rw [StateT.run_lift]
    exact (GuardedSafePost.query (by simp [fsInjectLong])).bind fun _ ha => GuardedSafePost.pure ⟨ha, trivial⟩
  · intro _ _; dsimp only [FSAEAD.pubRedImpl, FSAEAD.challengeQuery]; rw [StateT.run_lift]
    exact (GuardedSafePost.query (by simp [fsInjectLong])).bind fun _ ha => GuardedSafePost.pure ⟨ha, trivial⟩
  · intro _ _; dsimp only [FSAEAD.pubRedImpl, FSAEAD.corruptSenderQuery]; rw [StateT.run_lift]
    exact (GuardedSafePost.query (by simp [fsInjectLong])).bind fun _ ha => GuardedSafePost.pure ⟨ha, trivial⟩
  · dsimp only [FSAEAD.pubRedImpl, FSAEAD.corruptReceiverQuery]
    refine guardedSafeS_bind_query (by simp [fsInjectLong]) fun r _ => ?_
    split_ifs
    · exact guardedSafeS_bind_true (guardedSafeS_set_true true fun _ _ => trivial)
        fun _ => guardedSafeS_pure r fun _ _ => ⟨trivial, trivial⟩
    · exact guardedSafeS_pure r fun _ _ => ⟨trivial, trivial⟩
  · dsimp only [FSAEAD.pubRedImpl, FSAEAD.deliverQuery]
    cases pubOf c with
    | none => exact guardedSafeS_pure none fun _ _ => ⟨trivial, trivial⟩
    | some _ =>
      intro _ _; rw [StateT.run_lift]
      exact ((GuardedSafePost.query (by simp [fsInjectLong])).bind fun _ _ =>
        GuardedSafePost.pure (P := fun _ => True) trivial).bind fun _ _ =>
        GuardedSafePost.pure ⟨trivial, trivial⟩
  · dsimp only [FSAEAD.pubRedImpl, FSAEAD.injectQuery]
    cases pubOf (i, e) with
    | none => exact guardedSafeS_get_bind fun _ _ => guardedSafeS_pure _ fun _ _ => ⟨trivial, trivial⟩
    | some _ =>
      intro _ _; rw [StateT.run_lift]
      exact ((GuardedSafePost.query (by simpa [fsInjectLong] using ht)).bind fun _ _ =>
        GuardedSafePost.pure (P := fun _ => True) trivial).bind fun _ _ =>
        GuardedSafePost.pure ⟨trivial, trivial⟩

theorem multiEncIdx_guardedSafePost [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (hfit : SignalEncodeFits32 codec)
    (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (N i : ℕ) (a : ADPub) (msg : Plain ℓ) (ha : a.2.shortB = true) (s : HStL(ℓ)) :
    GuardedSafePost otRespShort otDecLong (fun r => r.1.1.1.length + 8 < 2 ^ 32)
      ((multiEncIdxWith (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) 0 N
        (some (otOpsWith (lIdeal C codec ℓ encT))) i a msg).run s) := by
  classical
  have hQu : ∀ u, ¬ otDecLong (AD := ℕ × ADPub) (M := Plain ℓ) (.inl u) := fun _ => by simp [otDecLong]
  have hIdeal : ∀ s' : HStL(ℓ),
      GuardedSafePost otRespShort otDecLong (fun r : Cts × HStL(ℓ) => r.1.1.1.length + 8 < 2 ^ 32)
        ((liftM (lIdeal C codec ℓ encT (i, a)) :
            OracleComp (IndexedOtccaSpec ADPub (Plain ℓ) Cts) Cts) >>= fun x => pure (x, s')) :=
    fun s' => (ProstMsgAeadCorrect.guardedSafePost_liftM_lIdeal hQu C codec hfit ℓ hℓ encT (i, a) ha).bind
      fun _ he => GuardedSafePost.pure he
  unfold multiEncIdxWith; rw [StateT.run_bind]
  refine (GuardedSafePost.of_isQueryBoundP (qb_getH (Q := otDecLong) s)).bind fun _ _ => ?_
  split
  · simp only [sampleH, StateT.run_monadLift]; exact hIdeal _
  · rename_i _ hops; obtain rfl := Option.some.inj hops
    dsimp only [otOpsWith, StateT.run_monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [bind_assoc]
    refine (GuardedSafePost.query (by simp [otDecLong])).bind fun r hr => ?_
    cases r with
    | none => exact hIdeal _
    | some e => rw [pure_bind]; exact GuardedSafePost.pure (hr e rfl)
  · split
    · rw [StateT.run_pure]
      exact GuardedSafePost.pure (ProstMsgAeadCorrect.lAeadK_enc_length_lt C codec hfit ℓ hℓ encT idOf
        (deriveMessageKeys C.F (some a.2.salt) (keyToBytes32 _)) ((i, a.1), a.2) msg ha)
    · simp only [sampleH, StateT.run_monadLift]; exact hIdeal _

theorem multiRedWith_guardedOTDecShort [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (hfit : SignalEncodeFits32 codec)
    (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (maxSkip N : ℕ) (la : Bool)
    (A : FSAEAD.RatchetAdversary (BitVec 256) (BitVec 256) ADPub (Plain ℓ) Cts)
    (hA : FSAEAD.EncADsOk (fun ap : ADPub => ap.2.shortB) A) (hinj : GuardedFSInjectShort A) :
    GuardedOTDecShort (multiSlotOtccaReduction (lIdeal C codec ℓ encT)
      (lAeadR C codec ℓ encT idOf) (lChainPRG C.F) maxSkip N la A) := by
  classical
  have hQu : ∀ u, ¬ otDecLong (AD := ℕ × ADPub) (M := Plain ℓ) (.inl u) := fun _ => by simp [otDecLong]
  unfold GuardedOTDecShort multiSlotOtccaReduction multiRunWith
  refine (GuardedSafePost.liftComp_unif hQu ($ᵗ Bool)).bind fun _ _ =>
    (GuardedSafePost.simulateQ_run (I := fun _ => True) (hinj.and_isQueryBoundP hA) ?_ trivial).bind
      fun _ _ => GuardedSafePost.pure trivial
  intro t ht s _
  have ht1 : ¬ fsInjectLong t := fun h => ht (Or.inl h)
  have ht2 : ¬ FSAEAD.encBadAD (fun ap : ADPub => ap.2.shortB) t = true := fun h => ht (Or.inr h)
  set P := hp N 0 la
  have hSendBody : ∀ (a : ADPub) (msg : Plain ℓ) (ha : a.2.shortB = true) (idx : ℕ) (f : Cts → _ → _)
      (s0 : HStL(ℓ)),
      GuardedSafePost otRespShort otDecLong
        (fun p => (∀ ie : ℕ × Cts, p.1 = some ie → ie.2.1.1.length + 8 < 2 ^ 32) ∧ True)
        ((do
          genUpTo (lChainPRG C.F) P (DG (lChainPRG C.F)) idx
          let e ← multiEncIdxWith (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
            (P.t.getD 0) N (some (otOpsWith (lIdeal C codec ℓ encT))) idx a msg
          modifyH (f e); pure (some (idx, e))).run s0) := fun a msg ha idx f s0 => by
    rw [StateT.run_bind]
    refine (GuardedSafePost.of_isQueryBoundP
      (qb_genUpTo hQu (lChainPRG C.F) P (DG (lChainPRG C.F)) idx s0)).bind fun u1 _ => ?_
    rw [StateT.run_bind]
    refine (multiEncIdx_guardedSafePost C codec hfit ℓ hℓ encT idOf N idx a msg ha u1.2).bind
      fun ec hec => ?_
    rw [StateT.run_bind]
    exact (GuardedSafePost.of_isQueryBoundP (qb_modifyH (Q := otDecLong) _ ec.2)).bind fun _ _ => by
      rw [StateT.run_pure]
      exact GuardedSafePost.pure ⟨by rintro _ h; obtain rfl := Option.some.inj h; exact hec, trivial⟩
  rcases t with u | (((((⟨a, m⟩ | ⟨a, m₀, m₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, i, e⟩)
  · exact (GuardedSafePost.of_isQueryBoundP (qb_sampleH hQu _ s)).mono fun _ _ => ⟨trivial, trivial⟩
  · have ha : a.2.shortB = true := by simpa [FSAEAD.encBadAD] using ht2
    dsimp only [multiImplWith, multiOraclesWith, HAdd.hAdd, Add.add, QueryImpl.add, multiTransmitHWith]
    rw [StateT.run_bind]
    refine (GuardedSafePost.of_isQueryBoundP (qb_getH (Q := otDecLong) s)).bind fun st _ => ?_
    split_ifs
    · rw [StateT.run_pure]; exact GuardedSafePost.pure ⟨by rintro _ ⟨⟩, trivial⟩
    · exact hSendBody a m ha _ _ st.2
  · have ha : a.2.shortB = true := by simpa [FSAEAD.encBadAD] using ht2
    dsimp only [multiImplWith, multiOraclesWith, HAdd.hAdd, Add.add, QueryImpl.add, multiChallengeHWith]
    rw [StateT.run_bind]
    refine (GuardedSafePost.of_isQueryBoundP (qb_getH (Q := otDecLong) s)).bind fun st _ => ?_
    split_ifs
    · rw [StateT.run_pure]; exact GuardedSafePost.pure ⟨by rintro _ ⟨⟩, trivial⟩
    all_goals exact hSendBody a _ ha _ _ st.2
  · exact (GuardedSafePost.of_isQueryBoundP
      (qb_corruptSenderH hQu (lChainPRG C.F) P u s)).mono fun _ _ => ⟨trivial, trivial⟩
  · exact (GuardedSafePost.of_isQueryBoundP
      (qb_corruptReceiverH hQu (lChainPRG C.F) P u s)).mono fun _ _ => ⟨trivial, trivial⟩
  · refine (GuardedSafePost.of_isQueryBoundP ?_).mono fun _ _ => ⟨trivial, trivial⟩
    change IsQueryBoundP ((multiDeliverH (lAeadR C codec ℓ encT idOf) (lChainPRG C.F) maxSkip P N
      (DG (lChainPRG C.F)) (some (otOpsWith (lIdeal C codec ℓ encT))) (a, c)).run s) otDecLong 0
    unfold multiDeliverH
    refine (qb_bind0 (qb_getH (Q := otDecLong)) fun _ => ?_) s
    split_ifs
    · exact fun _ => by simp
    · split
      · exact fun _ => by simp
      · refine qb_bind_r (qb_multiReceiveH_at (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
          (lChainPRG C.F) maxSkip hQu P N rfl (DG (lChainPRG C.F)) _ a c (fun h => nomatch h)) fun r => ?_
        cases r <;> exact qb_bind0 (qb_modifyH (Q := otDecLong) _) fun _ _ => by simp
  · refine (GuardedSafePost.of_isQueryBoundP ?_).mono fun _ _ => ⟨trivial, trivial⟩
    change IsQueryBoundP ((multiInjectH (lAeadR C codec ℓ encT idOf) (lChainPRG C.F) maxSkip P N
      (DG (lChainPRG C.F)) (some (otOpsWith (lIdeal C codec ℓ encT))) (a, (i, e))).run s) otDecLong 0
    unfold multiInjectH
    refine (qb_bind0 (qb_getH (Q := otDecLong)) fun _ => ?_) s
    split_ifs
    · exact fun _ => by simp
    · refine qb_bind_r (qb_multiReceiveH_at (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
        (lChainPRG C.F) maxSkip hQu P N rfl (DG (lChainPRG C.F)) none a (i, e)
        (fun _ _ _ => by simpa [otDecLong, fsInjectLong] using ht1)) fun r => ?_
      rcases r with _ | ⟨_, _⟩
      · exact fun _ => by simp
      · exact qb_bind0 (qb_modifyH (Q := otDecLong) _) fun _ _ => by simp

/-! ## Composed multi-slot and full FS-AEAD bounds -/

theorem multiSaltNF_false_boolDist_multiOtBranch_true [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (hrt : SignalRoundTripShort codec)
    (ℓ : ℕ) (hℓ : ℓ + 16 < rustLenBound) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) {N : ℕ} (hN : N ≤ 2 ^ 32) (B : OTAdv(ℓ))
    (hoff : B.IsQueryBoundP (fun t => multiOffRange N t = true) 0)
    (hcls : OTAllQueriesInOneADClass lCls B) (hshort : OTEncADsOk ShortAD B) :
    𝒟[Prod.fst <$> (simulateQ (slotLift (slotSaltImplNF C codec ℓ encT idOf false)) B).run
        (fun _ => {})].boolDist
      𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) true N B] ≤
    ∑ k ∈ Finset.range N, (lWire C codec ℓ).wireOtccaAdvantage
      (lWireRed C codec ℓ encT idOf 0 (slotWireRed C codec ℓ encT idOf k B)) := by
  rw [← wireHyb_zero C codec ℓ encT idOf B, ← evalDist_wireHyb_self C codec ℓ encT idOf N B hoff]
  refine (Measure.boolDist_le_sum_range (fun k => 𝒟[wireHyb C codec ℓ encT idOf k B]) N).trans
    (Finset.sum_le_sum fun k hk => ?_)
  have hk32 : k < 2 ^ 32 := lt_of_lt_of_le (Finset.mem_range.mp hk) hN
  rw [wireHyb_step_left C codec ℓ encT idOf k B, wireHyb_step_right C codec ℓ encT idOf k B,
    Measure.boolDist_comm, WireHop.wireOtccaAdvantage_eq_boolDist,
    WireHop.evalDist_wireBranch_true_zero,
    ProstWireHop.Helpers.evalDist_wireBranch_false C codec ℓ hℓ encT idOf
      (slotWireRed C codec ℓ encT idOf k B) hinj hdum hrt
      (slotWireRed_adClassConst C codec ℓ encT idOf k B hcls)
      (slotWireRed_badIdx C codec ℓ encT idOf hk32 B)
      (slotWireRed_encADsOk C codec ℓ encT idOf k B hshort)]

theorem multiOtBranch_boolDist_le_short [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (hrt : SignalRoundTripShort codec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) {N qd : ℕ} (hN : N ≤ 2 ^ 32) (B : OTAdv(ℓ))
    (hoff : B.IsQueryBoundP (fun t => multiOffRange N t = true) 0)
    (hqd : MakesAtMostDecQueries B qd) (hcls : OTAllQueriesInOneADClass lCls B)
    (hshort : OTEncADsOk ShortAD B) (hdec : GuardedOTDecShort B) :
    𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) true N B].boolDist
      𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) false N B] ≤
    (∑ k ∈ Finset.range N,
      (2 * (lSaltPRF32 C.F).prfAdvantage
          (lSaltRed C codec ℓ encT idOf (slotSaltRed C codec ℓ encT idOf N k B)) +
        (lWire C codec ℓ).wireOtccaAdvantage
          (lWireRed C codec ℓ encT idOf 0 (slotWireRed C codec ℓ encT idOf k B)))) +
      (qd : ℝ≥0∞) * macForgeryProb C.F := by
  have hℓ_rust : ℓ + 16 < rustLenBound := by unfold rustLenBound; bound_solve
  rw [Measure.boolDist_comm]
  have h2 := SaltHop.multiOtBranch_false_boolDist_multiSalt_false C codec ℓ encT idOf N B hoff
  have h3 := SaltHop.multiSalt_false_boolDist_multiSaltNF_false C codec hfit ℓ hℓ encT idOf B hqd
    hshort hdec
  have h4 := multiSaltNF_false_boolDist_multiOtBranch_true C codec hrt ℓ hℓ_rust encT hinj hdum
    idOf hN B hoff hcls hshort
  refine ((Measure.boolDist_triangle _ _ _).trans (add_le_add h2
    ((Measure.boolDist_triangle _ _ _).trans (add_le_add h3 h4)))).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]; ring

theorem lFS_full_bound_short_proof [DecidableEq Pt] (C : Crypto) (hD : ∀ k x, C.D k (C.E k x) = x)
    (codec : SignalMessageProtoCodec) (hrt : SignalRoundTripShort codec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (maxSkip : ℕ) (hms : maxSkip ≤ 25000)
    (A : FSAEAD.RatchetAdversary (BitVec 256) (BitVec 256) (Header Pt)
      (LibsignalMsgPublicPart × Plain ℓ) Cts) (q qd : ℕ)
    (hq : FSAEAD.MakesAtMostQueries A q) (hqd : FSAEAD.MakesAtMostDecQueries A qd)
    (hq32 : q + 25002 < 2 ^ 32) (heq : FSAEAD.EqualPubChallenges A)
    (hcls : FSAEAD.AllQueriesInOneADClass (fun h : Header Pt => h.1) A)
    (hshort : FSAEAD.EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) A)
    (hinj_short : GuardedFSInjectShort A) :
    let A' := FSAEAD.pubRed (fun c : ℕ × Cts => lPubOf codec c.2) A
    let B (la : Bool) := multiSlotOtccaReduction (lIdeal C codec ℓ encT)
      (lAeadR C codec ℓ encT idOf) (lChainPRG C.F) maxSkip
      (if la then q + (maxSkip + 1) else q) la A'
    FSAEAD.advantage (lFS C codec ℓ encT idOf maxSkip) A ≤
      2 * ∑ j ∈ Finset.range (slotCount maxSkip q),
        ((lChainPRG C.F (slotToHybridHopIndex q j / 2)).prgAdvantage
            (cumulativeChainPrgReduction (lIdeal C codec ℓ encT)
              (lAeadR C codec ℓ encT idOf) (lChainPRG C.F) maxSkip
              (slotToHybridHopIndex q j) A') +
          (2 * (lSaltPRF32 C.F).prfAdvantage
              (lSaltRed C codec ℓ encT idOf
                (slotSaltRed C codec ℓ encT idOf
                  (if isLookaheadHop (slotToHybridHopIndex q j)
                   then q + (maxSkip + 1) else q)
                  (slotToHybridHopIndex q j / 2)
                  (B (isLookaheadHop (slotToHybridHopIndex q j))))) +
            (lWire C codec ℓ).wireOtccaAdvantage
              (lWireRed C codec ℓ encT idOf 0
                (slotWireRed C codec ℓ encT idOf (slotToHybridHopIndex q j / 2)
                  (B (isLookaheadHop (slotToHybridHopIndex q j))))))) +
      4 * ((qd : ℝ≥0∞) * macForgeryProb C.F) := by
  intro A' B
  have hℓ_rust : ℓ + 16 < rustLenBound := by unfold rustLenBound; bound_solve
  obtain ⟨hq', -, hA', hadv⟩ := ProstPubToAD.pubMsg_red_on (lAead C codec ℓ encT idOf) (lPubOf codec)
    LibsignalMsgPublicPart.shortB (ProstMsgAeadCorrect.lPubOf_enc_short_proof C codec hrt ℓ hℓ_rust
      encT idOf) (lChainPRG C.F) maxSkip (fun h : Header Pt => h.1) A q hq heq hcls hshort
  have hthm5 := hadv.trans (theorem5With_on_multi (lAeadR C codec ℓ encT idOf)
    (lChainPRG C.F) maxSkip (fun ap : ADPub => ap.2.shortB)
    (ProstMsgAeadCorrect.lAeadR_correctOn_short_proof C hD codec hrt ℓ hℓ_rust encT idOf)
    (lIdeal C codec ℓ encT) A' q hq' hA')
  set fSW : ℕ → ℝ≥0∞ := fun m =>
    2 * (lSaltPRF32 C.F).prfAdvantage (lSaltRed C codec ℓ encT idOf (slotSaltRed C codec ℓ encT idOf
        (if isLookaheadHop m then q + (maxSkip + 1) else q) (m / 2) (B (isLookaheadHop m)))) +
      (lWire C codec ℓ).wireOtccaAdvantage (lWireRed C codec ℓ encT idOf 0
        (slotWireRed C codec ℓ encT idOf (m / 2) (B (isLookaheadHop m))))
  have hchain : ∀ (la : Bool),
      let N := if la then q + (maxSkip + 1) else q
      𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) true N (B la)].boolDist
        𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) false N (B la)] ≤
      (∑ k ∈ Finset.range N, fSW (if la then 2 * k + 1 else 2 * k)) +
        (qd : ℝ≥0∞) * macForgeryProb C.F := by
    intro la N
    have hN : N ≤ 2 ^ 32 := by cases la <;> dsimp [N] <;> bound_solve
    refine (multiOtBranch_boolDist_le_short C codec hrt hfit ℓ hℓ encT hinj hdum idOf hN (B la)
      (multiRedWith_offRange _ _ _ _ N la A')
      (multiRedWith_makesAtMostDecQueries _ _ _ _ N la A'
        (IndexRestrictions.pubRed_makesAtMostDecQueries _ A hqd))
      (multiRedWith_otADClassConst (fun ap : ADPub => ap.1.1) _ _ _ _ N la A'
        (IndexRestrictions.pubRed_adClassConst (fun h : Header Pt => h.1) _ A hcls))
      (multiRedWith_otEncADsOk (fun ap : ADPub => ap.2.shortB) _ _ _ _ N la A' hA')
      (multiRedWith_guardedOTDecShort C codec hfit ℓ hℓ encT idOf maxSkip N la A' hA'
        (pubRed_guardedFSInjectShort _ A hinj_short))).trans_eq ?_
    refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
    cases la
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [fSW, N]
      rw [show (2 * k) / 2 = k by bound_solve,
        show isLookaheadHop (2 * k) = false by simp [isLookaheadHop]]
    · simp only [↓reduceIte]; dsimp only [fSW, N]
      rw [show (2 * k + 1) / 2 = k by bound_solve,
        show isLookaheadHop (2 * k + 1) = true by simp [isLookaheadHop, Nat.add_mod]]
  have hF := hchain false; have hT := hchain true
  simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
  have hFT : 2 * (𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
          true q (B false)].boolDist
        𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) false q (B false)] +
      𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
          true (q + (maxSkip + 1)) (B true)].boolDist
        𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
          false (q + (maxSkip + 1)) (B true)]) ≤
      2 * (((∑ k ∈ Finset.range q, fSW (2 * k)) + (qd : ℝ≥0∞) * macForgeryProb C.F) +
        ((∑ k ∈ Finset.range (q + (maxSkip + 1)), fSW (2 * k + 1)) +
          (qd : ℝ≥0∞) * macForgeryProb C.F)) := by gcongr
  refine (hthm5.trans (add_le_add le_rfl hFT)).trans (le_of_eq ?_)
  have hring : ∀ x y z : ℝ≥0∞, 2 * ((x + z) + (y + z)) = 2 * (x + y) + 4 * z :=
    fun _ _ _ => by ring
  rw [hring, ← sum_range_hopIdx fSW maxSkip q, ← add_assoc, ← mul_add, ← Finset.sum_add_distrib]

end CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound
