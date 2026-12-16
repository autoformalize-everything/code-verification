/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.HiddenSaltBound -- shake: keep -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedBase -- shake: keep
public import Computational.Proofs.ReductionDsl.Ratchet.LibsignalSim -- shake: keep -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain -- shake: keep
import VCVio.EvalDist.EvalDistEq -- shake: keep
import Computational.Proofs.ReductionDsl.Bridge -- shake: keep
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire -- shake: keep
import Computational.Proofs.ReductionDsl.PubRed -- shake: keep
import Computational.Proofs.ReductionDsl.SM.RedFS -- shake: keep
import Computational.Proofs.GameHop.StateSim -- shake: keep
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv -- shake: keep
import Computational.Proofs.GameHop.CompDedup -- shake: keep
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.ReductionDsl.MacroLift
import ProofLib.Solvers

/-!
# Soundness and Resource Bounds for `simDeliverForgeProg` and `kemFailRedProg`

Proves static query bounds, `GRedBounded` cost bounds, evaluation agreement, and `2 ^ 32`-clamp
equivalence bridges for `simDeliverForgeProg` and `kemFailRedProg`.
-/

public section

namespace CryptoGames.Ratchet.LibsignalSim

set_option exponentiation.threshold 1024

open ReductionDsl OracleSpec OracleComp
open HMAC HKDF CBC LibsignalAead SM SM.Construction CKA LibsignalSession LibsignalInst
open CryptoGames.Ratchet.LibsignalSimC CryptoVerification.LibsignalSession
open Computational.Proofs.GameHop.CompDedup
open CryptoGames.LibsignalSM.Proofs CryptoGames.SM.Construction CryptoVerification.SpqrV1Sync
open CryptoVerification.LibsignalSpqrV1 (MlKem)

/-! ## Query bounds -/

section QueryBounds

theorem makesAtMostQueriesDF_iff_isGameQuery {St Msg Coins C : Type}
    (oa : DeliverForge.AdversaryDF St Msg Coins C) (q : ℕ) :
    DeliverForge.MakesAtMostQueriesDF oa q ↔
      oa.IsQueryBoundP (isGameQuery (G := SM.specDF St Msg Coins C)) q :=
  ⟨Computational.Proofs.GameHop.StateSim.isQueryBoundP_congr_pred (by rintro (_ | _) <;> simp [isGameQuery]),
   Computational.Proofs.GameHop.StateSim.isQueryBoundP_congr_pred (by rintro (_ | _) <;> simp [isGameQuery])⟩

end QueryBounds

/-! ## Evaluation agreement -/

section EvalAgreement

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (toKemCoins : PQC → BitVec 512)

local notation "S" => simSig PQ PQC Pt ℓ
local notation "OFig" => simOpsUnitCost (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins
local notation "SIfaceDF" => simIfaceDF PQ PQC Pt ℓ
local notation "KIface" => kemFailIface PQ PQC Pt ℓ
local notation "F8C" => fig8CTy PQ PQC Pt ℓ
local notation "LP" => LibsignalMsgPublicPart × Plain ℓ
local notation "SC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation "F8G" => GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)
local notation "MGS" => GameState Unit (Plain ℓ) (List (BitVec 8))
local notation "F8Spec" => SM.spec (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)
local notation "F8DFSpec" => SM.specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)
local notation "ADF" => DeliverForge.AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)
local notation "RRS" => FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "RSS" => FSAEAD.RatchetSenderState (BitVec 256)
local notation "F8Scheme" => SMScheme (RootKey × BitVec 256) (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)
local notation "ExprF" => Expr OFig
set_option quotPrecheck false in
local notation "idOfP" => (fun R : Party => if R == Party.A then P.idA else P.idB)
set_option quotPrecheck false in
local notation "lFigP" => lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
set_option quotPrecheck false in
local notation "lFSP" => lFS P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000
local notation "F8Rest" => Ty.prod (lpubPlainTy PQ PQC Pt ℓ) (fig8CTy PQ PQC Pt ℓ)
local notation "KFTrack" => Refinement.KemFailTrackState P.C.F
local notation "Wire" => List (BitVec 8)
local notation "BV256" => BitVec 256
local notation "F8St" => SimFig8St Pt
local notation "F8Ct" => SimFig8C Pt
local notation "SS" => SimState PQ Pt ℓ

attribute [local supp_simp]
  mem_support_bind_iff support_pure support_map Set.mem_singleton_iff Set.mem_image
  StateT.run_pure StateT.run_bind StateT.run_get StateT.run_set
  StateT.run_modify StateT.run_lift StateT.run_map
  bind_assoc pure_bind Prod.mk.injEq

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] theorem expr_snd_eval {O' : Ops S} {Γ} {t₁ t₂ : Ty S}
    (e : Expr O' Γ (.prod t₁ t₂)) (ρ : Env Γ) :
    (Expr.snd e).eval ρ = (e.eval ρ).2 := rfl

@[expose] def keptDec (k : (@keptTy PQ PQC Pt ℓ).denote) : Kept Pt :=
  ⟨k.1, fun t => match k.2.2 t with
    | some v? => v?
    | none => match k.2.1 with | some st => st.vR t | none => none⟩

@[expose] def snapDec (e : (@snapEntryTy PQ PQC Pt ℓ).denote) : Party × ℕ × GhostState PQ :=
  (partyDec e.1, e.2.1, e.2.2)

@[expose] def snapEnc (e : Party × ℕ × GhostState PQ) : (@snapEntryTy PQ PQC Pt ℓ).denote :=
  (partyEnc e.1, e.2.1, e.2.2)

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] theorem snapDec_snapEnc (e : Party × ℕ × GhostState PQ) :
    snapDec (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ) (snapEnc e) = e := by
  rcases e with ⟨Q, ep, g⟩; simp [snapDec, snapEnc]

@[expose] def simParseRecvC (B : ℕ) (qB : Bool) (pq : PQ) (w : Wire) :
    Option (PQ × (ℕ × (PublicKey × (Option Pt × (ℕ × LibsignalCiphertextWithSalt32))))) :=
  let Q := partyDec qB
  if w.length < 9 then none
  else
    let ser := w.take (w.length - 8)
    let tag := bytesToWord64LE (w.drop (w.length - 8))
    match (signalWireCodec P.codec).parse ser with
    | none => none
    | some (h, _) =>
      if !(addressCheckPasses h.addresses (P.expectedAddrs Q)) || P.spqr.recvPanics pq h.pqRatchet then none
      else
        match P.spqr.recv pq h.pqRatchet with
        | .error _ => none
        | .ok (pq', salt) =>
          some (pq', (min (h.counter.toNat + 1) B,
            (h.senderRatchetKey, (decT h.senderRatchetKey,
              (h.counter.toNat + 1, ((ser, tag), effectiveHkdfSalt32 salt))))))

/-- `B`-clamped `SMScheme` wrapper matching `SimOp.fig8SendStep B` and `SimOp.fig8Receive B`. -/
@[expose] def fig8Clamp (B : ℕ)
    (fig : SMScheme (BV256 × BV256) (F8St)
      (LP) (BV256) (F8Ct)) :
    SMScheme (BV256 × BV256) (F8St)
      (LP) (BV256) (F8Ct) :=
  { fig with
    send := fun st m r =>
      let (st', c) := fig.send st m r
      (st', ((min c.1.1 B, c.1.2), c.2))
    receive := fun st c =>
      (fig.receive st c).map fun (st', t, i, pm) => (st', min t B, min i B, pm) }

/-- `B`-clamped `FSAEADScheme` wrapper matching `SimOp.fsReceive B`. -/
@[expose] def fsClampSim (B : ℕ)
    (fs : FSAEADScheme (BV256) (FSAEAD.RatchetSenderState (BV256))
      (FSAEAD.RatchetReceiverState (BV256) (BV256))
      (Header Pt) (LP) (ℕ × LibsignalCiphertextWithSalt32)) :
    FSAEADScheme (BV256) (FSAEAD.RatchetSenderState (BV256))
      (FSAEAD.RatchetReceiverState (BV256) (BV256))
      (Header Pt) (LP) (ℕ × LibsignalCiphertextWithSalt32) :=
  { fs with
    receive := fun v hdr ct =>
      (fs.receive v hdr ct).map fun (v', i, pm) => (v', min i B, pm) }

@[expose] def evalCKClamp (B : ℕ) (sC : SC) (Q : Party)
    (w : Wire) (c c' : F8Ct) :
    Option (Option (ℕ × ℕ × (LP))) :=
  let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
  let fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
  let fs := fsClampSim B (lFS P.C P.codec ℓ encT idOf 25000)
  (predictReceive (fig := fig) (fs := fs) sC Q c c').orElse fun _ =>
    (snapshotMessageKeySeed P sC.snaps Q c.1.1 w).map (simKDecryptFig8 P ℓ B (partyEnc Q) w c')

@[expose] def scPostSendPure (sC : SC)
    (s₁ : GameState Unit (Plain ℓ) (Wire))
    (Q : Party) (m₀ : Plain ℓ) (isChall : Bool) (pq' : PQ)
    (pn5 : BitVec 32) (c : F8Ct) : SC :=
  let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let w := toWire c
  let rec' : Record (Plain ℓ) (Wire) :=
    ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩
  let mir' := s₁.record 3 Q () rec' isChall
  let base' : SS :=
    { sC.base with
      mir := mir'
      pq := Function.update sC.base.pq Q pq'
      pn := Function.update sC.base.pn Q pn5
      honest := (w, c) :: sC.base.honest }
  let sent' := match (sC.kept Q).full with
    | some st =>
      if st.id.sendsIn (st.tcur + 1) then sC.sent
      else match st.vS with
        | some v => (c, v) :: sC.sent
        | none => sC.sent
    | none => sC.sent
  { sC with
    base := base'
    kept := Function.update sC.kept Q (Kept.send (fig := fig) (sC.kept Q))
    sent := sent' }

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem fsClampSim_receive_eq (B : ℕ) (idOf : Party → IdentityKey)
    (v : RRS) (hdr : Header Pt) (ct : ℕ × LibsignalCiphertextWithSalt32) (hi : ct.1 ≤ B) :
    (fsClampSim B (lFS P.C P.codec ℓ encT idOf 25000)).receive v hdr ct =
      (lFS P.C P.codec ℓ encT idOf 25000).receive v hdr ct := by
  dsimp only [fsClampSim, lFS, FSAEAD.fromAEADPRG]; rcases ct with ⟨i, e⟩; dsimp only at hi ⊢
  rcases v.skippedKeys.lookup i with _ | key
  · dsimp only []; split_ifs
    · rfl
    · cases ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).dec
        ((lChainPRG P.C.F (i - 1)).gen (FSAEAD.skipKeys (lChainPRG P.C.F) (i - v.lastIndex - 1) v.chainKey v.lastIndex v.skippedKeys).1).2
        (i, hdr) e <;> simp [Option.map, Nat.min_eq_left hi]
  · dsimp only []
    cases ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).dec key (i, hdr) e <;>
      simp [Option.map, Nat.min_eq_left hi]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem lFS_receive_index_eq (idOf : Party → IdentityKey)
    (v v' : RRS) (hdr : Header Pt) (ct : ℕ × LibsignalCiphertextWithSalt32) (i_out : ℕ) (pm : LP)
    (h : (lFS P.C P.codec ℓ encT idOf 25000).receive v hdr ct = some (v', i_out, pm)) :
    i_out = ct.1 := by
  dsimp only [lFS, FSAEAD.fromAEADPRG] at h; rcases ct with ⟨i, e⟩; dsimp only at h ⊢
  rcases hlk : v.skippedKeys.lookup i with _ | key <;> simp only [hlk] at h
  · split_ifs at h
    cases hdec : ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).dec
        ((lChainPRG P.C.F (i - 1)).gen (FSAEAD.skipKeys (lChainPRG P.C.F) (i - v.lastIndex - 1) v.chainKey v.lastIndex v.skippedKeys).1).2
        (i, hdr) e <;> simp only [hdec, Option.map, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact h.2.1.symm
  · cases hdec : ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).dec key (i, hdr) e <;>
      simp only [hdec, Option.map, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact h.2.1.symm

omit [DecidableEq Pt] [SampleableType PQC] in
theorem lFig8_receive_epoch_index_eq (idOf : Party → IdentityKey)
    (st st' : F8St) (c' : F8Ct) (t_out i_out : ℕ) (pm : LP)
    (h : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive st c' = some (st', t_out, i_out, pm)) :
    t_out = c'.1.1 ∧ i_out = c'.2.1 := by
  dsimp only [lFig8, SM.Construction.scheme, SM.Construction.receive] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i v _
  rcases hfs : (lFS P.C P.codec ℓ encT idOf 25000).receive v c'.1 c'.2 with _ | ⟨v', i', pm'⟩ <;>
    simp only [hfs, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  exact ⟨h.2.1.symm, h.2.2.1.symm.trans (lFS_receive_index_eq P encT idOf v v' c'.1 c'.2 i' pm' hfs)⟩

omit [DecidableEq Pt] [SampleableType PQC] in
theorem fig8Clamp_receive_eq (B : ℕ) (idOf : Party → IdentityKey) (st : F8St) (c' : F8Ct)
    (ht : c'.1.1 ≤ B) (hi : c'.2.1 ≤ B) :
    (fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)).receive st c' =
      (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive st c' := by
  dsimp only [fig8Clamp]
  rcases h : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive st c' with _ | ⟨st', t_out, i_out, pm⟩
  · rfl
  · obtain ⟨rfl, rfl⟩ := lFig8_receive_epoch_index_eq P Dh encPt encT lam idOf st st' c' t_out i_out pm h
    simp [Option.map, Nat.min_eq_left ht, Nat.min_eq_left hi]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem simKDecryptFig8_eq_kDecryptFig8 (B : ℕ) (Q : Party)
    (w : Wire) (c' : F8Ct) (seed : Wire) (ht : c'.1.1 ≤ B) (hi : c'.2.1 ≤ B) :
    simKDecryptFig8 P ℓ B (partyEnc Q) w c' seed = kDecryptFig8 P ℓ Q w c' seed := by
  dsimp only [simKDecryptFig8, kDecryptFig8, decryptWithKnownSeed]; rw [partyDec_partyEnc]
  rcases lPubOf P.codec c'.2.2 with _ | pub; · rfl
  rcases SignalMessage.tryFrom P.codec w with _ | msg; · rfl
  dsimp only [Except.toOption, Option.bind]
  split_ifs <;> try rfl
  all_goals
    cases aesCbcDecrypt P.C.D (deriveMessageKeys P.C.F (some c'.2.2.2) seed).1.1
      (deriveMessageKeys P.C.F (some c'.2.2.2) seed).1.2 msg.ciphertext <;>
    simp [Nat.min_eq_left ht, Nat.min_eq_left hi]

omit [DecidableEq Pt] [SampleableType PQC] in
theorem kept_eval_fig8Clamp_eq (B : ℕ) (idOf : Party → IdentityKey) (k : Kept Pt) (c' : F8Ct)
    (ht : c'.1.1 ≤ B) (hi : c'.2.1 ≤ B) :
    Kept.eval (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam))
      (fs := fsClampSim B (lFS P.C P.codec ℓ encT idOf 25000)) c' k =
    Kept.eval (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
      (fs := lFS P.C P.codec ℓ encT idOf 25000) c' k := by
  unfold Kept.eval; rcases k.full with _ | st <;> dsimp only []
  · congr 1; funext v; rw [fsClampSim_receive_eq P encT B idOf v c'.1 c'.2 hi]
  · rw [fig8Clamp_receive_eq P Dh encPt encT lam B idOf st c' ht hi]

omit [Zero Pt] [SampleableType PQC] in
theorem sentEval_fsClampSim_eq (B : ℕ) (idOf : Party → IdentityKey)
    (sent : List (F8Ct × RSS)) (c c' : F8Ct) (hi : c'.2.1 ≤ B) :
    sentEval (fs := fsClampSim B (lFS P.C P.codec ℓ encT idOf 25000)) sent c c' =
      sentEval (fs := lFS P.C P.codec ℓ encT idOf 25000) sent c c' := by
  unfold sentEval; congr 1; funext e
  rw [fsClampSim_receive_eq P encT B idOf ⟨e.2.chainKey, e.2.lastIndex, []⟩ c'.1 c'.2 hi]

omit [SampleableType PQC] in
theorem evalCKClamp_eq_evalCK (B : ℕ) (sC : SC) (Q : Party) (w : Wire)
    (c c' : F8Ct) (ht : c'.1.1 ≤ B) (hi : c'.2.1 ≤ B) :
    evalCKClamp P Dh encPt encT lam B sC Q w c c' =
      let fig := lFigP
      let fs := lFSP
      predictReceiveWithSnapshots (fig := fig) (fs := fs) P sC Q w c c' := by
  unfold evalCKClamp predictReceiveWithSnapshots predictReceive; dsimp only []
  rw [kept_eval_fig8Clamp_eq P Dh encPt encT lam B _ (sC.kept Q) c' ht hi,
    sentEval_fsClampSim_eq P encT B _ sC.sent c c' hi,
    show simKDecryptFig8 P ℓ B (partyEnc Q) w c' = kDecryptFig8 P ℓ Q w c' from
      funext fun seed => simKDecryptFig8_eq_kDecryptFig8 P B Q w c' seed ht hi]

@[expose] def kemCoinsEnc : Braid.Coins → SimKemCoins
  | .init => .init
  | .seed s => .seed s
  | .both s r => .both s r

@[expose] def kemTrackEnc {F : ShaCompress} (tr : Refinement.KemFailTrackState F) : SimKemFailTrack F :=
  { e := tr.e, auth := tr.auth, c := kemCoinsEnc tr.c, st := tr.st, sentB := tr.sentB, sendCtr := tr.sendCtr, cand := tr.cand }

@[simp]
theorem kemCoinsEnc_nextCoins (F : ShaCompress) (c : Braid.Coins) (st : SimBraidSt F) (tape : Wire) :
    kemCoinsEnc (Braid.nextCoins F c st tape) = simNextKemCoins F (kemCoinsEnc c) st tape := by
  cases c <;> cases st <;> simp only [Braid.nextCoins, simNextKemCoins, kemCoinsEnc] <;> try split_ifs <;> rfl

theorem simEkSideIsA_bne_eq (e : BitVec 64) (Q : Party) :
    (simEkSideIsA e != (Q == .A)) = (Braid.ekSide e != Refinement.kemBraidParty Q) := by
  cases Q <;> by_cases h : e.toNat % 2 = 1 <;>
    simp only [simEkSideIsA, Braid.ekSide, Refinement.kemBraidParty, h, ↓reduceIte] <;> decide

@[simp]
theorem simStepKemFailSend_kemTrackEnc (F : ShaCompress) (K : MlKem)
    (tr : Refinement.KemFailTrackState F) (Q : Party) (r : BitVec 512) :
    simStepKemFailSend F K (kemTrackEnc tr) Q r = kemTrackEnc (Refinement.stepKemFailSend F K tr Q r) := by
  unfold simStepKemFailSend Refinement.stepKemFailSend; dsimp only [kemTrackEnc]
  rcases (tr.st Q).send K (CryptoVerification.LibsignalSpqrV1.coinBytes r) with _ | ⟨_, _⟩ <;>
    simp only [kemCoinsEnc_nextCoins, simEkSideIsA_bne_eq] <;> congr 1 <;>
    rcases tr.cand with _ | _ <;> rcases tr.c with _ | _ | ⟨_, _⟩ <;> rcases tr.st Q <;> rfl

@[simp]
theorem simStepKemFailDeliver_kemTrackEnc (F : ShaCompress) (K : MlKem)
    (tr : Refinement.KemFailTrackState F) (Q : Party) (j : ℕ) :
    simStepKemFailDeliver F K (kemTrackEnc tr) Q j = kemTrackEnc (Refinement.stepKemFailDeliver F K tr Q j) := by
  unfold simStepKemFailDeliver Refinement.stepKemFailDeliver; dsimp only [kemTrackEnc]
  rcases tr.sentB[j]? with _ | ⟨m, _⟩; · rfl
  dsimp only []; rcases (tr.st Q).recv K m with _ | _; · rfl
  dsimp only [Braid.noneMsg]
  by_cases hm : m = { epoch := tr.e + 1#64, payload := .none }
  · rcases tr.c with _ | _ | ⟨_, _⟩ <;>
      simp [hm, kemCoinsEnc, simAuthNext, Braid.authNext, Braid.secOf, Braid.ss0Of, Braid.encOf,
        CryptoVerification.SpqrV1Sync.InSync.hdrOf, simBe64, Braid.be64]
  · simp [hm]

@[expose] def onAcceptPure (qep : ℕ) (Q : Party) (w : Wire) (isDel : Bool)
    (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) (s : SS) :
    Option (RecvResult (Plain ℓ)) × SS :=
  let cs := match ci? with
    | some ci => (s.chains Q).modify ci (·.accept i)
    | none => pushChain (s.chains Q) (GhostChain.accept ⟨some T, t, 0, []⟩ i)
  let s' := { s with chains := Function.update s.chains Q cs, pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A }
  if isDel then
    match s.mir.inTransit Q.other w with
    | none => (none, s)
    | some r => (some (.accepted t i (if s.mir.chall.contains r.pos then none else some m)), { s' with mir := s.mir.accept Q () r.pos })
  else
    if qep + 1 < t then (some .rejected, s)
    else
      let pos : SM.Pos := ⟨Q.other, t, i⟩
      if s.mir.trivial 3 pos then (some (.accepted t i (some m)), { s' with mir := s.mir.accept Q () pos })
      else (some .rejected, { s with mir := { s.mir with win := true } })

@[expose] def onAnswerPure (qep : ℕ) (Q : Party) (w : Wire) (isDel : Bool)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (RecvResult LP)) (s : SS) : Option (RecvResult (Plain ℓ)) × SS :=
  match res with
  | some (.accepted t i pm) => onAcceptPure qep Q w isDel t i ((pm.map (·.2)).getD default) ci? T pq' s
  | _ => (some .rejected, s)

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem onAccept_run_eq_pure (qep : ℕ) (Q : Party) (w : Wire) (isDel : Bool)
    (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) (s : SS) :
    (onAccept qep Q w isDel t i m ci? T pq').run s = pure (onAcceptPure qep Q w isDel t i m ci? T pq' s) := by
  unfold onAccept onAcceptPure; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
  · simp only [↓reduceIte]; rcases s.mir.inTransit Q.other w with _ | _ <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem onAnswer_run_eq_pure (qep : ℕ) (Q : Party) (w : Wire) (isDel : Bool)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) (res : Option (RecvResult LP)) (s : SS) :
    (onAnswer qep Q w isDel ci? T pq' res).run s = pure (onAnswerPure qep Q w isDel ci? T pq' res s) := by
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · rfl
  · rfl
  · exact onAccept_run_eq_pure qep Q w isDel t i ((pm.map (·.2)).getD default) ci? T pq' s

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem onAcceptPure_preserves_inv (qep L m : ℕ) (Q : Party) (w : Wire)
    (isDel : Bool) (t i : ℕ) (msg : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (st : SS) (hInv : SimStateInv L m st) :
    SimStateInv L m (onAcceptPure qep Q w isDel t i msg ci? T pq' st).2 := by
  exact onAccept_preserves_inv qep L m Q w isDel t i msg ci? T pq' st hInv
    (onAcceptPure qep Q w isDel t i msg ci? T pq' st) (by rw [onAccept_run_eq_pure]; simp)

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem onAnswerPure_preserves_inv (qep L m : ℕ) (Q : Party) (w : Wire)
    (isDel : Bool) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (RecvResult LP)) (st : SS) (hInv : SimStateInv L m st) :
    SimStateInv L m (onAnswerPure qep Q w isDel ci? T pq' res st).2 := by
  exact onAnswer_preserves_inv qep L m Q w isDel ci? T pq' res st hInv
    (onAnswerPure qep Q w isDel ci? T pq' res st) (by rw [onAnswer_run_eq_pure]; simp)

/-- List-length bounds on `SC` required for `L`-bounded `simHandleHookC`. -/
structure SimCStateBounded (L : ℕ) (sC : SC) : Prop where
  base : SimStateBounded L sC.base
  sent_le : sC.sent.length ≤ L
  snaps_le : sC.snaps.length ≤ L

/-- Query-budget invariant on `SC` with `m` adversary queries remaining. -/
@[expose] def SimCStateInv (L m : ℕ) (sC : SC) : Prop :=
  SimStateInv L m sC.base ∧ sC.sent.length + m ≤ L ∧ sC.snaps.length + m ≤ L

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimCStateInv.mono {L m₁ m₂ : ℕ} {sC : SC} (hle : m₁ ≤ m₂) (h : SimCStateInv L m₂ sC) :
    SimCStateInv L m₁ sC :=
  ⟨h.1.mono hle, by have := h.2.1; bound_solve, by have := h.2.2; bound_solve⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimCStateInv.toBounded {L m : ℕ} {sC : SC} (h : SimCStateInv L m sC) : SimCStateBounded L sC := by
  rcases h.1.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
  exact ⟨{ trans_le := by have := h.1.1; bound_solve
           chall_le := by have := h.1.2.1; bound_solve
           honest_le := by have := h.1.2.2.1; bound_solve
           comp_u := ⟨U, by bound_solve, hCU, htrU⟩
           chainsA_le := h.1.2.2.2.2.1, chainsB_le := h.1.2.2.2.2.2 },
         by have := h.2.1; bound_solve, by have := h.2.2; bound_solve⟩

/-- Semantic hook callbacks over extra state `Ex` in `OracleComp T`. -/
structure SemHook (PQC Pt : Type) (ℓ : ℕ) {ι : Type} (T : OracleSpec ι) (Ex : Type) where
  sampleBv256 : OracleComp T (BitVec 256)
  samplePqc : OracleComp T PQC
  onSendCoins : Party → PQC → Ex → OracleComp T (Ex × Ex)
  onTr : Party → (LibsignalMsgPublicPart × Plain ℓ) → Option (BitVec 256) → Ex →
    OracleComp T (Option (SimFig8C Pt) × Ex)
  onCh : Party → (LibsignalMsgPublicPart × Plain ℓ) → (LibsignalMsgPublicPart × Plain ℓ) → Option (BitVec 256) → Ex →
    OracleComp T (Option (SimFig8C Pt) × Ex)
  onDl : Party → SimFig8C Pt → Ex →
    OracleComp T (Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) × Ex)
  onIj : Party → SimFig8C Pt → Ex →
    OracleComp T (Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) × Ex)
  onCr : Party → Ex → OracleComp T (Option (SimFig8St Pt) × Ex)
  onProbe : Party → SimFig8C Pt → Ex → OracleComp T Ex
  onDeliverPost : Party → Option ℕ → Option (RecvResult (Plain ℓ)) → Ex → OracleComp T Ex

@[expose] def semDrawSendCoins {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (r : Option PQC) :
    OracleComp T (PQC × Option (BV256)) :=
  match r with
  | none => do
    let rq ← sh.samplePqc
    return (rq, none)
  | some rq => do
    let rc ← sh.sampleBv256
    return (rq, some rc)

@[expose] def semSendHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep : ℕ)
    (sC : SC) (ex : Ex)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    OracleComp T (Option (Wire) × (SC × Ex)) := do
  if sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q) then
    return (none, (sC, ex))
  else
    match sC.base.mir.epMgmt 3 qep Q r.isSome with
    | none => return (none, (sC, ex))
    | some s₁ =>
      if chal.isSome && !(s₁.safeCh 3 Q) then
        return (none, (sC, ex))
      else
        let (rq, rc) ← semDrawSendCoins sh r
        let (exOk, exFail) ← sh.onSendCoins Q rq ex
        let pn := if s₁.epoch Q ≠ sC.base.mir.epoch Q then
          BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
        match mkPub (P := P) sC.base Q rq pn with
        | none => return (none, (sC, exFail))
        | some (pq', pub) =>
          (match chal with
            | none => sh.onTr Q (pub, m₀) rc exOk
            | some m₁ => sh.onCh Q (pub, m₀) (pub, m₁) rc exOk) >>= fun (res, ex₂) =>
          match res with
          | none => pure (none, (sC, exFail))
          | some c =>
            let sC' := scPostSendPure P Dh encPt encT lam sC s₁ Q m₀ chal.isSome pq' pn c
            pure (some (toWire c), (sC', ex₂))

@[expose] def semFwdAnswerHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep : ℕ)
    (sC : SC) (ex : Ex)
    (Q : Party) (w : Wire) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : F8Ct) :
    OracleComp T (Option (RecvResult (Plain ℓ)) × (SC × Ex)) :=
  let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  let inT := sC.base.honest.any fun wc =>
    decide (wc.2 = c') && (sC.base.mir.inTransit Q.other wc.1).isSome
  (if inT then sh.onDl Q c' ex else sh.onIj Q c' ex) >>= fun (res, ex₁) =>
    let sC₂ : SC := match res with
      | some (.accepted _ _ _) =>
        { sC with
          kept := Function.update sC.kept Q (Kept.recv (fig := fig) (fs := fs) c' (sC.kept Q)) }
      | _ => sC
    let (rr, base') := onAnswerPure qep Q w isDel ci? Tpk pq' res sC.base
    pure (rr, ({ sC₂ with base := base' }, ex₁))

@[expose] def semResyncHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep : ℕ)
    (sC : SC) (ex : Ex)
    (Q : Party) (w : Wire) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c : F8Ct)
    (r : Option (ℕ × ℕ × (LP))) :
    OracleComp T (Option (RecvResult (Plain ℓ)) × (SC × Ex)) :=
  let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  match r with
  | none => return (some .rejected, (sC, ex))
  | some (t, i, (_, m')) => do
    let (res, ex₁) ← sh.onDl Q c ex
    match res with
    | some (.accepted _ _ _) =>
      let sC₅ : SC :=
        { sC with
          kept := Function.update sC.kept Q (Kept.recv (fig := fig) (fs := fs) c (sC.kept Q)) }
      let (rr, base') := onAcceptPure qep Q w true t i m' ci? Tpk pq' sC.base
      return (rr, ({ sC₅ with base := base' }, ex₁))
    | _ => return (some .rejected, (sC, ex₁))

@[expose] def semFwdHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (sC : SC) (ex : Ex)
    (Q : Party) (w : Wire) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ)
    (honestC : Option (F8Ct)) (c' : F8Ct) :
    OracleComp T (Option (RecvResult (Plain ℓ)) × (SC × Ex)) :=
  match honestC with
  | none => semFwdAnswerHook P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c'
  | some c =>
    if !(decide (c = c')) && (isDel && !(sC.base.mir.safeInj 3)) then
      match evalCKClamp P Dh encPt encT lam B sC Q w c c' with
      | none => do
        let ex₁ ← sh.onProbe Q c' ex
        return (some .rejected, (sC, ex₁))
      | some r =>
        semResyncHook P Dh encPt encT lam sh qep sC ex Q w ci? Tpk pq' c r
    else
      semFwdAnswerHook P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c'

@[expose] def semFwdEvictHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep : ℕ)
    (sC : SC) (ex : Ex)
    (Q : Party) (w : Wire) (isDel : Bool)
    (Tpk : PublicKey) (pq' : PQ) (c' : F8Ct) :
    OracleComp T (Option (RecvResult (Plain ℓ)) × (SC × Ex)) :=
  if isDel && !(sC.base.mir.safeInj 3) then do
    let ex₁ ← sh.onProbe Q c' ex
    return (some .rejected, (sC, ex₁))
  else
    semFwdAnswerHook P Dh encPt encT lam sh qep sC ex Q w isDel none Tpk pq' c'

@[expose] def semRecvHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (sC : SC) (ex : Ex)
    (Q : Party) (w : Wire) (isDel : Bool) :
    OracleComp T (Option (RecvResult (Plain ℓ)) × (SC × Ex)) := do
  let refuse :=
    sC.base.stopped || sC.base.mir.win ||
      (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
      (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
        !(ratchetKeyAdmissible P.codec decT encT w)))
  if refuse then
    return (none, (sC, ex))
  else
    match simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
    | none => return (some .rejected, (sC, ex))
    | some (pq', (i, (pk, (T?, lct)))) =>
      let honestC := (sC.base.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
      let mkC (t : ℕ) (T : Option Pt) : F8Ct :=
        match honestC with
        | some c => if c.2.2.2 = lct.2.2 then c else ((t, T), lct)
        | none => ((t, T), lct)
      match (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with
      | none =>
        let evicted := (honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true
        let saltEq := (honestC.map fun c => decide (c.2.2.2 = lct.2.2)) == some true
        let amb := inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
        let sCAmb : SC :=
          { sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }
        if evicted && saltEq then
          return (some .rejected, (sC, ex))
        else if T? == some 0 then
          return (some .rejected, (sC, ex))
        else if inReceiveOnlyEpoch sC.base.mir Q || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i) then
          return (some .rejected, (sCAmb, ex))
        else
          match T? with
          | none => return (some .rejected, (sCAmb, ex))
          | some T =>
            if evicted then
              semFwdEvictHook P Dh encPt encT lam sh qep sCAmb ex Q w isDel pk pq'
                ((sC.base.mir.epoch Q + 1, some T), lct)
            else
              semFwdHook P Dh encPt encT lam sh qep B sCAmb ex Q w isDel none pk pq'
                honestC (mkC (sC.base.mir.epoch Q + 1) (some T))
      | some ci =>
        let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
        if g.rejects i then
          return (some .rejected, (sC, ex))
        else
          semFwdHook P Dh encPt encT lam sh qep B sC ex Q w isDel (some ci) pk pq'
            honestC (mkC g.epoch T?)

@[expose] def semCorrHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex)
    (sC : SC) (ex : Ex) (Q : Party) :
    OracleComp T (Option (GhostState PQ) × (SC × Ex)) := do
  if sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
     inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) then
    return (none, (sC, ex))
  else
    let (res, ex₁) ← sh.onCr Q ex
    match res with
    | none => return (none, (sC, ex₁))
    | some fig8st =>
      let chains' : Party → List GhostChain :=
        if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
          match fig8st.γ with
          | .exp x => Function.update sC.base.chains Party.A
              ((sC.base.chains Party.A).map fun g =>
                if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => sC.base.chains
        else sC.base.chains
      let base' : SS :=
        { sC.base with mir := sC.base.mir.afterCorr Q, chains := chains' }
      let ghostOut := toGhost P { sC.base with chains := chains' } Q fig8st
      let sC' : SC :=
        { base := base'
          kept := Function.update sC.kept Q (Kept.ofSt fig8st)
          sent := sC.sent
          snaps := (Q, sC.base.mir.epoch Q, ghostOut) :: sC.snaps }
      return (some ghostOut, (sC', ex₁))

@[expose] def semCorrHookDedup {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex)
    (sC : SC) (ex : Ex) (Q : Party) :
    OracleComp T (Option (GhostState PQ) × (SC × Ex)) := do
  if sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
     inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) then
    return (none, (sC, ex))
  else
    let (res, ex₁) ← sh.onCr Q ex
    match res with
    | none => return (none, (sC, ex₁))
    | some fig8st =>
      let chains' : Party → List GhostChain :=
        if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
          match fig8st.γ with
          | .exp x => Function.update sC.base.chains Party.A
              ((sC.base.chains Party.A).map fun g =>
                if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => sC.base.chains
        else sC.base.chains
      let base' : SS :=
        { sC.base with mir := afterCorrDedup sC.base.mir Q, chains := chains' }
      let ghostOut := toGhost P { sC.base with chains := chains' } Q fig8st
      let sC' : SC :=
        { base := base'
          kept := Function.update sC.kept Q (Kept.ofSt fig8st)
          sent := sC.sent
          snaps := (Q, sC.base.mir.epoch Q, ghostOut) :: sC.snaps }
      return (some ghostOut, (sC', ex₁))

@[expose] def semHandleHook {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (t : (SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire)).Domain)
    (sC : SC) (ex : Ex) :
    OracleComp T
      ((SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire)).Range t ×
        (SC × Ex)) :=
  match t with
  | .inl (.inl (.inl (.inl (Q, m, r)))) =>
    semSendHook P Dh encPt encT lam sh qep sC ex Q m none r
  | .inl (.inl (.inl (.inr (Q, m₀, m₁, r)))) =>
    semSendHook P Dh encPt encT lam sh qep sC ex Q m₀ (some m₁) r
  | .inl (.inl (.inr (Q, w))) => do
    let j? := sC.base.honest.reverse.findIdx? (fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
    let (rr, (sC₁, ex₁)) ← semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w true
    let ex₂ ← sh.onDeliverPost Q j? rr ex₁
    return (rr, (sC₁, ex₂))
  | .inl (.inr (Q, w)) =>
    semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w false
  | .inr Q =>
    semCorrHook P Dh encT sh sC ex Q

@[expose] def semHandleHookDedup {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (t : (SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire)).Domain)
    (sC : SC) (ex : Ex) :
    OracleComp T
      ((SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire)).Range t ×
        (SC × Ex)) :=
  match t with
  | .inl (.inl (.inl (.inl (Q, m, r)))) =>
    semSendHook P Dh encPt encT lam sh qep sC ex Q m none r
  | .inl (.inl (.inl (.inr (Q, m₀, m₁, r)))) =>
    semSendHook P Dh encPt encT lam sh qep sC ex Q m₀ (some m₁) r
  | .inl (.inl (.inr (Q, w))) => do
    let j? := sC.base.honest.reverse.findIdx? (fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
    let (rr, (sC₁, ex₁)) ← semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w true
    let ex₂ ← sh.onDeliverPost Q j? rr ex₁
    return (rr, (sC₁, ex₂))
  | .inl (.inr (Q, w)) =>
    semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w false
  | .inr Q =>
    semCorrHookDedup P Dh encT sh sC ex Q

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem epMgmt_bounds {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ) (Q : Party) (bad : Bool)
    (h : s.epMgmt Δ qep Q bad = some s₁) :
    (∀ R : Party, s₁.epoch R ≤ s.epoch R + 1) ∧ s₁.trans = s.trans ∧ s₁.chall = s.chall ∧ s₁.comp = s.comp := by
  unfold GameState.epMgmt at h; split_ifs at h <;> injection h with h <;> subst h
  · exact ⟨fun R => by by_cases hR : R = Q <;> simp [hR, GameState.leak], rfl, rfl, rfl⟩
  · exact ⟨fun R => by by_cases hR : R = Q <;> simp [hR], rfl, rfl, rfl⟩
  · exact ⟨fun _ => Nat.le_add_right _ 1, rfl, rfl, rfl⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem scPostSendPure_preserves_inv {L m : ℕ} {sC : SC} {s₁ : MGS} {Q : Party} {qep : ℕ} {hasCoins : Bool}
    (hep : sC.base.mir.epMgmt 3 qep Q hasCoins = some s₁)
    (m₀ : Plain ℓ) (isChall : Bool) (pq' : PQ) (pn : BitVec 32) (c : F8Ct)
    (hInv : SimCStateInv L (m + 1) sC) :
    SimCStateInv L m (scPostSendPure P Dh encPt encT lam sC s₁ Q m₀ isChall pq' pn c) := by
  have hInv0 := hInv.mono (Nat.le_succ m)
  obtain ⟨_, htr, hch, hcp⟩ := epMgmt_bounds sC.base.mir s₁ 3 qep Q hasCoins hep
  refine ⟨⟨?_, ?_, ?_, ?_, hInv0.1.2.2.2.2.1, hInv0.1.2.2.2.2.2⟩, ?_, hInv0.2.2⟩
  · simp only [scPostSendPure, GameState.record, List.length_cons, htr]; have := hInv.1.1; bound_solve
  · simp only [scPostSendPure, GameState.record, hch]
    cases isChall <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> (have := hInv.1.2.1; bound_solve)
  · simp only [scPostSendPure, List.length_cons]; have := hInv.1.2.2.1; bound_solve
  · rcases hInv.1.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
    refine ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩ :: U, by simp only [List.length_cons]; bound_solve, ?_, ?_⟩
    · simp only [scPostSendPure, GameState.record, hcp]
      cases s₁.safeCh 3 Q <;> [exact countLe_cons_cons _ hCU; exact countLe_cons_right _ hCU]
    · intro r' hr'; simp only [scPostSendPure, GameState.record, htr, List.mem_cons] at hr'
      rcases hr' with rfl | hr' <;> [simp; exact List.mem_cons_of_mem _ (htrU r' hr')]
  · dsimp only [scPostSendPure]
    rcases (sC.kept Q).full with _ | st
    · exact hInv0.2.1
    · dsimp only []; split_ifs
      · exact hInv0.2.1
      · rcases st.vS with _ | _
        · exact hInv0.2.1
        · simp only [List.length_cons]; have := hInv.2.1; bound_solve

private abbrev ambOf (sC : SC) (Q : Party) : SC :=
  { sC with base := if inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
      then { sC.base with amb := sC.base.amb + 1 } else sC.base }

section SCInvPres
variable {ι : Type} {T : OracleSpec ι} {Ex : Type} (sh : SemHook PQC Pt ℓ T Ex)

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem semSendHook_support_elim (qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    {R : Option (Wire) × SC × Ex → Prop}
    (hNoop : R (none, sC₀, ex₀))
    (hFail : ∀ (s₁ : MGS) (rq : PQC) (_ : Option (BV256)) (exOk exFail : Ex),
      sC₀.base.mir.epMgmt 3 qep Q r.isSome = some s₁ →
      (exOk, exFail) ∈ support (sh.onSendCoins Q rq ex₀) → R (none, sC₀, exFail))
    (hOk : ∀ (s₁ : MGS) (rq : PQC) (rc : Option (BV256))
      (exOk exFail : Ex) (pq' : PQ) (pub : LibsignalMsgPublicPart) (c : F8Ct) (ex₂ : Ex),
      sC₀.base.mir.epMgmt 3 qep Q r.isSome = some s₁ →
      (exOk, exFail) ∈ support (sh.onSendCoins Q rq ex₀) →
      (some c, ex₂) ∈ support (match chal with
        | none => sh.onTr Q (pub, m₀) rc exOk | some m₁ => sh.onCh Q (pub, m₀) (pub, m₁) rc exOk) →
      let pn := if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q
      R (some (toWire c), scPostSendPure P Dh encPt encT lam sC₀ s₁ Q m₀ chal.isSome pq' pn c, ex₂)) :
    ∀ x ∈ support (semSendHook P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r), R x := by
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semSendHook at hx
  by_cases href : (sC₀.base.stopped || sC₀.base.mir.win || !(noBobSendInEpoch0 sC₀.base.mir Q)) = true
  · supp_norm [href]; exact hNoop
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
    rcases hep : sC₀.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁ <;> simp only [hep] at hx
    · supp_norm; exact hNoop
    · by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · supp_norm [hch]; exact hNoop
      · simp only [hch, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hx
        obtain ⟨⟨rq, rc⟩, -, ⟨exOk, exFail⟩, hsc, hx⟩ := hx
        rcases hpub : mkPub P sC₀.base Q rq
          (if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q) with _ | ⟨pq', pub⟩ <;>
          simp only [hpub] at hx
        · supp_norm; exact hFail s₁ rq rc exOk _ hep hsc
        · rw [mem_support_bind_iff] at hx; obtain ⟨⟨res, ex₂⟩, hq, hx⟩ := hx
          rcases res with _ | c <;> supp_norm
          · exact hFail s₁ rq rc exOk _ hep hsc
          · exact hOk s₁ rq rc exOk exFail pq' pub c _ hep hsc hq

omit [DecidableEq Pt] [SampleableType PQC] in
theorem semSendHook_preserves_sC_inv (L m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) (hInv : SimCStateInv L (m + 1) sC₀) :
    ∀ x ∈ support (semSendHook P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r), SimCStateInv L m x.2.1 :=
  semSendHook_support_elim P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r
    (hInv.mono (Nat.le_succ m)) (fun _ _ _ _ _ _ _ => hInv.mono (Nat.le_succ m))
    (fun _ _ _ _ _ pq' _ c _ hep _ _ => scPostSendPure_preserves_inv P Dh encPt encT lam hep m₀ chal.isSome pq' _ c hInv)

omit [SampleableType PQC] in
private theorem semFwdAnswerHook_preserves_sC_inv (L m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c' : F8Ct)
    (hInv : SimCStateInv L m sC₀) :
    ∀ x ∈ support (semFwdAnswerHook P Dh encPt encT lam sh qep sC₀ ex₀ Q w isDel ci? Tpk pq' c'), SimCStateInv L m x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semFwdAnswerHook at hx
  rw [mem_support_bind_iff] at hx; obtain ⟨⟨res, _⟩, -, hx⟩ := hx; supp_norm
  refine ⟨onAnswerPure_preserves_inv qep L m Q w isDel ci? Tpk pq' res sC₀.base hInv.1, ?_, ?_⟩ <;>
    (rcases res with _ | (_ | _) <;> first | exact hInv.2.1 | exact hInv.2.2)

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem semResyncHook_preserves_sC_inv (L m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (c : F8Ct) (r : Option (ℕ × ℕ × LP)) (hInv : SimCStateInv L m sC₀) :
    ∀ x ∈ support (semResyncHook P Dh encPt encT lam sh qep sC₀ ex₀ Q w ci? Tpk pq' c r), SimCStateInv L m x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semResyncHook at hx
  rcases r with _ | ⟨t, i, _, m'⟩; · supp_norm; exact hInv
  rw [mem_support_bind_iff] at hx; obtain ⟨⟨res, _⟩, -, hx⟩ := hx
  rcases res with _ | (_ | ⟨_, _, _⟩) <;> supp_norm
  · exact hInv
  · exact hInv
  · exact ⟨onAcceptPure_preserves_inv qep L m Q w true t i m' ci? Tpk pq' sC₀.base hInv.1, hInv.2.1, hInv.2.2⟩

omit [SampleableType PQC] in
private theorem semFwdHook_preserves_sC_inv (L m qep B : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (honestC : Option (F8Ct)) (c' : F8Ct) (hInv : SimCStateInv L m sC₀) :
    ∀ x ∈ support (semFwdHook P Dh encPt encT lam sh qep B sC₀ ex₀ Q w isDel ci? Tpk pq' honestC c'), SimCStateInv L m x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semFwdHook at hx
  rcases honestC with _ | c
  · exact semFwdAnswerHook_preserves_sC_inv P Dh encPt encT lam sh L m qep sC₀ ex₀ Q w isDel ci? Tpk pq' c' hInv _ hx
  · dsimp only [] at hx; split_ifs at hx
    · rcases hev : evalCKClamp P Dh encPt encT lam B sC₀ Q w c c' with _ | r <;> simp only [hev] at hx
      · supp_norm; exact hInv
      · exact semResyncHook_preserves_sC_inv P Dh encPt encT lam sh L m qep sC₀ ex₀ Q w ci? Tpk pq' c r hInv _ hx
    · exact semFwdAnswerHook_preserves_sC_inv P Dh encPt encT lam sh L m qep sC₀ ex₀ Q w isDel ci? Tpk pq' c' hInv _ hx

omit [SampleableType PQC] in
private theorem semRecvHook_support_elim (qep B : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (isDel : Bool) {R : Option (RecvResult (Plain ℓ)) × SC × Ex → Prop}
    (hPure : ∀ a, R (a, sC₀, ex₀)) (hPureAmb : ∀ a, R (a, ambOf sC₀ Q, ex₀))
    (hEvict : ∀ pq' i pk T lct,
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC₀.base.pq Q) w = some (pq', i, pk, some T, lct) →
      ∀ x ∈ support (semFwdEvictHook P Dh encPt encT lam sh qep (ambOf sC₀ Q) ex₀ Q w isDel pk pq'
        ((sC₀.base.mir.epoch Q + 1, some T), lct)), R x)
    (hFwdNew : ∀ pq' i pk T lct,
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC₀.base.pq Q) w = some (pq', i, pk, some T, lct) →
      let honestC := (sC₀.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
      let c' := match honestC with
        | some c => if c.2.2.2 = lct.2.2 then c else ((sC₀.base.mir.epoch Q + 1, some T), lct)
        | none => ((sC₀.base.mir.epoch Q + 1, some T), lct)
      ∀ x ∈ support (semFwdHook P Dh encPt encT lam sh qep B (ambOf sC₀ Q) ex₀ Q w isDel none pk pq' honestC c'), R x)
    (hFwdSame : ∀ pq' i pk T? lct ci,
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC₀.base.pq Q) w = some (pq', i, pk, T?, lct) →
      let honestC := (sC₀.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
      let c' := match honestC with
        | some c => if c.2.2.2 = lct.2.2 then c else ((((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch, T?), lct)
        | none => ((((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch, T?), lct)
      ∀ x ∈ support (semFwdHook P Dh encPt encT lam sh qep B sC₀ ex₀ Q w isDel (some ci) pk pq' honestC c'), R x) :
    ∀ x ∈ support (semRecvHook P Dh encPt encT decT lam sh qep B sC₀ ex₀ Q w isDel), R x := by
  rintro ⟨a, sC₁, ex₁⟩ hx; unfold semRecvHook at hx
  by_cases href : (sC₀.base.stopped || sC₀.base.mir.win || (isDel && (sC₀.base.mir.inTransit Q.other w).isNone) ||
      (!isDel && ((sC₀.base.mir.inTransit Q.other w).isSome || !(sC₀.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w)))) = true
  · supp_norm [href]; exact hPure _
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
    rcases hparse : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC₀.base.pq Q) w with _ | ⟨pq', i, pk, T?, lct⟩ <;> simp only [hparse] at hx
    · supp_norm; exact hPure _
    · rcases hidx : (sC₀.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;> simp only [hidx] at hx
      · set hC := (sC₀.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
        by_cases hc1 : ((hC.map fun c => decide (c.1.1 ≠ sC₀.base.mir.epoch Q + 1)) == some true &&
            (hC.map fun c => decide (c.2.2.2 = lct.2.2)) == some true) = true
        · supp_norm [hc1]; exact hPure _
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases hz : (T? == some 0) = true; · supp_norm [hz]; exact hPure _
          simp only [hz, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases hc2 : (inReceiveOnlyEpoch sC₀.base.mir Q || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true
          · simp only [hc2, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; cases hx; exact hPureAmb _
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hx
            rcases hT : T? with _ | T <;> simp only [hT] at hx
            · rw [support_pure, Set.mem_singleton_iff] at hx; cases hx; exact hPureAmb _
            · subst hT
              by_cases hev_b : ((hC.map fun c => decide (c.1.1 ≠ sC₀.base.mir.epoch Q + 1)) == some true) = true
              · simp only [hev_b, ↓reduceIte] at hx; exact hEvict pq' i pk T lct hparse _ hx
              · simp only [hev_b, Bool.false_eq_true, ↓reduceIte] at hx; exact hFwdNew pq' i pk T lct hparse _ hx
      · by_cases hrej : ((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = true
        · supp_norm [hrej]; exact hPure _
        · simp only [hrej, Bool.false_eq_true, ↓reduceIte] at hx; exact hFwdSame pq' i pk T? lct ci hparse _ hx

omit [SampleableType PQC] in
private theorem semRecvHook_preserves_sC_inv (L m qep B : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (isDel : Bool) (hInv : SimCStateInv L m sC₀) :
    ∀ x ∈ support (semRecvHook P Dh encPt encT decT lam sh qep B sC₀ ex₀ Q w isDel), SimCStateInv L m x.2.1 := by
  have hInvAmb : SimCStateInv L m (ambOf sC₀ Q) := ⟨by dsimp [ambOf]; split_ifs <;> exact hInv.1, hInv.2.1, hInv.2.2⟩
  exact semRecvHook_support_elim P Dh encPt encT decT lam sh qep B sC₀ ex₀ Q w isDel (fun _ => hInv) (fun _ => hInvAmb)
    (fun pq' _ pk _ _ _ ⟨_, _, _⟩ hx => by
      unfold semFwdEvictHook at hx; split_ifs at hx
      · supp_norm; exact hInvAmb
      · exact semFwdAnswerHook_preserves_sC_inv P Dh encPt encT lam sh L m qep _ ex₀ Q w isDel none pk pq' _ hInvAmb _ hx)
    (fun _ _ _ _ _ _ => semFwdHook_preserves_sC_inv P Dh encPt encT lam sh L m qep B _ ex₀ Q w isDel none _ _ _ _ hInvAmb)
    (fun _ _ _ _ _ ci _ => semFwdHook_preserves_sC_inv P Dh encPt encT lam sh L m qep B sC₀ ex₀ Q w isDel (some ci) _ _ _ _ hInv)

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem semCorrHookDedup_preserves_sC_inv (L m : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party) (hInv : SimCStateInv L (m + 1) sC₀) :
    ∀ x ∈ support (semCorrHookDedup P Dh encT sh sC₀ ex₀ Q), SimCStateInv L m x.2.1 := by
  have hInv0 := hInv.mono (Nat.le_succ m)
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semCorrHookDedup at hx
  by_cases href : (sC₀.base.stopped || sC₀.base.mir.win || !(sC₀.base.mir.corrAllowed Q) ||
      inReceiveOnlyEpoch sC₀.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC₀.base.mir Q)) = true
  · supp_norm [href]; exact hInv0
  · simp only [href, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hx
    obtain ⟨⟨res, _⟩, -, hx⟩ := hx
    rcases res with _ | fig8st; · supp_norm; exact hInv0
    rw [support_pure, Set.mem_singleton_iff] at hx; cases hx
    have hch : ∀ R, ((if Q == Party.B && sC₀.base.mir.epoch Party.B == 0 then
        match fig8st.γ with
        | .exp x => Function.update sC₀.base.chains Party.A
            ((sC₀.base.chains Party.A).map fun g => if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => sC₀.base.chains
      else sC₀.base.chains) R).length ≤ 5 := fun R => by
      have hR : (sC₀.base.chains R).length ≤ 5 := by cases R <;> [exact hInv0.1.2.2.2.2.1; exact hInv0.1.2.2.2.2.2]
      split_ifs
      · rcases fig8st.γ with _ | x <;> [exact hR; (cases R <;> simp [Function.update, hInv0.1.2.2.2.2.1, hInv0.1.2.2.2.2.2])]
      · exact hR
    refine ⟨⟨hInv0.1.1, hInv0.1.2.1, hInv0.1.2.2.1, ?_, hch .A, hch .B⟩, hInv0.2.1, by simp only [List.length_cons]; have := hInv.2.2; bound_solve⟩
    rcases hInv0.1.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
    refine ⟨U, hUlen, countLe_dedupPrepend hCU fun x hx => ?_, htrU⟩
    rcases List.mem_map.mp hx with ⟨r', hr', rfl⟩; exact htrU r' (List.mem_of_mem_filter hr')

omit [SampleableType PQC] in
theorem semHandleHookDedup_preserves_sC_inv (L m qep B : ℕ)
    (t : (SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire)).Domain) (sC₀ : SC) (ex₀ : Ex)
    (hInv : SimCStateInv L (m + 1) sC₀) :
    ∀ x ∈ support (semHandleHookDedup P Dh encPt encT decT lam sh qep B t sC₀ ex₀), SimCStateInv L m x.2.1 := by
  have hInv0 := hInv.mono (Nat.le_succ m)
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact semSendHook_preserves_sC_inv P Dh encPt encT lam sh L m qep sC₀ ex₀ Q m₀ none r hInv
  · exact semSendHook_preserves_sC_inv P Dh encPt encT lam sh L m qep sC₀ ex₀ Q m₀ (some m₁) r hInv
  · rintro ⟨_, sC₁, ex₁⟩ hx; unfold semHandleHookDedup at hx; supp_norm
    exact semRecvHook_preserves_sC_inv P Dh encPt encT decT lam sh L m qep B sC₀ ex₀ Q w true hInv0 _ ‹_›
  · exact semRecvHook_preserves_sC_inv P Dh encPt encT decT lam sh L m qep B sC₀ ex₀ Q w false hInv0
  · exact semCorrHookDedup_preserves_sC_inv P Dh encT sh L m sC₀ ex₀ Q hInv

end SCInvPres

/-- Invariant preservation conditions on a `SemHook` for `L`-bounded execution. -/
structure SemHookInv {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (ExBound : ℕ → Ex → Prop) (ExInv : ℕ → ℕ → Ex → Prop) (L : ℕ) (sh : SemHook PQC Pt ℓ T Ex) : Prop where
  mono : ∀ {m₁ m₂ ex}, m₁ ≤ m₂ → ExInv L m₂ ex → ExInv L m₁ ex
  toBound : ∀ {m ex}, ExInv L m ex → ExBound L ex
  onSendCoins_inv : ∀ {m Q rq ex}, ExInv L m ex → ∀ y ∈ support (sh.onSendCoins Q rq ex), ExInv L m y.1 ∧ ExInv L m y.2
  onTr_inv : ∀ {m Q msg rc ex}, ExInv L (m + 1) ex → ∀ y ∈ support (sh.onTr Q msg rc ex), ExInv L m y.2
  onCh_inv : ∀ {m Q m₀ m₁ rc ex}, ExInv L (m + 1) ex → ∀ y ∈ support (sh.onCh Q m₀ m₁ rc ex), ExInv L m y.2
  onDl_inv : ∀ {m Q c ex}, ExInv L m ex → ∀ y ∈ support (sh.onDl Q c ex), ExInv L m y.2
  onIj_inv : ∀ {m Q c ex}, ExInv L m ex → ∀ y ∈ support (sh.onIj Q c ex), ExInv L m y.2
  onCr_inv : ∀ {m Q ex}, ExInv L (m + 1) ex → ∀ y ∈ support (sh.onCr Q ex), ExInv L m y.2
  onProbe_inv : ∀ {m Q c' ex}, ExInv L m ex → ∀ ex' ∈ support (sh.onProbe Q c' ex), ExInv L m ex'
  onDeliverPost_inv : ∀ {m Q j? rr ex}, ExInv L m ex → ∀ ex' ∈ support (sh.onDeliverPost Q j? rr ex), ExInv L m ex'

omit [DecidableEq Pt] [SampleableType PQC] in
theorem semSendHook_preserves_ex_inv {ι : Type} {T : OracleSpec ι} {Ex : Type}
    {ExBound : ℕ → Ex → Prop} {ExInv : ℕ → ℕ → Ex → Prop} {L : ℕ}
    {sh : SemHook PQC Pt ℓ T Ex} (h_inv : SemHookInv ExBound ExInv L sh)
    (m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (hEx : ExInv L (m + 1) ex₀) :
    ∀ x ∈ support (semSendHook P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r), ExInv L m x.2.2 :=
  semSendHook_support_elim P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r
    (h_inv.mono (Nat.le_succ m) hEx)
    (fun _ _ _ _ _ _ hsc => h_inv.mono (Nat.le_succ m) (h_inv.onSendCoins_inv hEx _ hsc).2)
    (fun _ _ _ exOk _ _ _ c ex₂ _ hsc hq => by
      have hOk := (h_inv.onSendCoins_inv hEx _ hsc).1
      rcases chal with _ | _ <;> [exact h_inv.onTr_inv hOk (some c, ex₂) hq; exact h_inv.onCh_inv hOk (some c, ex₂) hq])

@[expose] def deliverForgeSemHook : SemHook PQC Pt ℓ (unifSpec + F8DFSpec) (List (F8Ct)) where
  sampleBv256 := liftM ($ᵗ (BV256) : ProbComp (BV256))
  samplePqc := liftM ($ᵗ PQC : ProbComp PQC)
  onSendCoins _ _ ex := pure (ex, ex)
  onTr Q m rc ex := do
    let res ← DeliverForge.transmitQueryDF (St := F8St) (Msg := LP) (Coins := BV256) (C := F8Ct) Q m rc
    return (res, match res with | none => ex | some c => c :: ex)
  onCh Q m₀ m₁ rc ex := do
    let res ← DeliverForge.challQueryDF (St := F8St) (Msg := LP) (Coins := BV256) (C := F8Ct) Q m₀ m₁ rc
    return (res, match res with | none => ex | some c => c :: ex)
  onDl Q c ex := do
    let res ← DeliverForge.deliverQueryDF (St := F8St) (Msg := LP) (Coins := BV256) (C := F8Ct) Q c
    return (res, ex)
  onIj Q c ex := do
    let res ← DeliverForge.injectQueryDF (St := F8St) (Msg := LP) (Coins := BV256) (C := F8Ct) Q c
    return (res, ex)
  onCr Q ex := do
    let res ← DeliverForge.corrQueryDF (St := F8St) (Msg := LP) (Coins := BV256) (C := F8Ct) Q
    return (res, ex)
  onProbe Q c' ex :=
    match ex.find? (fun c => Refinement.sameWireFig8 c c') with
    | none => pure ex
    | some c => do
      let _ ← DeliverForge.deliverForgeQuery (St := F8St) (Msg := LP) (Coins := BV256) (C := F8Ct) Q c c'
      return ex
  onDeliverPost _ _ _ ex := pure ex

local notation "DFHook" => deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)

omit [Zero Pt] in
theorem deliverForgeSemHookInv (L : ℕ) :
    SemHookInv (PQC := PQC) (Pt := Pt) (ℓ := ℓ) (fun L (ex : List (F8Ct)) => ex.length ≤ L)
      (fun L m (ex : List (F8Ct)) => ex.length + m ≤ L) L DFHook where
  mono hle h := by bound_solve
  toBound h := by bound_solve
  onSendCoins_inv hEx _ hy := by supp_norm [deliverForgeSemHook]; exact ⟨hEx, hEx⟩
  onTr_inv hEx _ hy := by
    rw [deliverForgeSemHook, mem_support_bind_iff] at hy; obtain ⟨res, -, hy⟩ := hy
    rcases res with _ | _ <;> (supp_norm; bound_solve)
  onCh_inv hEx _ hy := by
    rw [deliverForgeSemHook, mem_support_bind_iff] at hy; obtain ⟨res, -, hy⟩ := hy
    rcases res with _ | _ <;> (supp_norm; bound_solve)
  onDl_inv hEx _ hy := by supp_norm [deliverForgeSemHook]; exact hEx
  onIj_inv hEx _ hy := by supp_norm [deliverForgeSemHook]; exact hEx
  onCr_inv hEx _ hy := by supp_norm [deliverForgeSemHook]; bound_solve
  onProbe_inv {m Q c' ex} hEx _ hy := by
    unfold deliverForgeSemHook at hy
    rcases hfind : ex.find? (fun c => Refinement.sameWireFig8 c c') with _ | _ <;>
      (simp only [hfind] at hy; supp_norm; exact hEx)
  onDeliverPost_inv hEx _ hy := by supp_norm [deliverForgeSemHook]; exact hEx

@[expose] def simStateCCanon (sC : SC) :
    SC :=
  { sC with base := simStateCanon sC.base }

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem simStateCCanon_idem (sC : SC) :
    simStateCCanon (simStateCCanon sC) = simStateCCanon sC := by
  simp [simStateCCanon, simStateCanon_idem]

@[expose] def simDeliverForgeOracle (qep B : ℕ) :
    QueryImpl (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire))
      (StateT (SC × List (F8Ct))
        (DeliverForge.AdversaryCompDF
          (F8St) (LP) (BV256) (F8Ct)))
  | .inl n =>
    StateT.lift
      (query (spec := unifSpec +
        F8DFSpec) (.inl n))
  | .inr t => StateT.mk fun ⟨sC, ex⟩ =>
    semHandleHook P Dh encPt encT decT lam deliverForgeSemHook qep B t sC ex

@[expose] def simDeliverForgeOracleDedup (qep B : ℕ) :
    QueryImpl (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire))
      (StateT (SC × List (F8Ct))
        (DeliverForge.AdversaryCompDF
          (F8St) (LP) (BV256) (F8Ct)))
  | .inl n =>
    StateT.lift
      (query (spec := unifSpec +
        F8DFSpec) (.inl n))
  | .inr t => StateT.mk fun ⟨sC, ex⟩ =>
    semHandleHookDedup P Dh encPt encT decT lam deliverForgeSemHook qep B t sC ex

/-- `B`-clamped semantic counterpart of `simDeliverForge` matching `simDeliverForgeProg`. -/
@[expose] def simDeliverForgeClamp (qep B : ℕ)
    (A : SM.Adversary (GhostState PQ) (Plain ℓ) PQC (Wire)) :
    DeliverForge.AdversaryCompDF
      (F8St) (LP) (BV256) (F8Ct) Bool := do
  let pqrKey ← (liftM ($ᵗ (BV256) : ProbComp (BV256)) :
    DeliverForge.AdversaryCompDF
      (F8St) (LP) (BV256) (F8Ct) (BV256))
  let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
  (simulateQ (simDeliverForgeOracle P Dh encPt encT decT lam qep B) A).run' (sC₀, [])

abbrev KemExtraRaw (PQ PQC Pt : Type) [Zero Pt] (ℓ : ℕ) : Type :=
  (@kemExtraTy PQ PQC Pt ℓ).denote

@[expose] def kemFailSemHook (L qep B : ℕ) :
    SemHook PQC Pt ℓ unifSpec (KemExtraRaw PQ PQC Pt ℓ) where
  sampleBv256 := ($ᵗ (BV256) : ProbComp (BV256))
  samplePqc := ($ᵗ PQC : ProbComp PQC)
  onSendCoins Q rq ex :=
    ((kemFailHookC (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B).onSendCoins
      (Γ := [.prod .bool (.prod (.base .pqc) (@kemExtraTy PQ PQC Pt ℓ))])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))).eval
      (Env.cons (partyEnc Q, rq, ex) Env.nil)
  onTr Q m rc ex :=
    ((kemFailHookC (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B).onTr
      (Γ := [.prod (.prod .bool (.prod (lpubPlainTy PQ PQC Pt ℓ) (.opt (.base .bv256))))
        (@kemExtraTy PQ PQC Pt ℓ)])
      (.fst .v0) (.snd .v0)).eval
      (Env.cons ((partyEnc Q, m, rc), ex) Env.nil)
  onCh Q m₀ m₁ rc ex :=
    ((kemFailHookC (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B).onCh
      (Γ := [.prod (.prod .bool (.prod (lpubPlainTy PQ PQC Pt ℓ)
        (.prod (lpubPlainTy PQ PQC Pt ℓ) (.opt (.base .bv256)))))
        (@kemExtraTy PQ PQC Pt ℓ)])
      (.fst .v0) (.snd .v0)).eval
      (Env.cons ((partyEnc Q, m₀, m₁, rc), ex) Env.nil)
  onDl Q c ex :=
    Prod.map (Option.map SM.smRrDec) id <$>
      ((kemFailHookC (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B).onDl
        (Γ := [.prod (.prod .bool (F8C)) (@kemExtraTy PQ PQC Pt ℓ)])
        (.fst .v0) (.snd .v0)).eval
        (Env.cons ((partyEnc Q, c), ex) Env.nil)
  onIj Q c ex :=
    Prod.map (Option.map SM.smRrDec) id <$>
      ((kemFailHookC (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B).onIj
        (Γ := [.prod (.prod .bool (F8C)) (@kemExtraTy PQ PQC Pt ℓ)])
        (.fst .v0) (.snd .v0)).eval
        (Env.cons ((partyEnc Q, c), ex) Env.nil)
  onCr Q ex :=
    ((kemFailHookC (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B).onCr
      (Γ := [.prod .bool (@kemExtraTy PQ PQC Pt ℓ)])
      (.fst .v0) (.snd .v0)).eval
      (Env.cons (partyEnc Q, ex) Env.nil)
  onProbe _ _ ex := pure ex
  onDeliverPost Q j? res ex :=
    ((kemFailHookC (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B).onDeliverPost
      (Γ := [.prod .bool (.prod (.opt .nat)
        (.prod (.opt (simRrTy PQ PQC Pt ℓ)) (@kemExtraTy PQ PQC Pt ℓ)))])
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))).eval
      (Env.cons (partyEnc Q, j?, res.map SM.smRrEnc, ex) Env.nil)

local notation "KFHook" => kemFailSemHook (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem letE_pair_fst_snd_eval {S' : Sig} {O' : Ops S'} {a b u : Ty S'}
    (body : Expr O' (.prod a b :: [.prod a b]) u) (x : a.denote) (y : b.denote) :
    (Expr.letE (.pair (.fst .v0) (.snd .v0)) body).eval (Env.cons (x, y) Env.nil) =
      body.eval (Env.cons (x, y) (Env.cons (x, y) Env.nil)) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem letE_triple_eval {S' : Sig} {O' : Ops S'} {a b c u : Ty S'}
    (body : Expr O' (.prod a (.prod b c) :: [.prod a (.prod b c)]) u)
    (x : a.denote) (y : b.denote) (z : c.denote) :
    (Expr.letE (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))) body).eval
        (Env.cons (x, y, z) Env.nil) =
      body.eval (Env.cons (x, y, z) (Env.cons (x, y, z) Env.nil)) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem letE_quad_eval {S' : Sig} {O' : Ops S'} {a b c d u : Ty S'}
    (body : Expr O' (.prod a (.prod b (.prod c d)) :: [.prod a (.prod b (.prod c d))]) u)
    (w : a.denote) (x : b.denote) (y : c.denote) (z : d.denote) :
    (Expr.letE
      (.pair (.fst .v0)
        (.pair (.fst (.snd .v0))
          (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))) body).eval
      (Env.cons (w, x, y, z) Env.nil) =
    body.eval (Env.cons (w, x, y, z) (Env.cons (w, x, y, z) Env.nil)) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem bind_ret_pair_fst_snd_eval {S' : Sig} {O' : Ops S'} {ι : Type}
    {T : OracleSpec ι} {I : Iface S' T} {a b u : Ty S'}
    (body : Comp O' I (.prod a b :: [.prod a b]) u) (x : a.denote) (y : b.denote) :
    (Comp.bind (.ret (.pair (.fst .v0) (.snd .v0))) body).eval (Env.cons (x, y) Env.nil) =
      body.eval (Env.cons (x, y) (Env.cons (x, y) Env.nil)) := rfl

omit [DecidableEq Pt] [Zero Pt] in
private theorem kemFailIface_liftP {α : Type} (p : ProbComp α) :
    (KIface).liftP p = p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t mx ih =>
    simp only [Iface.liftP, simulateQ_query_bind] at ih ⊢
    exact congrArg (query (spec := unifSpec) t >>= ·) (funext ih)

@[expose] def kemFailOracle (L qep B : ℕ) :
    QueryImpl (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire))
      (StateT (SC × KemExtraRaw PQ PQC Pt ℓ) (OracleComp unifSpec))
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr t => StateT.mk fun ⟨sC, ex⟩ =>
    semHandleHook P Dh encPt encT decT lam
      (kemFailSemHook (ℓ := ℓ) P Dh encPt encT decT lam K toKemCoins L qep B) qep B t sC ex

/-- `B`-clamped semantic counterpart of `redKemFailHiddenSalt` matching `kemFailRedProg`. -/
@[expose] def redKemFailHiddenSaltClamp (L qep B : ℕ)
    (A : SM.Adversary (GhostState PQ) (Plain ℓ) PQC (Wire)) :
    OracleComp unifSpec (SimKemSeed × SimKemEncRand) := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let k1 ← ($ᵗ (BV256) : ProbComp (BV256))
  let k2 ← ($ᵗ (BV256) : ProbComp (BV256))
  let pqrKey ← ($ᵗ (BV256) : ProbComp (BV256))
  let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
  let gFig₀ : (@fig8GsTy PQ PQC Pt ℓ).denote :=
    ((OFig).eval SimOp.fig8Init (k1, k2),
     (b, false, (0, 0), (0, 0), none, [], [], [], (fun _ => 0, fun _ => 0), [], []))
  let trCand₀ := (OFig).eval SimOp.initKemFailTrack pqrKey
  let (_, (_, exFinal)) ←
    (simulateQ (kemFailOracle P Dh encPt encT decT lam K toKemCoins L qep B) A).run
      (sC₀, (gFig₀, trCand₀))
  return exFinal.2.2

@[expose] def runDFM {α : Type}
    (x : StateT (SC)
      (Refinement.DeliverForgeM Pt ℓ) α)
    (sC : SC) (ex : List (F8Ct)) :
    DeliverForge.AdversaryCompDF
      (F8St) (LP) (BV256) (F8Ct)
      (α × (SC × List (F8Ct))) := do
  let ((a, sC'), ex') ← (x.run sC).run ex
  return (a, (sC', ex'))

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem simParseRecvC_bounds (qB : Bool) (pq : PQ) (w : Wire)
    {pq' : PQ} {i : ℕ} {pk : PublicKey} {T? : Option Pt} {lct : ℕ × LibsignalCiphertextWithSalt32}
    (hp : simParseRecvC P decT (2 ^ 32) qB pq w = some (pq', (i, (pk, (T?, lct))))) :
    i = lct.1 ∧ lct.1 ≤ 2 ^ 32 := by
  unfold simParseRecvC at hp; split_ifs at hp; dsimp only [] at hp
  rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, _⟩ <;>
    simp only [hparse, reduceCtorEq] at hp
  split_ifs at hp
  rcases hspqr : P.spqr.recv pq h.pqRatchet with _ | ⟨pq1, salt⟩ <;> simp only [hspqr, reduceCtorEq] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨_, hi, _, _, hlct⟩
  have hlt : h.counter.toNat < 2 ^ 32 := h.counter.isLt; rw [← hlct]
  exact ⟨hi.symm.trans (Nat.min_eq_left (by bound_solve)), by bound_solve⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem fig8ToDFImpl_liftM_probComp {α : Type} (p : ProbComp α) (ex : List (F8Ct)) :
    (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (liftM p : OracleComp (unifSpec + F8Spec) α)).run ex =
      ((liftM p : ADF α) >>= fun a => pure (a, ex)) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t mx ih =>
    change (simulateQ (Refinement.fig8ToDFImpl Pt ℓ)
      (query (spec := unifSpec + F8Spec) (.inl t) >>= fun u => liftM (mx u))).run ex =
      ((query (spec := unifSpec + F8DFSpec) (.inl t) >>= fun u => liftM (mx u)) >>= fun a => pure (a, ex))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    change (StateT.lift (query (spec := unifSpec + F8DFSpec) (.inl t)) >>=
      fun u => simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (liftM (mx u))).run ex = _
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]; exact bind_congr ih

omit [Zero Pt] in
private theorem fig8ToDFImpl_transmitQuery (Q : Party) (m : LP) (rc : Option (BV256)) (ex : List (F8Ct)) :
    (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (SM.transmitQuery Q m rc)).run ex = (DFHook).onTr Q m rc ex := by
  simp only [SM.transmitQuery, query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, Refinement.fig8ToDFImpl, deliverForgeSemHook, StateT.run_bind, stateT_lift_run, pure_bind, bind_assoc]
  exact bind_congr fun res => by cases res <;> rfl

omit [Zero Pt] in
private theorem fig8ToDFImpl_challQuery (Q : Party) (m₀ m₁ : LP) (rc : Option (BV256)) (ex : List (F8Ct)) :
    (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (SM.challQuery Q m₀ m₁ rc)).run ex = (DFHook).onCh Q m₀ m₁ rc ex := by
  simp only [SM.challQuery, query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, Refinement.fig8ToDFImpl, deliverForgeSemHook, StateT.run_bind, stateT_lift_run, pure_bind, bind_assoc]
  exact bind_congr fun res => by cases res <;> rfl

omit [Zero Pt] in
private theorem fig8ToDFImpl_deliverQuery (Q : Party) (c : F8Ct) (ex : List (F8Ct)) :
    (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (SM.deliverQuery Q c)).run ex = (DFHook).onDl Q c ex := by
  simp only [SM.deliverQuery, query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl

omit [Zero Pt] in
private theorem fig8ToDFImpl_injectQuery (Q : Party) (c : F8Ct) (ex : List (F8Ct)) :
    (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (SM.injectQuery Q c)).run ex = (DFHook).onIj Q c ex := by
  simp only [SM.injectQuery, query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl

omit [Zero Pt] in
private theorem fig8ToDFImpl_corrQuery (Q : Party) (ex : List (F8Ct)) :
    (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (SM.corrQuery Q)).run ex = (DFHook).onCr Q ex := by
  simp only [SM.corrQuery, query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl

omit [Zero Pt] [SampleableType PQC] in
@[simp] private theorem zoomB_deliverForge_run {α : Type}
    (x : StateT (SS) (OracleComp (unifSpec + F8Spec)) α) (sC : SC) :
    (runOnBaseState (H := Refinement.deliverForgeHook Pt ℓ) x).run sC =
      (do let (a, s') ← simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (x.run sC.base); return (a, { sC with base := s' })) := rfl

omit [Zero Pt] [SampleableType PQC] in
@[simp] private theorem liftC_deliverForge_run {α : Type} (x : OracleComp (unifSpec + F8Spec) α) (sC : SC) :
    (LibsignalSimC.liftC (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (H := Refinement.deliverForgeHook Pt ℓ) x).run sC =
      (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) x >>= fun a => pure (a, sC)) := rfl

private abbrev DFM (PQ Pt : Type) (ℓ : ℕ) := StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Refinement.DeliverForgeM Pt ℓ)

private def runST {ι : Type} {T : OracleSpec ι} {ExS Ex α : Type} (exProj : ExS → Ex)
    (x : StateT SC (StateT ExS (OracleComp T)) α) (sC : SC) (exS : ExS) : OracleComp T (α × SC × Ex) :=
  (x.run sC).run exS >>= fun ⟨⟨a, s'⟩, e'⟩ => pure (a, (s', exProj e'))

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem runST_pure {ι : Type} {T : OracleSpec ι} {ExS Ex α : Type} (exProj : ExS → Ex)
    (a : α) (sC : SC) (exS : ExS) :
    runST exProj (pure a : StateT SC (StateT ExS (OracleComp T)) α) sC exS = pure (a, (sC, exProj exS)) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem runST_guardC_neg {ι : Type} {T : OracleSpec ι} {ExS Ex α : Type} (exProj : ExS → Ex)
    (x : StateT SC (StateT ExS (OracleComp T)) (Option α)) (sC : SC) (exS : ExS) (h : ¬sC.base.stopped = true) :
    runST exProj (LibsignalSimC.guardC x) sC exS = runST exProj x sC exS := by
  unfold runST LibsignalSimC.guardC; simp [h]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem runST_ite_modify {ι : Type} {T : OracleSpec ι} {ExS Ex α : Type} (exProj : ExS → Ex)
    (c : Bool) (k : StateT SC (StateT ExS (OracleComp T)) α) (sC : SC) (exS : ExS) :
    runST exProj (if c then (modify (fun sC : SC => { sC with base := { sC.base with amb := sC.base.amb + 1 } }) >>= fun _ => k) else k) sC exS =
      runST exProj k { sC with base := if c then { sC.base with amb := sC.base.amb + 1 } else sC.base } exS := by
  cases c <;> rfl

private structure RecvHookBridge {ι : Type} {T : OracleSpec ι} {ExS Ex : Type}
    (Pc : F8Ct → Prop) (exProj : ExS → Ex) (sh : SemHook PQC Pt ℓ T Ex)
    (H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T))) (exS : ExS) : Prop where
  hPure : ∀ {α} (a : α) (e : ExS), (H.lift (pure a)).run e = pure (a, e)
  hBind : ∀ {α β} (x : OracleComp (unifSpec + F8Spec) α) (f : α → OracleComp (unifSpec + F8Spec) β) (e : ExS),
    (H.lift (x >>= f)).run e = ((H.lift x).run e >>= fun p => (H.lift (f p.1)).run p.2)
  hDl : ∀ Q c, Pc c → sh.onDl Q c (exProj exS) = Prod.map id exProj <$> (H.lift (SM.deliverQuery (St := F8St) Q c)).run exS
  hIj : ∀ Q c, Pc c → sh.onIj Q c (exProj exS) = Prod.map id exProj <$> (H.lift (SM.injectQuery (St := F8St) Q c)).run exS
  hProbe : ∀ Q c', sh.onProbe Q c' (exProj exS) = ((H.probe Q c').run exS >>= fun p => pure (exProj p.2))

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] private theorem runOnBaseState_run {ι : Type} {T : OracleSpec ι} {ExS α : Type}
    (H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T)))
    (x : StateT (SS) (OracleComp (unifSpec + F8Spec)) α) (sC : SC) :
    (runOnBaseState (H := H) x).run sC =
      (H.lift (x.run sC.base) >>= fun p => pure (p.1, { sC with base := p.2 })) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem semCorrHook_eq_simCorrC {ι : Type} {T : OracleSpec ι} {ExS Ex : Type}
    (exProj : ExS → Ex) (sh : SemHook PQC Pt ℓ T Ex)
    (H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T))) (sC : SC) (exS : ExS) (Q : Party)
    (hCr : sh.onCr Q (exProj exS) = Prod.map id exProj <$> (H.lift (SM.corrQuery (St := F8St) Q)).run exS) :
    semCorrHook P Dh encT sh sC (exProj exS) Q =
      runST exProj (LibsignalSimC.guardC (LibsignalSimC.simCorrC (P := P) (encT := encT) (H := H) Dh Q)) sC exS := by
  by_cases hstop : sC.base.stopped = true
  · unfold semCorrHook runST LibsignalSimC.guardC; simp [hstop]
  · rw [runST_guardC_neg _ _ sC exS hstop]
    unfold semCorrHook runST LibsignalSimC.simCorrC LibsignalSimC.liftC
    have hstopF : sC.base.stopped = false := Bool.eq_false_iff.mpr hstop
    simp only [hstopF, Bool.false_or, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases href : (sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
        inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
    · simp [href]
    · simp only [href, Bool.false_eq_true, ↓reduceIte, hCr, StateT.run_bind, stateT_lift_run,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun ⟨res, _⟩ => ?_
      rcases res with _ | fig8st <;> [simp; (rcases hγ : fig8st.γ with _ | _ <;> simp [hγ])]

omit [SampleableType PQC] in
private theorem semFwdAnswerHook_eq_fwdAnswerC {ι : Type} {T : OracleSpec ι} {ExS Ex : Type}
    {Pc : F8Ct → Prop} {exProj : ExS → Ex} {sh : SemHook PQC Pt ℓ T Ex}
    {H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T))} {exS : ExS}
    (hb : RecvHookBridge (PQC := PQC) Pc exProj sh H exS)
    (qep : ℕ) (sC : SC) (Q : Party) (w : Wire) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : F8Ct) (hc' : Pc c') :
    semFwdAnswerHook P Dh encPt encT lam sh qep sC (exProj exS) Q w isDel ci? Tpk pq' c' =
      runST exProj (fwdAnswerC (qep := qep) (fig := lFigP) (fs := lFSP) (H := H) Q w isDel ci? Tpk pq' c') sC exS := by
  unfold semFwdAnswerHook runST fwdAnswerC
  simp only [StateT.run_bind, runOnBaseState_run, fwd_run_eq, hb.hBind, hb.hPure, pure_bind, bind_assoc]
  split_ifs <;> simp only [hb.hDl Q c' hc', hb.hIj Q c' hc', map_eq_bind_pure_comp, Function.comp_def, pure_bind, bind_assoc] <;>
    (refine bind_congr fun ⟨res, e'⟩ => ?_
     rcases res with _ | (_ | ⟨_, _, _⟩) <;>
       simp [StateT.run_bind, StateT.run_modify, runOnBaseState_run, onAnswer_run_eq_pure, hb.hPure, pure_bind])

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem semResyncHook_eq_resyncC {ι : Type} {T : OracleSpec ι} {ExS Ex : Type}
    {Pc : F8Ct → Prop} {exProj : ExS → Ex} {sh : SemHook PQC Pt ℓ T Ex}
    {H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T))} {exS : ExS}
    (hb : RecvHookBridge (PQC := PQC) Pc exProj sh H exS)
    (qep : ℕ) (sC : SC) (Q : Party) (w : Wire) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c : F8Ct) (r : Option (ℕ × ℕ × LP)) (hc : Pc c) :
    semResyncHook P Dh encPt encT lam sh qep sC (exProj exS) Q w ci? Tpk pq' c r =
      runST exProj (resyncC (qep := qep) (fig := lFigP) (fs := lFSP) (H := H) Q w ci? Tpk pq' c r) sC exS := by
  unfold semResyncHook runST resyncC LibsignalSimC.liftC
  rcases r with _ | ⟨_, _, ⟨_, _⟩⟩; · simp
  simp only [StateT.run_bind, stateT_lift_run, hb.hDl Q c hc, map_eq_bind_pure_comp, Function.comp_def, pure_bind, bind_assoc]
  refine bind_congr fun ⟨res, e'⟩ => ?_
  rcases res with _ | (_ | ⟨_, _, _⟩)
  · simp
  · simp
  · simp [StateT.run_bind, StateT.run_modify, runOnBaseState_run, onAccept_run_eq_pure, hb.hPure, pure_bind]

omit [SampleableType PQC] in
private theorem semFwdEvictHook_eq_fwdEvictC {ι : Type} {T : OracleSpec ι} {ExS Ex : Type}
    {Pc : F8Ct → Prop} {exProj : ExS → Ex} {sh : SemHook PQC Pt ℓ T Ex}
    {H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T))} {exS : ExS}
    (hb : RecvHookBridge (PQC := PQC) Pc exProj sh H exS)
    (qep : ℕ) (sC : SC) (Q : Party) (w : Wire) (isDel : Bool)
    (Tpk : PublicKey) (pq' : PQ) (c' : F8Ct) (hc' : Pc c') :
    semFwdEvictHook P Dh encPt encT lam sh qep sC (exProj exS) Q w isDel Tpk pq' c' =
      runST exProj (fwdEvictC (qep := qep) (fig := lFigP) (fs := lFSP) (H := H) Q w isDel Tpk pq' c') sC exS := by
  unfold semFwdEvictHook fwdEvictC
  by_cases h : (isDel && !(sC.base.mir.safeInj 3)) = true
  · simp only [h, ↓reduceIte, runST, hb.hProbe, StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_lift_run, pure_bind, bind_assoc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [semFwdAnswerHook_eq_fwdAnswerC P Dh encPt encT lam hb qep sC Q w isDel none Tpk pq' c' hc']
    simp only [runST, StateT.run_bind, StateT.run_get, pure_bind, h, Bool.false_eq_true, ↓reduceIte]

omit [SampleableType PQC] in
private theorem semFwdHook_eq_fwdC {ι : Type} {T : OracleSpec ι} {ExS Ex : Type}
    {Pc : F8Ct → Prop} {exProj : ExS → Ex} {sh : SemHook PQC Pt ℓ T Ex}
    {H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T))} {exS : ExS}
    (hb : RecvHookBridge (PQC := PQC) Pc exProj sh H exS)
    (qep B : ℕ) (sC : SC) (Q : Party) (w : Wire) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (F8Ct)) (c' : F8Ct)
    (hhon : ∀ c, honestC = some c → Pc c) (hc'Pc : Pc c')
    (hc' : ∀ c, honestC = some c → c ≠ c' → c'.1.1 ≤ B ∧ c'.2.1 ≤ B) :
    semFwdHook P Dh encPt encT lam sh qep B sC (exProj exS) Q w isDel ci? Tpk pq' honestC c' =
      runST exProj (LibsignalSimC.fwdC (P := P) (qep := qep) (fig := lFigP) (fs := lFSP) (H := H) Q w isDel ci? Tpk pq' honestC c') sC exS := by
  unfold semFwdHook LibsignalSimC.fwdC
  rcases honestC with _ | c
  · dsimp only []; rw [semFwdAnswerHook_eq_fwdAnswerC P Dh encPt encT lam hb qep sC Q w isDel ci? Tpk pq' c' hc'Pc]; simp [runST]
  · dsimp only []; rw [show (!(decide (c = c')) && (isDel && !(sC.base.mir.safeInj 3))) =
        (decide (c ≠ c') && isDel && !(sC.base.mir.safeInj 3)) by rw [decide_not, Bool.and_assoc]]
    by_cases h : (decide (c ≠ c') && isDel && !(sC.base.mir.safeInj 3)) = true
    · obtain ⟨ht, hi⟩ := hc' c rfl (of_decide_eq_true (by revert h; cases decide (c ≠ c') <;> simp))
      simp only [h, ↓reduceIte, evalCKClamp_eq_evalCK P Dh encPt encT lam B sC Q w c c' ht hi]
      rcases heval : predictReceiveWithSnapshots (fig := lFigP) (fs := lFSP) P sC Q w c c' with _ | r
      · simp only [h, ↓reduceIte, heval, runST, hb.hProbe, StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_lift_run, pure_bind, bind_assoc]
      · dsimp only []; rw [semResyncHook_eq_resyncC P Dh encPt encT lam hb qep sC Q w ci? Tpk pq' c r (hhon c rfl)]
        simp only [runST, StateT.run_bind, StateT.run_get, pure_bind, h, ↓reduceIte, heval]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [semFwdAnswerHook_eq_fwdAnswerC P Dh encPt encT lam hb qep sC Q w isDel ci? Tpk pq' c' hc'Pc]
      simp only [runST, StateT.run_bind, StateT.run_get, pure_bind, h, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem getD_chains_epoch_le (cs : List GhostChain) (ci B : ℕ) (hch : ∀ g ∈ cs, g.epoch ≤ B) :
    (cs.getD ci ⟨none, 0, 0, []⟩).epoch ≤ B := by
  rw [List.getD_eq_getElem?_getD]; rcases h : cs[ci]? with _ | g <;> [exact Nat.zero_le B; exact hch g (List.mem_of_getElem? h)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem rejects_eq_false_le (g : GhostChain) (i : ℕ) (h : g.rejects i = false) : i ≤ g.last + 25001 := by
  unfold GhostChain.rejects at h; split_ifs at h
  · bound_solve
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem getD_chains_last_le (cs : List GhostChain) (ci B : ℕ) (hB : 25001 ≤ B)
    (hch : ∀ g ∈ cs, g.last + 25001 ≤ B) : (cs.getD ci ⟨none, 0, 0, []⟩).last + 25001 ≤ B := by
  rw [List.getD_eq_getElem?_getD]; rcases h : cs[ci]? with _ | g <;> [exact hB; exact hch g (List.mem_of_getElem? h)]

omit [SampleableType PQC] in
private theorem semRecvHook_eq_simRecvC {ι : Type} {T : OracleSpec ι} {ExS Ex : Type}
    {Pc : F8Ct → Prop} {exProj : ExS → Ex} {sh : SemHook PQC Pt ℓ T Ex}
    {H : LibsignalSimC.Hook Pt ℓ (StateT ExS (OracleComp T))} {exS : ExS}
    (hb : RecvHookBridge (PQC := PQC) Pc exProj sh H exS)
    (qep B : ℕ) (sC : SC) (Q : Party) (w : Wire) (isDel : Bool)
    (hB : 25001 ≤ B) (hep : sC.base.mir.epoch Q + 1 ≤ B) (hch : ∀ g ∈ sC.base.chains Q, g.epoch ≤ B)
    (hlast : 2 ^ 32 ≤ B ∨ ∀ g ∈ sC.base.chains Q, g.last + 25001 ≤ B)
    (hPcMk : ∀ c : F8Ct, c.1.1 ≤ B → c.2.1 ≤ B → Pc c)
    (hPcHon : ∀ wc ∈ sC.base.honest, Pc wc.2) :
    semRecvHook P Dh encPt encT decT lam sh qep B sC (exProj exS) Q w isDel =
      runST exProj (LibsignalSimC.guardC (LibsignalSimC.simRecvC (P := P) (encT := encT)
        (decT := decT) (qep := qep) (fig := lFigP) (fs := lFSP) (H := H) Q w isDel)) sC exS := by
  have hhon : ∀ c, (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c → Pc c :=
    fun c hc => by rw [Option.map_eq_some_iff] at hc; rcases hc with ⟨wc, hm, rfl⟩; exact hPcHon wc (List.mem_of_find?_eq_some hm)
  have hFwdAux : ∀ (sC' : SC) (ci? : Option ℕ) (pk : PublicKey) (pq' : PQ) (t : ℕ) (T? : Option Pt)
      (lct : ℕ × LibsignalCiphertextWithSalt32), t ≤ B → lct.1 ≤ B →
      let honestC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
      let c' := match honestC with | some c => if c.2.2.2 = lct.2.2 then c else ((t, T?), lct) | none => ((t, T?), lct)
      semFwdHook P Dh encPt encT lam sh qep B sC' (exProj exS) Q w isDel ci? pk pq' honestC c' =
        runST exProj (LibsignalSimC.fwdC (P := P) (qep := qep) (fig := lFigP) (fs := lFSP) (H := H) Q w isDel ci? pk pq' honestC c') sC' exS :=
    fun sC' ci? pk pq' t T? lct ht hlct => by
      dsimp only []
      refine semFwdHook_eq_fwdC P Dh encPt encT lam hb qep B sC' Q w isDel ci? pk pq' _ _ hhon ?_ ?_
      · rcases hfc : (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with _ | c <;> simp only [hfc]
        · exact hPcMk _ ht hlct
        · split_ifs <;> [exact hhon c hfc; exact hPcMk _ ht hlct]
      · intro c hc hne; rw [hc] at hne ⊢
        by_cases hs : c.2.2.2 = lct.2.2 <;> [simp [hs] at hne; (simp only [hs, ↓reduceIte]; exact ⟨ht, hlct⟩)]
  by_cases hstop : sC.base.stopped = true
  · unfold semRecvHook runST LibsignalSimC.guardC; simp [hstop]
  · rw [runST_guardC_neg _ _ sC exS hstop]; unfold semRecvHook LibsignalSimC.simRecvC
    change _ = runST exProj (get >>= _) sC exS
    have hGet : ∀ (f : SC → StateT SC (StateT ExS (OracleComp T)) (Option (RecvResult (Plain ℓ)))),
        runST exProj (get >>= f) sC exS = runST exProj (f sC) sC exS := fun _ => rfl
    rw [hGet]
    have hstopF : sC.base.stopped = false := Bool.eq_false_iff.mpr hstop
    simp only [hstopF, Bool.false_or]
    by_cases hwin : (sC.base.mir.win || (isDel && (sC.base.mir.inTransit Q.other w).isNone)) = true
    · rcases Bool.or_eq_true_iff.mp hwin with hw | hd <;> [simp [hw, runST_pure]; simp [hd, runST_pure]]
    · rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hwin) with ⟨hw, hd⟩
      simp only [hw, hd, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      by_cases hinj : (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w))) = true
      · simp [hinj, runST_pure]
      · simp only [hinj, Bool.false_eq_true, ↓reduceIte]; unfold simParseRecvC; rw [partyDec_partyEnc]
        by_cases hlen : w.length < 9; · simp [hlen, runST_pure]
        simp only [hlen, ↓reduceIte]
        rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, _⟩; · simp [runST_pure]
        cases haddr : addressCheckPasses h.addresses (P.expectedAddrs Q); · simp [haddr, runST_pure]
        cases hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet
        · simp only [haddr, hpan, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rcases hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨pq', salt⟩; · simp [runST_pure]
          have hlt : h.counter.toNat < 2 ^ 32 := h.counter.isLt
          simp only [Nat.min_eq_left (show h.counter.toNat + 1 ≤ 2 ^ 32 by bound_solve)]
          rcases hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with _ | ci <;> simp only [hfind]
          · set hC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
            by_cases hev : ((hC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true &&
                (hC.map fun c => decide (c.2.2.2 = effectiveHkdfSalt32 salt)) == some true) = true
            · simp only [hev, ↓reduceIte, runST_pure]
            · simp only [hev, Bool.false_eq_true, ↓reduceIte]
              by_cases hT0 : (decT h.senderRatchetKey == some 0) = true; · simp [hT0, runST_pure]
              simp only [hT0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, runST_ite_modify, hstopF]
              by_cases hexit : (inReceiveOnlyEpoch sC.base.mir Q || decide (25000 < h.counter.toNat) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true
              · simp only [hexit, ↓reduceIte, runST_pure]
              · simp only [hexit, Bool.false_eq_true, ↓reduceIte]
                have h25000 : h.counter.toNat ≤ 25000 := by
                  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hexit; bound_solve
                rcases hT : decT h.senderRatchetKey with _ | T; · simp only [runST_pure]
                by_cases hev1 : ((hC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = true
                · simp only [hev1, ↓reduceIte]
                  exact semFwdEvictHook_eq_fwdEvictC P Dh encPt encT lam hb qep _ Q w isDel h.senderRatchetKey pq'
                    ((sC.base.mir.epoch Q + 1, some T), (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))
                    (hPcMk _ hep (by dsimp only []; bound_solve))
                · simp only [hev1, Bool.false_eq_true, ↓reduceIte]
                  exact hFwdAux _ none h.senderRatchetKey pq' (sC.base.mir.epoch Q + 1) (some T)
                    (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))
                    hep (by dsimp only []; bound_solve)
          · by_cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = true
            · simp only [hrej, ↓reduceIte, runST_pure]
            · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
              have hgi : h.counter.toNat + 1 ≤ B := by
                rcases hlast with hB32 | hgl
                · bound_solve
                · have := rejects_eq_false_le _ _ (Bool.eq_false_iff.mpr hrej)
                  have := getD_chains_last_le (sC.base.chains Q) ci B hB hgl; bound_solve
              exact hFwdAux sC (some ci) h.senderRatchetKey pq' ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch
                (decT h.senderRatchetKey)
                (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))
                (getD_chains_epoch_le (sC.base.chains Q) ci B hch) hgi
        · simp [haddr, hpan, runST_pure]

local notation "DFH" => Refinement.deliverForgeHook Pt ℓ

omit [Zero Pt] in
private theorem deliverForgeRecvBridge (ex : List (F8Ct)) :
    RecvHookBridge (PQC := PQC) (fun _ => True) id DFHook DFH ex where
  hPure _ _ := rfl
  hBind _ _ _ := by dsimp only [Refinement.deliverForgeHook]; rw [simulateQ_bind, StateT.run_bind]
  hDl Q c _ := by dsimp only [Refinement.deliverForgeHook, id_eq]; simpa only [id_map, Prod.map_id] using (fig8ToDFImpl_deliverQuery (PQC := PQC) Q c ex).symm
  hIj Q c _ := by dsimp only [Refinement.deliverForgeHook, id_eq]; simpa only [id_map, Prod.map_id] using (fig8ToDFImpl_injectQuery (PQC := PQC) Q c ex).symm
  hProbe Q c' := by
    simp only [deliverForgeSemHook, Refinement.deliverForgeHook, StateT.run_bind, StateT.run_get, pure_bind]
    rcases h : ex.find? (fun c => Refinement.sameWireFig8 c c') with _ | _ <;> simp [h]

theorem semSendHook_deliverForge_eq (qep : ℕ) (sC : SC) (ex : List (F8Ct))
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    semSendHook P Dh encPt encT lam deliverForgeSemHook qep sC ex Q m₀ chal r =
      let fig := lFigP
      runDFM (LibsignalSimC.guardC (LibsignalSimC.simSendC (P := P) (qep := qep) (fig := fig)
        (H := DFH) Q m₀ chal r)) sC ex := by
  by_cases hstop : sC.base.stopped = true
  · unfold semSendHook runDFM LibsignalSimC.guardC; simp [hstop]
  · change _ = runST id _ sC ex; rw [runST_guardC_neg _ _ sC ex hstop]
    unfold semSendHook runST LibsignalSimC.simSendC simSend semDrawSendCoins coin liftQ scPostSendPure putS
    simp only [hstop, Bool.false_or, StateT.run_bind, StateT.run_get, zoomB_deliverForge_run, pure_bind, bind_assoc]
    by_cases href : (sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) = true
    · simp [href]
    · simp only [href, Bool.false_eq_true, ↓reduceIte]
      rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
      · simp
      · dsimp only []; by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true
        · simp [hch]
        · simp only [hch, Bool.false_eq_true, ↓reduceIte]
          have hsc : (DFHook).onSendCoins = fun _ _ ex => pure (ex, ex) := rfl
          have hbv : (DFHook).sampleBv256 = liftM ($ᵗ (BV256) : ProbComp (BV256)) := rfl
          have hpqc : (DFHook).samplePqc = liftM ($ᵗ PQC : ProbComp PQC) := rfl
          rw [hsc, hbv, hpqc]
          rcases r with _ | rq <;>
          ( simp only [bind_map_left, StateT.run_bind, stateT_lift_run, simulateQ_bind,
              fig8ToDFImpl_liftM_probComp, pure_bind, bind_assoc]
            refine bind_congr fun x => ?_
            rcases hpub : mkPub (P := P) sC.base Q _
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
            · simp
            · dsimp only []
              cases chal <;> simp only [StateT.run_bind, stateT_lift_run, simulateQ_bind,
                fig8ToDFImpl_transmitQuery (PQC := PQC), fig8ToDFImpl_challQuery (PQC := PQC),
                deliverForgeSemHook, pure_bind, bind_assoc]
              all_goals
                refine bind_congr fun res => ?_
                rcases res with _ | c; · simp
                rcases hkept : (sC.kept Q).full with _ | _ <;> (simp [hkept]; try rfl))

omit [Zero Pt] in
theorem semCorrHook_deliverForge_eq (sC : SC) (ex : List (F8Ct)) (Q : Party) :
    semCorrHook P Dh encT deliverForgeSemHook sC ex Q =
      runDFM (LibsignalSimC.guardC (LibsignalSimC.simCorrC (P := P) (encT := encT)
        (H := DFH) Dh Q)) sC ex :=
  semCorrHook_eq_simCorrC P Dh encT id DFHook DFH sC ex Q
    (by dsimp only [Refinement.deliverForgeHook, id_eq]; simpa only [id_map, Prod.map_id] using (fig8ToDFImpl_corrQuery (PQC := PQC) Q ex).symm)

theorem semHandleHook_deliverForge_eq (qep B : ℕ)
    (t : (SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire)).Domain)
    (sC : SC) (ex : List (F8Ct)) (hB : 25001 ≤ B) (hep : ∀ Q : Party, sC.base.mir.epoch Q + 1 ≤ B)
    (hch : ∀ Q : Party, ∀ g ∈ sC.base.chains Q, g.epoch ≤ B)
    (hlast : ∀ Q : Party, 2 ^ 32 ≤ B ∨ ∀ g ∈ sC.base.chains Q, g.last + 25001 ≤ B) :
    semHandleHook P Dh encPt encT decT lam deliverForgeSemHook qep B t sC ex =
      let fig := lFigP
      let fs := lFSP
      runDFM (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep) (fig := fig) (fs := fs)
        (H := DFH) Dh (.inr t)) sC ex := by
  have hRecv := fun Q w isDel => by
    simpa only [id_eq] using semRecvHook_eq_simRecvC P Dh encPt encT decT lam (deliverForgeRecvBridge ex)
      qep B sC Q w isDel hB (hep Q) (hch Q) (hlast Q) (fun _ _ _ => trivial) (fun _ _ => trivial)
  rcases t with (((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
  · exact semSendHook_deliverForge_eq P Dh encPt encT lam qep sC ex Q m none r
  · exact semSendHook_deliverForge_eq P Dh encPt encT lam qep sC ex Q m₀ (some m₁) r
  · unfold semHandleHook
    change (do let (rr, (sC₁, ex₁)) ← semRecvHook P Dh encPt encT decT lam deliverForgeSemHook qep B sC ex Q w true; pure (rr, (sC₁, ex₁))) = _
    simp only [Prod.mk.eta, bind_pure, hRecv Q w true]; rfl
  · exact hRecv Q w false
  · exact semCorrHook_deliverForge_eq P Dh encT sC ex Q

theorem simDeliverForgeOracle_inl_eq (qep B : ℕ) (n : unifSpec.Domain) (sC : SC) (ex : List (F8Ct)) :
    (simDeliverForgeOracle P Dh encPt encT decT lam qep B (.inl n)).run (sC, ex) =
      let fig := lFigP
      let fs := lFSP
      runDFM (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep) (fig := fig) (fs := fs)
        (H := DFH) Dh (.inl n)) sC ex := by
  unfold simDeliverForgeOracle runDFM simImplC
  change (StateT.lift (query (spec := unifSpec + F8DFSpec) (.inl n))).run (sC, ex) =
    (do let __x ← ((LibsignalSimC.liftC (H := DFH)
          (query (spec := unifSpec + F8Spec) (.inl n))).run sC).run ex
        pure (__x.1.1, __x.1.2, __x.2))
  simp only [liftC_deliverForge_run, query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, Refinement.fig8ToDFImpl, StateT.run_bind, StateT.run_pure, stateT_lift_run, pure_bind, bind_assoc]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem run'_run'_eq_bind_runDFM {α : Type} (x : DFM PQ Pt ℓ α) (sC : SC) (ex : List (F8Ct)) :
    (x.run' sC).run' ex = (runDFM x sC ex >>= fun r => pure r.1) := by
  unfold runDFM; simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

theorem simDeliverForge_eq_bind_runDFM (qep : ℕ) (idOf : Party → IdentityKey) (hid : idOf = idOfP)
    (A : SM.Adversary (GhostState PQ) (Plain ℓ) PQC (Wire)) :
    Refinement.simDeliverForge P ℓ Dh encPt encT decT idOf lam qep A =
      ((liftM ($ᵗ (BV256) : ProbComp (BV256)) : ADF (BV256)) >>= fun pqrKey =>
        let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
        runDFM (simulateQ (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep)
          (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
          (fs := lFS P.C P.codec ℓ encT idOf 25000) (H := Refinement.deliverForgeHook Pt ℓ) Dh) A) sC₀ [] >>= fun r => pure r.1) := by
  subst hid; unfold Refinement.simDeliverForge simRunCWith
  change (StateT.run' (simulateQ (Refinement.fig8ToDFImpl Pt ℓ) (liftM ($ᵗ (BV256) : ProbComp (BV256))) >>= fun pqrKey =>
      StateT.run' (simulateQ (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep)
        (fig := lFigP) (fs := lFSP) (H := Refinement.deliverForgeHook Pt ℓ) Dh) A)
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))) []) = _
  simp only [StateT.run'_eq, StateT.run_bind, fig8ToDFImpl_liftM_probComp, map_bind, pure_bind, bind_assoc]
  refine bind_congr fun pqrKey => ?_
  simpa only [StateT.run'_eq] using run'_run'_eq_bind_runDFM (simulateQ (simImplC (P := P) (encT := encT) (decT := decT)
    (qep := qep) (fig := lFigP) (fs := lFSP) (H := Refinement.deliverForgeHook Pt ℓ) Dh) A)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []

@[expose] def fig8RecEnc (r : Record (LP) (F8Ct)) :
    (Bool × ℕ × ℕ) × (LP) × F8Ct :=
  (posEnc r.pos, (r.msg, r.ct))

@[expose] def fig8MirEnc (s : F8G) :
    (mirTy (@fig8RecTy PQ PQC Pt ℓ)).denote :=
  (s.b,
   (s.win,
    ((s.epoch .A, s.epoch .B),
     ((s.idx .A, s.idx .B),
      (s.tL,
       (s.trans.map fig8RecEnc,
        (s.chall.map posEnc,
         (s.comp.dedup.map posEnc,
          ((s.maxAcc .A, s.maxAcc .B),
           (s.leaks,
            s.corrs.map (fun pe => (partyEnc pe.1, pe.2))))))))))))

@[expose] def fig8GsEnc (g : F8G) :
    (@fig8GsTy PQ PQC Pt ℓ).denote :=
  ((g.st .A, g.st .B), fig8MirEnc g)

def kemExtraEnc (g : F8G)
    (tr : KFTrack) :
    KemExtraRaw PQ PQC Pt ℓ :=
  (fig8GsEnc g, (⟨P.C.F, kemTrackEnc tr⟩, simKemFailCand (kemTrackEnc tr)))

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mSafeChE_fig8_eval {O' : Ops S} {Γ} {s : Expr O' Γ (mirTy fig8RecTy)} {p : Expr O' Γ .bool} {ρ : Env Γ}
    {st : F8G} {Q : Party} (hs : s.eval ρ = fig8MirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mSafeChE s p).eval ρ = st.safeCh 3 Q :=
  mSafeChE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup s p ρ st Q hs hp

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mSafeInjE_fig8_eval {O' : Ops S} {Γ} {s : Expr O' Γ (mirTy fig8RecTy)} {ρ : Env Γ}
    {st : F8G} (hs : s.eval ρ = fig8MirEnc st) : (mSafeInjE s).eval ρ = st.safeInj 3 :=
  mSafeInjE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup s ρ st hs

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mEpMgmtE_fig8_eval {O' : Ops S} {Γ} (qep : ℕ) {s : Expr O' Γ (mirTy fig8RecTy)}
    {p bad : Expr O' Γ .bool} {ρ : Env Γ} {st : F8G} {Q : Party}
    (hs : s.eval ρ = fig8MirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mEpMgmtE qep s p bad).eval ρ = (st.epMgmt 3 qep Q (bad.eval ρ)).map fig8MirEnc :=
  mEpMgmtE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup qep s p bad ρ st Q hs hp

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mRecordE_fig8_eval {O' : Ops S} {Γ} {s : Expr O' Γ (mirTy fig8RecTy)} {p : Expr O' Γ .bool}
    {r : Expr O' Γ fig8RecTy} {isChall : Expr O' Γ .bool} {ρ : Env Γ} {st : F8G} {Q : Party}
    (st' : F8St) {rec_ : Record LP (F8Ct)} (hFresh : rec_.pos ∉ st.comp)
    (hs : s.eval ρ = fig8MirEnc st) (hp : p.eval ρ = partyEnc Q) (hr : r.eval ρ = fig8RecEnc rec_) :
    (mRecordE s p r isChall).eval ρ = fig8MirEnc (st.record 3 Q st' rec_ (isChall.eval ρ)) :=
  mRecordE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup s p r isChall ρ st Q st' rec_ rfl
    (List.dedup_cons_of_notMem hFresh) hs hp hr

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mSetWin_fig8_eval {O' : Ops S} {Γ} {s : Expr O' Γ (mirTy fig8RecTy)} {w : Expr O' Γ .bool} {ρ : Env Γ}
    {st : F8G} (hs : s.eval ρ = fig8MirEnc st) :
    (mSetWin s w).eval ρ = fig8MirEnc { st with win := w.eval ρ } :=
  mSetWin_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup s w ρ st hs

omit [SampleableType PQC] in
private theorem fgInTransitE_eval {Γ} (L : ℕ) {s : ExprF Γ (mirTy fig8RecTy)} {qParty : ExprF Γ .bool}
    {c : ExprF Γ F8C} {ρ : Env Γ} {st : F8G} {Q : Party} (hL : st.trans.length ≤ L)
    (hs : s.eval ρ = fig8MirEnc st) (hq : qParty.eval ρ = partyEnc Q) :
    (fgInTransitE P Dh encPt encT decT lam K toKemCoins L s qParty c).eval ρ =
      (st.inTransit Q (c.eval ρ)).map fig8RecEnc := by
  have htake : (st.trans.map fig8RecEnc).take L = st.trans.map fig8RecEnc := List.take_of_length_le (by simpa using hL)
  simp only [fgInTransitE, GameState.inTransit, mTrans, posSender, Expr.eval, Expr.v0, Expr.v1,
    Env.get_cons_zero, Env.get_cons_succ, boolEq_eval, simOpsUnitCost, hs, hq, fig8MirEnc, htake]
  rw [find?_map_eq]; congr 2; funext ⟨⟨sender, _, _⟩, _, ct⟩
  cases sender <;> cases Q <;> by_cases h : ct = c.eval ρ <;> simp [fig8RecEnc, posEnc, partyEnc, h]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mAcceptE_fig8_eval {O' : Ops S} {Γ} (L : ℕ) {s : Expr O' Γ (mirTy fig8RecTy)}
    {p : Expr O' Γ .bool} {pos : Expr O' Γ posTy} {ρ : Env Γ} {st : F8G} {Q : Party} (st' : F8St)
    {pos₀ : SM.Pos} (hTrans : st.trans.length ≤ L) (hChall : st.chall.length ≤ L) (hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = fig8MirEnc st) (hp : p.eval ρ = partyEnc Q) (hpos : pos.eval ρ = posEnc pos₀) :
    (mAcceptE L s p pos).eval ρ = fig8MirEnc (st.accept Q st' pos₀) :=
  mAcceptE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup L s p pos ρ st Q st' pos₀ (fun _ => rfl)
    (dedup_filter_eq _ _) hTrans hChall hComp hs hp hpos

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mChallContainsE_fig8_eval {O' : Ops S} {Γ} (L : ℕ) {s : Expr O' Γ (mirTy fig8RecTy)}
    {pos : Expr O' Γ posTy} {ρ : Env Γ} {st : F8G} {pos₀ : SM.Pos} (hChall : st.chall.length ≤ L)
    (hs : s.eval ρ = fig8MirEnc st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mChallContainsE L s pos).eval ρ = st.chall.contains pos₀ :=
  mChallContainsE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup L s pos ρ st pos₀ hChall hs hpos

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mTrivialE_fig8_eval {O' : Ops S} {Γ} (L : ℕ) {s : Expr O' Γ (mirTy fig8RecTy)}
    {pos : Expr O' Γ posTy} {ρ : Env Γ} {st : F8G} {pos₀ : SM.Pos}
    (hTrans : st.trans.length ≤ L) (hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = fig8MirEnc st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mTrivialE L s pos).eval ρ = st.trivial 3 pos₀ :=
  mTrivialE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup L s pos ρ st pos₀ (fun _ => rfl)
    (canonComp_comp_contains st pos₀) hTrans hComp hs hpos

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mCorrAllowedE_fig8_eval {O' : Ops S} {Γ} (L : ℕ) {s : Expr O' Γ (mirTy fig8RecTy)}
    {p : Expr O' Γ .bool} {ρ : Env Γ} {st : F8G} {Q : Party}
    (hTrans : st.trans.length ≤ L) (hChall : st.chall.length ≤ L) (hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = fig8MirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mCorrAllowedE L s p).eval ρ = st.corrAllowed Q :=
  mCorrAllowedE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup L s p ρ st Q (fun _ => rfl)
    (canonComp_comp_contains st) hTrans hChall hComp hs hp

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mAfterCorrE_fig8_eval {O' : Ops S} {Γ} (L : ℕ) {s : Expr O' Γ (mirTy fig8RecTy)}
    {p : Expr O' Γ .bool} {ρ : Env Γ} {st : F8G} {Q : Party} (hTrans : st.trans.length ≤ L)
    (hCompU : ∃ U : List SM.Pos, U.length ≤ L ∧ CountLe st.comp.dedup U ∧ ∀ r ∈ st.trans, r.pos ∈ U)
    (hs : s.eval ρ = fig8MirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mAfterCorrE L s p).eval ρ = fig8MirEnc (st.afterCorr Q) :=
  mAfterCorrE_gen_eval (rRest := F8Rest) fig8RecEnc List.dedup L s p ρ st Q _ (fun _ => rfl)
    (dedup_append_eq_dedupPrepend _ _) hTrans hCompU hs hp

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem lFig8_send_epoch_le (idOf : Party → IdentityKey) (st : F8St) (m : LP) (coins : BV256) :
    ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send st m coins).2.1.1 ≤ st.tcur + 1 := by
  dsimp only [lFig8, SM.Construction.scheme, SM.Construction.send]; split <;> split_ifs <;> dsimp only [] <;> bound_solve

omit [SampleableType PQC] in
private theorem simOp_fig8SendStep_eq (B : ℕ) (st : F8St) (m : LP) (coins : BV256) (ht : st.tcur + 1 ≤ B) :
    (OFig).eval (SimOp.fig8SendStep B) (st, some (m, coins)) =
      (st.id.sendsIn (st.tcur + 1), (lFigP).send st m coins) := by
  have hle := Nat.le_trans (lFig8_send_epoch_le P Dh encPt encT lam idOfP st m coins) ht
  change (let (st', c) := (lFigP).send st m coins; (st.id.sendsIn (st.tcur + 1), (st', ((min c.1.1 B, c.1.2), c.2)))) = _
  simp only [Nat.min_eq_left hle, Prod.mk.eta]

omit [SampleableType PQC] in
private theorem simOp_fig8Receive_eq (B : ℕ) (st : F8St) (c : F8Ct) (ht : c.1.1 ≤ B) (hi : c.2.1 ≤ B) :
    (OFig).eval (SimOp.fig8Receive B) (st, c) = (lFigP).receive st c := by
  dsimp only [simOpsUnitCost, simParamOps]
  rcases h : (lFigP).receive st c with _ | ⟨st', t, i, pm⟩
  · rfl
  · obtain ⟨rfl, rfl⟩ := lFig8_receive_epoch_index_eq P Dh encPt encT lam idOfP st st' c t i pm h
    simp [Option.map, Nat.min_eq_left ht, Nat.min_eq_left hi]

private theorem samIfNecFig8C_eval {Γ} (r : ExprF Γ (.opt (.base .bv256))) (ρ : Env Γ) :
    (samIfNecFig8C P Dh encPt encT decT lam K toKemCoins r).eval ρ = SM.samIfNec (r.eval ρ) := by
  unfold samIfNecFig8C SM.samIfNec; rw [comp_eval_caseOpt]
  rcases r.eval ρ with _ | _ <;> [simp only [Comp.eval, kemFailIface_liftP]; skip] <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem stateT_liftM_probComp_run {σ α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = (p >>= fun x => pure (x, s)) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem epMgmt_st_b {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ) (Q : Party) (bad : Bool)
    (h : s.epMgmt Δ qep Q bad = some s₁) : s₁.st = s.st ∧ s₁.b = s.b := by
  unfold GameState.epMgmt at h; split_ifs at h <;> injection h with h <;> subst h <;> simp [GameState.leak]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem stepKemFailDeliver_cand (F : ShaCompress) (K : MlKem)
    (tr : Refinement.KemFailTrackState F) (Q : Party) (j : ℕ) :
    (Refinement.stepKemFailDeliver F K tr Q j).cand = tr.cand := by
  unfold Refinement.stepKemFailDeliver
  rcases tr.sentB[j]? with _ | ⟨m, _⟩; · rfl
  dsimp only []; rcases (tr.st Q).recv K m with _ | _; · rfl
  dsimp only []; split_ifs <;> [cases tr.c <;> rfl; rfl]

private theorem kemFailSemHook_onSendCoins_eq (L qep B : ℕ) (Q : Party) (rq : PQC)
    (g : F8G) (tr : KFTrack) :
    (KFHook L qep B).onSendCoins Q rq (kemExtraEnc P g tr) =
      let tr' := Refinement.stepKemFailSend P.C.F K tr Q (toKemCoins rq)
      pure (kemExtraEnc P g tr', kemExtraEnc P g { tr with cand := tr'.cand }) := by
  unfold kemFailSemHook kemFailHookC kemExtraEnc; dsimp only []
  rw [comp_eval_ret]; refine congrArg pure ?_; rw [letE_triple_eval]
  simp only [expr_pair_eval, Expr.eval, Expr.v0, Env.get_cons_zero, simOpsUnitCost, simParamOps,
    partyDec_partyEnc, simStepKemFailSend_kemTrackEnc]; rfl

private theorem kemFailSemHook_onDeliverPost_eq (L qep B : ℕ) (Q : Party) (j? : Option ℕ)
    (res : Option (RecvResult (Plain ℓ))) (g : F8G) (tr : KFTrack) :
    (KFHook L qep B).onDeliverPost Q j? res (kemExtraEnc P g tr) =
      match res, j? with
      | some (.accepted _ _ _), some j => pure (kemExtraEnc P g (Refinement.stepKemFailDeliver P.C.F K tr Q j))
      | _, _ => pure (kemExtraEnc P g tr) := by
  unfold kemFailSemHook kemFailHookC; dsimp only []; rw [comp_eval_ret, letE_quad_eval]
  rcases res with _ | (_ | ⟨_, _, _⟩)
  · rfl
  · rfl
  · rcases j? with _ | j; · rfl
    refine congrArg pure ?_
    dsimp only [Option.map, SM.smRrEnc, kemExtraEnc, Expr.eval, Expr.v0, Expr.v2, Expr.v3,
      Env.get_cons_zero, Env.get_cons_succ, simOpsUnitCost, simParamOps]
    rw [partyDec_partyEnc, simStepKemFailDeliver_kemTrackEnc]; dsimp only [kemTrackEnc, simKemFailCand]
    rw [stepKemFailDeliver_cand]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem pGet_fgSt_eval {O' : Ops S} {Γ} {g_e : Expr O' Γ fig8GsTy} {q_e : Expr O' Γ .bool}
    {ρ : Env Γ} {g : F8G} {Q : Party} (hg : g_e.eval ρ = fig8GsEnc g) (hq : q_e.eval ρ = partyEnc Q) :
    (pGet (fgSt g_e) q_e).eval ρ = g.st Q := by
  cases Q <;> simp [pGet_eval, fgSt, hg, hq, fig8GsEnc, partyEnc, Expr.eval]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem pSet_fgSt_eval {O' : Ops S} {Γ} {g_e : Expr O' Γ fig8GsTy} {q_e : Expr O' Γ .bool}
    {st'_e : Expr O' Γ (.base .fig8st)} {ρ : Env Γ} {g : F8G} {Q : Party} {st' : F8St}
    (hg : g_e.eval ρ = fig8GsEnc g) (hq : q_e.eval ρ = partyEnc Q) (hst' : st'_e.eval ρ = st') :
    (pSet (fgSt g_e) q_e st'_e).eval ρ = ((Function.update g.st Q st') .A, (Function.update g.st Q st') .B) := by
  cases Q <;> simp [pSet_eval, fgSt, hg, hq, hst', fig8GsEnc, partyEnc, Function.update, Expr.eval]

omit [SampleableType PQC] in
private theorem kemFailSendStep_eval {Γ} (qep B : ℕ) {gsE : ExprF Γ (@fig8GsTy PQ PQC Pt ℓ)}
    {qE : ExprF Γ .bool} {mE : ExprF Γ (lpubPlainTy PQ PQC Pt ℓ)} {coinsE : ExprF Γ (.base SimSort.bv256)}
    {s1E : ExprF Γ (mirTy (@fig8RecTy PQ PQC Pt ℓ))} {ρ : Env Γ} {Q : Party} {m : LP} {coins : BV256}
    (isChall : Bool) {g s₁ : F8G} {bad : Bool} (hmgmt : g.epMgmt 3 (qep + 1) Q bad = some s₁)
    (ht : (g.st Q).tcur + 1 ≤ B) (hFresh : PosFreshInv g)
    (hgs : gsE.eval ρ = fig8GsEnc g) (hq : qE.eval ρ = partyEnc Q) (hm : mE.eval ρ = m)
    (hcoins : coinsE.eval ρ = coins) (hs1 : s1E.eval ρ = fig8MirEnc s₁) :
    let out := (lFigP).send (s₁.st Q) m coins
    let sendOp : ExprF Γ (.prod .bool (.prod (.base SimSort.fig8st) F8C)) :=
      Expr.op (O := OFig) (SimOp.fig8SendStep B) (.pair (pGet (fgSt gsE) qE) (.some (.pair mE coinsE)))
    sendOp.eval ρ = ((g.st Q).id.sendsIn ((g.st Q).tcur + 1), out) ∧
    (mRecordE (O' := OFig) s1E qE (.pair (.pair qE (.pair (pGet (mEpoch s1E) qE) (.add (pGet (mIdx s1E) qE) (.nat 1))))
      (.pair mE (.snd (.snd sendOp)))) (.bool isChall)).eval ρ =
      fig8MirEnc (s₁.record 3 Q out.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, out.2⟩ isChall) ∧
    (pSet (fgSt gsE) qE (.fst (.snd sendOp))).eval ρ =
      ((Function.update s₁.st Q out.1) .A, (Function.update s₁.st Q out.1) .B) := by
  obtain ⟨hst₁, _⟩ := epMgmt_st_b g s₁ 3 (qep + 1) Q bad hmgmt
  have hout_st : (lFigP).send (g.st Q) m coins = (lFigP).send (s₁.st Q) m coins := by rw [hst₁]
  have hout : (Expr.op (O := OFig) (SimOp.fig8SendStep B) (.pair (pGet (fgSt gsE) qE) (.some (.pair mE coinsE)))).eval ρ =
      ((g.st Q).id.sendsIn ((g.st Q).tcur + 1), (lFigP).send (s₁.st Q) m coins) := by
    change (OFig).eval (SimOp.fig8SendStep B) ((pGet (fgSt gsE) qE).eval ρ, some (mE.eval ρ, coinsE.eval ρ)) = _
    rw [pGet_fgSt_eval hgs hq, hm, hcoins, simOp_fig8SendStep_eq P Dh encPt encT decT lam K toKemCoins B (g.st Q) m coins ht, hout_st]
  refine ⟨hout, ?_, ?_⟩
  · apply mRecordE_fig8_eval _ ((hFresh.epMgmt hmgmt).notMem_comp_next Q) hs1 hq
    simp only [expr_pair_eval, expr_snd_eval, hm, hout]
    cases Q <;> (simp only [mEpoch, mIdx, pGet_eval, hs1, hq, fig8MirEnc, fig8RecEnc, posEnc, partyEnc, Expr.eval]; rfl)
  · rw [hst₁, hout_st]
    exact pSet_fgSt_eval hgs hq (by change ((Expr.op (O := OFig) (SimOp.fig8SendStep B) _).eval ρ).2.1 = _; rw [hout])

omit [SampleableType PQC] in
private theorem simOp_fig8Receive_expr_eval {Γ} (B : ℕ) {gsE : ExprF Γ (@fig8GsTy PQ PQC Pt ℓ)}
    {qE : ExprF Γ .bool} {cE : ExprF Γ F8C} {ρ : Env Γ} {g : F8G} {Q : Party} {c : F8Ct}
    (ht : c.1.1 ≤ B) (hi : c.2.1 ≤ B) (hgs : gsE.eval ρ = fig8GsEnc g) (hq : qE.eval ρ = partyEnc Q) (hc : cE.eval ρ = c) :
    (Expr.op (O := OFig) (SimOp.fig8Receive B) (.pair (pGet (fgSt gsE) qE) cE)).eval ρ = (lFigP).receive (g.st Q) c := by
  change (OFig).eval (SimOp.fig8Receive B) ((pGet (fgSt gsE) qE).eval ρ, cE.eval ρ) = _
  rw [pGet_fgSt_eval hgs hq, hc, simOp_fig8Receive_eq P Dh encPt encT decT lam K toKemCoins B (g.st Q) c ht hi]

private theorem kemFailSemHook_onTr_eq (L qep B : ℕ) (Q : Party) (m : LP) (rc : Option (BV256))
    (g : F8G) (tr : KFTrack) (ht : (g.st Q).tcur + 1 ≤ B) (hFresh : PosFreshInv g) :
    (KFHook L qep B).onTr Q m rc (kemExtraEnc P g tr) =
      Prod.map id (fun g' => kemExtraEnc P g' tr) <$> (SM.transmitImpl lFigP 3 (qep + 1) (Q, m, rc)).run g := by
  unfold kemFailSemHook kemFailHookC SM.transmitImpl; dsimp only []
  rw [bind_ret_pair_fst_snd_eval, comp_eval_ite]
  set X : (Ty.prod (.prod .bool (.prod (lpubPlainTy PQ PQC Pt ℓ) (.opt (.base SimSort.bv256)))) (@kemExtraTy PQ PQC Pt ℓ)).denote :=
    ((partyEnc Q, m, rc), kemExtraEnc P g tr)
  set ρ₀ := Env.cons X (Env.cons X Env.nil)
  change (if g.win then _ else _) = _
  by_cases hw : g.win = true
  · simp only [hw, ↓reduceIte, Comp.eval, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]; rfl
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, comp_eval_bind, samIfNecFig8C_eval,
      StateT.run_bind, StateT.run_get, stateT_liftM_probComp_run, pure_bind, bind_assoc, map_bind]
    refine bind_congr fun ⟨coins, bad⟩ => ?_
    rw [comp_eval_ret, expr_caseOpt_eval]
    rw [mEpMgmtE_fig8_eval (qep + 1) (ρ := Env.cons (t := .prod (.base SimSort.bv256) .bool) (coins, bad) ρ₀) (st := g) (Q := Q) rfl rfl]
    have hbad : (Expr.snd (Expr.v0 (O := OFig))).eval (Env.cons (t := .prod (.base SimSort.bv256) .bool) (coins, bad) ρ₀) = bad := rfl
    rw [hbad]; rcases hmgmt : g.epMgmt 3 (qep + 1) Q bad with _ | s₁; · rfl
    dsimp only [Option.map_some]
    set ρ₂ := Env.cons (t := mirTy (@fig8RecTy PQ PQC Pt ℓ)) (fig8MirEnc s₁) (Env.cons (t := .prod (.base SimSort.bv256) .bool) (coins, bad) ρ₀)
    obtain ⟨hout, hrec, hpSet⟩ := kemFailSendStep_eval P Dh encPt encT decT lam K toKemCoins
      qep B (gsE := .fst (.snd .v2)) (qE := .fst (.fst .v2)) (mE := .fst (.snd (.fst .v2)))
      (coinsE := .fst .v1) (s1E := .v0) (ρ := ρ₂) (m := m) (coins := coins) false hmgmt ht hFresh rfl rfl rfl rfl rfl
    simp only [expr_pair_eval, expr_some_eval, expr_snd_eval, hout, hrec, hpSet, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; rfl

private theorem kemFailSemHook_onCh_eq (L qep B : ℕ) (Q : Party) (m₀ m₁ : LP) (rc : Option (BV256))
    (g : F8G) (tr : KFTrack) (ht : (g.st Q).tcur + 1 ≤ B) (hFresh : PosFreshInv g) :
    (KFHook L qep B).onCh Q m₀ m₁ rc (kemExtraEnc P g tr) =
      Prod.map id (fun g' => kemExtraEnc P g' tr) <$> (SM.challImpl lFigP 3 (qep + 1) SM.Config.h1 (Q, m₀, m₁, rc)).run g := by
  unfold kemFailSemHook kemFailHookC SM.challImpl; dsimp only []
  rw [bind_ret_pair_fst_snd_eval, comp_eval_ite]
  set X : (Ty.prod (.prod .bool (.prod (lpubPlainTy PQ PQC Pt ℓ) (.prod (lpubPlainTy PQ PQC Pt ℓ) (.opt (.base SimSort.bv256)))))
      (@kemExtraTy PQ PQC Pt ℓ)).denote := ((partyEnc Q, m₀, m₁, rc), kemExtraEnc P g tr)
  set ρ₀ := Env.cons X (Env.cons X Env.nil)
  change (if g.win then _ else _) = _
  by_cases hw : g.win = true
  · simp only [hw, ↓reduceIte, Comp.eval, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]; rfl
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, comp_eval_bind, samIfNecFig8C_eval,
      StateT.run_bind, StateT.run_get, stateT_liftM_probComp_run, pure_bind, bind_assoc, map_bind]
    refine bind_congr fun ⟨coins, bad⟩ => ?_
    rw [comp_eval_ret, expr_caseOpt_eval]
    rw [mEpMgmtE_fig8_eval (qep + 1) (ρ := Env.cons (t := .prod (.base SimSort.bv256) .bool) (coins, bad) ρ₀) (st := g) (Q := Q) rfl rfl]
    have hbad : (Expr.snd (Expr.v0 (O := OFig))).eval (Env.cons (t := .prod (.base SimSort.bv256) .bool) (coins, bad) ρ₀) = bad := rfl
    rw [hbad]; rcases hmgmt : g.epMgmt 3 (qep + 1) Q bad with _ | s₁; · rfl
    obtain ⟨_, hb₁⟩ := epMgmt_st_b g s₁ 3 (qep + 1) Q bad hmgmt; dsimp only [Option.map_some]
    set ρ₂ := Env.cons (t := mirTy (@fig8RecTy PQ PQC Pt ℓ)) (fig8MirEnc s₁) (Env.cons (t := .prod (.base SimSort.bv256) .bool) (coins, bad) ρ₀)
    rw [ite_eval, show (Expr.not (mSafeChE (O' := OFig) .v0 (.fst (.fst .v2)))).eval ρ₂ = !(s₁.safeCh 3 Q) by
      simp only [Expr.eval, mSafeChE_fig8_eval (O' := OFig) (s := .v0) (p := .fst (.fst .v2)) (ρ := ρ₂) (st := s₁) (Q := Q) rfl rfl]]
    have hchallOK : SM.Config.h1.challAllowedIn (Msg := LP) (s₁.epoch Q) = true := rfl
    have hchallMsg : (SM.Config.h1.challMsg (Msg := LP) (s₁.epoch Q)).getD (if g.b then m₁ else m₀) = (if g.b then m₁ else m₀) := rfl
    simp only [hchallOK, Bool.not_true, Bool.or_false, hchallMsg]
    by_cases hsafe : (!(s₁.safeCh 3 Q)) = true; · simp only [hsafe, ↓reduceIte]; rfl
    simp only [hsafe, Bool.false_eq_true, ↓reduceIte]
    have hm2 : (Expr.ite (mB (Expr.v0 (O := OFig))) (.fst (.snd (.snd (.fst .v2)))) (.fst (.snd (.fst .v2)))).eval ρ₂ =
        (if g.b then m₁ else m₀) := by change (if s₁.b then m₁ else m₀) = _; rw [hb₁]
    obtain ⟨hout, hrec, hpSet⟩ := kemFailSendStep_eval P Dh encPt encT decT lam K toKemCoins
      qep B (gsE := .fst (.snd .v2)) (qE := .fst (.fst .v2))
      (mE := .ite (mB .v0) (.fst (.snd (.snd (.fst .v2)))) (.fst (.snd (.fst .v2))))
      (coinsE := .fst .v1) (s1E := .v0) (ρ := ρ₂) (m := if g.b then m₁ else m₀) (coins := coins) true hmgmt ht hFresh rfl rfl hm2 rfl rfl
    simp only [expr_pair_eval, expr_some_eval, expr_snd_eval, hout, hrec, hpSet, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; rfl

private theorem kemFailSemHook_onCr_eq (L qep B : ℕ) (Q : Party) (g : F8G) (tr : KFTrack)
    (hTrans : g.trans.length ≤ L) (hChall : g.chall.length ≤ L) (hComp : g.comp.dedup.length ≤ L)
    (hCompU : ∃ U : List SM.Pos, U.length ≤ L ∧ CountLe g.comp.dedup U ∧ ∀ r ∈ g.trans, r.pos ∈ U) :
    (KFHook L qep B).onCr Q (kemExtraEnc P g tr) =
      Prod.map id (fun g' => kemExtraEnc P g' tr) <$> (SM.corrImpl (St := F8St) (Msg := LP) (C := F8Ct) Q).run g := by
  unfold kemFailSemHook kemFailHookC SM.corrImpl; dsimp only []
  rw [comp_eval_ret, letE_pair_fst_snd_eval, ite_eval]
  set X : (Ty.prod .bool (@kemExtraTy PQ PQC Pt ℓ)).denote := (partyEnc Q, kemExtraEnc P g tr)
  set ρ₀ := Env.cons X (Env.cons X Env.nil)
  rw [orE_eval, Expr.eval, mCorrAllowedE_fig8_eval L (ρ := ρ₀) (st := g) (Q := Q) hTrans hChall hComp rfl rfl]
  change pure (if g.win || !(g.corrAllowed Q) then _ else _) = _
  by_cases h1 : (g.win || !(g.corrAllowed Q)) = true
  · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, map_pure,
      expr_pair_eval, expr_some_eval,
      pGet_fgSt_eval (O' := OFig) (g_e := .fst (.snd .v0)) (q_e := .fst .v0) (ρ := ρ₀) (g := g) (Q := Q) rfl rfl,
      mAfterCorrE_fig8_eval (O' := OFig) L (s := fgMir (.fst (.snd .v0))) (p := .fst .v0) (ρ := ρ₀) (st := g) (Q := Q) hTrans hCompU rfl rfl]; rfl

private theorem kemFailSemHook_onDl_eq (L qep B : ℕ) (Q : Party) (c : F8Ct)
    (g : F8G) (tr : KFTrack)
    (hTrans : g.trans.length ≤ L) (hChall : g.chall.length ≤ L) (hComp : g.comp.dedup.length ≤ L)
    (ht : c.1.1 ≤ B) (hi : c.2.1 ≤ B) :
    (KFHook L qep B).onDl Q c (kemExtraEnc P g tr) =
      Prod.map id (fun g' => kemExtraEnc P g' tr) <$> (SM.deliverImpl lFigP SM.Config.h1 (Q, c)).run g := by
  unfold kemFailSemHook kemFailHookC SM.deliverImpl; dsimp only []
  rw [comp_eval_ret, letE_pair_fst_snd_eval, ite_eval]
  set X : (Ty.prod (.prod .bool (fig8CTy PQ PQC Pt ℓ)) (@kemExtraTy PQ PQC Pt ℓ)).denote := ((partyEnc Q, c), kemExtraEnc P g tr)
  set ρ₀ := Env.cons X (Env.cons X Env.nil)
  change _ <$> pure (if g.win then _ else _) = _
  by_cases hw : g.win = true
  · simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]; rfl
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    rw [expr_caseOpt_eval, fgInTransitE_eval P Dh encPt encT decT lam K toKemCoins L (ρ := ρ₀) (st := g) (Q := Q.other) hTrans rfl
      (by simp [ρ₀, X, otherE, partyEnc_other, Expr.eval, Expr.v0])]
    have hc0 : (Expr.snd (.fst (Expr.v0 (O := OFig)))).eval ρ₀ = c := rfl
    rw [hc0]; rcases g.inTransit Q.other c with _ | r; · rfl
    dsimp only [Option.map_some]
    set ρ₁ := Env.cons (t := fig8RecTy) (fig8RecEnc r) ρ₀
    have hdw : SM.Config.h1.deliverWin (Msg := LP) = false := rfl; simp only [hdw, Bool.false_and]
    rw [expr_caseOpt_eval, simOp_fig8Receive_expr_eval P Dh encPt encT decT lam K toKemCoins B (ρ := ρ₁) ht hi rfl rfl rfl]
    rcases hrcv : (lFigP).receive (g.st Q) c with _ | ⟨st', t', i', m'⟩
    · rfl
    · dsimp only []; set ρ₂ := Env.cons (t := .prod (.base SimSort.fig8st) (.prod .nat (.prod .nat (lpubPlainTy PQ PQC Pt ℓ)))) (st', t', i', m') ρ₁
      simp only [expr_pair_eval, expr_some_eval, inr_eval, ite_eval,
        mChallContainsE_fig8_eval (O' := OFig) L (s := fgMir (.fst (.snd .v2))) (pos := .fst .v1) (ρ := ρ₂) (st := g) (pos₀ := r.pos) hChall rfl rfl,
        mAcceptE_fig8_eval (O' := OFig) L (s := fgMir (.fst (.snd .v2))) (p := .fst (.fst .v2)) (pos := .fst .v1) (ρ := ρ₂) (st := g) (Q := Q) st' (pos₀ := r.pos) hTrans hChall hComp rfl rfl rfl,
        pSet_fgSt_eval (O' := OFig) (g_e := .fst (.snd .v2)) (q_e := .fst (.fst .v2)) (st'_e := .fst .v0) (ρ := ρ₂) (g := g) (Q := Q) (st' := st') rfl rfl rfl,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
      cases g.chall.contains r.pos <;> rfl

private theorem kemFailSemHook_onIj_eq (L qep B : ℕ) (Q : Party) (c : F8Ct)
    (g : F8G) (tr : KFTrack)
    (hTrans : g.trans.length ≤ L) (hChall : g.chall.length ≤ L) (hComp : g.comp.dedup.length ≤ L)
    (ht : c.1.1 ≤ B) (hi : c.2.1 ≤ B) :
    (KFHook L qep B).onIj Q c (kemExtraEnc P g tr) =
      Prod.map id (fun g' => kemExtraEnc P g' tr) <$> (SM.injectImpl lFigP 3 (qep + 1) SM.Config.h1 (Q, c)).run g := by
  unfold kemFailSemHook kemFailHookC SM.injectImpl; dsimp only []
  rw [comp_eval_ret, letE_pair_fst_snd_eval, ite_eval]
  set X : (Ty.prod (.prod .bool (fig8CTy PQ PQC Pt ℓ)) (@kemExtraTy PQ PQC Pt ℓ)).denote := ((partyEnc Q, c), kemExtraEnc P g tr)
  set ρ₀ := Env.cons X (Env.cons X Env.nil)
  have hc0 : (Expr.snd (.fst (Expr.v0 (O := OFig)))).eval ρ₀ = c := rfl
  rw [orE_eval, orE_eval, isSomeE_eval, Expr.eval,
    fgInTransitE_eval P Dh encPt encT decT lam K toKemCoins L (ρ := ρ₀) (st := g) (Q := Q.other) hTrans rfl (by simp [ρ₀, X, otherE, partyEnc_other, Expr.eval, Expr.v0]),
    hc0, mSafeInjE_fig8_eval (ρ := ρ₀) (st := g) rfl, Option.isSome_map]
  rw [show (mWin (fgMir (.fst (.snd (Expr.v0 (O := OFig)))))).eval ρ₀ = g.win from rfl, ← Bool.or_assoc]
  by_cases h1 : (g.win || (g.inTransit Q.other c).isSome || !(g.safeInj 3)) = true
  · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    rw [expr_caseOpt_eval, simOp_fig8Receive_expr_eval P Dh encPt encT decT lam K toKemCoins B (ρ := ρ₀) ht hi rfl rfl rfl]
    rcases hrcv : (lFigP).receive (g.st Q) c with _ | ⟨st', t', i', m'⟩
    · rfl
    · dsimp only []; set ρ₁ := Env.cons (t := .prod (.base SimSort.fig8st) (.prod .nat (.prod .nat (lpubPlainTy PQ PQC Pt ℓ)))) (st', t', i', m') ρ₀
      rw [ite_eval]; change _ <$> pure (if decide (qep + 1 + 1 < t') then _ else _) = _
      by_cases h2 : qep + 1 + 1 < t'; · simp only [h2, decide_true, ↓reduceIte]; rfl
      simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eval, mTrivialE_fig8_eval (O' := OFig) L (s := fgMir (.fst (.snd .v1))) (ρ := ρ₁) (st := g) (pos₀ := ⟨Q.other, t', i'⟩) hTrans hComp rfl
        (by simp [ρ₁, ρ₀, X, otherE, partyEnc_other, posEnc, Expr.eval, Expr.v0, Expr.v1])]
      by_cases h3 : (g.trivial 3 ⟨Q.other, t', i'⟩) = true
      · simp only [h3, ↓reduceIte, expr_pair_eval, expr_some_eval,
          mAcceptE_fig8_eval (O' := OFig) L (s := fgMir (.fst (.snd .v1))) (p := .fst (.fst .v1))
            (pos := .pair (otherE (.fst (.fst .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
            (ρ := ρ₁) (st := g) (Q := Q) st' (pos₀ := ⟨Q.other, t', i'⟩)
            hTrans hChall hComp rfl rfl (by simp [ρ₁, ρ₀, X, otherE, partyEnc_other, posEnc, Expr.eval, Expr.v0, Expr.v1]),
          pSet_fgSt_eval (O' := OFig) (g_e := .fst (.snd .v1)) (q_e := .fst (.fst .v1)) (st'_e := .fst .v0) (ρ := ρ₁) (g := g) (Q := Q) (st' := st') rfl rfl rfl,
          StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; rfl
      · have hinjFull : SM.Config.h1.injectFull (Msg := LP) t' = true := rfl
        simp only [h3, Bool.false_eq_true, ↓reduceIte, hinjFull, expr_pair_eval, expr_some_eval,
          mSetWin_fig8_eval (O' := OFig) (s := fgMir (.fst (.snd .v1))) (ρ := ρ₁) (st := g) rfl,
          StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem transmitImpl_run_none_eq (fig : F8Scheme) (d qepF : ℕ) (Q : Party) (m : LP)
    (r? : Option (BV256)) (g g' : F8G) (h : (none, g') ∈ support ((SM.transmitImpl fig d qepF (Q, m, r?)).run g)) :
    g' = g := by
  unfold SM.transmitImpl at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  by_cases h1 : g.win = true
  · supp_norm [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_liftM_probComp_run, bind_assoc, pure_bind, mem_support_bind_iff] at h
    rcases h with ⟨⟨_, _⟩, _, h⟩; split at h <;> supp_norm

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem challImpl_run_none_eq (fig : F8Scheme) (d qepF : ℕ) (cfg : SM.Config LP)
    (Q : Party) (m₀ m₁ : LP) (r? : Option (BV256)) (g g' : F8G)
    (h : (none, g') ∈ support ((SM.challImpl fig d qepF cfg (Q, m₀, m₁, r?)).run g)) : g' = g := by
  unfold SM.challImpl at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  by_cases h1 : g.win = true
  · supp_norm [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_liftM_probComp_run, bind_assoc, pure_bind, mem_support_bind_iff] at h
    rcases h with ⟨⟨_, _⟩, _, h⟩; split at h
    · supp_norm
    · next s₁ _ => by_cases h2 : (!(s₁.safeCh d Q) || !(cfg.challAllowedIn (s₁.epoch Q))) = true <;> supp_norm [h2]

omit [Zero Pt] [SampleableType PQC] in
private theorem fig8ImplH1_transmitQuery (fig : F8Scheme) (qepF : ℕ) (Q : Party) (m : LP) (r? : Option (BV256)) :
    simulateQ (fig8ImplH1 fig qepF) (SM.transmitQuery (St := F8St) Q m r?) = SM.transmitImpl fig (2 + 1) qepF (Q, m, r?) := by
  simp [fig8ImplH1, SM.transmitQuery, SM.oracleImpl]

omit [Zero Pt] [SampleableType PQC] in
private theorem fig8ImplH1_challQuery (fig : F8Scheme) (qepF : ℕ) (Q : Party) (m₀ m₁ : LP) (r? : Option (BV256)) :
    simulateQ (fig8ImplH1 fig qepF) (SM.challQuery (St := F8St) Q m₀ m₁ r?) = SM.challImpl fig (2 + 1) qepF SM.Config.h1 (Q, m₀, m₁, r?) := by
  simp [fig8ImplH1, SM.challQuery, SM.oracleImpl]

omit [Zero Pt] [SampleableType PQC] in
private theorem fig8ImplH1_deliverQuery (fig : F8Scheme) (qepF : ℕ) (Q : Party) (c : F8Ct) :
    simulateQ (fig8ImplH1 fig qepF) (SM.deliverQuery (St := F8St) Q c) = SM.deliverImpl fig SM.Config.h1 (Q, c) := by
  simp [fig8ImplH1, SM.deliverQuery, SM.oracleImpl]

omit [Zero Pt] [SampleableType PQC] in
private theorem fig8ImplH1_injectQuery (fig : F8Scheme) (qepF : ℕ) (Q : Party) (c : F8Ct) :
    simulateQ (fig8ImplH1 fig qepF) (SM.injectQuery (St := F8St) Q c) = SM.injectImpl fig (2 + 1) qepF SM.Config.h1 (Q, c) := by
  simp [fig8ImplH1, SM.injectQuery, SM.oracleImpl]

omit [Zero Pt] [SampleableType PQC] in
private theorem fig8ImplH1_corrQuery (fig : F8Scheme) (qepF : ℕ) (Q : Party) :
    simulateQ (fig8ImplH1 fig qepF) (SM.corrQuery (St := F8St) Q) = SM.corrImpl (St := F8St) (Msg := LP) (C := F8Ct) Q := by
  simp [fig8ImplH1, SM.corrQuery, SM.oracleImpl]

private abbrev ProbeSimM (PQ Pt : Type) (ℓ : ℕ) := StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (ProbeM Pt ℓ)

private def runKemFailM {F : ShaCompress} {α : Type}
    (x : Refinement.KemFailSimM PQ Pt F ℓ α) (s : SC × (F8G × Bool) × Refinement.KemFailTrackState F) :
    ProbComp (α × (SC × (F8G × Bool) × Refinement.KemFailTrackState F)) := x.run s

omit [Zero Pt] [SampleableType PQC] in
@[simp] private theorem probeHook_lift_run (fig : F8Scheme) (qepF : ℕ) {α : Type}
    (x : OracleComp (unifSpec + F8Spec) α) (gh : F8G × Bool) :
    ((probeHook fig qepF).lift x).run gh = (do let (a, g') ← (simulateQ (fig8ImplH1 fig qepF) x).run gh.1; return (a, (g', gh.2))) := rfl

private def kemStateProj (s : SC × (F8G × Bool) × KFTrack) : SC × KemExtraRaw PQ PQC Pt ℓ :=
  (s.1, kemExtraEnc P s.2.1.1 s.2.2)

private theorem kemFailRecvBridge (L qep B : ℕ) (gh : F8G × Bool) (tr : KFTrack)
    (hTrans : gh.1.trans.length ≤ L) (hChall : gh.1.chall.length ≤ L) (hComp : gh.1.comp.dedup.length ≤ L) :
    RecvHookBridge (PQC := PQC) (fun c => c.1.1 ≤ B ∧ c.2.1 ≤ B) (fun gh' => kemExtraEnc P gh'.1 tr)
      (KFHook L qep B) (probeHook lFigP (qep + 1)) gh where
  hPure _ _ := rfl
  hBind _ _ _ := by simp only [probeHook_lift_run, simulateQ_bind, StateT.run_bind, bind_assoc, pure_bind]
  hDl Q c hc := by
    rw [kemFailSemHook_onDl_eq P Dh encPt encT decT lam K toKemCoins L qep B Q c gh.1 tr hTrans hChall hComp hc.1 hc.2]
    simp only [probeHook_lift_run, fig8ImplH1_deliverQuery, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl
  hIj Q c hc := by
    rw [kemFailSemHook_onIj_eq P Dh encPt encT decT lam K toKemCoins L qep B Q c gh.1 tr hTrans hChall hComp hc.1 hc.2]
    simp only [probeHook_lift_run, fig8ImplH1_injectQuery, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl
  hProbe _ _ := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem evalDistEq_bind_bool_prod {α : Type} (f : Bool → BV256 × BV256 → ProbComp α) :
    (do let b ← $ᵗ Bool; let k1 ← $ᵗ (BV256); let k2 ← $ᵗ (BV256); f b (k1, k2)) =ᵈ
    (do let b ← $ᵗ Bool; let k ← $ᵗ (BV256 × BV256); f b k) := by
  refine EvalDistEq.bind EvalDistEq.rfl fun b => ?_
  have hprod : (do let k1 ← ($ᵗ (BV256) : ProbComp (BV256)); let k2 ← ($ᵗ (BV256) : ProbComp (BV256)); return (k1, k2)) =ᵈ
      ($ᵗ (BV256 × BV256) : ProbComp (BV256 × BV256)) :=
    EvalDistEq.of_forall_prEvent_eq fun p => by simpa only [prEvent_norm] using (SampleableType.prEvent_uniformSample_prod p).symm
  simpa only [bind_assoc, pure_bind] using EvalDistEq.bind hprod fun k => EvalDistEq.refl (f b k)

/-! ### Step-indexed clamp invariant -/

/-- Step-indexed clamp invariant on `s : SS` for `m` remaining queries. -/
structure SimBaseClampInv (B m : ℕ) (s : SS) : Prop where
  hep : ∀ Q : Party, s.mir.epoch Q + m + 1 ≤ B
  htrans : ∀ r ∈ s.mir.trans, r.pos.epoch + m + 1 ≤ B
  hch : ∀ Q : Party, ∀ g ∈ s.chains Q, g.epoch + m + 1 ≤ B
  hhonest : ∀ wc ∈ s.honest, wc.2.1.1 + m + 1 ≤ B ∧ wc.2.2.1 + m + 1 ≤ B

/-- Step-indexed clamp invariant on `gs : F8G` for `m` remaining queries. -/
structure Fig8GameClampInv (L B m : ℕ) (gs : F8G) : Prop where
  hmB : m + 3 ≤ B
  hmL : m ≤ L
  htcur : ∀ Q : Party, (gs.st Q).tcur + m + 1 ≤ B
  hvS : ∀ Q : Party, ∀ v, (gs.st Q).vS = some v → v.lastIndex + m + 1 ≤ B
  hFresh : PosFreshInv gs
  hTrans : gs.trans.length + m ≤ L
  hChall : gs.chall.length + m ≤ L
  hCompU : ∃ U : List SM.Pos, U.length + m ≤ L ∧ (∀ p ∈ gs.comp, p ∈ U) ∧ (∀ r ∈ gs.trans, r.pos ∈ U)

/-- Combined step-indexed invariant on `(sC, gs)` for `m` remaining queries. -/
def SimGameClampInv (L B m : ℕ) (sC : SC) (gs : F8G) : Prop :=
  SimBaseClampInv B m sC.base ∧ Fig8GameClampInv L B m gs

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem SimBaseClampInv.mono {B m₁ m₂ : ℕ} {s : SS} (hle : m₁ ≤ m₂) (h : SimBaseClampInv B m₂ s) :
    SimBaseClampInv B m₁ s where
  hep Q := by have := h.hep Q; bound_solve
  htrans r hr := by have := h.htrans r hr; bound_solve
  hch Q g hg := by have := h.hch Q g hg; bound_solve
  hhonest wc hwc := by obtain ⟨_, _⟩ := h.hhonest wc hwc; exact ⟨by bound_solve, by bound_solve⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem Fig8GameClampInv.mono {L B m₁ m₂ : ℕ} {gs : F8G} (hle : m₁ ≤ m₂) (h : Fig8GameClampInv L B m₂ gs) :
    Fig8GameClampInv L B m₁ gs where
  hmB := by have := h.hmB; bound_solve
  hmL := by have := h.hmL; bound_solve
  htcur Q := by have := h.htcur Q; bound_solve
  hvS Q v hv := by have := h.hvS Q v hv; bound_solve
  hFresh := h.hFresh
  hTrans := by have := h.hTrans; bound_solve
  hChall := by have := h.hChall; bound_solve
  hCompU := let ⟨U, hUL, hU1, hU2⟩ := h.hCompU; ⟨U, by bound_solve, hU1, hU2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem Fig8GameClampInv.comp_dedup_le {L B m : ℕ} {gs : F8G} (h : Fig8GameClampInv L B m gs) :
    gs.comp.dedup.length ≤ L :=
  let ⟨_, hUL, hU1, _⟩ := h.hCompU; (length_dedup_le_of_subset hU1).trans (by bound_solve)

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem Fig8GameClampInv.comp_u {L B m : ℕ} {gs : F8G} (h : Fig8GameClampInv L B m gs) :
    ∃ U : List SM.Pos, U.length ≤ L ∧ CountLe gs.comp.dedup U ∧ ∀ r ∈ gs.trans, r.pos ∈ U :=
  let ⟨U, hUL, hU1, hU2⟩ := h.hCompU; ⟨U, by bound_solve, countLe_dedup_of_subset hU1, hU2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem accept_bounds {St Msg C : Type} (s : GameState St Msg C) (Q : Party) (st' : St) (pos : SM.Pos) :
    (∀ R : Party, (s.accept Q st' pos).epoch R ≤ max (s.epoch R) pos.epoch) ∧
    (∀ r ∈ (s.accept Q st' pos).trans, r ∈ s.trans) ∧ (s.accept Q st' pos).trans.length ≤ s.trans.length ∧
    (s.accept Q st' pos).chall.length ≤ s.chall.length ∧ (s.accept Q st' pos).comp.length ≤ s.comp.length := by
  dsimp only [GameState.accept, GameState.delete]
  exact ⟨fun R => by by_cases hR : R = Q <;> simp [hR], fun r hr => (List.mem_filter.mp hr).1,
    List.length_filter_le _ _, List.length_filter_le _ _, List.length_filter_le _ _⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem afterCorr_bounds {St Msg C : Type} (s : GameState St Msg C) (Q : Party) :
    (s.afterCorr Q).st = s.st ∧ (s.afterCorr Q).epoch = s.epoch ∧ (s.afterCorr Q).trans = s.trans ∧
    (s.afterCorr Q).chall = s.chall ∧ (s.afterCorr Q).comp.length ≤ s.trans.length + s.comp.length := by
  dsimp only [GameState.afterCorr, GameState.leak]
  exact ⟨rfl, rfl, rfl, rfl, by rw [List.length_append, List.length_map]; exact Nat.add_le_add_right (List.length_filter_le _ _) _⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem lFig8_init_bounds (k : RootKey × BV256) (b : Bool) (Q : Party) :
    ((SM.initState lFigP k b).st Q).tcur = 0 ∧ ∀ v, ((SM.initState lFigP k b).st Q).vS = some v → v.lastIndex = 0 := by
  dsimp only [SM.initState, lFig8, SM.Construction.scheme, SM.Construction.initParty, lFS, FSAEAD.fromAEADPRG]
  cases Q <;> refine ⟨rfl, fun v hv => ?_⟩ <;> [cases hv; (injection hv with hv; subst hv; rfl)]

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem lFig8_send_bounds (st : F8St) (m : LP) (coins : BV256) :
    let out := (lFigP).send st m coins
    out.1.tcur ≤ st.tcur + 1 ∧ out.2.1.1 ≤ st.tcur + 1 ∧
    (∀ v', out.1.vS = some v' → v'.lastIndex ≤ 1 ∨ ∃ v, st.vS = some v ∧ v'.lastIndex = v.lastIndex + 1) ∧
    (out.2.2.1 ≤ 1 ∨ ∃ v, st.vS = some v ∧ out.2.2.1 = v.lastIndex + 1) := by
  dsimp only [lFig8, SM.Construction.scheme, SM.Construction.send]
  by_cases hs : st.id.sendsIn (st.tcur + 1) = true
  · simp only [hs, ↓reduceIte, lFS, FSAEAD.fromAEADPRG]
    exact ⟨le_rfl, le_rfl, fun _ hv' => by injection hv' with hv'; subst hv'; exact Or.inl le_rfl, Or.inl le_rfl⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases hv : st.vS with
    | none => dsimp only []; exact ⟨Nat.le_add_right _ 1, Nat.le_add_right _ 1, fun _ hv' => (by rw [hv] at hv'; cases hv'), Or.inl (Nat.zero_le 1)⟩
    | some v =>
      dsimp only [lFS, FSAEAD.fromAEADPRG]
      exact ⟨Nat.le_add_right _ 1, Nat.le_add_right _ 1, fun _ hv' => by injection hv' with hv'; subst hv'; exact Or.inr ⟨v, rfl, rfl⟩, Or.inr ⟨v, rfl, rfl⟩⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem lFig8_receive_bounds (st st' : F8St) (c : F8Ct) (t i : ℕ) (m : LP)
    (h : (lFigP).receive st c = some (st', t, i, m)) :
    t = c.1.1 ∧ i = c.2.1 ∧ t ≤ st.tcur + 1 ∧ st'.tcur ≤ st.tcur + 1 ∧ st'.vS = st.vS := by
  obtain ⟨rfl, rfl⟩ := lFig8_receive_epoch_index_eq P Dh encPt encT lam idOfP st st' c t i m h
  refine ⟨rfl, rfl, ?_⟩; dsimp only [lFig8, SM.Construction.scheme, SM.Construction.receive] at h
  split at h; · cases h
  rename_i h1; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1
  split at h; · cases h
  rename_i s₁ hs₁
  have hs₁_b : s₁.tcur ≤ st.tcur + 1 ∧ s₁.vS = st.vS := by
    split_ifs at hs₁
    · rcases hc12 : c.1.2 with _ | _ <;> rw [hc12] at hs₁ <;> [cases hs₁; (injection hs₁ with hs₁; subst hs₁; exact ⟨h1.2, rfl⟩)]
    · injection hs₁ with hs₁; subst hs₁; exact ⟨Nat.le_add_right _ 1, rfl⟩
  split at h; · cases h
  rename_i v _
  rcases hfs : (lFSP).receive v c.1 c.2 with _ | ⟨_, _, _⟩ <;> simp only [hfs, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  obtain ⟨rfl, _⟩ := h; exact ⟨h1.2, hs₁_b.1, hs₁_b.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem simBaseClampInv_init (B q : ℕ) (pqA pqB : PQ) (hqB : q + 3 ≤ B) :
    SimBaseClampInv B q (initSim (Pt := Pt) (ℓ := ℓ) pqA pqB) where
  hep _ := by dsimp [initSim]; bound_solve
  htrans _ hr := by simp [initSim] at hr
  hch Q _ hg := by cases Q <;> simp [initSim] at hg; subst hg; dsimp; bound_solve
  hhonest _ hwc := by simp [initSim] at hwc

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem fig8GameClampInv_init (L B q : ℕ) (k : RootKey × BV256) (b : Bool) (hqB : q + 3 ≤ B) (hqL : q ≤ L) :
    Fig8GameClampInv L B q (SM.initState lFigP k b) where
  hmB := hqB; hmL := hqL
  htcur Q := by rw [(lFig8_init_bounds P Dh encPt encT lam k b Q).1]; bound_solve
  hvS Q v hv := by rw [(lFig8_init_bounds P Dh encPt encT lam k b Q).2 v hv]; bound_solve
  hFresh := PosFreshInv.init _ _
  hTrans := by simp [SM.initState, hqL]
  hChall := by simp [SM.initState, hqL]
  hCompU := ⟨[], by simp [hqL], by simp [SM.initState], by simp [SM.initState]⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem fig8GameClampInv_record (L B m qep : ℕ) (gs s₁ : F8G) (Q : Party) (bad isChall : Bool) (msg : LP)
    (coins : BV256) (hfg : Fig8GameClampInv L B (m + 1) gs) (hep : gs.epMgmt 3 (qep + 1) Q bad = some s₁) :
    let out := (lFigP).send (s₁.st Q) msg coins
    Fig8GameClampInv L B m (s₁.record 3 Q out.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, msg, out.2⟩ isChall) ∧
      out.2.1.1 + m + 1 ≤ B ∧ out.2.2.1 + m + 1 ≤ B := by
  obtain ⟨hst, _⟩ := epMgmt_st_b gs s₁ 3 (qep + 1) Q bad hep
  obtain ⟨_, htr, hch, hcp⟩ := epMgmt_bounds gs s₁ 3 (qep + 1) Q bad hep
  obtain ⟨htcur', hc1, hvS', hc2⟩ := lFig8_send_bounds P Dh encPt encT lam (s₁.st Q) msg coins
  have htQ : (s₁.st Q).tcur + (m + 1) + 1 ≤ B := by rw [hst]; exact hfg.htcur Q
  have hvSQ : ∀ v, (s₁.st Q).vS = some v → v.lastIndex + (m + 1) + 1 ≤ B := by rw [hst]; exact hfg.hvS Q
  have hmB := hfg.hmB; have hmL := hfg.hmL
  refine ⟨{
    hmB := by bound_solve, hmL := by bound_solve
    htcur := fun R => by
      dsimp only [GameState.record]; by_cases hR : R = Q
      · cases hR; simp only [Function.update_self]; bound_solve
      · simp only [Function.update_of_ne hR, hst]; have := hfg.htcur R; bound_solve
    hvS := fun R v' hv' => by
      dsimp only [GameState.record] at hv'; by_cases hR : R = Q
      · cases hR; simp only [Function.update_self] at hv'
        rcases hvS' v' hv' with h1 | ⟨v, hv, h2⟩ <;> [bound_solve; (have := hvSQ v hv; bound_solve)]
      · simp only [Function.update_of_ne hR, hst] at hv'; have := hfg.hvS R v' hv'; bound_solve
    hFresh := (hfg.hFresh.epMgmt hep).record 3 Q _ _ isChall rfl
    hTrans := by dsimp only [GameState.record, List.length_cons]; rw [htr]; have := hfg.hTrans; bound_solve
    hChall := by dsimp only [GameState.record]; split_ifs <;> simp only [List.length_cons, hch] <;> (have := hfg.hChall; bound_solve)
    hCompU := by
      rcases hfg.hCompU with ⟨U, hUL, hU1, hU2⟩
      refine ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩ :: U, by simp only [List.length_cons]; bound_solve, ?_, ?_⟩
      · intro p hp; dsimp only [GameState.record] at hp; split_ifs at hp
        · rw [hcp] at hp; exact List.mem_cons_of_mem _ (hU1 p hp)
        · rcases List.mem_cons.mp hp with rfl | hp <;> [exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hU1 p (hcp ▸ hp))]
      · intro r hr; rcases List.mem_cons.mp hr with rfl | hr <;> [exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hU2 r (htr ▸ hr))] },
    by bound_solve, by rcases hc2 with _ | ⟨v, hv, _⟩ <;> [bound_solve; (have := hvSQ v hv; bound_solve)]⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem fig8GameClampInv_transmitImpl (L B m qep : ℕ) (gs gs' : F8G) (Q : Party) (msg : LP)
    (rc : Option (BV256)) (res : Option (F8Ct)) (hfg : Fig8GameClampInv L B (m + 1) gs)
    (hmem : (res, gs') ∈ support ((SM.transmitImpl lFigP 3 (qep + 1) (Q, msg, rc)).run gs)) :
    Fig8GameClampInv L B m gs' ∧ ∀ c, res = some c → c.1.1 + m + 1 ≤ B ∧ c.2.1 + m + 1 ≤ B := by
  unfold SM.transmitImpl at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : gs.win = true; · supp_norm [hw]; exact ⟨hfg.mono (Nat.le_succ m), fun _ => trivial⟩
  simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_liftM_probComp_run, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
  rcases hep : gs.epMgmt 3 (qep + 1) Q bad with _ | s₁ <;> simp only [hep] at hmem
  · supp_norm; exact ⟨hfg.mono (Nat.le_succ m), fun _ => trivial⟩
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
    obtain ⟨hfg', hc1, hc2⟩ := fig8GameClampInv_record P Dh encPt encT lam L B m qep gs s₁ Q bad false msg coins hfg hep
    exact ⟨hfg', fun _ hc => by injection hc with hc; subst hc; exact ⟨hc1, hc2⟩⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem fig8GameClampInv_challImpl (L B m qep : ℕ) (cfg : SM.Config LP) (gs gs' : F8G) (Q : Party)
    (m₀ m₁ : LP) (rc : Option (BV256)) (res : Option (F8Ct)) (hfg : Fig8GameClampInv L B (m + 1) gs)
    (hmem : (res, gs') ∈ support ((SM.challImpl lFigP 3 (qep + 1) cfg (Q, m₀, m₁, rc)).run gs)) :
    Fig8GameClampInv L B m gs' ∧ ∀ c, res = some c → c.1.1 + m + 1 ≤ B ∧ c.2.1 + m + 1 ≤ B := by
  unfold SM.challImpl at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : gs.win = true; · supp_norm [hw]; exact ⟨hfg.mono (Nat.le_succ m), fun _ => trivial⟩
  simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_liftM_probComp_run, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
  rcases hep : gs.epMgmt 3 (qep + 1) Q bad with _ | s₁ <;> simp only [hep] at hmem
  · supp_norm; exact ⟨hfg.mono (Nat.le_succ m), fun _ => trivial⟩
  · by_cases hch : (!(s₁.safeCh 3 Q) || !(cfg.challAllowedIn (s₁.epoch Q))) = true
    · supp_norm [hch]; exact ⟨hfg.mono (Nat.le_succ m), fun _ => trivial⟩
    · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      obtain ⟨hfg', hc1, hc2⟩ := fig8GameClampInv_record P Dh encPt encT lam L B m qep gs s₁ Q bad true
        ((cfg.challMsg (s₁.epoch Q)).getD (if gs.b then m₁ else m₀)) coins hfg hep
      exact ⟨hfg', fun _ hc => by injection hc with hc; subst hc; exact ⟨hc1, hc2⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem Fig8GameClampInv.withWin {L B m : ℕ} {gs : F8G} (h : Fig8GameClampInv L B m gs) (w : Bool) :
    Fig8GameClampInv L B m { gs with win := w } :=
  ⟨h.hmB, h.hmL, h.htcur, h.hvS, h.hFresh.setWin w, h.hTrans, h.hChall, h.hCompU⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem fig8GameClampInv_accept (L B m : ℕ) (gs : F8G) (Q : Party) (c : F8Ct)
    (st' : F8St) (t i : ℕ) (pm : LP) (pos : SM.Pos) (hfg : Fig8GameClampInv L B (m + 1) gs)
    (hrcv : (lFigP).receive (gs.st Q) c = some (st', t, i, pm)) :
    Fig8GameClampInv L B m (gs.accept Q st' pos) ∧ t + m + 1 ≤ B := by
  obtain ⟨_, _, ht_le, hst'_tcur, hst'_vS⟩ := lFig8_receive_bounds P Dh encPt encT lam (gs.st Q) st' c t i pm hrcv
  obtain ⟨_, _, htr_le, hch_le, _⟩ := accept_bounds gs Q st' pos
  have htQ := hfg.htcur Q; have hmB := hfg.hmB; have hmL := hfg.hmL
  refine ⟨{
    hmB := by bound_solve, hmL := by bound_solve
    htcur := fun R => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
      · cases hR; simp only [Function.update_self]; bound_solve
      · simp only [Function.update_of_ne hR]; have := hfg.htcur R; bound_solve
    hvS := fun R v' hv' => by
      dsimp only [GameState.accept, GameState.delete] at hv'; by_cases hR : R = Q
      · cases hR; simp only [Function.update_self, hst'_vS] at hv'; have := hfg.hvS Q v' hv'; bound_solve
      · simp only [Function.update_of_ne hR] at hv'; have := hfg.hvS R v' hv'; bound_solve
    hFresh := hfg.hFresh.accept Q st' pos
    hTrans := by have := hfg.hTrans; bound_solve
    hChall := by have := hfg.hChall; bound_solve
    hCompU := let ⟨U, hUL, hU1, hU2⟩ := hfg.hCompU
      ⟨U, by bound_solve, fun p hp => hU1 p (List.mem_of_mem_filter hp), fun r hr => hU2 r (List.mem_of_mem_filter hr)⟩ },
    by bound_solve⟩

omit [SampleableType PQC] in
private theorem fig8GameClampInv_deliverImpl (L B m : ℕ) (gs gs' : F8G) (Q : Party) (c : F8Ct)
    (res : Option (RecvResult LP)) (hfg : Fig8GameClampInv L B (m + 1) gs)
    (hmem : (res, gs') ∈ support ((SM.deliverImpl lFigP SM.Config.h1 (Q, c)).run gs)) :
    Fig8GameClampInv L B m gs' ∧ ∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B := by
  unfold SM.deliverImpl at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : gs.win = true; · supp_norm [hw]; exact ⟨hfg.mono (Nat.le_succ m), fun _ _ _ => trivial⟩
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at hmem
  rcases htr : gs.inTransit Q.other c with _ | r <;> simp only [htr] at hmem
  · supp_norm; exact ⟨hfg.mono (Nat.le_succ m), fun _ _ _ => trivial⟩
  rcases hrcv : (lFigP).receive (gs.st Q) c with _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
  · split_ifs at hmem <;> (supp_norm; exact ⟨(hfg.mono (Nat.le_succ m)).withWin _, fun _ _ _ hc => by cases hc⟩)
  · obtain ⟨hfg', ht'⟩ := fig8GameClampInv_accept P Dh encPt encT lam L B m gs Q c st' t' i' m' r.pos hfg hrcv
    split_ifs at hmem <;> (supp_norm; exact ⟨hfg'.withWin _, fun _ _ _ hc => by cases hc; exact ht'⟩)

omit [SampleableType PQC] in
private theorem fig8GameClampInv_injectImpl (L B m qep : ℕ) (gs gs' : F8G) (Q : Party) (c : F8Ct)
    (res : Option (RecvResult LP)) (hfg : Fig8GameClampInv L B (m + 1) gs)
    (hmem : (res, gs') ∈ support ((SM.injectImpl lFigP 3 (qep + 1) SM.Config.h1 (Q, c)).run gs)) :
    Fig8GameClampInv L B m gs' ∧ ∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B := by
  unfold SM.injectImpl at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3)) = true
  · supp_norm [hw]; exact ⟨hfg.mono (Nat.le_succ m), fun _ _ _ => trivial⟩
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at hmem
  rcases hrcv : (lFigP).receive (gs.st Q) c with _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
  · supp_norm; exact ⟨hfg.mono (Nat.le_succ m), fun _ _ _ hc => by cases hc⟩
  by_cases hqep : qep + 1 + 1 < t'
  · supp_norm [hqep]; exact ⟨hfg.mono (Nat.le_succ m), fun _ _ _ hc => by cases hc⟩
  simp only [hqep, ↓reduceIte] at hmem
  obtain ⟨hfg', ht'⟩ := fig8GameClampInv_accept P Dh encPt encT lam L B m gs Q c st' t' i' m' ⟨Q.other, t', i'⟩ hfg hrcv
  by_cases htriv : gs.trivial 3 ⟨Q.other, t', i'⟩ = true
  · supp_norm [htriv]; exact ⟨hfg', fun _ _ _ hc => by cases hc; exact ht'⟩
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
    split_ifs at hmem <;> (supp_norm; exact ⟨(hfg.mono (Nat.le_succ m)).withWin _, fun _ _ _ hc => by cases hc⟩)

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem fig8GameClampInv_corrImpl (L B m : ℕ) (gs gs' : F8G) (Q : Party) (res : Option (F8St))
    (hfg : Fig8GameClampInv L B (m + 1) gs)
    (hmem : (res, gs') ∈ support ((SM.corrImpl (St := F8St) (Msg := LP) (C := F8Ct) Q).run gs)) :
    Fig8GameClampInv L B m gs' := by
  unfold SM.corrImpl at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : (gs.win || !(gs.corrAllowed Q)) = true; · supp_norm [hw]; exact hfg.mono (Nat.le_succ m)
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at hmem; supp_norm
  obtain ⟨hst, _, htr, hch, _⟩ := afterCorr_bounds gs Q
  have hmB := hfg.hmB; have hmL := hfg.hmL; have htr0 := hfg.hTrans; have hch0 := hfg.hChall
  exact {
    hmB := by bound_solve, hmL := by bound_solve
    htcur := fun R => by rw [hst]; have := hfg.htcur R; bound_solve
    hvS := fun R v hv => by rw [hst] at hv; have := hfg.hvS R v hv; bound_solve
    hFresh := hfg.hFresh.afterCorr Q, hTrans := by rw [htr]; bound_solve, hChall := by rw [hch]; bound_solve
    hCompU := by
      rcases hfg.hCompU with ⟨U, hUL, hU1, hU2⟩
      refine ⟨U, by bound_solve, fun p hp => ?_, fun r hr => hU2 r (htr ▸ hr)⟩
      dsimp only [GameState.afterCorr, GameState.leak] at hp; simp only [List.mem_append, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨r, ⟨hr, _⟩, rfl⟩ | hp <;> [exact hU2 r hr; exact hU1 p hp] }

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem ghostChain_accept_epoch (g : GhostChain) (i : ℕ) : (g.accept i).epoch = g.epoch := by
  unfold GhostChain.accept; split_ifs <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem mem_modify_accept_epoch (cs : List GhostChain) (ci i : ℕ)
    {g' : GhostChain} (hg' : g' ∈ cs.modify ci (·.accept i)) : ∃ g ∈ cs, g'.epoch = g.epoch := by
  induction cs generalizing ci with
  | nil => simp at hg'
  | cons g gs ih =>
    cases ci with
    | zero =>
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact ⟨g, List.mem_cons_self, ghostChain_accept_epoch g i⟩
      · exact ⟨g', List.mem_cons_of_mem g hg', rfl⟩
    | succ ci =>
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact ⟨g', List.mem_cons_self, rfl⟩
      · obtain ⟨g₀, hg₀, heq⟩ := ih ci hg'; exact ⟨g₀, List.mem_cons_of_mem g hg₀, heq⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem onAcceptPure_clampInv (qep B m : ℕ) (Q : Party) (w : Wire)
    (isDel : Bool) (t i : ℕ) (msg : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (st : SS) (hInv : SimBaseClampInv B m st) (ht : t + m + 1 ≤ B) :
    SimBaseClampInv B m (onAcceptPure qep Q w isDel t i msg ci? T pq' st).2 := by
  have hacc : ∀ (pos : SM.Pos), pos.epoch + m + 1 ≤ B →
      SimBaseClampInv B m { st with
        chains := Function.update st.chains Q (match ci? with
          | some ci => (st.chains Q).modify ci (·.accept i) | none => pushChain (st.chains Q) (GhostChain.accept ⟨some T, t, 0, []⟩ i)),
        pq := Function.update st.pq Q pq', unackA := st.unackA && Q != Party.A, mir := st.mir.accept Q () pos } := fun pos hpos => by
    obtain ⟨hep_le, _, _, _, _⟩ := accept_bounds st.mir Q () pos
    refine ⟨fun R => by have := hep_le R; have := hInv.hep R; bound_solve,
      fun r hr => hInv.htrans r (List.mem_of_mem_filter hr), fun R g' hg' => ?_, hInv.hhonest⟩
    dsimp only [] at hg'; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self] at hg'
      rcases ci? with _ | ci
      · rcases (List.mem_append.mp (List.mem_of_mem_drop hg')).symm.imp List.mem_singleton.mp id with rfl | hg'
        · rw [ghostChain_accept_epoch]; exact ht
        · exact hInv.hch R g' hg'
      · obtain ⟨g, hg, heq⟩ := mem_modify_accept_epoch (st.chains R) ci i hg'; rw [heq]; exact hInv.hch R g hg
    · simp only [Function.update_of_ne hR] at hg'; exact hInv.hch R g' hg'
  unfold onAcceptPure; cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> [exact hInv; exact hacc ⟨Q.other, t, i⟩ ht; exact ⟨hInv.hep, hInv.htrans, hInv.hch, hInv.hhonest⟩]
  · simp only [↓reduceIte]
    rcases hin : st.mir.inTransit Q.other w with _ | r
    · exact hInv
    · exact hacc r.pos (hInv.htrans r (List.mem_of_find?_eq_some hin))

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem onAnswerPure_clampInv (qep B m : ℕ) (Q : Party) (w : Wire)
    (isDel : Bool) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) (res : Option (RecvResult LP))
    (st : SS) (hInv : SimBaseClampInv B m st)
    (hres : ∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B) :
    SimBaseClampInv B m (onAnswerPure qep Q w isDel ci? T pq' res st).2 := by
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · exact hInv
  · exact hInv
  · exact onAcceptPure_clampInv qep B m Q w isDel t i ((pm.map (·.2)).getD default) ci? T pq' st hInv (hres t i pm rfl)

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem scPostSendPure_clampInv {B m : ℕ} {sC : SC} {s₁ : MGS} {Q : Party} {qep : ℕ} {hasCoins : Bool}
    (hep : sC.base.mir.epMgmt 3 qep Q hasCoins = some s₁) (m₀ : Plain ℓ) (isChall : Bool)
    (pq' : PQ) (pn : BitVec 32) (c : F8Ct) (hInv : SimBaseClampInv B (m + 1) sC.base)
    (hc : c.1.1 + m + 1 ≤ B ∧ c.2.1 + m + 1 ≤ B) :
    SimBaseClampInv B m (scPostSendPure P Dh encPt encT lam sC s₁ Q m₀ isChall pq' pn c).base := by
  have hInv0 := hInv.mono (Nat.le_succ m)
  obtain ⟨hep_le, htr_eq, _, _⟩ := epMgmt_bounds sC.base.mir s₁ 3 qep Q hasCoins hep
  exact {
    hep := fun R => by dsimp only [scPostSendPure, GameState.record]; have := hep_le R; have := hInv.hep R; bound_solve
    htrans := fun r hr => by
      dsimp only [scPostSendPure, GameState.record] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · have := hep_le Q; have := hInv.hep Q; bound_solve
      · exact hInv0.htrans r (htr_eq ▸ hr)
    hch := hInv0.hch
    hhonest := fun wc hwc => by
      dsimp only [scPostSendPure] at hwc
      rcases List.mem_cons.mp hwc with rfl | hwc <;> [exact hc; exact hInv0.hhonest wc hwc] }

omit [SampleableType PQC] in
private theorem evalCKClamp_epoch_le (B : ℕ) (sC : SC) (Q : Party) (w : Wire)
    (c c' : F8Ct) (t i : ℕ) (pm : LP) (h : evalCKClamp P Dh encPt encT lam B sC Q w c c' = some (some (t, i, pm))) :
    t ≤ c'.1.1 := by
  unfold evalCKClamp predictReceive at h; dsimp only [Option.orElse] at h
  rcases hk : Kept.eval (fig := fig8Clamp B lFigP) (fs := fsClampSim B lFSP) c' (sC.kept Q) with _ | _ <;> rw [hk] at h
  · rcases hs : sentEval (fs := fsClampSim B lFSP) sC.sent c c' with _ | _ <;> rw [hs] at h
    · rcases hks : snapshotMessageKeySeed P sC.snaps Q c.1.1 w with _ | seed <;> rw [hks] at h
      · cases h
      · injection h with h; dsimp only [simKDecryptFig8, decryptWithKnownSeed] at h
        rcases hl : lPubOf P.codec c'.2.2 with _ | _ <;> simp only [hl, reduceCtorEq] at h
        rcases htr : SignalMessage.tryFrom P.codec w with _ | msg <;> simp only [htr, reduceCtorEq] at h
        split_ifs at h <;> try cases h
        all_goals
          rcases hdec : aesCbcDecrypt P.C.D (deriveMessageKeys P.C.F (some c'.2.2.2) seed).1.1
              (deriveMessageKeys P.C.F (some c'.2.2.2) seed).1.2 msg.ciphertext with _ | _ <;>
            simp only [hdec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          bound_solve
    · injection h with h; subst h; unfold sentEval at hs
      rcases hfind : sC.sent.find? (fun e => decide (e.1 = c)) with _ | e <;> simp only [hfind, Option.map, reduceCtorEq] at hs
      rcases hfs : (fsClampSim B lFSP).receive ⟨e.2.chainKey, e.2.lastIndex, []⟩ c'.1 c'.2 with _ | ⟨_, _, _⟩ <;>
        simp only [hfs, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
      bound_solve
  · injection h with h; subst h; unfold Kept.eval at hk
    rcases hfull : (sC.kept Q).full with _ | st <;> simp only [hfull, Option.map] at hk
    · rcases hrs : (sC.kept Q).rs c'.1.1 with _ | v <;> simp only [hrs, reduceCtorEq] at hk
      rcases hfs : (fsClampSim B lFSP).receive v c'.1 c'.2 with _ | ⟨_, _, _⟩ <;>
        simp only [hfs, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk
      bound_solve
    · dsimp only [fig8Clamp] at hk
      rcases hfig : (lFigP).receive st c' with _ | ⟨st', t_out, i_out, pm'⟩ <;>
        simp only [hfig, Option.map, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk
      obtain ⟨rfl, _⟩ := lFig8_receive_epoch_index_eq P Dh encPt encT lam idOfP st st' c' t_out i_out pm' hfig
      bound_solve

private structure SemHookClampInv {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (B : ℕ) (ExClampInv : ℕ → Ex → Prop) (sh : SemHook PQC Pt ℓ T Ex) : Prop where
  mono : ∀ {m₁ m₂ ex}, m₁ ≤ m₂ → ExClampInv m₂ ex → ExClampInv m₁ ex
  onSendCoins_inv : ∀ {m Q rq ex}, ExClampInv m ex → ∀ y ∈ support (sh.onSendCoins Q rq ex), ExClampInv m y.1 ∧ ExClampInv m y.2
  onTr_inv : ∀ {m Q msg rc ex}, ExClampInv (m + 1) ex →
    ∀ y ∈ support (sh.onTr Q msg rc ex), ExClampInv m y.2 ∧ ∀ c, y.1 = some c → c.1.1 + m + 1 ≤ B ∧ c.2.1 + m + 1 ≤ B
  onCh_inv : ∀ {m Q m₀ m₁ rc ex}, ExClampInv (m + 1) ex →
    ∀ y ∈ support (sh.onCh Q m₀ m₁ rc ex), ExClampInv m y.2 ∧ ∀ c, y.1 = some c → c.1.1 + m + 1 ≤ B ∧ c.2.1 + m + 1 ≤ B
  onDl_inv : ∀ {m Q c ex}, c.1.1 ≤ B ∧ c.2.1 ≤ B → ExClampInv (m + 1) ex →
    ∀ y ∈ support (sh.onDl Q c ex), ExClampInv m y.2 ∧ ∀ t i pm, y.1 = some (.accepted t i pm) → t + m + 1 ≤ B
  onIj_inv : ∀ {m Q c ex}, c.1.1 ≤ B ∧ c.2.1 ≤ B → ExClampInv (m + 1) ex →
    ∀ y ∈ support (sh.onIj Q c ex), ExClampInv m y.2 ∧ ∀ t i pm, y.1 = some (.accepted t i pm) → t + m + 1 ≤ B
  onCr_inv : ∀ {m Q ex}, ExClampInv (m + 1) ex → ∀ y ∈ support (sh.onCr Q ex), ExClampInv m y.2
  onProbe_inv : ∀ {m Q c' ex}, ExClampInv (m + 1) ex → ∀ ex' ∈ support (sh.onProbe Q c' ex), ExClampInv m ex'
  onDeliverPost_inv : ∀ {m Q j? rr ex}, ExClampInv m ex → ∀ ex' ∈ support (sh.onDeliverPost Q j? rr ex), ExClampInv m ex'

section ClampInvPres
variable {ι : Type} {T : OracleSpec ι} {Ex : Type} {B : ℕ} {ExClampInv : ℕ → Ex → Prop}
  {sh : SemHook PQC Pt ℓ T Ex}

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem semSendHook_preserves_clampInv (h_clamp : SemHookClampInv B ExClampInv sh)
    (m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (hBase : SimBaseClampInv B (m + 1) sC₀.base) (hEx : ExClampInv (m + 1) ex₀) :
    ∀ x ∈ support (semSendHook P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r), SimBaseClampInv B m x.2.1.base ∧ ExClampInv m x.2.2 :=
  semSendHook_support_elim P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r
    ⟨hBase.mono (Nat.le_succ m), h_clamp.mono (Nat.le_succ m) hEx⟩
    (fun _ _ _ _ _ _ hsc => ⟨hBase.mono (Nat.le_succ m), h_clamp.mono (Nat.le_succ m) (h_clamp.onSendCoins_inv hEx _ hsc).2⟩)
    (fun _ _ _ exOk _ pq' _ c ex₂ hep hsc hq => by
      have hOk := (h_clamp.onSendCoins_inv hEx _ hsc).1
      have hEx2 : ExClampInv m ex₂ ∧ c.1.1 + m + 1 ≤ B ∧ c.2.1 + m + 1 ≤ B := by
        rcases chal with _ | _
        · have ⟨h1, h2⟩ := h_clamp.onTr_inv hOk (some c, ex₂) hq; exact ⟨h1, h2 c rfl⟩
        · have ⟨h1, h2⟩ := h_clamp.onCh_inv hOk (some c, ex₂) hq; exact ⟨h1, h2 c rfl⟩
      exact ⟨scPostSendPure_clampInv P Dh encPt encT lam hep m₀ chal.isSome pq' _ c hBase hEx2.2, hEx2.1⟩)

omit [SampleableType PQC] in
private theorem semFwdAnswerHook_preserves_clampInv (h_clamp : SemHookClampInv B ExClampInv sh) (m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c' : F8Ct)
    (hc' : c'.1.1 ≤ B ∧ c'.2.1 ≤ B) (hBase : SimBaseClampInv B m sC₀.base) (hEx : ExClampInv (m + 1) ex₀) :
    ∀ x ∈ support (semFwdAnswerHook P Dh encPt encT lam sh qep sC₀ ex₀ Q w isDel ci? Tpk pq' c'),
      SimBaseClampInv B m x.2.1.base ∧ ExClampInv m x.2.2 := by
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semFwdAnswerHook at hx
  rw [mem_support_bind_iff] at hx; obtain ⟨⟨res, ex'⟩, hq, hx⟩ := hx; supp_norm
  have hq' : ExClampInv m ex₁ ∧ ∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B := by
    split_ifs at hq <;> [exact h_clamp.onDl_inv hc' hEx (res, ex₁) hq; exact h_clamp.onIj_inv hc' hEx (res, ex₁) hq]
  exact ⟨onAnswerPure_clampInv qep B m Q w isDel ci? Tpk pq' res sC₀.base hBase hq'.2, hq'.1⟩

omit [DecidableEq Pt] [SampleableType PQC] in
private theorem semResyncHook_preserves_clampInv (h_clamp : SemHookClampInv B ExClampInv sh) (m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c : F8Ct) (r : Option (ℕ × ℕ × LP))
    (hc : c.1.1 ≤ B ∧ c.2.1 ≤ B) (hr : ∀ t i pm, r = some (t, i, pm) → t + m + 1 ≤ B)
    (hBase : SimBaseClampInv B m sC₀.base) (hEx : ExClampInv (m + 1) ex₀) :
    ∀ x ∈ support (semResyncHook P Dh encPt encT lam sh qep sC₀ ex₀ Q w ci? Tpk pq' c r),
      SimBaseClampInv B m x.2.1.base ∧ ExClampInv m x.2.2 := by
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semResyncHook at hx
  rcases r with _ | ⟨t, i, pub, m'⟩; · supp_norm; exact ⟨hBase, h_clamp.mono (Nat.le_succ m) hEx⟩
  rw [mem_support_bind_iff] at hx; obtain ⟨⟨res, ex'⟩, hdl, hx⟩ := hx
  have hEx' := (h_clamp.onDl_inv hc hEx (res, ex') hdl).1
  rcases res with _ | (_ | ⟨_, _, _⟩) <;> supp_norm
  · exact ⟨hBase, hEx'⟩
  · exact ⟨hBase, hEx'⟩
  · exact ⟨onAcceptPure_clampInv qep B m Q w true t i m' ci? Tpk pq' sC₀.base hBase (hr t i (pub, m') ⟨rfl, rfl, rfl⟩), hEx'⟩

omit [SampleableType PQC] in
private theorem semFwdHook_preserves_clampInv (h_clamp : SemHookClampInv B ExClampInv sh) (m qep : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (honestC : Option (F8Ct)) (c' : F8Ct) (hhc : ∀ c, honestC = some c → c.1.1 ≤ B ∧ c.2.1 ≤ B)
    (hc' : c'.1.1 + m + 1 ≤ B ∧ c'.2.1 ≤ B) (hBase : SimBaseClampInv B m sC₀.base) (hEx : ExClampInv (m + 1) ex₀) :
    ∀ x ∈ support (semFwdHook P Dh encPt encT lam sh qep B sC₀ ex₀ Q w isDel ci? Tpk pq' honestC c'),
      SimBaseClampInv B m x.2.1.base ∧ ExClampInv m x.2.2 := by
  have hc'0 : c'.1.1 ≤ B ∧ c'.2.1 ≤ B := ⟨by bound_solve, hc'.2⟩
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semFwdHook at hx
  rcases hhc_eq : honestC with _ | c <;> simp only [hhc_eq] at hx
  · exact semFwdAnswerHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep sC₀ ex₀ Q w isDel ci? Tpk pq' c' hc'0 hBase hEx _ hx
  · split_ifs at hx
    · rcases hev : evalCKClamp P Dh encPt encT lam B sC₀ Q w c c' with _ | r <;> simp only [hev] at hx
      · supp_norm; exact ⟨hBase, h_clamp.onProbe_inv hEx ex₁ ‹_›⟩
      · refine semResyncHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep sC₀ ex₀ Q w ci? Tpk pq' c r (hhc c hhc_eq)
          (fun t i pm hr => by subst hr; have := evalCKClamp_epoch_le P Dh encPt encT lam B sC₀ Q w c c' t i pm hev; bound_solve) hBase hEx _ hx
    · exact semFwdAnswerHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep sC₀ ex₀ Q w isDel ci? Tpk pq' c' hc'0 hBase hEx _ hx

omit [SampleableType PQC] in
private theorem semRecvHook_preserves_clampInv (h_clamp : SemHookClampInv B ExClampInv sh) (m qep : ℕ) (h232 : 2 ^ 32 ≤ B) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (w : Wire) (isDel : Bool) (hBase : SimBaseClampInv B (m + 1) sC₀.base) (hEx : ExClampInv (m + 1) ex₀) :
    ∀ x ∈ support (semRecvHook P Dh encPt encT decT lam sh qep B sC₀ ex₀ Q w isDel),
      SimBaseClampInv B m x.2.1.base ∧ ExClampInv m x.2.2 := by
  have hBase0 := hBase.mono (Nat.le_succ m); have hEx0 := h_clamp.mono (Nat.le_succ m) hEx
  have hBaseAmb : SimBaseClampInv B m (ambOf sC₀ Q).base := by
    dsimp [ambOf]; split_ifs <;> exact ⟨hBase0.hep, hBase0.htrans, hBase0.hch, hBase0.hhonest⟩
  set honC := (sC₀.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
  have hhc : ∀ c, honC = some c → c.1.1 + m + 1 ≤ B ∧ c.2.1 ≤ B := fun c hc => by
    rw [Option.map_eq_some_iff] at hc; rcases hc with ⟨wc, hmem, rfl⟩
    have := hBase.hhonest wc (List.mem_of_find?_eq_some hmem); exact ⟨by bound_solve, by bound_solve⟩
  have hhc0 : ∀ c, honC = some c → c.1.1 ≤ B ∧ c.2.1 ≤ B := fun c hc => ⟨by have := (hhc c hc).1; bound_solve, (hhc c hc).2⟩
  have hmkC : ∀ (lct : ℕ × LibsignalCiphertextWithSalt32) (t : ℕ) (T1 : Option Pt), lct.1 ≤ B → t + m + 1 ≤ B →
      let c' := match honC with | some c => if c.2.2.2 = lct.2.2 then c else ((t, T1), lct) | none => ((t, T1), lct)
      c'.1.1 + m + 1 ≤ B ∧ c'.2.1 ≤ B := fun lct t T1 hlct ht => by
    dsimp only []; rcases hfc : honC with _ | c
    · exact ⟨ht, hlct⟩
    · dsimp only []; split_ifs <;> [exact hhc c hfc; exact ⟨ht, hlct⟩]
  exact semRecvHook_support_elim P Dh encPt encT decT lam sh qep B sC₀ ex₀ Q w isDel (fun _ => ⟨hBase0, hEx0⟩) (fun _ => ⟨hBaseAmb, hEx0⟩)
    (fun pq' _ pk _ lct hparse ⟨_, sC₁, ex₁⟩ hx => by
      have hlct : lct.1 ≤ B := (simParseRecvC_bounds P decT (partyEnc Q) (sC₀.base.pq Q) w hparse).2.trans h232
      have hep1 : (sC₀.base.mir.epoch Q + 1) + m + 1 ≤ B := by have := hBase.hep Q; bound_solve
      unfold semFwdEvictHook at hx; split_ifs at hx
      · supp_norm; exact ⟨hBaseAmb, h_clamp.onProbe_inv hEx ex₁ ‹_›⟩
      · exact semFwdAnswerHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep _ ex₀ Q w isDel none pk pq' _
          ⟨by dsimp only []; bound_solve, hlct⟩ hBaseAmb hEx _ hx)
    (fun _ _ pk T lct hparse =>
      have hlct : lct.1 ≤ B := (simParseRecvC_bounds P decT (partyEnc Q) (sC₀.base.pq Q) w hparse).2.trans h232
      have hep1 : (sC₀.base.mir.epoch Q + 1) + m + 1 ≤ B := by have := hBase.hep Q; bound_solve
      semFwdHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep _ ex₀ Q w isDel none pk _ _ _ hhc0
        (hmkC lct (sC₀.base.mir.epoch Q + 1) (some T) hlct hep1) hBaseAmb hEx)
    (fun _ _ pk T? lct ci hparse => by
      have hlct : lct.1 ≤ B := (simParseRecvC_bounds P decT (partyEnc Q) (sC₀.base.pq Q) w hparse).2.trans h232
      have hgep : ((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch + m + 1 ≤ B := by
        rw [List.getD_eq_getElem?_getD]; rcases h : (sC₀.base.chains Q)[ci]? with _ | g
        · have := hBase.hep Q; dsimp only [Option.getD]; bound_solve
        · have := hBase.hch Q g (List.mem_of_getElem? h); dsimp only [Option.getD]; bound_solve
      exact semFwdHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep sC₀ ex₀ Q w isDel (some ci) pk _ _ _ hhc0
        (hmkC lct ((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch T? hlct hgep) hBase0 hEx)

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem semCorrHook_preserves_clampInv (h_clamp : SemHookClampInv B ExClampInv sh) (m : ℕ) (sC₀ : SC) (ex₀ : Ex) (Q : Party)
    (hBase : SimBaseClampInv B (m + 1) sC₀.base) (hEx : ExClampInv (m + 1) ex₀) :
    ∀ x ∈ support (semCorrHook P Dh encT sh sC₀ ex₀ Q), SimBaseClampInv B m x.2.1.base ∧ ExClampInv m x.2.2 := by
  have hBase0 := hBase.mono (Nat.le_succ m); have hEx0 := h_clamp.mono (Nat.le_succ m) hEx
  rintro ⟨_, sC₁, ex₁⟩ hx; unfold semCorrHook at hx
  by_cases href : (sC₀.base.stopped || sC₀.base.mir.win || !(sC₀.base.mir.corrAllowed Q) ||
      inReceiveOnlyEpoch sC₀.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC₀.base.mir Q)) = true
  · supp_norm [href]; exact ⟨hBase0, hEx0⟩
  · simp only [href, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hx
    obtain ⟨⟨res, ex'⟩, hcr, hx⟩ := hx; have hEx' := h_clamp.onCr_inv hEx (res, ex') hcr
    rcases res with _ | fig8st; · supp_norm; exact ⟨hBase0, hEx'⟩
    supp_norm
    refine ⟨{ hep := hBase0.hep, htrans := hBase0.htrans, hhonest := hBase0.hhonest, hch := fun R g' hg' => ?_ }, hEx'⟩
    dsimp only [] at hg'; split_ifs at hg'
    · rcases hγ : fig8st.γ with _ | x <;> simp only [hγ] at hg'
      · exact hBase0.hch R g' hg'
      · by_cases hR : R = Party.A
        · subst hR; simp only [Function.update_self, List.mem_map] at hg'
          obtain ⟨g, hg, hge⟩ := hg'; rw [show g'.epoch = g.epoch by split_ifs at hge <;> (subst hge; rfl)]
          exact hBase0.hch Party.A g hg
        · simp only [Function.update_of_ne hR] at hg'; exact hBase0.hch R g' hg'
    · exact hBase0.hch R g' hg'

omit [SampleableType PQC] in
private theorem semHandleHook_preserves_clampInv (h_clamp : SemHookClampInv B ExClampInv sh) (m qep : ℕ) (h232 : 2 ^ 32 ≤ B)
    (t : (SM.spec (GhostState PQ) (Plain ℓ) PQC (Wire)).Domain) (sC₀ : SC) (ex₀ : Ex)
    (hBase : SimBaseClampInv B (m + 1) sC₀.base) (hEx : ExClampInv (m + 1) ex₀) :
    ∀ x ∈ support (semHandleHook P Dh encPt encT decT lam sh qep B t sC₀ ex₀),
      SimBaseClampInv B m x.2.1.base ∧ ExClampInv m x.2.2 := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact semSendHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep sC₀ ex₀ Q m₀ none r hBase hEx
  · exact semSendHook_preserves_clampInv P Dh encPt encT lam h_clamp m qep sC₀ ex₀ Q m₀ (some m₁) r hBase hEx
  · rintro ⟨rr0, sC₁, ex₁⟩ hx; unfold semHandleHook at hx
    rw [mem_support_bind_iff] at hx; obtain ⟨⟨rr, sC', ex'⟩, hrec, hx⟩ := hx; supp_norm
    obtain ⟨hB', hE'⟩ := semRecvHook_preserves_clampInv P Dh encPt encT decT lam h_clamp m qep h232 sC₀ ex₀ Q w true hBase hEx (rr0, sC₁, ex') hrec
    exact ⟨hB', h_clamp.onDeliverPost_inv hE' ex₁ ‹_›⟩
  · exact semRecvHook_preserves_clampInv P Dh encPt encT decT lam h_clamp m qep h232 sC₀ ex₀ Q w false hBase hEx
  · exact semCorrHook_preserves_clampInv P Dh encT h_clamp m sC₀ ex₀ Q hBase hEx

end ClampInvPres

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem fig8GameClampInv_of_fig8GsEnc_eq {L B m : ℕ} {g₁ g₂ : F8G} (h : Fig8GameClampInv L B m g₁)
    (heq : fig8GsEnc (PQ := PQ) (PQC := PQC) g₁ = fig8GsEnc (PQ := PQ) (PQC := PQC) g₂) :
    Fig8GameClampInv L B m g₂ := by
  have hst : ∀ Q : Party, g₂.st Q = g₁.st Q := fun Q => by
    injection heq with hst_eq _; injection hst_eq with hA hB; cases Q <;> [exact hA.symm; exact hB.symm]
  have hmir : fig8MirEnc (PQ := PQ) (PQC := PQC) g₁ = fig8MirEnc (PQ := PQ) (PQC := PQC) g₂ := by injection heq
  have hep_eq : ∀ R : Party, g₂.epoch R = g₁.epoch R := fun R => by
    have h1 := congrArg (fun x => x.2.2.1) hmir; cases R <;> [exact (Prod.mk.inj h1).1.symm; exact (Prod.mk.inj h1).2.symm]
  have hidx_eq : ∀ R : Party, g₂.idx R = g₁.idx R := fun R => by
    have h1 := congrArg (fun x => x.2.2.2.1) hmir; cases R <;> [exact (Prod.mk.inj h1).1.symm; exact (Prod.mk.inj h1).2.symm]
  have htr_eq : g₂.trans = g₁.trans := by
    have h1 := congrArg (fun x => x.2.2.2.2.2.1.map (fun rE => (⟨posDec rE.1, rE.2.1, rE.2.2⟩ : Record LP (F8Ct)))) hmir
    simp only [fig8MirEnc, List.map_map, Function.comp_def, fig8RecEnc, posDec_posEnc, List.map_id'] at h1
    exact h1.symm
  have hch : g₂.chall.length = g₁.chall.length := by
    simpa [fig8MirEnc] using (congrArg (fun x => x.2.2.2.2.2.2.1.length) hmir).symm
  have hcp_dedup : g₂.comp.dedup = g₁.comp.dedup := by
    have h1 := congrArg (fun x => x.2.2.2.2.2.2.2.1.map posDec) hmir
    simp only [fig8MirEnc, List.map_map, Function.comp_def, posDec_posEnc, List.map_id'] at h1
    exact h1.symm
  have hcp_mem : ∀ p : SM.Pos, p ∈ g₂.comp ↔ p ∈ g₁.comp := fun p => by rw [← List.mem_dedup, hcp_dedup, List.mem_dedup]
  exact {
    hmB := h.hmB, hmL := h.hmL
    htcur := fun Q => by rw [hst Q]; exact h.htcur Q
    hvS := fun Q v hv => by rw [hst Q] at hv; exact h.hvS Q v hv
    hFresh := ⟨fun r hr => by rw [hep_eq, hidx_eq]; exact h.hFresh.1 r (htr_eq ▸ hr),
      fun p hp => by rw [hep_eq, hidx_eq]; exact h.hFresh.2 p ((hcp_mem p).mp hp)⟩
    hTrans := by rw [htr_eq]; exact h.hTrans
    hChall := by rw [hch]; exact h.hChall
    hCompU := let ⟨U, hUL, hU1, hU2⟩ := h.hCompU; ⟨U, hUL, fun p hp => hU1 p ((hcp_mem p).mp hp), fun r hr => hU2 r (htr_eq ▸ hr)⟩ }

private def KemExtraClampInv (L B m : ℕ) (ex : KemExtraRaw PQ PQC Pt ℓ) : Prop :=
  ∃ g tr, ex = kemExtraEnc (PQC := PQC) P g tr ∧ Fig8GameClampInv L B m g

private theorem kemFailSemHookClampInv (L qep B : ℕ) :
    SemHookClampInv B (KemExtraClampInv (PQC := PQC) P L B) (KFHook L qep B) := by
  have hMap : ∀ {α} {c : ProbComp (α × F8G)} {tr : KFTrack} {y : α × KemExtraRaw PQ PQC Pt ℓ},
      y ∈ support (Prod.map id (fun g' => kemExtraEnc P g' tr) <$> c) →
      ∃ g', (y.1, g') ∈ support c ∧ y.2 = kemExtraEnc P g' tr := by
    rintro _ _ _ ⟨r, ex'⟩ hy; rw [support_map, Set.mem_image] at hy
    obtain ⟨⟨r', g'⟩, hmem, hEq⟩ := hy; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨g', hmem, rfl⟩
  exact {
  mono := by rintro _ _ _ hle ⟨g, tr, rfl, hg⟩; exact ⟨g, tr, rfl, hg.mono hle⟩
  onSendCoins_inv := by
    rintro _ _ _ _ ⟨g, tr, rfl, hg⟩ _ hy; rw [kemFailSemHook_onSendCoins_eq] at hy; supp_norm; exact ⟨⟨g, _, rfl, hg⟩, ⟨g, _, rfl, hg⟩⟩
  onTr_inv := by
    rintro m Q msg rc _ ⟨g, tr, rfl, hg⟩ ⟨res, ex'⟩ hy
    rw [kemFailSemHook_onTr_eq P Dh encPt encT decT lam K toKemCoins L qep B Q msg rc g tr (by have := hg.htcur Q; bound_solve) hg.hFresh] at hy
    obtain ⟨g', hmem, rfl⟩ := hMap hy
    obtain ⟨hg', hc⟩ := fig8GameClampInv_transmitImpl P Dh encPt encT lam L B m qep g g' Q msg rc res hg hmem
    exact ⟨⟨g', tr, rfl, hg'⟩, hc⟩
  onCh_inv := by
    rintro m Q m₀ m₁ rc _ ⟨g, tr, rfl, hg⟩ ⟨res, ex'⟩ hy
    rw [kemFailSemHook_onCh_eq P Dh encPt encT decT lam K toKemCoins L qep B Q m₀ m₁ rc g tr (by have := hg.htcur Q; bound_solve) hg.hFresh] at hy
    obtain ⟨g', hmem, rfl⟩ := hMap hy
    obtain ⟨hg', hc⟩ := fig8GameClampInv_challImpl P Dh encPt encT lam L B m qep SM.Config.h1 g g' Q m₀ m₁ rc res hg hmem
    exact ⟨⟨g', tr, rfl, hg'⟩, hc⟩
  onDl_inv := by
    rintro m Q c _ ⟨ht, hi⟩ ⟨g, tr, rfl, hg⟩ ⟨res, ex'⟩ hy
    rw [kemFailSemHook_onDl_eq P Dh encPt encT decT lam K toKemCoins L qep B Q c g tr
      (by have := hg.hTrans; bound_solve) (by have := hg.hChall; bound_solve) hg.comp_dedup_le ht hi] at hy
    obtain ⟨g', hmem, rfl⟩ := hMap hy
    obtain ⟨hg', ht'⟩ := fig8GameClampInv_deliverImpl P Dh encPt encT lam L B m g g' Q c res hg hmem
    exact ⟨⟨g', tr, rfl, hg'⟩, ht'⟩
  onIj_inv := by
    rintro m Q c _ ⟨ht, hi⟩ ⟨g, tr, rfl, hg⟩ ⟨res, ex'⟩ hy
    rw [kemFailSemHook_onIj_eq P Dh encPt encT decT lam K toKemCoins L qep B Q c g tr
      (by have := hg.hTrans; bound_solve) (by have := hg.hChall; bound_solve) hg.comp_dedup_le ht hi] at hy
    obtain ⟨g', hmem, rfl⟩ := hMap hy
    obtain ⟨hg', ht'⟩ := fig8GameClampInv_injectImpl P Dh encPt encT lam L B m qep g g' Q c res hg hmem
    exact ⟨⟨g', tr, rfl, hg'⟩, ht'⟩
  onCr_inv := by
    rintro m Q _ ⟨g, tr, rfl, hg⟩ ⟨res, ex'⟩ hy
    rw [kemFailSemHook_onCr_eq P Dh encPt encT decT lam K toKemCoins L qep B Q g tr
      (by have := hg.hTrans; bound_solve) (by have := hg.hChall; bound_solve) hg.comp_dedup_le hg.comp_u] at hy
    obtain ⟨g', hmem, rfl⟩ := hMap hy
    exact ⟨g', tr, rfl, fig8GameClampInv_corrImpl L B m g g' Q res hg hmem⟩
  onProbe_inv := by
    rintro m _ _ _ ⟨g, tr, rfl, hg⟩ _ hy; change _ ∈ support (pure (kemExtraEnc P g tr)) at hy
    supp_norm; exact ⟨g, tr, rfl, hg.mono (Nat.le_succ m)⟩
  onDeliverPost_inv := by
    rintro _ _ j? rr _ ⟨g, tr, rfl, hg⟩ _ hy; rw [kemFailSemHook_onDeliverPost_eq] at hy
    rcases rr with _ | (_ | ⟨_, _, _⟩) <;> rcases j? with _ | _ <;> (supp_norm; exact ⟨g, _, rfl, hg⟩) }

end EvalAgreement

section KemFailBV512

variable {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  (P : Params PQ (BitVec 512)) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (K : MlKem)

local notation "LP" => LibsignalMsgPublicPart × Plain ℓ
local notation "SC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation "F8G" => GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)
local notation "MGS" => GameState Unit (Plain ℓ) (List (BitVec 8))
set_option quotPrecheck false in
local notation "idOfP" => (fun R : Party => if R == Party.A then P.idA else P.idB)
set_option quotPrecheck false in
local notation "lFigP" => lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
set_option quotPrecheck false in
local notation "lFSP" => lFS P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000
local notation "KFHookId" => kemFailSemHook (ℓ := ℓ) P Dh encPt encT decT lam K id
local notation "KFTrack" => Refinement.KemFailTrackState P.C.F
local notation "Wire" => List (BitVec 8)
local notation "BV256" => BitVec 256
local notation "F8St" => SimFig8St Pt
local notation "F8Ct" => SimFig8C Pt
local notation "SS" => SimState PQ Pt ℓ
local notation "SM512" => SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))
set_option quotPrecheck false in
local notation "KFImpl" => Refinement.kemFailSimImpl P K ℓ Dh encPt encT decT idOfP lam
set_option quotPrecheck false in
local notation "KFOracle" => kemFailOracle P Dh encPt encT decT lam K id

private theorem semSendHook_kemFail_postCoins_eq (L qep B : ℕ) (sC : SC) (s₁ : MGS)
    (gh : F8G × Bool) (tr : KFTrack)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rq : BitVec 512) (rc : Option (BV256))
    (htcur : (gh.1.st Q).tcur + 1 ≤ B) (hFresh : PosFreshInv gh.1) :
    let pn := if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
    (do let (exOk, exFail) ← (KFHookId L qep B).onSendCoins Q rq (kemExtraEnc P gh.1 tr)
        match mkPub (P := P) sC.base Q rq pn with
        | none => return (none, (sC, exFail))
        | some (pq', pub) =>
          (match chal with
            | none => (KFHookId L qep B).onTr Q (pub, m₀) rc exOk
            | some m₁ => (KFHookId L qep B).onCh Q (pub, m₀) (pub, m₁) rc exOk) >>= fun (res, ex₂) =>
          match res with
          | none => pure (none, (sC, exFail))
          | some c => pure (some (toWire c), (scPostSendPure P Dh encPt encT lam sC s₁ Q m₀ chal.isSome pq' pn c, ex₂))) =
    let tr' := Refinement.stepKemFailSend P.C.F K tr Q rq
    Prod.map id (kemStateProj P) <$>
      (match mkPub (P := P) sC.base Q rq pn with
      | none => do set (sC, gh, { tr with cand := tr'.cand }); return none
      | some (pq', pub) => do
        let qFig := match chal with
          | none => SM.transmitQuery (St := F8St) Q (pub, m₀) rc
          | some m₁ => SM.challQuery (St := F8St) Q (pub, m₀) (pub, m₁) rc
        let (res, gh') ← ((probeHook lFigP (qep + 1)).lift qFig).run gh
        match res with
        | none => set (sC, gh', { tr with cand := tr'.cand }); return none
        | some c =>
          let w := toWire c
          let base' : SS :=
            { sC.base with
              mir := s₁.record 3 Q () ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩ chal.isSome
              pq := Function.update sC.base.pq Q pq'
              pn := Function.update sC.base.pn Q pn
              honest := (w, c) :: sC.base.honest }
          let sent' := match (sC.kept Q).full, base'.honest.head? with
            | some st, some (_, c₀) =>
              if st.id.sendsIn (st.tcur + 1) then sC.sent else match st.vS with | some v => (c₀, v) :: sC.sent | none => sC.sent
            | _, _ => sC.sent
          set ({ sC with base := base', kept := Function.update sC.kept Q (Kept.send (fig := lFigP) (sC.kept Q)), sent := sent' }, gh', tr')
          return some w : Refinement.KemFailSimM PQ Pt P.C.F ℓ (Option (Wire))).run (sC, gh, tr) := by
  dsimp only []; rw [kemFailSemHook_onSendCoins_eq P Dh encPt encT decT lam K id L qep B Q rq gh.1 tr, pure_bind]; dsimp only [id_eq]
  rcases hpub : mkPub (P := P) sC.base Q rq
      (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
  · simp [kemStateProj]
  · dsimp only []; set tr' := Refinement.stepKemFailSend P.C.F K tr Q rq
    cases chal with
    | none =>
      simp only [kemFailSemHook_onTr_eq P Dh encPt encT decT lam K id L qep B Q (pub, m₀) rc gh.1 tr' htcur hFresh,
        probeHook_lift_run, fig8ImplH1_transmitQuery, StateT.run_bind, stateT_liftM_probComp_run, bind_map_left, map_bind, pure_bind, bind_assoc]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨res, g'⟩ hmem => ?_
      rcases res with _ | _
      · rw [transmitImpl_run_none_eq _ 3 (qep + 1) Q (pub, m₀) rc gh.1 g' hmem]; simp [kemStateProj]
      · rcases hkept : (sC.kept Q).full with _ | _ <;> simp [scPostSendPure, hkept, kemStateProj]
    | some m₁ =>
      simp only [kemFailSemHook_onCh_eq P Dh encPt encT decT lam K id L qep B Q (pub, m₀) (pub, m₁) rc gh.1 tr' htcur hFresh,
        probeHook_lift_run, fig8ImplH1_challQuery, StateT.run_bind, stateT_liftM_probComp_run, bind_map_left, map_bind, pure_bind, bind_assoc]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨res, g'⟩ hmem => ?_
      rcases res with _ | _
      · rw [challImpl_run_none_eq _ 3 (qep + 1) SM.Config.h1 Q (pub, m₀) (pub, m₁) rc gh.1 g' hmem]; simp [kemStateProj]
      · rcases hkept : (sC.kept Q).full with _ | _ <;> simp [scPostSendPure, hkept, kemStateProj]

private theorem semSendHook_kemFail_eq (L qep B : ℕ) (sC : SC) (gh : F8G × Bool) (tr : KFTrack)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (htcur : (gh.1.st Q).tcur + 1 ≤ B) (hFresh : PosFreshInv gh.1) :
    semSendHook P Dh encPt encT lam (KFHookId L qep B) qep sC (kemExtraEnc P gh.1 tr) Q m₀ chal r =
      Prod.map id (kemStateProj P) <$> runKemFailM (Refinement.kemFailSendStep P K ℓ Dh encPt encT decT idOfP lam qep Q m₀ chal r) (sC, gh, tr) := by
  unfold semSendHook runKemFailM Refinement.kemFailSendStep semDrawSendCoins
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href : (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) = true
  · simp [href, kemStateProj]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]
    rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁; · simp [kemStateProj]
    dsimp only []; by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true; · simp [hch, kemStateProj]
    simp only [hch, Bool.false_eq_true, ↓reduceIte]
    have hbv : (KFHookId L qep B).sampleBv256 = ($ᵗ (BV256) : ProbComp (BV256)) := rfl
    have hpqc : (KFHookId L qep B).samplePqc = ($ᵗ (BitVec 512) : ProbComp (BitVec 512)) := rfl
    rw [hbv, hpqc]
    rcases r with _ | rq <;>
      (simp only [bind_map_left, StateT.run_bind, stateT_liftM_probComp_run, pure_bind, bind_assoc, map_bind];
       exact bind_congr fun x => semSendHook_kemFail_postCoins_eq P Dh encPt encT decT lam K L qep B sC s₁ gh tr Q m₀ chal _ _ htcur hFresh)

omit [DecidableEq Pt] in
private theorem runProbeStep_run (qep : ℕ) {α : Type} (step : ProbeSimM PQ Pt ℓ α)
    (sC : SC) (gh : F8G × Bool) (tr : KFTrack) :
    (Refinement.runProbeStep P ℓ Dh encPt encT decT idOfP lam qep step).run (sC, gh, tr) =
      ((step.run sC).run gh >>= fun ⟨⟨a, s'⟩, gh'⟩ => pure (a, (s', gh', tr))) := rfl

omit [DecidableEq Pt] in
private theorem runST_probe_eq (qep : ℕ) {α : Type} (step : ProbeSimM PQ Pt ℓ α)
    (sC : SC) (gh : F8G × Bool) (tr : KFTrack) :
    runST (fun gh' : F8G × Bool => kemExtraEnc P gh'.1 tr) step sC gh =
      Prod.map id (kemStateProj P) <$> runKemFailM (Refinement.runProbeStep P ℓ Dh encPt encT decT idOfP lam qep step) (sC, gh, tr) := by
  unfold runST runKemFailM Refinement.runProbeStep; dsimp only [StateT.run]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl

private theorem semHandleHook_kemFail_eq (L qep B m : ℕ) (h232 : 2 ^ 32 ≤ B)
    (t : (SM512).Domain)
    (sC : SC) (gh : F8G × Bool) (tr : KFTrack) (hInv : SimGameClampInv L B (m + 1) sC gh.1) :
    semHandleHook P Dh encPt encT decT lam (KFHookId L qep B) qep B t sC (kemExtraEnc P gh.1 tr) =
      Prod.map id (kemStateProj P) <$> runKemFailM (KFImpl qep (.inr t)) (sC, gh, tr) := by
  have hTrans : gh.1.trans.length ≤ L := by have := hInv.2.hTrans; bound_solve
  have hChall : gh.1.chall.length ≤ L := by have := hInv.2.hChall; bound_solve
  have hRecv := fun Q w isDel =>
    semRecvHook_eq_simRecvC P Dh encPt encT decT lam
      (kemFailRecvBridge P Dh encPt encT decT lam K id L qep B gh tr hTrans hChall hInv.2.comp_dedup_le)
      qep B sC Q w isDel (by bound_solve) (by have := hInv.1.hep Q; bound_solve)
      (fun g hg => by have := hInv.1.hch Q g hg; bound_solve) (Or.inl h232)
      (fun _ ht hi => ⟨ht, hi⟩) (fun wc hwc => by obtain ⟨_, _⟩ := hInv.1.hhonest wc hwc; exact ⟨by bound_solve, by bound_solve⟩)
  rcases t with (((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
  · exact semSendHook_kemFail_eq P Dh encPt encT decT lam K L qep B sC gh tr Q m₀ none r (by have := hInv.2.htcur Q; bound_solve) hInv.2.hFresh
  · exact semSendHook_kemFail_eq P Dh encPt encT decT lam K L qep B sC gh tr Q m₀ (some m₁) r (by have := hInv.2.htcur Q; bound_solve) hInv.2.hFresh
  · change (do
        let (rr, (sC₁, ex₁)) ← semRecvHook P Dh encPt encT decT lam (KFHookId L qep B) qep B sC (kemExtraEnc P gh.1 tr) Q w true
        let ex₂ ← (KFHookId L qep B).onDeliverPost Q
          (sC.base.honest.reverse.findIdx? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) rr ex₁
        pure (rr, (sC₁, ex₂))) =
      Prod.map id (kemStateProj P) <$> runKemFailM (do
        let (sC₀, _, _) ← get
        let res ← Refinement.runProbeStep P ℓ Dh encPt encT decT idOfP lam qep
          (LibsignalSimC.guardC (LibsignalSimC.simRecvC P encT decT qep lFigP lFSP (probeHook lFigP (qep + 1)) Q w true))
        match res, sC₀.base.honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
        | some (.accepted _ _ _), some j => do modify fun (sC', gh', tr') => (sC', gh', Refinement.stepKemFailDeliver P.C.F K tr' Q j); return res
        | _, _ => return res) (sC, gh, tr)
    rw [hRecv Q w true]
    simp only [runST, runKemFailM, runProbeStep_run, StateT.run_bind, StateT.run_get, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨⟨res, sC'⟩, gh'⟩ => ?_
    rw [kemFailSemHook_onDeliverPost_eq P Dh encPt encT decT lam K id L qep B Q _ res gh'.1 tr]
    rcases res with _ | (_ | ⟨_, _, _⟩) <;>
      cases sC.base.honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) <;>
      simp [kemStateProj]
  · exact (hRecv Q w false).trans (runST_probe_eq P Dh encPt encT decT lam qep _ sC gh tr)
  · refine (semCorrHook_eq_simCorrC P Dh encT (fun gh' => kemExtraEnc P gh'.1 tr) (KFHookId L qep B) (probeHook lFigP (qep + 1)) sC gh Q ?_).trans
      (runST_probe_eq P Dh encPt encT decT lam qep _ sC gh tr)
    rw [kemFailSemHook_onCr_eq P Dh encPt encT decT lam K id L qep B Q gh.1 tr hTrans hChall hInv.2.comp_dedup_le hInv.2.comp_u]
    simp only [probeHook_lift_run, fig8ImplH1_corrQuery, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl

private theorem kemFailSimImpl_preserves_clampInv (L qep B m : ℕ) (h232 : 2 ^ 32 ≤ B)
    (t : (SM512).Domain)
    (sC : SC) (gh : F8G × Bool) (tr : KFTrack) (hInv : SimGameClampInv L B (m + 1) sC gh.1) :
    ∀ r ∈ support (runKemFailM (KFImpl qep (.inr t)) (sC, gh, tr)),
      SimGameClampInv L B m r.2.1 r.2.2.1.1 := by
  rintro ⟨resp, sC', gh', tr'⟩ hr
  have hmem : (resp, (sC', kemExtraEnc P gh'.1 tr')) ∈
      support (semHandleHook P Dh encPt encT decT lam (KFHookId L qep B) qep B t sC (kemExtraEnc P gh.1 tr)) := by
    rw [semHandleHook_kemFail_eq P Dh encPt encT decT lam K L qep B m h232 t sC gh tr hInv, support_map, Set.mem_image]
    exact ⟨(resp, (sC', gh', tr')), hr, rfl⟩
  obtain ⟨hB', g₂, tr₂, hEq, hg₂⟩ := semHandleHook_preserves_clampInv P Dh encPt encT decT lam
    (kemFailSemHookClampInv P Dh encPt encT decT lam K id L qep B) m qep h232 t sC (kemExtraEnc P gh.1 tr) hInv.1 ⟨gh.1, tr, rfl, hInv.2⟩ _ hmem
  exact ⟨hB', fig8GameClampInv_of_fig8GsEnc_eq hg₂ (by injection hEq.symm)⟩

private theorem simulateQ_kemFailOracle_eq_of_inv (L qep B : ℕ) (h232 : 2 ^ 32 ≤ B)
    {α : Type} (oa : OracleComp (unifSpec + SM512) α)
    (m : ℕ) (hm : oa.IsQueryBoundP (isGameQuery (G := SM512)) m)
    (sC : SC) (gh : F8G × Bool) (tr : KFTrack) (hInv : SimGameClampInv L B m sC gh.1) :
    (simulateQ (KFOracle L qep B) oa).run (sC, kemExtraEnc P gh.1 tr) =
      Prod.map id (kemStateProj P) <$> runKemFailM (simulateQ (KFImpl qep) oa) (sC, gh, tr) := by
  induction oa using OracleComp.inductionOn generalizing m sC gh tr with
  | pure _ => rfl
  | query_bind qy u ih =>
    rw [isQueryBoundP_query_bind_iff] at hm; rcases hm with ⟨hq0, hu⟩
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, MonadLift.monadLift]
    change _ = Prod.map id (kemStateProj P) <$>
      (runKemFailM (KFImpl qep qy) (sC, gh, tr) >>=
        fun ⟨r, sC', gh', tr'⟩ => runKemFailM (simulateQ (KFImpl qep) (u r)) (sC', gh', tr'))
    rw [map_bind]
    rcases qy with n | t
    · simp only [isGameQuery, ↓reduceIte] at hu
      have hinl : ((KFOracle L qep B (.inl n)).run (sC, kemExtraEnc P gh.1 tr) >>= fun p =>
            (simulateQ (KFOracle L qep B) (u p.1)).run p.2) =
          (query (spec := unifSpec) n >>= fun r => (simulateQ (KFOracle L qep B) (u r)).run (sC, kemExtraEnc P gh.1 tr)) := by
        simp only [kemFailOracle, stateT_lift_run, bind_assoc, pure_bind]; rfl
      have hinr : (runKemFailM (KFImpl qep (.inl n)) (sC, gh, tr) >>= fun ⟨r, sC', gh', tr'⟩ =>
            Prod.map id (kemStateProj P) <$> runKemFailM (simulateQ (KFImpl qep) (u r)) (sC', gh', tr')) =
          (query (spec := unifSpec) n >>= fun r => Prod.map id (kemStateProj P) <$>
            runKemFailM (simulateQ (KFImpl qep) (u r)) (sC, gh, tr)) := by
        change ((StateT.lift (query (spec := unifSpec) n)).run (sC, gh, tr) >>= _) = _; simp only [stateT_lift_run, bind_assoc, pure_bind]
      rw [hinl, hinr]; exact bind_congr fun r => ih r m (hu r) sC gh tr hInv
    · simp only [isGameQuery, ↓reduceIte] at hq0 hu
      have hm_pos : 0 < m := hq0.resolve_left (by decide)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by bound_solve⟩
      change (semHandleHook P Dh encPt encT decT lam (KFHookId L qep B) qep B t sC (kemExtraEnc P gh.1 tr) >>= _) = _
      rw [semHandleHook_kemFail_eq P Dh encPt encT decT lam K L qep B m' h232 t sC gh tr hInv]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨r, sC', gh', tr'⟩ hmem => ?_
      simpa only [Prod.map, id_eq, kemStateProj, map_eq_bind_pure_comp, Function.comp_def] using
        ih r m' (by simpa using hu r) sC' gh' tr' (kemFailSimImpl_preserves_clampInv P Dh encPt encT decT lam K L qep B m' h232 t sC gh tr hInv _ hmem)

/-- Distribution equivalence between `redKemFailHiddenSaltClamp` and `Refinement.redKemFailHiddenSalt` when `2 ^ 32 ≤ B`, `q + 3 ≤ B`, and `q ≤ L`. -/
theorem redKemFailHiddenSaltClamp_evalDistEq (toKemCoins : BitVec 512 → BitVec 512) (hto : toKemCoins = id)
    (idOf : Party → IdentityKey) (hid : idOf = idOfP) (L qep B : ℕ) (h232 : 2 ^ 32 ≤ B)
    (A : SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) (Wire))
    (q : ℕ) (hq : SM.MakesAtMostQueries A q) (hqB : q + 3 ≤ B) (hqL : q ≤ L) :
    redKemFailHiddenSaltClamp P Dh encPt encT decT lam K toKemCoins L qep B A =ᵈ
      Refinement.redKemFailHiddenSalt P K ℓ Dh encPt encT decT idOf lam qep A := by
  subst hto; subst hid; have hq' := (makesAtMostQueries_iff_isGameQuery A q).mp hq
  have heq : redKemFailHiddenSaltClamp P Dh encPt encT decT lam K id L qep B A =
      (do let b ← $ᵗ Bool; let k1 ← $ᵗ (BV256); let k2 ← $ᵗ (BV256); let pqrKey ← $ᵗ (BV256)
          let sC₀ : SC := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
          let (_, (_, _, tr)) ← (simulateQ (KFImpl qep) A).run
            (sC₀, (initState lFigP (k1, k2) b, false), Refinement.initKemFailTrack P.C.F pqrKey)
          return tr.cand.getD (List.Vector.replicate 64 0, List.Vector.replicate 32 0)) := by
    unfold redKemFailHiddenSaltClamp
    refine bind_congr fun b => bind_congr fun k1 => bind_congr fun k2 => bind_congr fun pqrKey => ?_
    let sC₀ : SC := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    let gh₀ : F8G × Bool := (initState lFigP (k1, k2) b, false)
    let tr₀ := Refinement.initKemFailTrack P.C.F pqrKey
    have hSim := simulateQ_kemFailOracle_eq_of_inv P Dh encPt encT decT lam K L qep B h232 A q hq' sC₀ gh₀ tr₀
      ⟨simBaseClampInv_init B q _ _ hqB, fig8GameClampInv_init P Dh encPt encT lam L B q (k1, k2) b hqB hqL⟩
    change ((simulateQ (KFOracle L qep B) A).run (sC₀, kemExtraEnc P gh₀.1 tr₀) >>= _) = _
    rw [hSim]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl
  rw [heq]
  exact evalDistEq_bind_bool_prod (fun b k => do
    let pqrKey ← $ᵗ (BV256)
    let (_, (_, _, tr)) ← (simulateQ (KFImpl qep) A).run
      (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), (initState lFigP k b, false), Refinement.initKemFailTrack P.C.F pqrKey)
    return tr.cand.getD (List.Vector.replicate 64 0, List.Vector.replicate 32 0))

/-- `KemFailFind` advantage equality between `redKemFailHiddenSaltClamp` and `Refinement.redKemFailHiddenSalt` when `2 ^ 32 ≤ B`, `q + 3 ≤ B`, and `q ≤ L`. -/
theorem redKemFailHiddenSaltClamp_advantage_eq (toKemCoins : BitVec 512 → BitVec 512) (hto : toKemCoins = id)
    (idOf : Party → IdentityKey) (hid : idOf = idOfP) (L qep B : ℕ) (h232 : 2 ^ 32 ≤ B)
    (A : SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) (Wire))
    (q : ℕ) (hq : SM.MakesAtMostQueries A q) (hqB : q + 3 ≤ B) (hqL : q ≤ L) :
    K.kemFailFindAdvantage (redKemFailHiddenSaltClamp P Dh encPt encT decT lam K toKemCoins L qep B A) =
    K.kemFailFindAdvantage (Refinement.redKemFailHiddenSalt P K ℓ Dh encPt encT decT idOf lam qep A) := by
  unfold MlKem.kemFailFindAdvantage MlKem.kemFailFindGame; congr 1
  exact ((redKemFailHiddenSaltClamp_evalDistEq P Dh encPt encT decT lam K toKemCoins hto idOf hid L qep B h232 A q hq hqB hqL).bind fun _ => EvalDistEq.rfl).evalDist_eq

end KemFailBV512

end CryptoGames.Ratchet.LibsignalSim

