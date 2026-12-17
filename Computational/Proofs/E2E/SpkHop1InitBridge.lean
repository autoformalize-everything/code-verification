/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1Phases01B -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.SignalWireRoundTrip

/-!
# Initial Hop 2 Bridge

Couples the `SpkBad` game to `runHop2Cfg` at hybrid `k = 0` for any `Hop2RunCfg`, proves the
generic `spkLeakRedCfg` bridge (`evalDist_spkLeakRedCfg_apply_le_prg0`), and specializes to
`evalDist_spkLeakRed_apply_le_hop2PrgRedK_zero`.
-/

public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Classical OracleComp OracleSpec ENNReal
namespace CryptoVerification.E2E.SpkHop1
open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CryptoGames.HMAC CryptoGames.MACScheme CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq
  CryptoGames.LibsignalSM.Proofs.Refinement
open CryptoGames.CKA (DHFun)

section HInitBridge
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

abbrev SpkBadSt (Pt : Type) (ℓ : ℕ) := GameSt Bytes ℓ × List (Pt × BitVec 256) × Bool

private abbrev CfgR (ℓ : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := CBC.Plain ℓ) decT encT

private abbrev AdSpec (ℓ : ℕ) :=
  unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes

private def spkDeliverPostL {ℓ : ℕ} (P : Params Bytes PQC) (s : BitVec 256) (Q : Party)
    (c : Bytes) (g₀ : GhostState Bytes) (r : SM.Record (CBC.Plain ℓ) Bytes)
    (res : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ)) (stL : SpkBadSt Pt ℓ) :
    Option (SM.RecvResult (CBC.Plain ℓ)) × SpkBadSt Pt ℓ :=
  match res with
  | none => (some .rejected, stL)
  | some (st', t', i', m') =>
    (some (.accepted t' i' (if stL.1.chall.contains r.pos then none else some m')),
      (stL.1.accept Q st' r.pos, stL.2.1, stL.2.2 || hop2BadAt P s g₀ c))

private def spkInjectPostL {ℓ : ℕ} (P : Params Bytes PQC) (qep : ℕ) (s : BitVec 256) (Q : Party)
    (c : Bytes) (g₀ : GhostState Bytes)
    (res : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ)) (stL : SpkBadSt Pt ℓ) :
    Option (SM.RecvResult (CBC.Plain ℓ)) × SpkBadSt Pt ℓ :=
  match res with
  | none => (some .rejected, stL)
  | some (st', t', i', m') =>
    let bad' := stL.2.2 || hop2BadAt P s g₀ c
    if qep + 1 < t' then (some .rejected, (stL.1, stL.2.1, bad'))
    else
      let pos : SM.Pos := ⟨Q.other, t', i'⟩
      if stL.1.trivial 3 pos then
        (some (.accepted t' i' (some m')), (stL.1.accept Q st' pos, stL.2.1, bad'))
      else (some .rejected, ({ stL.1 with win := true }, stL.2.1, bad'))

structure Hop2Init3Rel {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (s x prk : BitVec 256) (A0 : Pt)
    (stL : SpkBadSt Pt ℓ) (stR : Hop2State Pt ℓ) : Prop where
  inv_R : Hop2GameInv P decT encT stR
  st1_eq :
    stL.1 = patchGamePartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1 stR.2.idx stR.1
  bad_eq : stL.2.2 = stR.2.bad
  idx_A : stR.2.idx .A = none ∨ (stR.2.idx .A = some 1 ∧ (stR.1.st .A).chainEpochs = [0])
  idx_B : (stR.2.idx .B = none ∧ (stR.1.st .B).epoch ≠ 0) ∨
    (stR.2.idx .B = some 0 ∧ (stR.1.st .B).epoch = 0 ∧ stR.1.epoch .B = 0 ∧ stR.2.coins .B = x ∧
      (stR.1.st .B).chainEpochs = [] ∧ (stR.1.st .B).session.receiverChains = [] ∧
      ∃ ck0, (stR.1.st .B).session.senderChain = some ⟨KeyPair.generate P.C x, ⟨ck0, 0⟩⟩)
  tbl_rel : ∀ T : Pt,
    (Dh.dh s T = Dh.dh s A0 → (tableFor Dh s stL.2.1).lookup (Dh.dh s T) = some prk ∧
      stR.2.made.lookup (0, Dh.dh x T) = some (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).2) ∧
    (Dh.dh s T ≠ Dh.dh s A0 → stR.2.made.lookup (0, Dh.dh x T) = none ∧
      (tableFor Dh s stL.2.1).lookup (Dh.dh s T) = stR.2.lazy.lookup (0, Dh.dh x T))

@[expose] def hop2InitState0 {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (b : Bool) (ck0 x alice pqr prk : BitVec 256) : Hop2State Pt ℓ :=
  hop2InitState P Dh b ck0 x alice pqr (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).2

omit [Zero Pt] [SampleableType Pt] in
theorem hop2Init3Rel_init {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (s x prk ck0 alice pqr : BitVec 256) (b : Bool)
    (hker : ∀ (z : BitVec 256) (P_pt P' : Pt),
      Dh.dh z P_pt = Dh.dh z P' ↔ Dh.dh s P_pt = Dh.dh s P') :
    let A0 := Dh.dh alice Dh.base
    let sRef := initGameSpkRef P ℓ b s prk alice pqr
    Hop2Init3Rel P Dh decT encT s x prk A0
      (patchGameSpk P.C x ck0 sRef, [(A0, prk)], false)
      (hop2InitState0 P Dh b ck0 x alice pqr prk) := by
  intro A0 sRef
  refine ⟨hop2GameInv_init P decT encT b ck0 x alice pqr _ _, ?_, rfl,
    .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨ck0, rfl⟩⟩, fun T => ?_⟩
  · dsimp only [sRef, hop2InitState0, hop2InitState]
    rw [← initGameSpk_eq_patchGameSpk]; unfold patchGamePartyIdx
    dsimp only []; congr 1; funext Q; cases Q <;> rfl
  · have hiff := hker x T A0
    refine ⟨fun hs => by
        dsimp only [hop2InitState0, hop2InitState, tableFor, List.map, List.lookup]
        simp [hs, hiff.mpr hs, A0],
      fun hns => ?_⟩
    have hnx : Dh.dh x T ≠ Dh.dh x A0 := fun hx => hns (hiff.mp hx)
    have hne : (((0 : ℕ), Dh.dh x T) == ((0 : ℕ), Dh.dh x A0)) = false := by simp [hnx]
    dsimp only [hop2InitState0, hop2InitState, tableFor, List.map, List.lookup]
    rw [beq_eq_false_iff_ne.mpr hns, hne]; exact ⟨rfl, rfl⟩

section BridgeAux
variable {ℓ : ℕ} {P : Params Bytes PQC} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
variable {s x prk : BitVec 256} {A0 : Pt}

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem epMgmt_record_epoch_B_zero {qep : ℕ} {Q : Party} {st st1 : GameSt Bytes ℓ}
    {bad : Bool} (hok : noBobSendInEpoch0 st Q = true) (he0 : st.epoch .B = 0)
    (hep : st.epMgmt 3 qep Q bad = some st1) (g' : GhostState Bytes)
    (rec : SM.Record (CBC.Plain ℓ) Bytes) (ch : Bool) :
    (st1.record 3 Q g' rec ch).st .B = st.st .B ∧ (st1.record 3 Q g' rec ch).epoch .B = 0 := by
  have hQ : Q = .A := by
    cases Q with | A => rfl | B => unfold noBobSendInEpoch0 at hok; simp [he0] at hok
  subst hQ; unfold SM.GameState.record; dsimp only []
  rw [Function.update_of_ne (by decide), (epMgmt_st_trans hep).1]
  exact ⟨rfl, (SpkHop2.epMgmt_epoch_pos_of_noBobEpoch0 hok hep).2.mpr he0⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem transmitR_support_epoch_B_zero (qep : ℕ)
    (y : Party × CBC.Plain ℓ × Option PQC) (st : GameSt Bytes ℓ) (he0 : st.epoch .B = 0) :
    ∀ z ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) y).run st),
      z.2.st .B = st.st .B ∧ z.2.epoch .B = 0 :=
  transmitR_support_inv (Inv := fun g => g.st .B = st.st .B ∧ g.epoch .B = 0) ⟨rfl, he0⟩
    fun hok _ _ _ _ hep => epMgmt_record_epoch_B_zero hok he0 hep _ _ _

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem challR_support_epoch_B_zero (qep : ℕ)
    (y : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (st : GameSt Bytes ℓ)
    (he0 : st.epoch .B = 0) :
    ∀ z ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) y).run st),
      z.2.st .B = st.st .B ∧ z.2.epoch .B = 0 :=
  challR_support_inv (Inv := fun g => g.st .B = st.st .B ∧ g.epoch .B = 0) ⟨rfl, he0⟩
    fun hok _ _ _ _ _ hep => epMgmt_record_epoch_B_zero hok he0 hep _ _ _

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem corrR_support_epoch_B_zero (Q : Party) (st : GameSt Bytes ℓ) :
    ∀ z ∈ support ((SM.corrR (CfgR ℓ decT encT) Q).run st),
      z.2.st = st.st ∧ z.2.epoch = st.epoch := by
  intro z hz; unfold SM.corrR at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz <;>
    (simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, rfl⟩)

omit [Zero Pt] [SampleableType Pt] in
private theorem Hop2Init3Rel.of_st1_step {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR) (st1' : GameSt Bytes ℓ)
    (hinv' : Hop2GameInv P decT encT (st1', stR.2)) (hstep : StSendStep P stR.1 st1')
    (hb0 : stR.1.epoch .B = 0 → st1'.st .B = stR.1.st .B ∧ st1'.epoch .B = 0) :
    Hop2Init3Rel P Dh decT encT s x prk A0
      (patchGamePartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1 stR.2.idx st1',
        stL.2.1, stL.2.2) (st1', stR.2) where
  inv_R := hinv'
  st1_eq := rfl
  bad_eq := hrel.bad_eq
  idx_A := by
    rcases hrel.idx_A with hnone | ⟨hsome, hce⟩
    · exact .inl hnone
    · refine .inr ⟨hsome, ?_⟩
      rcases hstep .A with heq | ⟨m, r, heq⟩
      · rw [heq]; exact hce
      · rw [heq, (sessionSchemeU_send_props P (stR.1.st .A) m r).2.1]; exact hce
  idx_B := by
    rcases hrel.idx_B with ⟨hnone, hne0⟩ | ⟨hsome, he0, hep0, hcoins, hce, hrc, hsc⟩
    · refine .inl ⟨hnone, ?_⟩
      rcases hstep .B with heq | ⟨m, r, heq⟩
      · rw [heq]; exact hne0
      · rw [heq]
        obtain ⟨_, _, hep⟩ :=
          SpkHop2.sessionSenderInv_send P (stR.1.st .B) m r (hrel.inv_R.sender_inv .B)
        rcases hep with h1 | h2 <;> omega
    · obtain ⟨hstB, hepB⟩ := hb0 hep0; rw [hstB, hepB]
      exact .inr ⟨hsome, he0, rfl, hcoins, hce, hrc, hsc⟩
  tbl_rel := hrel.tbl_rel

private theorem sessionSchemeU_receive_epoch_ne_zero (g : GhostState Bytes) (c : Bytes)
    (rc : BitVec 256) (st' : GhostState Bytes) (t' i' : ℕ) (m' : CBC.Plain ℓ) (hne : g.epoch ≠ 0)
    (hrec : (sessionSchemeU P ℓ).receive g c rc = some (st', t', i', m')) : st'.epoch ≠ 0 := by
  unfold sessionSchemeU Params.receive at hrec; simp only [Option.map_eq_some_iff] at hrec
  rcases hrec with ⟨⟨g1, t1, i1, m1⟩, hy, htuple⟩; rcases Prod.mk.inj htuple with ⟨rfl, _⟩
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => rw [htry] at hy; cases hy
  | ok msg =>
    rw [htry] at hy; dsimp only [] at hy
    rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
      msg .whisper rc g.session with ⟨r_tr, s_out⟩
    rw [htr] at hy; cases r_tr with
    | error _ => cases hy
    | ok _ =>
      dsimp only [] at hy; injection hy with hy'; rcases Prod.mk.inj hy' with ⟨rfl, _⟩
      cases g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) <;>
        dsimp only [] <;> omega

private theorem receiveB0Post_epoch_ne_zero (g : GhostState Bytes) (msg : SignalMessage)
    (rc prk0 : BitVec 256) (st' : GhostState Bytes) (t' i' : ℕ) (m' : CBC.Plain ℓ)
    (h : receiveB0Post P ℓ g msg rc prk0 = some (st', t', i', m')) : st'.epoch ≠ 0 := by
  unfold receiveB0Post at h; dsimp only [] at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; dsimp only []; omega

private structure Hop2Init3RecvOutRel (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (s x prk : BitVec 256) (A0 : Pt) (Q : Party) (c : Bytes) (rc : BitVec 256)
    (stR : Hop2State Pt ℓ)
    (outL : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256))
    (outR : Hop2Out Pt ℓ × Hop2State Pt ℓ) : Prop where
  mem_supp : (outR, ([] : List (Pt × BitVec 256))) ∈ support
    ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run [])
  st1_eq : outR.2.1 = stR.1
  idx_eq : outR.2.2.idx = stR.2.idx
  coins_eq : outR.2.2.coins = stR.2.coins
  made_eq : outR.2.2.made = stR.2.made
  bad_eq : outR.2.2.bad = stR.2.bad
  res_eq : outL.1 = outR.1.map (fun r =>
    (patchPartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1
      ((hop2Commit stR.2 Q r.2).idx Q) r.1.1, r.1.2))
  on_some : ∀ r ∈ outR.1,
    (∀ R ≠ Q, (hop2Commit stR.2 Q r.2).idx R = stR.2.idx R ∧
      (hop2Commit stR.2 Q r.2).coins R = stR.2.coins R) ∧
    (hop2Commit stR.2 Q r.2).made = stR.2.made ∧
    (Q = .A → (hop2Commit stR.2 .A r.2).idx .A = none ∨
      ((hop2Commit stR.2 .A r.2).idx .A = some 1 ∧ r.1.1.chainEpochs = [0])) ∧
    (Q = .B → (hop2Commit stR.2 .B r.2).idx .B = none ∧ r.1.1.epoch ≠ 0)
  tbl_rel : ∀ T : Pt,
    (Dh.dh s T = Dh.dh s A0 → (tableFor Dh s outL.2).lookup (Dh.dh s T) = some prk ∧
      outR.2.2.made.lookup (0, Dh.dh x T) = some (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).2) ∧
    (Dh.dh s T ≠ Dh.dh s A0 → outR.2.2.made.lookup (0, Dh.dh x T) = none ∧
      (tableFor Dh s outL.2).lookup (Dh.dh s T) = outR.2.2.lazy.lookup (0, Dh.dh x T))

omit [SampleableType Pt] in
private theorem Hop2Init3RecvOutRel.noop_step {Q : Party} {c : Bytes} {rc : BitVec 256}
    {stL : SpkBadSt Pt ℓ} {stR stR' : Hop2State Pt ℓ}
    {res : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ)} {L' : List (Pt × BitVec 256)}
    {o : Hop2Out Pt ℓ} (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hout : Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 Q c rc stR (res, L') (o, stR'))
    (st1L' st1R' : GameSt Bytes ℓ) (badL' badR' : Bool)
    (hinv' : Hop2GameInv P decT encT (st1R', { stR'.2 with bad := badR' }))
    (hst1' : st1L' = patchGamePartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1
      stR'.2.idx st1R')
    (hbad' : badL' = badR') (hst_eq : st1R'.st = stR.1.st) (hep_eq : st1R'.epoch = stR.1.epoch) :
    Hop2Init3Rel P Dh decT encT s x prk A0 (st1L', L', badL')
      (st1R', { stR'.2 with bad := badR' }) :=
  ⟨hinv', hst1', hbad', by rw [hout.idx_eq, hst_eq]; exact hrel.idx_A,
    by rw [hout.idx_eq, hout.coins_eq, hst_eq, hep_eq]; exact hrel.idx_B, hout.tbl_rel⟩

omit [SampleableType Pt] in
private theorem hop2Init3Rel_accept_step {Q : Party} {c : Bytes} {rc : BitVec 256}
    {stL : SpkBadSt Pt ℓ} {stR stR' : Hop2State Pt ℓ}
    {res : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ)} {L' : List (Pt × BitVec 256)}
    {st' : GhostState Bytes} {t' i' : ℕ} {m' : CBC.Plain ℓ} {u : Option (Hop2Upd Pt)}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hout : Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 Q c rc stR
      (res, L') (some ((st', t', i', m'), u), stR'))
    (pos : SM.Pos) (aux_R : Hop2Aux Pt)
    (hidx : aux_R.idx = (hop2Commit stR.2 Q u).idx)
    (hcoins : aux_R.coins = (hop2Commit stR.2 Q u).coins)
    (hmade : aux_R.made = (hop2Commit stR.2 Q u).made)
    (hlazy : aux_R.lazy = stR'.2.lazy)
    (hbad : aux_R.bad = (stR'.2.bad || hop2BadAt P s (stR.1.st Q) c))
    (hinv' : Hop2GameInv P decT encT (stR'.1.accept Q st' pos, aux_R)) :
    Hop2Init3Rel P Dh decT encT s x prk A0
      (stL.1.accept Q (patchPartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1
        ((hop2Commit stR.2 Q u).idx Q) st') pos,
        L', stL.2.2 || hop2BadAt P s (stL.1.st Q) c)
      (stR'.1.accept Q st' pos, aux_R) := by
  obtain ⟨hoth, hmade_eq, hA, hB⟩ := hout.on_some ((st', t', i', m'), u) (by simp)
  have hbad_at : hop2BadAt P s (stL.1.st Q) c = hop2BadAt P s (stR.1.st Q) c := by
    rw [hrel.st1_eq]; exact hop2BadAt_patchPartyIdx P s 1 _ (stR.2.idx Q) (stR.1.st Q) c
  refine ⟨hinv', ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only []; rw [hrel.st1_eq, hout.st1_eq, hidx]
    exact patchGamePartyIdx_accept 1 _ stR.2.idx (hop2Commit stR.2 Q u).idx stR.1 Q st' pos
      (fun R hR => (hoth R hR).1)
  · dsimp only []; rw [hbad, hrel.bad_eq, hout.bad_eq, hbad_at]
  · dsimp only [SM.GameState.accept]; rw [hidx, hout.st1_eq]
    cases Q with
    | A => rw [Function.update_self]; exact hA rfl
    | B => rw [(hoth .A (by decide)).1, Function.update_of_ne (by decide)]; exact hrel.idx_A
  · dsimp only [SM.GameState.accept]; rw [hidx, hcoins, hout.st1_eq]
    cases Q with
    | A =>
      rw [(hoth .B (by decide)).1, (hoth .B (by decide)).2, Function.update_of_ne (by decide)]
      exact hrel.idx_B
    | B => left; rw [Function.update_self]; exact hB rfl
  · dsimp only []; rw [hmade, hlazy, hmade_eq, ← hout.made_eq]; exact hout.tbl_rel

omit [SampleableType Pt] in
private theorem Hop2Init3RecvOutRel.deliverPost {Q : Party} {c : Bytes} {rc : BitVec 256}
    {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    {outL : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256)}
    {outR : Hop2Out Pt ℓ × Hop2State Pt ℓ} (r : SM.Record (CBC.Plain ℓ) Bytes)
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hout : Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 Q c rc stR outL outR) :
    (spkDeliverPostL P s Q c (stL.1.st Q) r outL.1 (stL.1, outL.2, stL.2.2)).1 =
      (hop2DeliverPost P s Q c (stR.1.st Q) r outR.1 outR.2).1 ∧
    Hop2Init3Rel P Dh decT encT s x prk A0
      (spkDeliverPostL P s Q c (stL.1.st Q) r outL.1 (stL.1, outL.2, stL.2.2)).2
      (hop2DeliverPost P s Q c (stR.1.st Q) r outR.1 outR.2).2 := by
  have hinv_post := IsDeliverOrInjectPost.preserves_hop2GameInv (qep := 0) (s := s)
    (post := hop2DeliverPost P s Q c (stR.1.st Q) r) (.inl ⟨r, rfl⟩) hrel.inv_R
    (outR, []) hout.mem_supp
  rcases outR with ⟨o, stR'⟩; rcases outL with ⟨res, L'⟩; dsimp only [] at hout hinv_post ⊢
  cases o with
  | none =>
    have hres : res = none := by simpa using hout.res_eq
    subst hres; dsimp only [spkDeliverPostL, hop2DeliverPost]
    exact ⟨rfl, hout.noop_step hrel stL.1 stR'.1 stL.2.2 stR'.2.bad hinv_post
      (by rw [hrel.st1_eq, hout.st1_eq, hout.idx_eq]) (hrel.bad_eq.trans hout.bad_eq.symm)
      (congrArg SM.GameState.st hout.st1_eq) (congrArg SM.GameState.epoch hout.st1_eq)⟩
  | some val =>
    rcases val with ⟨⟨st', t', i', m'⟩, u⟩
    have hres : res = some (patchPartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1
        ((hop2Commit stR.2 Q u).idx Q) st', t', i', m') := by simpa using hout.res_eq
    subst hres; dsimp only [spkDeliverPostL, hop2DeliverPost]
    refine ⟨by rw [show stL.1.chall = stR'.1.chall by rw [hrel.st1_eq, hout.st1_eq]; rfl], ?_⟩
    have hidx : stR'.2.idx = stR.2.idx := hout.idx_eq
    have hcoins : stR'.2.coins = stR.2.coins := hout.coins_eq
    have hmade : stR'.2.made = stR.2.made := hout.made_eq
    exact hop2Init3Rel_accept_step hrel hout r.pos _
      (by cases u <;> simp [hop2Commit, hidx]) (by cases u <;> simp [hop2Commit, hcoins])
      (by cases u <;> simp [hop2Commit, hmade]) (by cases u <;> simp [hop2Commit]) rfl hinv_post

omit [SampleableType Pt] in
private theorem Hop2Init3RecvOutRel.injectPost {qep : ℕ} {Q : Party} {c : Bytes} {rc : BitVec 256}
    {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    {outL : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256)}
    {outR : Hop2Out Pt ℓ × Hop2State Pt ℓ}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hout : Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 Q c rc stR outL outR) :
    (spkInjectPostL P qep s Q c (stL.1.st Q) outL.1 (stL.1, outL.2, stL.2.2)).1 =
      (hop2InjectPost P qep s Q c (stR.1.st Q) outR.1 outR.2).1 ∧
    Hop2Init3Rel P Dh decT encT s x prk A0
      (spkInjectPostL P qep s Q c (stL.1.st Q) outL.1 (stL.1, outL.2, stL.2.2)).2
      (hop2InjectPost P qep s Q c (stR.1.st Q) outR.1 outR.2).2 := by
  have hinv_post := IsDeliverOrInjectPost.preserves_hop2GameInv (qep := qep) (s := s)
    (post := hop2InjectPost P qep s Q c (stR.1.st Q)) (.inr rfl) hrel.inv_R
    (outR, []) hout.mem_supp
  rcases outR with ⟨o, stR'⟩; rcases outL with ⟨res, L'⟩; dsimp only [] at hout hinv_post ⊢
  cases o with
  | none =>
    have hres : res = none := by simpa using hout.res_eq
    subst hres; dsimp only [spkInjectPostL, hop2InjectPost]
    exact ⟨rfl, hout.noop_step hrel stL.1 stR'.1 stL.2.2 stR'.2.bad hinv_post
      (by rw [hrel.st1_eq, hout.st1_eq, hout.idx_eq]) (hrel.bad_eq.trans hout.bad_eq.symm)
      (congrArg SM.GameState.st hout.st1_eq) (congrArg SM.GameState.epoch hout.st1_eq)⟩
  | some val =>
    rcases val with ⟨⟨st', t', i', m'⟩, u⟩
    have hres : res = some (patchPartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1
        ((hop2Commit stR.2 Q u).idx Q) st', t', i', m') := by simpa using hout.res_eq
    subst hres
    have hbad_at : hop2BadAt P s (stL.1.st Q) c = hop2BadAt P s (stR.1.st Q) c := by
      rw [hrel.st1_eq]; exact hop2BadAt_patchPartyIdx P s 1 _ (stR.2.idx Q) (stR.1.st Q) c
    have htriv : stL.1.trivial 3 ⟨Q.other, t', i'⟩ = stR'.1.trivial 3 ⟨Q.other, t', i'⟩ := by
      rw [hrel.st1_eq, hout.st1_eq]; rfl
    dsimp only [spkInjectPostL, hop2InjectPost]; rw [htriv]
    split_ifs with hqep htr
    · exact ⟨rfl, hout.noop_step hrel stL.1 stR'.1 _ _ (by simpa [hop2InjectPost, hqep] using hinv_post)
        (by rw [hrel.st1_eq, hout.st1_eq, hout.idx_eq]) (by rw [hrel.bad_eq, hout.bad_eq, hbad_at])
        (congrArg SM.GameState.st hout.st1_eq) (congrArg SM.GameState.epoch hout.st1_eq)⟩
    · have hidx : stR'.2.idx = stR.2.idx := hout.idx_eq
      have hcoins : stR'.2.coins = stR.2.coins := hout.coins_eq
      have hmade : stR'.2.made = stR.2.made := hout.made_eq
      exact ⟨rfl, hop2Init3Rel_accept_step hrel hout ⟨Q.other, t', i'⟩ _
        (by cases u <;> simp [hop2Commit, hidx]) (by cases u <;> simp [hop2Commit, hcoins])
        (by cases u <;> simp [hop2Commit, hmade]) (by cases u <;> simp [hop2Commit])
        (by cases u <;> simp [hop2Commit]) (by simpa [hop2InjectPost, hqep, htr] using hinv_post)⟩
    · exact ⟨rfl, hout.noop_step hrel { stL.1 with win := true } { stR'.1 with win := true } _ _
        (by simpa [hop2InjectPost, hqep, htr] using hinv_post)
        (by dsimp only [patchGamePartyIdx]; rw [hrel.st1_eq, hout.st1_eq, hout.idx_eq]; rfl)
        (by rw [hrel.bad_eq, hout.bad_eq, hbad_at])
        (by dsimp only []; rw [hout.st1_eq]) (by dsimp only []; rw [hout.st1_eq])⟩

omit [SampleableType Pt] in
private theorem hop2Init3RecvOutRel_of_none {Q : Party} {c : Bytes} {rc : BitVec 256}
    {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hmem : ((none, stR), ([] : List (Pt × BitVec 256))) ∈ support
      ((simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run [])) :
    Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 Q c rc stR (none, stL.2.1) (none, stR) :=
  ⟨hmem, rfl, rfl, rfl, rfl, rfl, rfl, by simp, hrel.tbl_rel⟩

omit [SampleableType Pt] in
private theorem hop2Init3RecvOutRel_of_B0_out {c : Bytes} {rc u : BitVec 256}
    {msg : SignalMessage} {stR : Hop2State Pt ℓ} {L' : List (Pt × BitVec 256)}
    {lazy' : List ((ℕ × Pt) × BitVec 256)}
    (hmem : (((receiveB0Post P ℓ (stR.1.st .B) msg rc u).map (fun r => (r, some ⟨none, rc, none⟩)),
        (stR.1, { stR.2 with lazy := lazy' })), ([] : List (Pt × BitVec 256))) ∈ support
      ((simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st .B) c rc).run stR)).run []))
    (htbl : ∀ T : Pt,
      (Dh.dh s T = Dh.dh s A0 → (tableFor Dh s L').lookup (Dh.dh s T) = some prk ∧
        stR.2.made.lookup (0, Dh.dh x T) = some (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).2) ∧
      (Dh.dh s T ≠ Dh.dh s A0 → stR.2.made.lookup (0, Dh.dh x T) = none ∧
        (tableFor Dh s L').lookup (Dh.dh s T) = lazy'.lookup (0, Dh.dh x T))) :
    Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 .B c rc stR
      (receiveB0Post P ℓ (stR.1.st .B) msg rc u, L')
      ((receiveB0Post P ℓ (stR.1.st .B) msg rc u).map (fun r => (r, some ⟨none, rc, none⟩)),
        (stR.1, { stR.2 with lazy := lazy' })) where
  mem_supp := hmem
  st1_eq := rfl
  idx_eq := rfl
  coins_eq := rfl
  made_eq := rfl
  bad_eq := rfl
  res_eq := by
    cases receiveB0Post P ℓ (stR.1.st .B) msg rc u with
    | none => rfl
    | some v => rcases v with ⟨st', t', i', m'⟩; simp [hop2Commit, patchPartyIdx]
  on_some := by
    intro r hr; simp only [Option.mem_def, Option.map_eq_some_iff] at hr
    rcases hr with ⟨⟨st', t', i', m'⟩, hrec, rfl⟩
    exact ⟨fun R hR => by simp [hop2Commit, Function.update_of_ne hR], by simp [hop2Commit],
      (fun hA => by cases hA),
      fun _ => ⟨by simp [hop2Commit],
        receiveB0Post_epoch_ne_zero (stR.1.st .B) msg rc u st' t' i' m' hrec⟩⟩
  tbl_rel := htbl

private theorem stepReceiveSpk_bind_hop2Recv_zero_nonB0
    (hcodec : P.codec = protoSignalCodec) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hz : ∀ z, Dh.dh z 0 = 0) {Q : Party} {c : Bytes} {rc : BitVec 256}
    {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true)
    (hnonB0 : Q = .A ∨ (Q = .B ∧ (stR.1.st .B).epoch ≠ 0))
    (FL : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256) → ProbComp Bool)
    (FR : Hop2Out Pt ℓ × Hop2State Pt ℓ → ProbComp Bool) (d : ℝ≥0∞)
    (hF : ∀ outL outR, Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 Q c rc stR outL outR →
      𝒟[FL outL] {true} ≤ 𝒟[FR outR] {true} + d) :
    𝒟[stepReceiveSpk P ℓ Dh encT decT s (stL.1.st Q) c rc stL.2.1 >>= FL] {true} ≤
      𝒟[simulateQ (pureStepImpl ((extractPRF P.C.F encPt).tag
          (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR) >>= FR]
        {true} + d := by
  have hpQ : (stR.1.st Q).party = Q := hrel.inv_R.party_eq Q
  have hstL_Q : stL.1.st Q = patchPartyIdx 1
      (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1 (stR.2.idx Q) (stR.1.st Q) := by
    rw [hrel.st1_eq]; rfl
  have hcondF : ((stL.1.st Q).party == .B && (stL.1.st Q).epoch == 0) = false := by
    rw [hstL_Q, patchPartyIdx_party, patchPartyIdx_epoch, hpQ]
    rcases hnonB0 with rfl | ⟨rfl, hne0⟩; · rfl
    · simp [hne0]
  have hidx_cases : stR.2.idx (stR.1.st Q).party = none ∨
      (stR.2.idx (stR.1.st Q).party = some 1 ∧
        ∃ ckS0, (stR.1.st Q).session.senderChain =
          some ⟨KeyPair.generate P.C (stR.2.coins (stR.1.st Q).party), ckS0⟩) := by
    rw [hpQ]; rcases hnonB0 with rfl | ⟨rfl, hne0⟩
    · rcases hrel.idx_A with h | ⟨h, _⟩
      · exact .inl h
      · exact .inr ⟨h, hrel.inv_R.coins_sc .A (by simp [h])⟩
    · rcases hrel.idx_B with ⟨h, _⟩ | ⟨_, he0, _⟩
      · exact .inl h
      · exact absurd he0 hne0
  obtain ⟨opt, hrun, hmap, hprops⟩ := hop2Recv_patchPartyIdx_eq (ℓ := ℓ) P hcodec Dh encPt encT
    decT hX hz 0 1 (by omega) (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1
    (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).2 (stR.1.st Q) c rc stR horc hidx_cases
  have hrun' :
      (hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR =
        pure (opt, stR) := hrun
  unfold stepReceiveSpk; rw [hcondF]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hrun', simulateQ_pure]
  apply hF
  refine ⟨by rw [hrun']; simp [StateT.run_pure], rfl, rfl, rfl, rfl, rfl,
    by rw [hpQ] at hmap; dsimp only []; rw [hstL_Q, ← hmap], ?_, hrel.tbl_rel⟩
  intro r hr; obtain ⟨hidx_out, hoth, hmade, _, _⟩ := hprops r hr
  rw [hpQ] at hidx_out hoth hmade
  refine ⟨hoth, hmade, fun hQA => ?_, fun hQB => ?_⟩
  · subst hQA; rcases hidx_out with hnone | ⟨hsome, _⟩
    · exact .inl hnone
    · refine .inr ⟨hsome, ?_⟩
      rcases hrel.idx_A with hnone_A | ⟨hsome_A, hce_A⟩
      · exfalso
        have hrun_none := hop2Recv_run_of_idx_none (ℓ := ℓ) P Dh encT decT
          (hop2HybPrg P encPt 0 prk) (stR.1.st .A) c rc stR (by rw [hpQ]; exact hnone_A)
        rw [hrun'] at hrun_none; injection hrun_none with hpair
        rcases Prod.mk.inj hpair with ⟨hopt_eq, _⟩; subst hopt_eq
        simp only [Option.mem_def, Option.map_eq_some_iff] at hr
        rcases hr with ⟨_, _, rfl⟩; simp [hop2Commit, hnone_A] at hsome
      · rcases r with ⟨⟨st', t', i', m'⟩, u⟩
        have hsupp_R : ((opt, stR), ([] : List (Pt × BitVec 256))) ∈ support
            ((simulateQ (lazyImpl (Pt := Pt))
              ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk)
                (stR.1.st .A) c rc).run stR)).run []) := by rw [hrun']; simp [StateT.run_pure]
        obtain ⟨msg, htry, ⟨idx, hfind, _, hce_eq, _, hlen_eq, _⟩ | ⟨hfind_none, _⟩⟩ :=
          hop2Recv_support_window_props P Dh encT decT (hop2HybPrg P encPt 0 prk)
            (stR.1.st .A) c rc stR [] ((opt, stR), []) hsupp_R st' t' i' m' u hr
        · have hpos_len : 0 < st'.session.receiverChains.length := by
            rw [hlen_eq]; exact List.length_pos_iff.mpr fun hnil => by simp [hnil] at hfind
          rw [hce_eq, hce_A]
          simp [Nat.sub_eq_zero_of_le (by omega : 1 ≤ st'.session.receiverChains.length)]
        · exfalso
          have hbot : (pure (none, stR) : Hop2Comp Pt _) = pure (opt, stR) → False := fun h => by
            injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩; cases hr
          have hrun2 := hrun'; unfold hop2Recv at hrun2; rw [htry] at hrun2; dsimp only [] at hrun2
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hpQ, hsome_A, hfind_none,
            Option.isNone_none, ↓reduceIte] at hrun2
          unfold hop2DH at hrun2
          cases hdec : decT msg.senderRatchetKey with
          | none => rw [hdec] at hrun2; exact hbot hrun2
          | some T =>
            rw [hdec] at hrun2; dsimp only [] at hrun2; split at hrun2; · exact hbot hrun2
            cases hsc : (stR.1.st .A).session.senderChain with
            | none => rw [hsc] at hrun2; exact hbot hrun2
            | some sc =>
              rw [hsc] at hrun2; unfold hop2RecvHalf at hrun2; dsimp only [] at hrun2
              split at hrun2; · exact hbot hrun2
              dsimp only [hop2HybPrg, pureStepHyb] at hrun2
              simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, StateT.run_bind,
                stateT_lift_run_hop2, StateT.run_pure, pure_bind] at hrun2
              unfold hop2SendHalf at hrun2; dsimp only [] at hrun2
              split at hrun2; · exact hbot hrun2
              simp only [pure_bind] at hrun2; split at hrun2; · exact hbot hrun2
              simp only [Pure.pure] at hrun2; injection hrun2 with hpair
              rcases Prod.mk.inj hpair with ⟨hopt_eq, _⟩
              rw [← hopt_eq] at hr; injection hr with hr_eq
              rcases Prod.mk.inj hr_eq with ⟨_, rfl⟩; simp [hop2Commit] at hsome
  · subst hQB; rcases hnonB0 with hA | ⟨_, hne0⟩
    · cases hA
    · rcases hrel.idx_B with ⟨hnone, _⟩ | ⟨_, he0, _⟩
      · have hrun_none := hop2Recv_run_of_idx_none (ℓ := ℓ) P Dh encT decT
          (hop2HybPrg P encPt 0 prk) (stR.1.st .B) c rc stR (by rw [hpQ]; exact hnone)
        rw [hrun'] at hrun_none; injection hrun_none with hpair
        rcases Prod.mk.inj hpair with ⟨hopt_eq, _⟩; subst hopt_eq
        simp only [Option.mem_def, Option.map_eq_some_iff] at hr
        rcases hr with ⟨⟨st', t', i', m'⟩, hrec, rfl⟩
        exact ⟨by simp [hop2Commit, hnone],
          sessionSchemeU_receive_epoch_ne_zero (stR.1.st .B) c rc st' t' i' m' hne0 hrec⟩
      · exact absurd he0 hne0

private theorem hop2DH_tail_eq_receiveB0Post
    (hX : X25519RealizesDh P.C Dh encPt encT) (g : GhostState Bytes) (msg : SignalMessage)
    (rc u : BitVec 256) (T : Pt) (st' : Hop2State Pt ℓ)
    (hpB : g.party = .B) (he0 : g.epoch = 0) (hce : g.chainEpochs = [])
    (hrc : g.session.receiverChains = []) (hT0 : T ≠ 0) (hencT : encT T = msg.senderRatchetKey) :
    let rk := (Ratchet.rootExpand P.C.F (keyToBytes32 u)).1
    let tag := (extractPRF P.C.F encPt).tag rk (Dh.dh rc T)
    let exp := Ratchet.rootExpand P.C.F (keyToBytes32 tag)
    rootCreateChain P.C rk msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey =
      .ok (exp.1, ⟨exp.2, 0⟩) ∧
    (match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
        { g.session with
          previousCounter := 0
          rootKey := exp.1
          receiverChains := RatchetState.evictReceiverChains
            (g.session.receiverChains ++
              [(⟨msg.senderRatchetKey, some ⟨(Ratchet.rootExpand P.C.F (keyToBytes32 u)).2, 0⟩, []⟩ :
                ReceiverChain)])
          senderChain := some ⟨KeyPair.generate P.C rc, ⟨exp.2, 0⟩⟩ } with
      | (.error _, _) => (pure none : Hop2M Pt ℓ (Hop2Out Pt ℓ))
      | (.ok m, s_out) =>
        let epochs := (g.chainEpochs ++ [g.epoch + 1]).drop
          ((g.chainEpochs.length + 1) - s_out.receiverChains.length)
        pure (some (({ g with session := s_out, epoch := g.epoch + 1, chainEpochs := epochs },
          g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m),
          some (⟨none, rc, none⟩ : Hop2Upd Pt)))).run st' =
      pure ((receiveB0Post P ℓ g msg rc u).map
        (fun r => (r, some (⟨none, rc, none⟩ : Hop2Upd Pt))), st') := by
  intro rk tag exp
  have hcc := rootCreateChain_generate_honest P.C (libX25519Rel_model hX) rk rc hT0
    (their := msg.senderRatchetKey) (by rw [← hencT]; exact encT_bytes_toList hX T)
  rw [← SpkHop2.expand_extract_eq_rootPRNG P.C.F encPt _ _] at hcc
  dsimp only [expandPRG] at hcc; refine ⟨hcc, ?_⟩
  unfold receiveB0Post expandPRG; dsimp only []
  rw [hcc, hpB, he0, hce, hrc]; dsimp only [List.nil_append, List.length_nil, Nat.zero_add]
  have hevict : RatchetState.evictReceiverChains
      ([⟨msg.senderRatchetKey, some ⟨(Ratchet.rootExpand P.C.F (keyToBytes32 u)).2, 0⟩, []⟩] :
        List ReceiverChain) =
      [⟨msg.senderRatchetKey, some ⟨(Ratchet.rootExpand P.C.F (keyToBytes32 u)).2, 0⟩, []⟩] := rfl
  rw [hevict]
  rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .B) msg .whisper rc _ with
    ⟨r_tr, s_out⟩
  cases r_tr <;> rfl

omit [SampleableType Pt] in
private theorem mem_support_lazyImpl_hop2Recv_of_pureStep {Q : Party} {c : Bytes} {rc : BitVec 256}
    {stR : Hop2State Pt ℓ} {outR : Hop2Out Pt ℓ × Hop2State Pt ℓ}
    (h : outR ∈ support (simulateQ
      (pureStepImpl ((extractPRF P.C.F encPt).tag (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1))
      ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR))) :
    (outR, ([] : List (Pt × BitVec 256))) ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run []) := by
  rw [hop2HybPrg, simulateQ_lazyImpl_hop2Recv_pureStep]
  simp only [support_map, Set.mem_image]; exact ⟨outR, h, rfl⟩

private theorem hop2Recv_B0_pureStep_eq (hX : X25519RealizesDh P.C Dh encPt encT)
    {ck0 : BitVec 256} {c : Bytes} {rc : BitVec 256}
    {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hsome : stR.2.idx .B = some 0) (he0 : (stR.1.st .B).epoch = 0) (hcoins : stR.2.coins .B = x)
    (hce : (stR.1.st .B).chainEpochs = []) (hrc : (stR.1.st .B).session.receiverChains = [])
    (hsc : (stR.1.st .B).session.senderChain = some ⟨KeyPair.generate P.C x, ⟨ck0, 0⟩⟩) :
    simulateQ (pureStepImpl ((extractPRF P.C.F encPt).tag
        (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1))
      ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st .B) c rc).run stR) =
      match SignalMessage.tryFrom P.codec c with
      | .error _ => pure (none, stR)
      | .ok msg => match decT msg.senderRatchetKey with
        | none => pure (none, stR)
        | some T => if T = 0 ∨ encT T ≠ msg.senderRatchetKey then pure (none, stR)
          else if Dh.dh s T = Dh.dh s A0 then
            pure ((receiveB0Post P ℓ (stR.1.st .B) msg rc prk).map
              (fun r => (r, some (⟨none, rc, none⟩ : Hop2Upd Pt))),
              (stR.1, { stR.2 with lazy := stR.2.lazy }))
          else match stR.2.lazy.lookup (0, Dh.dh x T) with
            | some u =>
              pure ((receiveB0Post P ℓ (stR.1.st .B) msg rc u).map
                (fun r => (r, some (⟨none, rc, none⟩ : Hop2Upd Pt))),
                (stR.1, { stR.2 with lazy := stR.2.lazy }))
            | none => do
              let u ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              return ((receiveB0Post P ℓ (stR.1.st .B) msg rc u).map
                (fun r => (r, some (⟨none, rc, none⟩ : Hop2Upd Pt))),
                (stR.1, { stR.2 with lazy := ((0, Dh.dh x T), u) :: stR.2.lazy })) := by
  set g := stR.1.st .B; have hpB : g.party = .B := hrel.inv_R.party_eq .B
  have hM := libX25519Rel_model hX
  unfold hop2Recv; cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp [StateT.run_pure]
  | ok msg =>
    dsimp only []
    have hfind : (g.session.receiverChains.findIdx?
        (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true := by simp [hrc]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hpB, hsome, hfind, ↓reduceIte, hcoins]
    unfold hop2DH; cases hdec : decT msg.senderRatchetKey with
    | none => simp [StateT.run_pure]
    | some T =>
      dsimp only []; by_cases hT : T = 0 ∨ encT T ≠ msg.senderRatchetKey
      · simp [hT, StateT.run_pure]
      · simp only [hT, ↓reduceIte, hsc]
        have hT0 : T ≠ 0 := fun h0 => hT (.inl h0)
        have hencT : encT T = msg.senderRatchetKey := Classical.not_not.mp fun hne => hT (.inr hne)
        have hxT0 : Dh.dh x T ≠ 0 := hM.dh_ne_zero x T hT0
        have hrcT0 : Dh.dh rc T ≠ 0 := hM.dh_ne_zero rc T hT0
        dsimp only [hop2HybPrg, pureStepHyb]
        by_cases hs : Dh.dh s T = Dh.dh s A0
        · obtain ⟨_, hlR⟩ := (hrel.tbl_rel T).1 hs
          have htail := (hop2DH_tail_eq_receiveB0Post (ℓ := ℓ) (P := P) hX g msg rc prk T stR
            hpB he0 hce hrc hT0 hencT).2
          unfold hop2RecvHalf hop2SendHalf
          simp only [hs, hxT0, hrcT0, le_refl, Nat.not_lt_zero, Nat.add_one_ne_zero, ↓reduceIte,
            StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_lift_run_hop2,
            bind_assoc, pure_bind, hlR]
          exact (congrArg (simulateQ _) htail).trans rfl
        · obtain ⟨hmR, _⟩ := (hrel.tbl_rel T).2 hs; unfold hop2RecvHalf hop2SendHalf hop2Lazy
          simp only [hs, hxT0, le_refl, ↓reduceIte, StateT.run_bind, StateT.run_get,
            StateT.run_pure, stateT_lift_run_hop2, bind_assoc, pure_bind, hmR]
          cases hlazy : stR.2.lazy.lookup (0, Dh.dh x T) with
          | some u =>
            obtain ⟨hcc, htail⟩ := hop2DH_tail_eq_receiveB0Post (ℓ := ℓ) (P := P) hX g msg rc u T
              stR hpB he0 hce hrc hT0 hencT
            simp only [StateT.run_pure, pure_bind, hcc]; exact (congrArg (simulateQ _) htail).trans rfl
          | none =>
            simp only [stateT_lift_run_hop2, StateT.run_bind, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind, simulateQ_bind, simulateQ_pureStepImpl_hop2Unif]
            refine bind_congr fun u => ?_
            obtain ⟨hcc, htail⟩ := hop2DH_tail_eq_receiveB0Post (ℓ := ℓ) (P := P) hX g msg rc u T
              (stR.1, { stR.2 with lazy := ((0, Dh.dh x T), u) :: stR.2.lazy })
              hpB he0 hce hrc hT0 hencT
            simp only [hcc, simulateQ_pure, pure_bind]; exact (congrArg (simulateQ _) htail).trans rfl

private theorem stepReceiveSpk_bind_hop2Recv_zero_B0
    {ck0 : BitVec 256} (hX : X25519RealizesDh P.C Dh encPt encT)
    (hker : ∀ (z : BitVec 256) (P_pt P' : Pt),
      Dh.dh z P_pt = Dh.dh z P' ↔ Dh.dh s P_pt = Dh.dh s P')
    {c : Bytes} {rc : BitVec 256} {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hsome : stR.2.idx .B = some 0) (he0 : (stR.1.st .B).epoch = 0) (hcoins : stR.2.coins .B = x)
    (hce : (stR.1.st .B).chainEpochs = []) (hrc : (stR.1.st .B).session.receiverChains = [])
    (hsc : (stR.1.st .B).session.senderChain = some ⟨KeyPair.generate P.C x, ⟨ck0, 0⟩⟩)
    (FL : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256) → ProbComp Bool)
    (FR : Hop2Out Pt ℓ × Hop2State Pt ℓ → ProbComp Bool) (d : ℝ≥0∞)
    (hF : ∀ outL outR, Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 .B c rc stR outL outR →
      𝒟[FL outL] {true} ≤ 𝒟[FR outR] {true} + d) :
    𝒟[stepReceiveSpk P ℓ Dh encT decT s (stL.1.st .B) c rc stL.2.1 >>= FL] {true} ≤
      𝒟[simulateQ (pureStepImpl ((extractPRF P.C.F encPt).tag
          (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st .B) c rc).run stR) >>= FR]
        {true} + d := by
  have hpB : (stR.1.st .B).party = .B := hrel.inv_R.party_eq .B
  have hstL_B : stL.1.st .B = stR.1.st .B := by
    rw [hrel.st1_eq]; dsimp only [patchGamePartyIdx]; rw [hsome]; rfl
  have hcondT : ((stR.1.st .B).party == .B && (stR.1.st .B).epoch == 0) = true := by simp [hpB, he0]
  have hpure := hop2Recv_B0_pureStep_eq hX hrel hsome he0 hcoins hce hrc hsc (c := c) (rc := rc)
  unfold stepReceiveSpk; rw [hstL_B, hcondT, hpure]; simp only [↓reduceIte]; unfold stepReceiveB0
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ =>
    simp only [pure_bind]
    exact hF _ _ (hop2Init3RecvOutRel_of_none hrel
      (mem_support_lazyImpl_hop2Recv_of_pureStep (by rw [hpure, htry]; simp)))
  | ok msg =>
    dsimp only []; cases hdec : decT msg.senderRatchetKey with
    | none =>
      simp only [pure_bind]
      exact hF _ _ (hop2Init3RecvOutRel_of_none hrel
        (mem_support_lazyImpl_hop2Recv_of_pureStep (by rw [hpure]; simp [htry, hdec])))
    | some T =>
      dsimp only []; by_cases hT : T = 0 ∨ encT T ≠ msg.senderRatchetKey
      · simp only [hT, ↓reduceIte, pure_bind]
        exact hF _ _ (hop2Init3RecvOutRel_of_none hrel
          (mem_support_lazyImpl_hop2Recv_of_pureStep (by rw [hpure]; simp [htry, hdec, hT])))
      · simp only [hT, ↓reduceIte]; by_cases hs : Dh.dh s T = Dh.dh s A0
        · obtain ⟨hlL, _⟩ := (hrel.tbl_rel T).1 hs
          unfold stepTableFor; rw [hlL]; simp only [hs, ↓reduceIte, pure_bind]
          exact hF _ _ (hop2Init3RecvOutRel_of_B0_out
            (mem_support_lazyImpl_hop2Recv_of_pureStep (by rw [hpure]; simp [htry, hdec, hT, hs]))
            hrel.tbl_rel)
        · obtain ⟨_, hlEq⟩ := (hrel.tbl_rel T).2 hs; unfold stepTableFor; simp only [hs, ↓reduceIte]
          cases hlazy : stR.2.lazy.lookup (0, Dh.dh x T) with
          | some u =>
            rw [hlEq.trans hlazy]; simp only [pure_bind]
            exact hF _ _ (hop2Init3RecvOutRel_of_B0_out
              (mem_support_lazyImpl_hop2Recv_of_pureStep
                (by rw [hpure]; simp [htry, hdec, hT, hs, hlazy]))
              hrel.tbl_rel)
          | none =>
            rw [hlEq.trans hlazy]; simp only [bind_assoc, pure_bind]
            refine bind_evalDist_true_le_add_of_support_window ($ᵗ BitVec 256) _ _ d fun u _ =>
              hF _ _ (hop2Init3RecvOutRel_of_B0_out
                (mem_support_lazyImpl_hop2Recv_of_pureStep
                  (by rw [hpure]; simp [htry, hdec, hT, hs, hlazy])) fun T' => ⟨fun hs' => by
                have hne_s : (Dh.dh s T' == Dh.dh s T) = false :=
                  beq_eq_false_iff_ne.mpr fun heq => hs (heq ▸ hs')
                dsimp only [tableFor, List.map, List.lookup]; rw [hne_s]
                exact (hrel.tbl_rel T').1 hs',
              fun hns' => by
                obtain ⟨hmR', hlEq'⟩ := (hrel.tbl_rel T').2 hns'; refine ⟨hmR', ?_⟩
                dsimp only [tableFor, List.map, List.lookup]
                by_cases heq_s : Dh.dh s T' = Dh.dh s T
                · simp [heq_s, (hker x T' T).mpr heq_s]
                · have hne_x : Dh.dh x T' ≠ Dh.dh x T := fun hx => heq_s ((hker x T' T).mp hx)
                  have hbeq_x : (((0 : ℕ), Dh.dh x T') == ((0 : ℕ), Dh.dh x T)) = false := by
                    simp [hne_x]
                  rw [beq_eq_false_iff_ne.mpr heq_s, hbeq_x]; exact hlEq'⟩)

private theorem stepReceiveSpk_bind_hop2Recv_zero
    (hcodec : P.codec = protoSignalCodec) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hz : ∀ z, Dh.dh z 0 = 0)
    (hker : ∀ (z : BitVec 256) (P_pt P' : Pt),
      Dh.dh z P_pt = Dh.dh z P' ↔ Dh.dh s P_pt = Dh.dh s P')
    {Q : Party} {c : Bytes} {rc : BitVec 256} {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ}
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true)
    (FL : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256) → ProbComp Bool)
    (FR : Hop2Out Pt ℓ × Hop2State Pt ℓ → ProbComp Bool) (d : ℝ≥0∞)
    (hF : ∀ outL outR, Hop2Init3RecvOutRel P Dh encPt decT encT s x prk A0 Q c rc stR outL outR →
      𝒟[FL outL] {true} ≤ 𝒟[FR outR] {true} + d) :
    𝒟[stepReceiveSpk P ℓ Dh encT decT s (stL.1.st Q) c rc stL.2.1 >>= FL] {true} ≤
      𝒟[(simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run []
        >>= fun z => FR z.1] {true} + d := by
  rw [show ((simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run []
        >>= fun z => FR z.1) =
      (simulateQ (pureStepImpl ((extractPRF P.C.F encPt).tag
          (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR) >>= FR) by
    rw [hop2HybPrg, simulateQ_lazyImpl_hop2Recv_pureStep]; simp [map_eq_bind_pure_comp, bind_assoc]]
  cases Q with
  | A => exact stepReceiveSpk_bind_hop2Recv_zero_nonB0 hcodec hX hz hrel horc (.inl rfl) FL FR d hF
  | B =>
    rcases hrel.idx_B with ⟨_, hne0⟩ | ⟨hsome, he0, _, hcoins, hce, hrc, ck0, hsc⟩
    · exact stepReceiveSpk_bind_hop2Recv_zero_nonB0 hcodec hX hz hrel horc (.inr ⟨rfl, hne0⟩)
        FL FR d hF
    · exact stepReceiveSpk_bind_hop2Recv_zero_B0 hX hker hrel hsome he0 hcoins hce hrc hsc
        FL FR d hF

omit [SampleableType Pt] in
private theorem hop2RecvWithPost_zero_pull {Q : Party} {c : Bytes} {stR : Hop2State Pt ℓ}
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (cont : Option (SM.RecvResult (CBC.Plain ℓ)) → Hop2State Pt ℓ →
      List (Pt × BitVec 256) → ProbComp Bool) :
    ((simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR
        return post res.1 res.2)).run [] >>= fun z => cont z.1.1 z.1.2 z.2) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        (simulateQ (lazyImpl (Pt := Pt)) ((hop2Recv P Dh encT decT
          (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run [] >>= fun z =>
        let p := post z.1.1 z.1.2
        cont p.1 p.2 []) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif,
    stateT_lift_probComp_run, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  refine bind_congr fun _ => ?_
  rw [hop2HybPrg, simulateQ_lazyImpl_hop2Recv_pureStep]
  simp [map_eq_bind_pure_comp, bind_assoc]

/-! ## Parameterized `runSpkBadCfg` to `runHop2Cfg` at `k = 0` -/

private theorem evalDist_runSpkBadCfg_deliver_le {Tr : Type} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (hcodec : P.codec = protoSignalCodec)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ z, Dh.dh z 0 = 0)
    (hker : ∀ (z : BitVec 256) (P_pt P' : Pt),
      Dh.dh z P_pt = Dh.dh z P' ↔ Dh.dh s P_pt = Dh.dh s P')
    {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ} (tr : Tr)
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hwin_inv : Hop2WindowInv P stR.1) (Q : Party) (c : Bytes)
    (cont_L : Option (SM.RecvResult (CBC.Plain ℓ)) → SpkBadSt Pt ℓ → Tr → ProbComp Bool)
    (cont_R : Option (SM.RecvResult (CBC.Plain ℓ)) → Hop2State Pt ℓ → Tr →
      List (Pt × BitVec 256) → ProbComp Bool) (d : ℝ≥0∞)
    (hcont : ∀ r sL sR tr', Hop2Init3Rel P Dh decT encT s x prk A0 sL sR → Hop2WindowInv P sR.1 →
      𝒟[cont_L r sL tr'] {true} ≤ 𝒟[cont_R r sR tr' []] {true} + d) :
    𝒟[(deliverSpkBadCfg cfg Dh s (Q, c)).run (stL.1, stL.2.1, stL.2.2, tr) >>= fun r =>
        cont_L r.1 (r.2.1, r.2.2.1, r.2.2.2.1) r.2.2.2.2] {true} ≤
      𝒟[(simulateQ (lazyImpl (Pt := Pt))
          ((hop2Deliver P Dh encT decT s (hop2HybPrg P encPt 0 prk) (Q, c)).run stR)).run [] >>=
        fun z => cont_R z.1.1 z.1.2 (cfg.onDeliver tr (Q, c) z.1.1) z.2] {true} +
        d + (5 : ℝ≥0∞) * hop2GuessUnit Dh := by
  have hwin_eq : stL.1.win = stR.1.win := by rw [hrel.st1_eq]; rfl
  have hin_eq : stL.1.inTransit Q.other c = stR.1.inTransit Q.other c := by rw [hrel.st1_eq]; rfl
  by_cases hwin : stR.1.win = true
  · unfold deliverSpkBadCfg deliverSpkFlagCfg hop2Deliver
    simp only [StateT.run_bind, StateT.run_get, StateT.run_mk, pure_bind,
      hwin_eq.trans hwin, hwin, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact (hcont none stL stR _ hrel hwin_inv).trans le_self_add
  · have hwin_R := Bool.eq_false_iff.mpr hwin; have hwin_L := hwin_eq.trans hwin_R
    cases hin_R : stR.1.inTransit Q.other c with
    | none =>
      unfold deliverSpkBadCfg deliverSpkFlagCfg hop2Deliver
      simp only [StateT.run_bind, StateT.run_get, StateT.run_mk, pure_bind,
        hwin_L, hwin_R, Bool.false_eq_true, ↓reduceIte, hin_eq.trans hin_R, hin_R,
        StateT.run_pure, simulateQ_pure]
      exact (hcont none stL stR _ hrel hwin_inv).trans le_self_add
    | some r =>
      have hin_L := hin_eq.trans hin_R
      have hrun_L : (deliverSpkBadCfg cfg Dh s (Q, c)).run (stL.1, stL.2.1, stL.2.2, tr) =
          (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
            stepReceiveSpk P ℓ Dh encT decT s (stL.1.st Q) c rc stL.2.1 >>= fun outL =>
            let p := spkDeliverPostL P s Q c (stL.1.st Q) r outL.1 (stL.1, outL.2, stL.2.2)
            pure (p.1, (p.2.1, p.2.2.1, p.2.2.2, cfg.onDeliver tr (Q, c) p.1))) := by
        unfold deliverSpkBadCfg deliverSpkFlagCfg
        simp only [StateT.run_mk, hwin_L, Bool.false_eq_true, ↓reduceIte, hin_L]
        exact bind_congr fun _ => bind_congr fun outL => by cases outL.1 <;> rfl
      rw [hrun_L, hop2Deliver_run_eq_post P Dh encT decT s
        (hop2HybPrg P encPt 0 prk) Q c stR r hwin_R hin_R,
        hop2RecvWithPost_zero_pull _ (fun o sR tR => cont_R o sR (cfg.onDeliver tr (Q, c) o) tR)]
      have horc := inTransit_hop2GameInv hrel.inv_R hin_R
      have hstep : ∀ rc,
          (∀ outR, (outR, ([] : List (Pt × BitVec 256))) ∈ support ((simulateQ (lazyImpl (Pt := Pt))
              ((hop2Recv P Dh encT decT (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run []) →
            Hop2WindowInv P (hop2DeliverPost P s Q c (stR.1.st Q) r outR.1 outR.2).2.1) →
          𝒟[stepReceiveSpk P ℓ Dh encT decT s (stL.1.st Q) c rc stL.2.1 >>= fun outL =>
              let p := spkDeliverPostL P s Q c (stL.1.st Q) r outL.1 (stL.1, outL.2, stL.2.2)
              cont_L p.1 p.2 (cfg.onDeliver tr (Q, c) p.1)] {true} ≤
            𝒟[(simulateQ (lazyImpl (Pt := Pt)) ((hop2Recv P Dh encT decT
                (hop2HybPrg P encPt 0 prk) (stR.1.st Q) c rc).run stR)).run [] >>= fun z =>
              let p := hop2DeliverPost P s Q c (stR.1.st Q) r z.1.1 z.1.2
              cont_R p.1 p.2 (cfg.onDeliver tr (Q, c) p.1) []] {true} + d :=
        fun rc hwin_rc =>
          stepReceiveSpk_bind_hop2Recv_zero (Q := Q) (rc := rc) hcodec hX hz hker hrel horc
            (fun outL =>
              let p := spkDeliverPostL P s Q c (stL.1.st Q) r outL.1 (stL.1, outL.2, stL.2.2)
              cont_L p.1 p.2 (cfg.onDeliver tr (Q, c) p.1))
            (fun outR =>
              let p := hop2DeliverPost P s Q c (stR.1.st Q) r outR.1 outR.2
              cont_R p.1 p.2 (cfg.onDeliver tr (Q, c) p.1) []) d fun outL outR hout => by
              obtain ⟨hres_eq, hrel'⟩ := hout.deliverPost r hrel
              dsimp only []; rw [hres_eq]; exact hcont _ _ _ _ hrel' (hwin_rc outR hout.mem_supp)
      simp only [bind_assoc, pure_bind]
      rcases hwin_inv with hpos | hcore
      · refine (bind_evalDist_true_le_add_of_support_window ($ᵗ BitVec 256) _ _ d fun rc _ =>
          hstep rc fun outR hmem =>
            hop2DeliverPost_preserves_pos_chainEpochs P Dh encT decT s
              (hop2HybPrg P encPt 0 prk) Q c r rc stR [] hpos (outR, []) hmem).trans le_self_add
      · have hcs_le : ((stR.1.st Q.other).session.receiverChains.length : ℝ≥0∞) ≤ 5 := by
          cases Q.other with | A => exact_mod_cast hcore.nA_le | B => exact_mod_cast hcore.csB_le
        have hbad_le := (hasKeyInChainsBool_prob_le_hop2GuessUnit P Dh encPt decT encT hX hdec
          (stR.1.st Q.other).session.receiverChains).trans (mul_le_mul_of_nonneg_right hcs_le zero_le)
        refine (bind_apply_le_add_of_evalDist_le_on_good_window ($ᵗ BitVec 256) _ _
          (fun rc => hasKeyInChainsBool (KeyPair.generate P.C rc).publicKey
            (stR.1.st Q.other).session.receiverChains) d fun rc hgood =>
          hstep rc fun outR hmem =>
            hop2DeliverPost_preserves_hop2WindowInv P Dh encT decT s
              (hop2HybPrg P encPt 0 prk) Q c r rc stR [] (.inr hcore) hin_R hgood
              (outR, []) hmem).trans (add_le_add_right hbad_le _)

private theorem evalDist_runSpkBadCfg_inject_le {Tr : Type}
    (hcodec : P.codec = protoSignalCodec) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hz : ∀ z, Dh.dh z 0 = 0) {qep : ℕ}
    (hker : ∀ (z : BitVec 256) (P_pt P' : Pt),
      Dh.dh z P_pt = Dh.dh z P' ↔ Dh.dh s P_pt = Dh.dh s P')
    {stL : SpkBadSt Pt ℓ} {stR : Hop2State Pt ℓ} (tr : Tr)
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hwin_inv : Hop2WindowInv P stR.1) (Q : Party) (c : Bytes)
    (cont_L : Option (SM.RecvResult (CBC.Plain ℓ)) → SpkBadSt Pt ℓ → Tr → ProbComp Bool)
    (cont_R : Option (SM.RecvResult (CBC.Plain ℓ)) → Hop2State Pt ℓ →
      List (Pt × BitVec 256) → ProbComp Bool) (d : ℝ≥0∞)
    (hcont : ∀ r sL sR, Hop2Init3Rel P Dh decT encT s x prk A0 sL sR → Hop2WindowInv P sR.1 →
      𝒟[cont_L r sL tr] {true} ≤ 𝒟[cont_R r sR []] {true} + d) :
    𝒟[(injectSpkBadCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s
          (Q, c)).run (stL.1, stL.2.1, stL.2.2, tr) >>= fun r =>
        cont_L r.1 (r.2.1, r.2.2.1, r.2.2.2.1) r.2.2.2.2] {true} ≤
      𝒟[(simulateQ (lazyImpl (Pt := Pt))
          ((hop2Inject P Dh encT decT qep s (hop2HybPrg P encPt 0 prk) (Q, c)).run stR)).run [] >>=
        fun z => cont_R z.1.1 z.1.2 z.2] {true} + d := by
  have hguard_eq : (stL.1.win || (stL.1.inTransit Q.other c).isSome || !(stL.1.safeInj 3) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c)) =
      (stR.1.win || (stR.1.inTransit Q.other c).isSome || !(stR.1.safeInj 3) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c)) := by rw [hrel.st1_eq]; rfl
  by_cases hg : (stR.1.win || (stR.1.inTransit Q.other c).isSome || !(stR.1.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
  · unfold injectSpkBadCfg injectSpkFlagCfg hop2Inject
    simp only [StateT.run_bind, StateT.run_get, StateT.run_mk, pure_bind,
      hguard_eq.trans hg, hg, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact hcont none stL stR hrel hwin_inv
  · have hg_R := Bool.eq_false_iff.mpr hg; have hg_L := hguard_eq.trans hg_R
    have horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true := by
      revert hg_R; cases ratchetKeyAdmissible protoSignalCodec decT encT c <;> simp
    have hrun_L : (injectSpkBadCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s
          (Q, c)).run (stL.1, stL.2.1, stL.2.2, tr) =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
          stepReceiveSpk P ℓ Dh encT decT s (stL.1.st Q) c rc stL.2.1 >>= fun outL =>
          let p := spkInjectPostL P qep s Q c (stL.1.st Q) outL.1 (stL.1, outL.2, stL.2.2)
          pure (p.1, (p.2.1, p.2.2.1, p.2.2.2, tr))) := by
      unfold injectSpkBadCfg injectSpkFlagCfg
      simp only [StateT.run_mk, hg_L, Bool.false_eq_true, ↓reduceIte]
      refine bind_congr fun _ => bind_congr fun outL => ?_
      cases outL.1 with
      | none => rfl
      | some v => rcases v with ⟨st', t', i', m'⟩; dsimp only [spkInjectPostL]; split <;> [rfl; (split <;> rfl)]
    rw [hrun_L, hop2Inject_run_eq_post P Dh encT decT qep s (hop2HybPrg P encPt 0 prk) Q c stR hg_R,
      hop2RecvWithPost_zero_pull _ cont_R]
    simp only [bind_assoc, pure_bind]
    refine bind_evalDist_true_le_add_of_support_window ($ᵗ BitVec 256) _ _ d fun rc _ =>
      stepReceiveSpk_bind_hop2Recv_zero (Q := Q) (rc := rc) hcodec hX hz hker hrel horc
        (fun outL =>
          let p := spkInjectPostL P qep s Q c (stL.1.st Q) outL.1 (stL.1, outL.2, stL.2.2)
          cont_L p.1 p.2 tr)
        (fun outR =>
          let p := hop2InjectPost P qep s Q c (stR.1.st Q) outR.1 outR.2
          cont_R p.1 p.2 []) d fun outL outR hout => by
          obtain ⟨hres_eq, hrel'⟩ := hout.injectPost (qep := qep) hrel
          have hwin' := hop2InjectPost_preserves_hop2WindowInv P Dh encT decT qep s
            (hop2HybPrg P encPt 0 prk) Q c rc stR [] hwin_inv (outR, []) hout.mem_supp
          dsimp only []; rw [hres_eq]; exact hcont _ _ _ hrel' hwin'

end BridgeAux

theorem evalDist_runSpkBadCfg_le_runHop2Cfg_zero {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ z, Dh.dh z 0 = 0) (s x prk : BitVec 256)
    (hker : ∀ (z : BitVec 256) (P_pt P' : Pt),
      Dh.dh z P_pt = Dh.dh z P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (A0 : Pt) (oa : OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) Bool)
    (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (stL : SpkBadSt Pt ℓ) (stR : Hop2State Pt ℓ) (tr : Tr)
    (hrel : Hop2Init3Rel P Dh decT encT s x prk A0 stL stR)
    (hwin_inv : Hop2WindowInv P stR.1) :
    𝒟[runSpkBadCfg cfg Dh s oa stL.1 stL.2.1 stL.2.2 tr] {true} ≤
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) oa stR tr []] {true} +
        ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh := by
  induction oa using OracleComp.inductionOn generalizing rem stL stR tr with
  | pure a => rw [runSpkBadCfg_pure, runHop2Cfg_pure, hrel.bad_eq]; exact le_self_add
  | query_bind t k_oa ih =>
    rw [SM.MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hq
    rw [runSpkBadCfg_bind_query, runHop2Cfg_bind_query]
    have hle_rem : 0 < rem → ((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh ≤
        ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh :=
      fun _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
    have hSend : ∀ (step : GameSt Bytes ℓ → ProbComp ((Option Bytes × GameSt Bytes ℓ) × Tr))
        (k_s : Option Bytes → OracleComp (AdSpec ℓ) Bool),
        (∀ a, SM.MakesAtMostQueries (k_s a) (rem - 1)) → 0 < rem →
        step stL.1 = Prod.map (Prod.map id (patchGamePartyIdx 1
            (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1 stR.2.idx)) id <$> step stR.1 →
        (∀ z ∈ support (step stR.1), z.1 = (none, stR.1) ∨
          (Hop2GameInv P decT encT (z.1.2, stR.2) ∧ StSendStep P stR.1 z.1.2 ∧
           (stR.1.epoch .B = 0 → z.1.2.st .B = stR.1.st .B ∧ z.1.2.epoch .B = 0) ∧
           Hop2WindowInv P z.1.2)) →
        (∀ a rem', SM.MakesAtMostQueries (k_s a) rem' →
          ∀ sL sR tr', Hop2Init3Rel P Dh decT encT s x prk A0 sL sR → Hop2WindowInv P sR.1 →
            𝒟[runSpkBadCfg cfg Dh s (k_s a) sL.1 sL.2.1 sL.2.2 tr'] {true} ≤
              𝒟[runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) (k_s a) sR tr' []] {true} +
                ((5 * rem' : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh) →
        𝒟[step stL.1 >>= fun r => runSpkBadCfg cfg Dh s (k_s r.1.1) r.1.2 stL.2.1 stL.2.2 r.2] {true} ≤
          𝒟[step stR.1 >>= fun r => runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk)
              (k_s r.1.1) (r.1.2, stR.2) r.2 []] {true} +
            ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh :=
      fun step k_s hqk hq0 hmap hsupp ih_s => by
        rcases stL with ⟨st1L, LL, badL⟩; dsimp only [] at hmap ⊢
        rw [hmap]; simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, Prod.map]
        refine (bind_evalDist_true_le_add_of_support_window _ _ _ _ fun z hz => ?_).trans
          (add_le_add le_rfl (hle_rem hq0))
        rcases hsupp z hz with hnone | ⟨hginv', hstep', hb0', hwin'⟩
        · rcases z with ⟨⟨a, g'⟩, tr'⟩; cases hnone
          simpa only [← hrel.st1_eq, id_eq, Prod.mk.eta] using
            ih_s none (rem - 1) (hqk none) (st1L, LL, badL) stR tr' hrel hwin_inv
        · exact ih_s z.1.1 (rem - 1) (hqk z.1.1) _ (z.1.2, stR.2) z.2
            (hrel.of_st1_step z.1.2 hginv' hstep' hb0') hwin'
    rcases t with u_q | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
    · rw [runHop2Cfg_unif]; dsimp only [spkBadCfgImpl, spkFlagCfgImpl, StateT.lift, StateT.run]
      simp only [bind_assoc, pure_bind]
      exact bind_evalDist_true_le_add_of_support_window _ _ _ _ fun a _ =>
        ih a rem (by simpa [SM.MakesAtMostQueries] using hq.2 a) stL stR tr hrel hwin_inv
    · rw [runHop2Cfg_transmit]; dsimp only [spkBadCfgImpl, spkFlagCfgImpl, StateT.run_mk]
      simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
      exact hSend (fun sg => cfg.transmitStep y_tr sg tr) k_oa
        (fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a) (hq.1.resolve_left (by simp))
        (by rw [hrel.st1_eq]; exact cfg.transmitStep_patchGamePartyIdx 1 _ stR.2.idx stR.1 tr y_tr)
        (fun z hz => (cfg.transmit_support y_tr stR.1 tr z hz).imp id fun hmem =>
          ⟨transmitR_support_hop2GameInv P hcodec hL Dh encPt decT encT hX hdec qep y_tr stR hrel.inv_R z.1 hmem,
           transmitR_support_stSendStep P decT encT qep y_tr stR.1 z.1 hmem,
           fun he0 => transmitR_support_epoch_B_zero qep y_tr stR.1 he0 z.1 hmem,
           transmitR_support_hop2WindowInv P hcodec hL decT encT qep y_tr stR hrel.inv_R hwin_inv z.1 hmem⟩) ih
    · rw [runHop2Cfg_chall]; dsimp only [spkBadCfgImpl, spkFlagCfgImpl, StateT.run_mk]
      simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
      exact hSend (fun sg => cfg.challStep y_ch sg tr) k_oa
        (fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a) (hq.1.resolve_left (by simp))
        (by rw [hrel.st1_eq]; exact cfg.challStep_patchGamePartyIdx 1 _ stR.2.idx stR.1 tr y_ch)
        (fun z hz => (cfg.chall_support y_ch stR.1 tr z hz).imp id fun hmem =>
          ⟨challR_support_hop2GameInv P hcodec hL Dh encPt decT encT hX hdec qep y_ch stR hrel.inv_R z.1 hmem,
           challR_support_stSendStep P decT encT qep y_ch stR.1 z.1 hmem,
           fun he0 => challR_support_epoch_B_zero qep y_ch stR.1 he0 z.1 hmem,
           challR_support_hop2WindowInv P hcodec hL decT encT qep y_ch stR hrel.inv_R hwin_inv z.1 hmem⟩) ih
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      rw [runHop2Cfg_deliver]; dsimp only [spkBadCfgImpl, spkFlagCfgImpl]
      have hadd : ((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh +
          (5 : ℝ≥0∞) * hop2GuessUnit Dh = ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh := by
        rw [← add_mul]; congr 1; exact_mod_cast (by omega : 5 * (rem - 1) + 5 = 5 * rem)
      refine (evalDist_runSpkBadCfg_deliver_le cfg hcodec hX hdec hz hker tr hrel hwin_inv Q c
        (fun r sL tr' => runSpkBadCfg cfg Dh s (k_oa r) sL.1 sL.2.1 sL.2.2 tr')
        (fun r sR tr' tR => runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) (k_oa r) sR tr' tR)
        (((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh)
        (fun r sL sR tr' hrel' hwin' =>
          ih r (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r) sL sR tr' hrel' hwin')).trans ?_
      rw [add_assoc, hadd]
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      rw [runHop2Cfg_inject]; dsimp only [spkBadCfgImpl, spkFlagCfgImpl]
      exact (evalDist_runSpkBadCfg_inject_le (qep := qep) hcodec hX hz hker tr hrel hwin_inv Q c
        (fun r sL tr' => runSpkBadCfg cfg Dh s (k_oa r) sL.1 sL.2.1 sL.2.2 tr')
        (fun r sR tR => runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) (k_oa r) sR tr tR)
        (((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh)
        (fun r sL sR hrel' hwin' =>
          ih r (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r) sL sR tr hrel' hwin')).trans
        (add_le_add le_rfl (hle_rem hq0))
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp); rcases stL with ⟨st1L, LL, badL⟩
      rw [runHop2Cfg_corr]; dsimp only [spkBadCfgImpl, spkFlagCfgImpl]; unfold corrSpkRefCfg
      have hst1 := hrel.st1_eq; dsimp only [] at hst1
      rcases hwin_inv with hpos | hcore
      · have hidxA : stR.2.idx .A = none := hrel.idx_A.resolve_right fun ⟨_, hce⟩ => by
          have := hpos 0 (by simp [hce]); omega
        have hpatch_self : ∀ s_g : GameSt Bytes ℓ,
            patchGamePartyIdx 1 (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).1
              stR.2.idx s_g = s_g := fun s_g => by
          unfold patchGamePartyIdx; cases s_g; congr 1; funext R; cases R with
          | A => simp [patchPartyIdx, hidxA]
          | B => rcases hrel.idx_B with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [patchPartyIdx, h]
        have hst1_eq : st1L = stR.1 := hst1.trans (hpatch_self stR.1)
        have hbad_corr : badSpkCorrA decT encT st1L y_corr = false := by
          simp [badSpkCorrA, show 0 ∉ (st1L.st .A).chainEpochs from fun h0 => by
            have := hpos 0 (hst1_eq ▸ h0); omega]
        simp only [StateT.run_mk, bind_assoc, pure_bind]
        rw [hbad_corr, Bool.or_false, hst1_eq]
        refine (bind_evalDist_true_le_add_of_support_window _ _ _ _ fun r hr => ?_).trans
          (add_le_add le_rfl (hle_rem hq0))
        have hrel' := hrel.of_st1_step r.2
          (corrR_support_hop2GameInv P decT encT y_corr stR hrel.inv_R r hr)
          (corrR_support_stSendStep P decT encT y_corr stR.1 r hr)
          (fun he0 => by
            obtain ⟨hst, hep⟩ := corrR_support_epoch_B_zero y_corr stR.1 r hr
            exact ⟨congrFun hst .B, (congrFun hep .B).trans he0⟩)
        dsimp only [] at hrel'; rw [hpatch_self r.2] at hrel'
        exact ih r.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r.1)
          (r.2, LL, badL) (r.2, stR.2) tr hrel'
          (corrR_support_hop2WindowInv P decT encT y_corr stR.1 (.inl hpos) r hr)
      · have _ := hcore.nA_le; have _ := hcore.epA_le
        have hok_R := corrOK_eq_false_of_epoch_A_lt_10 decT encT stR.1 y_corr (by omega)
        have hok_RA := corrOK_eq_false_of_epoch_A_lt_10 decT encT stR.1 .A (by omega)
        have hok_L : (CfgR ℓ decT encT).corrOK st1L y_corr = false := by rw [hst1]; exact hok_R
        have hok_LA : (CfgR ℓ decT encT).corrOK st1L .A = false := by rw [hst1]; exact hok_RA
        simp only [StateT.run_mk, show badSpkCorrA decT encT st1L y_corr = false by
          simp [badSpkCorrA, hok_LA], Bool.or_false]
        unfold SM.corrR
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hok_L, hok_R,
          Bool.not_false, Bool.or_true, ↓reduceIte, StateT.run_pure, Prod.mk.eta]
        exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none)
          (st1L, LL, badL) stR tr hrel (.inr hcore)).trans (add_le_add le_rfl (hle_rem hq0))

/-! ## Generic `spkLeakRedCfg` initial bridge and plain specialization -/

theorem sample_prod_bind_bv256 {γ : Type} (f : BitVec 256 × BitVec 256 → ProbComp γ) :
    (($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) >>= f) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun a =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun b => f (a, b)) := by
  change (Prod.mk <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) <*>
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>= f = _
  simp only [seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]

@[expose] def sampleSpkInit5
    (f : Bool → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → ProbComp Bool) :
    ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let alice ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let pqr ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let prk ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let ck0 ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  f b alice pqr prk ck0

theorem evalDist_unif_bv_swap3
    (f : BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → ProbComp Bool) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun a =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun b =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c => f x a b c] {true} =
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun a =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun b =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => f x a b c] {true} := by
  repeat (rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
          try refine bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun _ => ?_)

theorem evalDist_unif_bv_swap_prg0
    (f : Bool → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → ProbComp Bool) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prk =>
      sampleHop2Init fun b ck0 x alice pqr _ => f b ck0 x alice pqr prk] {true} =
    𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => f b ck0 x alice pqr prk] {true} := by
  unfold sampleHop2Init sampleSpkInit5
  refine (bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun prk =>
    bind_evalDist_true_eq ($ᵗ Bool) _ _ fun b =>
    bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun ck0 =>
    bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun x =>
    bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun alice =>
    bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun pqr =>
    congrArg (fun d => d {true}) (OracleComp.evalDist_bind_const ($ᵗ BitVec 256)
      (f b ck0 x alice pqr prk))).trans ?_
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ Bool)]
  refine bind_evalDist_true_eq ($ᵗ Bool) _ _ fun _ => ?_
  have hswap2 : ∀ (g : BitVec 256 → BitVec 256 → BitVec 256 → ProbComp Bool),
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun a =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun b =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c => g a b c] {true} =
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun b =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun a => g a b c] {true} := fun _ => by
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
    refine bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun _ => ?_
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
  exact (bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun _ =>
    (bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun _ => hswap2 _).trans (hswap2 _)).trans (hswap2 _)

/-- Generic initial Hop-2 bridge coupling `runSpkTabCfg` in world `s` to world `x` plus
`runHop2Cfg` at `k = 0` for any `Hop2RunCfg`. -/
theorem evalDist_spkCfg_init_le_hop2Cfg_zero {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0) (q : ℕ) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt),
      Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes)
    (hq : SM.MakesAtMostQueries A q) (tr₀ : BitVec 256 → Tr) (v : Bool) :
    𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
      runSpkTabCfg cfg Dh s A (patchGameSpk P.C s ck0 (initGameSpkRef P ℓ b s prk alice pqr))
        [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)] {true} ≤
    𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
      runSpkTabCfg cfg Dh s A (patchGameSpk P.C x ck0 (initGameSpkRef P ℓ b s prk alice pqr))
        [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)] {true} +
      (epoch0ChainForgeryTerm P.C.F q + spkSwapHiddenScalarGuessTerm Dh q +
        𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) A
            (hop2InitState0 P Dh b ck0 x alice pqr prk) (tr₀ pqr) []] {true}) := by
  suffices hmain :
      𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
        runSpkTabCfg cfg Dh s A (patchGameSpk P.C s ck0 (initGameSpkRef P ℓ b s prk alice pqr))
          [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)] {true} ≤
      𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkTabCfg cfg Dh s A (patchGameSpk P.C x ck0 (initGameSpkRef P ℓ b s prk alice pqr))
          [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)] {true} +
      𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) A
          (hop2InitState0 P Dh b ck0 x alice pqr prk) (tr₀ pqr) []] {true} +
      (epoch0ChainForgeryTerm P.C.F q + spkSwapHiddenScalarGuessTerm Dh q) by
    exact hmain.trans (le_of_eq (by ac_rfl))
  unfold sampleSpkInit5
  refine bind_evalDist_true_le_add_two_of_support ($ᵗ Bool) _ _ _ _ fun b _ =>
    bind_evalDist_true_le_add_two_of_support ($ᵗ BitVec 256) _ _ _ _ fun alice _ =>
    bind_evalDist_true_le_add_two_of_support ($ᵗ BitVec 256) _ _ _ _ fun pqr _ =>
    bind_evalDist_true_le_add_two_of_support ($ᵗ BitVec 256) _ _ _ _ fun prk _ => ?_
  have h1 := evalDist_runSpkTabCfg_s_le_runSpkRefCfg cfg Dh s A q hq
    (initGameSpkRef P ℓ b s prk alice pqr) [(Dh.dh alice Dh.base, prk)] false (tr₀ pqr)
    (spkRefInv_initGameSpkRef P ℓ b s prk alice pqr) hcodec
    ⟨hcodec ▸ signalRoundTripShort_proto, hL, hcodec ▸ signalEncodeFits32_proto⟩
    (by intro r hr; simp [initGameSpkRef] at hr)
    (fun b' fin => (b == b' || fin.win) == v) (fun _ _ _ => rfl)
  have href_le :
      𝒟[runSpkRefCfg cfg Dh s A (initGameSpkRef P ℓ b s prk alice pqr)
          [(Dh.dh alice Dh.base, prk)] false (tr₀ pqr)
          (fun b' fin => (b == b' || fin.win) == v)] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkTabCfg cfg Dh s A (patchGameSpk P.C x ck0 (initGameSpkRef P ℓ b s prk alice pqr))
          [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)] {true} +
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) A
          (hop2InitState0 P Dh b ck0 x alice pqr prk) (tr₀ pqr) []] {true} +
      spkSwapHiddenScalarGuessTerm Dh q := by
    rw [← OracleComp.evalDist_bind_const ($ᵗ BitVec 256)
      (runSpkRefCfg cfg Dh s A (initGameSpkRef P ℓ b s prk alice pqr)
        [(Dh.dh alice Dh.base, prk)] false (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v))]
    refine bind_evalDist_true_le_add_two_of_support ($ᵗ BitVec 256) _ _ _ _ fun ck0 _ => ?_
    have h2 := evalDist_runSpkRefCfg_le_runSpkTabCfg_x_add_bad cfg Dh s encPt hX hdec ck0 A q hq
      (initGameSpkRef P ℓ b s prk alice pqr) [(Dh.dh alice Dh.base, prk)] false (tr₀ pqr)
      (spkRefInv_initGameSpkRef P ℓ b s prk alice pqr)
      (fun b' fin => (b == b' || fin.win) == v) (fun _ _ _ => rfl)
    have h3 : 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          runSpkBadCfg cfg Dh s A (patchGameSpk P.C x ck0 (initGameSpkRef P ℓ b s prk alice pqr))
            [(Dh.dh alice Dh.base, prk)] false (tr₀ pqr)] {true} ≤
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) A
            (hop2InitState0 P Dh b ck0 x alice pqr prk) (tr₀ pqr) []] {true} +
        ((5 * q : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh :=
      bind_evalDist_true_le_add_of_support_window ($ᵗ BitVec 256) _ _ _ fun x _ =>
        evalDist_runSpkBadCfg_le_runHop2Cfg_zero cfg hcodec hL hX hdec hz s x prk hker
          (Dh.dh alice Dh.base) A q hq
          (patchGameSpk P.C x ck0 (initGameSpkRef P ℓ b s prk alice pqr),
            [(Dh.dh alice Dh.base, prk)], false)
          _ (tr₀ pqr) (hop2Init3Rel_init P Dh decT encT s x prk ck0 alice pqr b hker)
          (hop2WindowInv_init P b 0 ck0 x alice pqr (Ratchet.rootExpand P.C.F (keyToBytes32 prk)).2)
    have hguess : ((5 * q : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh + (q : ℝ≥0∞) * hop2GuessUnit Dh =
        spkSwapHiddenScalarGuessTerm Dh q := by
      rw [hop2GuessTerm_eq_mul_unit, ← add_mul]; congr 1
      exact_mod_cast (by omega : 5 * q + q = 6 * q)
    exact h2.trans (calc _ ≤ _ + (_ + ((5 * q : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh) +
          (q : ℝ≥0∞) * hop2GuessUnit Dh := add_le_add (add_le_add le_rfl h3) le_rfl
      _ = _ := by rw [add_assoc, add_assoc, hguess]; ac_rfl)
  rw [spkForgeTerm_eq_mul_eps0IdealUnit]
  exact h1.trans (calc _ ≤ (_ + _ + spkSwapHiddenScalarGuessTerm Dh q) +
        (q : ℝ≥0∞) * eps0IdealUnit P.C.F := add_le_add href_le le_rfl
    _ = _ := by ac_rfl)

/-- Parameterized leaked-SPK reduction over any `Hop2RunCfg`. -/
@[expose] def spkLeakRedCfg {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (Dh : DHFun (BitVec 256) Pt)
    (tr₀ : BitVec 256 → Tr) (z : BitVec 256)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) Bool := do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) Bool)
  let ck0 ← (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256))
  let rest ← (liftM ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256 × BitVec 256))
  let stA ← initAOracle (Pt := Pt) P Dh ck0 z rest.1 rest.2
  let initSt : GameSt Bytes ℓ :=
    { st := fun Q => match Q with | .A => stA | .B => P.initB ⟨0, ck0, z, rest.1, rest.2⟩, b := b }
  let ((b', finalSt), _) ← ((simulateQ (spkOracleCfgImpl cfg Dh z) A).run initSt).run (tr₀ rest.2)
  return (b == b' || finalSt.win)

omit [SampleableType Pt] in
private theorem simulateQ_prfOracleImpl_spkLeakRedCfg_eq {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (tr₀ : BitVec 256 → Tr) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt),
      Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (key z : BitVec 256) (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) (v : Bool) :
    ((· == v) <$> (simulateQ (prfOracleImpl (extractPRF P.C.F encPt))
      (spkLeakRedCfg cfg Dh tr₀ z A)).run' ⟨key, true, tableFor Dh z []⟩) =
    (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let ck0 ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let alice ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let pqr ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let prk ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      runSpkTabCfg cfg Dh s A (patchGameSpk P.C z ck0 (initGameSpkRef P ℓ b s prk alice pqr))
        [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)) := by
  rw [StateT.run'_eq]; unfold spkLeakRedCfg
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  rw [simulateQ_prfOracleImpl_liftM_bind]; refine bind_congr fun b => ?_
  rw [simulateQ_prfOracleImpl_liftM_bind]; refine bind_congr fun ck0 => ?_
  rw [simulateQ_prfOracleImpl_liftM_bind, sample_prod_bind_bv256]
  refine bind_congr fun alice => bind_congr fun pqr => ?_
  rw [initAOracle_true_tableFor_bind (extractPRF P.C.F encPt) P Dh s hker key ck0 z alice pqr []]
  change (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>=
    fun prk => pure (prk, [(Dh.dh alice Dh.base, prk)])) >>= _ = _
  simp only [bind_assoc, pure_bind]; refine bind_congr fun prk => ?_
  rw [simulateQ_prfOracleImpl_spkOracleCfgImpl_bind cfg (extractPRF P.C.F encPt) Dh s hker key z A _
    [(Dh.dh alice Dh.base, prk)] (tr₀ pqr)]
  unfold runSpkTabCfg; rw [← initGameSpk_eq_patchGameSpk P ℓ b s prk ck0 z alice pqr]; rfl

/-- Uniform-SPK wrapper over `spkLeakRedCfg`. -/
@[expose] def spkLeakRedUCfg {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (Dh : DHFun (BitVec 256) Pt)
    (tr₀ : BitVec 256 → Tr) (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) :
    MACScheme.PRFAdversary Pt (BitVec 256) :=
  show OracleComp (unifSpec + prfSpec Pt (BitVec 256)) Bool from do
  let x ← (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256))
  spkLeakRedCfg cfg Dh tr₀ x A

/-- Generic initial Hop-2 bridge for any `Hop2RunCfg` reduction matching `spkLeakRedCfg` and
`runHop2Cfg` at `k = 0`. -/
theorem evalDist_spkLeakRedCfg_apply_le_prg0 {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0) (q : ℕ) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt),
      Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes)
    (hq : SM.MakesAtMostQueries A q) (tr₀ : BitVec 256 → Tr) (v : Bool)
    (prgExp : ProbComp Bool)
    (hprg : prgExp = (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prk =>
      sampleHop2Init fun b ck0 x alice pqr _ =>
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt 0 prk) A
          (hop2InitState0 P Dh b ck0 x alice pqr prk) (tr₀ pqr) [])) :
    𝒟[(extractPRF P.C.F encPt).branch true (spkLeakRedCfg cfg Dh tr₀ s A)] {v} ≤
    𝒟[(extractPRF P.C.F encPt).branch true (spkLeakRedUCfg cfg Dh tr₀ A)] {v} +
      (epoch0ChainForgeryTerm P.C.F q + spkSwapHiddenScalarGuessTerm Dh q + 𝒟[prgExp] {true}) := by
  have hL_eq :
      𝒟[(· == v) <$> (extractPRF P.C.F encPt).branch true (spkLeakRedCfg cfg Dh tr₀ s A)] {true} =
      𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
        runSpkTabCfg cfg Dh s A (patchGameSpk P.C s ck0 (initGameSpkRef P ℓ b s prk alice pqr))
          [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)] {true} := by
    rw [show ((· == v) <$> (extractPRF P.C.F encPt).branch true (spkLeakRedCfg cfg Dh tr₀ s A)) =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun key =>
          (· == v) <$> (simulateQ (prfOracleImpl (extractPRF P.C.F encPt))
            (spkLeakRedCfg cfg Dh tr₀ s A)).run' ⟨key, true, tableFor Dh s []⟩) by
      unfold MACScheme.branch; simp only [map_eq_bind_pure_comp, bind_assoc]; rfl]
    simp only [simulateQ_prfOracleImpl_spkLeakRedCfg_eq cfg Dh encPt tr₀ s hker _ s A v,
      OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
    exact bind_evalDist_true_eq ($ᵗ Bool) _ _ fun _ => evalDist_unif_bv_swap3 _
  have hU_eq :
      𝒟[(· == v) <$> (extractPRF P.C.F encPt).branch true (spkLeakRedUCfg cfg Dh tr₀ A)] {true} =
      𝒟[sampleSpkInit5 fun b alice pqr prk ck0 =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkTabCfg cfg Dh s A (patchGameSpk P.C x ck0 (initGameSpkRef P ℓ b s prk alice pqr))
          [(Dh.dh alice Dh.base, prk)] (tr₀ pqr) (fun b' fin => (b == b' || fin.win) == v)] {true} := by
    have h1 : ((· == v) <$> (extractPRF P.C.F encPt).branch true (spkLeakRedUCfg cfg Dh tr₀ A)) =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun key =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          (· == v) <$> (simulateQ (prfOracleImpl (extractPRF P.C.F encPt))
            (spkLeakRedCfg cfg Dh tr₀ x A)).run' ⟨key, true, tableFor Dh x []⟩) := by
      unfold MACScheme.branch spkLeakRedUCfg
      simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
        Function.comp_apply, bind_assoc, pure_bind]
      exact bind_congr fun key =>
        simulateQ_prfOracleImpl_liftM_bind (extractPRF P.C.F encPt) ($ᵗ BitVec 256) ⟨key, true, []⟩ _
    rw [h1]
    simp only [simulateQ_prfOracleImpl_spkLeakRedCfg_eq cfg Dh encPt tr₀ s hker _ _ A v,
      OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ Bool)]
    refine bind_evalDist_true_eq ($ᵗ Bool) _ _ fun _ => ?_
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
    exact (bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun _ => evalDist_unif_bv_swap3 _).trans
      (evalDist_unif_bv_swap3 _)
  rw [evalDist_apply_eq_beq _ v, evalDist_apply_eq_beq _ v, hL_eq, hU_eq, hprg,
    evalDist_unif_bv_swap_prg0]
  exact evalDist_spkCfg_init_le_hop2Cfg_zero cfg hcodec hL Dh encPt hX hdec hz q s hker A hq tr₀ v

theorem evalDist_spkLeakRed_apply_le_hop2PrgRedK_zero {ℓ : ℕ} (P : Params Bytes PQC)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0) (qep q : ℕ) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt),
      Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes)
    (hq : SM.MakesAtMostQueries A q) (v : Bool) :
    𝒟[(extractPRF P.C.F encPt).branch true (spkLeakRed P Dh encPt encT decT qep s A)] {v} ≤
    𝒟[(extractPRF P.C.F encPt).branch true (spkLeakRedU spkLeakRed P Dh encPt encT decT qep A)] {v} +
      (epoch0ChainForgeryTerm P.C.F q + spkSwapHiddenScalarGuessTerm Dh q +
        𝒟[(Ratchet.expandPRG P.C.F).prgRealExperiment
          (hop2PrgRedK P ℓ Dh encPt encT decT qep s 0 A)] {true}) := by
  have hred : ∀ z, spkLeakRed P Dh encPt encT decT qep z A =
      spkLeakRedCfg (plainRunCfg P decT encT qep) Dh (fun _ => ()) z A := fun z => by
    unfold spkLeakRed spkLeakRedCfg
    refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun rest => bind_congr fun stA => ?_
    dsimp only []
    rw [← spkOracleImpl_eq_cfg P Dh encT decT qep z A]
    simp [map_eq_bind_pure_comp, bind_assoc]; rfl
  rw [hred s, show spkLeakRedU spkLeakRed P Dh encPt encT decT qep A =
      spkLeakRedUCfg (plainRunCfg P decT encT qep) Dh (fun _ => ()) A by
    unfold spkLeakRedU spkLeakRedUCfg; exact bind_congr hred]
  refine evalDist_spkLeakRedCfg_apply_le_prg0 (plainRunCfg P decT encT qep) hcodec hL Dh encPt
    hX hdec hz q s hker A hq (fun _ => ()) v _ ?_
  unfold PRGScheme.prgRealExperiment hop2PrgRedK; refine bind_congr fun _ => ?_
  change simulateQ (pureStepImpl _) (hop2Game P ℓ Dh encT decT qep s (pureStepHyb 0 _ _) A) = _
  unfold hop2Game; rw [simulateQ_pureStepImpl_hop2Prefix]
  refine sampleHop2Init_congr fun _ _ _ _ _ _ => ?_
  rw [simulateQ_bind]; simp only [simulateQ_pure]
  exact (simulateQ_prfReal_hop2Impl_eq_runHop2 P Dh encT decT qep s 0 _ _ A _).trans
    (runHop2_eq_runHop2Cfg Dh s _ A _ [])

end HInitBridge
end CryptoVerification.E2E.SpkHop1
