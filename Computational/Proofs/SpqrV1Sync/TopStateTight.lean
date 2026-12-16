/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpqrV1Sync.SendTotalExtras -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendDefs
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain

/-!
# SPQR V1 Tight Reachable-State Size Invariant

Refines `TopStateW` with `BOkTight` and `RecvSmallTight` into `TopStateTight`, proving closure
under initialization, send, and receive, and bounding every reachable serialized state by
`286,196` bytes (`topStateTight_length_le`).
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SpqrV1Sync.SendTotal

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.InSync
open CryptoVerification.SpqrV1Sync.Braid
open CryptoVerification.SpqrV1Sync.ChainSync
open CryptoVerification.SpqrV1Sync.TopSync
open CryptoVerification.SpqrV1.Top.StateSize (optRaw rawVN rawChain rawEpochDir rawV1State)
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoGames.HKDF (Salt)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain (decoderNew_eq chainFromVN_ok
  chainFromVN_fresh chainFromVN_sendPrevNil topBytes_length_le)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal (chainCur_le_phiB st_recvSmallVN_tight
  st_recvSmallAdd_tight st_recvSmallSend_tight st_chainRecv_tight tsz_rawChain_tight_le
  st_bInit_tight st_bSendClosed_tight st_bRecvEk_tight st_bRecvCt_tight st_bSize_tight)

/-- Tight unbounded reachable-state invariant for `spqrV1 F K`. -/
structure TopStateTightW (F : ShaCompress) (K : MlKem) (bytes : Bytes) (w : TopWitness F) : Prop where
  htop : PartyTopW F K w.authKey w.dir w.secret w.st w.sendEp w.sendCtr w.recvSet bytes
    w.vn? w.ch? w.chE
  hauth : w.authKey.length = 32
  hbok : BOkTight w.st
  hphi : phiB w.st ≤ w.sendEp + 1
  hsmall : RecvSmallTight w.chE

@[expose] def TopStateTight (F : ShaCompress) (K : MlKem) (bytes : Bytes) : Prop :=
  ∃ w : TopWitness F, TopStateTightW F K bytes w

theorem TopStateTightW.toTopStateW {F : ShaCompress} {K : MlKem} {bytes : Bytes}
    {w : TopWitness F} (hw : TopStateTightW F K bytes w) : TopStateW F K bytes w :=
  ⟨hw.htop, hw.hauth, hw.hbok.1, hw.hphi, LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal.RecvSmallTight.toRecvSmall hw.hsmall⟩

theorem topStateTightW_length_le (F : ShaCompress) (K : MlKem) {bytes : Bytes} {w : TopWitness F}
    (hw : TopStateTightW F K bytes w) : bytes.length ≤ 286196 := by
  have htop := topBytes_length_le F K w.st w.vn? w.ch?
  rw [← hw.htop.hbytes] at htop
  have hvn : optRaw rawVN w.vn? ≤ w.authKey.length := by
    rcases hw.htop.hvn with h | h <;> rw [h]
    · exact Nat.zero_le _
    · exact le_refl _
  have hch : optRaw rawChain (w.ch?.map Chain.intoPb) ≤ 238532 := by
    rcases hw.htop.hch with h | ⟨h, -, -⟩
    · rw [h]
      dsimp only [Option.map, optRaw]
      have hlen := hw.htop.hok.hlen
      have hcur := hw.htop.hcur
      have hsendEp := hw.htop.hsendEp
      have hcur_le := chainCur_le_phiB w.st
      have hphi := hw.hphi
      exact tsz_rawChain_tight_le F w.authKey w.dir w.secret w.sendCtr w.recvSet w.chE
        hw.htop.hok hw.htop.hsendPrev hw.hsmall (by omega)
    · rw [h]
      exact Nat.zero_le _
  have hbraid : rawV1State w.st.into_pb ≤ 46880 := st_bSize_tight F w.st hw.hbok
  have hauth := hw.hauth
  omega

/-- Every `TopStateTight` serialized SPQR V1 state has length at most `286,196` bytes. -/
theorem topStateTight_length_le (F : ShaCompress) (K : MlKem) {bytes : Bytes}
    (h : TopStateTight F K bytes) : bytes.length ≤ 286196 := by
  obtain ⟨w, hw⟩ := h
  exact topStateTightW_length_le F K hw

private theorem ti_initStates_facts' (F : ShaCompress) (K : MlKem) (spqrdir : SpqrDirection)
    (k : BitVec 256) (st : St F)
    (hst : initStates F (CryptoGames.HMAC.keyToBytes32 k) (Direction.ofSpqrDirection spqrdir) =
      .ok st) :
    spqrV1Init F K spqrdir k =
      topBytes F K st
        (some (vnOf (Direction.ofSpqrDirection spqrdir) (CryptoGames.HMAC.keyToBytes32 k)))
        none ∧
      st.epoch.toNat = 1 ∧ chainCur st = 0 := by
  have hdec : ∀ n, n = 96 → spqrPolyApi.decoder_new n = .ok (.ok (freshDec 96)) := by
    rintro n rfl
    simp only [spqrPolyApi, decoderNew_eq 96 (by decide), Except.mapError]
  cases spqrdir with
  | a2b =>
    change States.init_a spqrPolyApi (spqrAuthApi F) (CryptoGames.HMAC.keyToBytes32 k) = .ok st at hst
    have ha : States.init_a spqrPolyApi (spqrAuthApi F) (CryptoGames.HMAC.keyToBytes32 k) =
        .ok (.keysUnsampled
          { uc := { epoch := 1#64, auth := Authenticator.new F (CryptoGames.HMAC.keyToBytes32 k) 1#64 } }) := rfl
    rw [ha] at hst
    cases hst
    exact ⟨rfl, rfl, rfl⟩
  | b2a =>
    change States.init_b spqrPolyApi (spqrAuthApi F) (CryptoGames.HMAC.keyToBytes32 k) = .ok st at hst
    have hb : States.init_b spqrPolyApi (spqrAuthApi F) (CryptoGames.HMAC.keyToBytes32 k) =
        .ok (.noHeaderReceived
          { uc := { epoch := 1#64, auth := Authenticator.new F (CryptoGames.HMAC.keyToBytes32 k) 1#64 },
            receiving_hdr := freshDec 96 }) := by
      simp only [States.init_b, Chunked.SendCt.NoHeaderReceived.new]
      rw [hdec]
      all_goals rfl
    rw [hb] at hst
    cases hst
    refine ⟨?_, rfl, rfl⟩
    simp only [spqrV1Init, spqrV1InitialStateFor, initialState, libsignalSpqrParams,
      libsignalChainParams_false, Direction.ofSpqrDirection, initInner, spqrDeps, hb,
      SpqrApiResult.ofPanic, topBytes, topPb, vnOf, dparams]
    rfl

theorem topStateTight_init (F : ShaCompress) (K : MlKem) (spqrdir : SpqrDirection)
    (k : BitVec 256) : TopStateTight F K (spqrV1Init F K spqrdir k) := by
  have hlen : (CryptoGames.HMAC.keyToBytes32 k).length = 32 := by
    simp [CryptoGames.HMAC.keyToBytes32]
  obtain ⟨st, hst, hbok, hphi⟩ :=
    st_bInit_tight F (dir := Direction.ofSpqrDirection spqrdir) hlen
  obtain ⟨hbytes, hep_st, hcur_st⟩ := ti_initStates_facts' F K spqrdir k st hst
  obtain ⟨chE, hvn_ok, hok⟩ :=
    chainFromVN_ok F (CryptoGames.HMAC.keyToBytes32 k) (Direction.ofSpqrDirection spqrdir)
      Version.v1.toI32 (fun _ => []) (fun _ => 0) (fun _ => ∅) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hcur_ch, hsend_ch⟩ :=
    chainFromVN_fresh F (Direction.ofSpqrDirection spqrdir) (CryptoGames.HMAC.keyToBytes32 k)
      chE hvn_ok
  refine ⟨⟨CryptoGames.HMAC.keyToBytes32 k, Direction.ofSpqrDirection spqrdir, fun _ => [], st, 0,
    fun _ => 0, fun _ => ∅,
    some (vnOf (Direction.ofSpqrDirection spqrdir) (CryptoGames.HMAC.keyToBytes32 k)), none, chE⟩,
    ?_⟩
  exact
    { htop :=
        { hbytes := hbytes
          hvn := Or.inr rfl
          hch := Or.inr ⟨rfl, rfl, hvn_ok⟩
          hok := hok
          hcur := by
            rw [hcur_ch, hcur_st]
            rfl
          hsendEp := by
            rw [hsend_ch]
            rfl
          hsendLe := by
            dsimp only
            rw [hep_st]
          hsendPrev := chainFromVN_sendPrevNil F _ _ chE hvn_ok }
      hauth := hlen
      hbok := hbok
      hphi := by
        dsimp only
        rw [hphi]
        omega
      hsmall := st_recvSmallVN_tight F hvn_ok }

theorem topStateTightW_send (F : ShaCompress) (K : MlKem) {bytes tape bytes' : Bytes}
    {salt : Salt} {msg : Bytes} {w : TopWitness F} (hw : TopStateTightW F K bytes w)
    (hsend : (spqrV1 F K).send bytes tape = some (bytes', salt, msg)) :
    ∃ w' : TopWitness F, TopStateTightW F K bytes' w' := by
  obtain ⟨_, key, _, _, _, chain1, _, hsendB, hadd, hsk, hw', -, -⟩ :=
    topStateW_send_step F K hw.toTopStateW hsend
  have hsmall1 : RecvSmallTight chain1 := by
    cases key with
    | none =>
      cases hadd
      exact hw.hsmall
    | some _ => exact st_recvSmallAdd_tight hw.hsmall hadd
  exact ⟨_, ⟨hw'.htop, hw'.hauth, st_bSendClosed_tight F K hw.hbok hsendB, hw'.hphi,
    st_recvSmallSend_tight hsmall1 hsk⟩⟩

theorem topStateTight_send (F : ShaCompress) (K : MlKem) {bytes tape bytes' : Bytes}
    {salt : Salt} {msg : Bytes} (h : TopStateTight F K bytes)
    (hsend : (spqrV1 F K).send bytes tape = some (bytes', salt, msg)) :
    TopStateTight F K bytes' :=
  let ⟨_, hw⟩ := h; topStateTightW_send F K hw hsend

theorem topStateTightW_recv (F : ShaCompress) (K : MlKem) {bytes msg bytes' : Bytes} {salt : Salt}
    {w : TopWitness F} (hw : TopStateTightW F K bytes w)
    (hrecv : (spqrV1 F K).recv bytes msg = .ok (bytes', salt)) :
    ∃ w' : TopWitness F, TopStateTightW F K bytes' w' := by
  obtain ⟨_, w', -, -, -, hw', -, -, -, -, hstep⟩ := topStateW_recv_step F K hw.toTopStateW hrecv
  refine ⟨w', ⟨hw'.htop, hw'.hauth, ?_, hw'.hphi, ?_⟩⟩
  · rcases hstep with ⟨_, _, _, _, hrecvB, -, -, -⟩ | ⟨_, hst, -, -⟩
    · cases hek : isEkSide w.st
      · exact st_bRecvCt_tight F K hek hw.hbok hrecvB
      · exact st_bRecvEk_tight F K hek hw.hbok hrecvB
    · exact hst ▸ hw.hbok
  · rcases hstep with ⟨_, key, chain1, _, -, hadd, hok1, hrk⟩ | ⟨_, -, -, hrk⟩
    · have hsmall1 : RecvSmallTight chain1 := by
        cases key with
        | none =>
          cases hadd
          exact hw.hsmall
        | some _ => exact st_recvSmallAdd_tight hw.hsmall hadd
      obtain ⟨_, _, hsmall', _, _⟩ := st_chainRecv_tight F hok1 hsmall1 hrk
      exact hsmall'
    · obtain ⟨_, _, hsmall', _, _⟩ := st_chainRecv_tight F hw.htop.hok hw.hsmall hrk
      exact hsmall'

theorem topStateTight_recv (F : ShaCompress) (K : MlKem) {bytes msg bytes' : Bytes} {salt : Salt}
    (h : TopStateTight F K bytes)
    (hrecv : (spqrV1 F K).recv bytes msg = .ok (bytes', salt)) :
    TopStateTight F K bytes' :=
  let ⟨_, hw⟩ := h; topStateTightW_recv F K hw hrecv

end CryptoVerification.SpqrV1Sync.SendTotal
