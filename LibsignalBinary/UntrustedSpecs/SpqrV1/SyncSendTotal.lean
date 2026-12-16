/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.Encaps1TotalDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSizeDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCalibDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Assembly
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidPhi
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidRecvCt
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidRecvEk
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidSendClosed
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidSize
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainDir
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainPrev
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainRecv
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainSmall
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecAdd
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecMsg
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopBytesSize
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecv
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecvEqual
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopSend

/-!
# SPQR V1 Send-Totality and Tight-Size Theorems

**Checked by Lean.** Public theorem facade for all SPQR V1 send-totality, braid/chain/erasure
component obligations, top-level send/receive step lemmas, and tight state-size bounds, delegating
proofs privately to `LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal

open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Top.StateSize (rawChain rawEpochDir rawV1State)
open CryptoVerification.SpqrV1Sync.InSync
open CryptoVerification.SpqrV1Sync.Braid
open CryptoVerification.SpqrV1Sync.ChainSync
open CryptoVerification.SpqrV1Sync.TopSync
open CryptoVerification.SpqrV1Sync.SendTotal
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain (length_keyAt)

/-! ## Top-Level Send-Totality Assembly & Reduction (`Assembly`, `Defs`) -/

theorem topStmts (F : ShaCompress) (K : MlKem) : TopStmts F K :=
  CryptoVerification.SpqrV1Sync.SendTotal.topStmts F K

theorem chainCur_le_phiB {F : ShaCompress} (st : St F) : chainCur st ≤ phiB st :=
  CryptoVerification.SpqrV1Sync.SendTotal.chainCur_le_phiB st

theorem sendPanics_eq_false_of_isSome (F : ShaCompress) (K : MlKem) (st : List (BitVec 8))
    (r : BitVec 512) (h : ((spqrV1SessionUniformCoins F K).send st r).isSome) :
    (spqrV1SessionUniformCoins F K).sendPanics st r = false :=
  CryptoVerification.SpqrV1Sync.SendTotal.sendPanics_eq_false_of_isSome F K st r h

theorem sendCorrectQ_of (F : ShaCompress) (K : MlKem) (h : TopStmts F K) (hK : Encaps1Total K)
    (q : ℕ) (hq : q < 2 ^ 32) :
    ∃ Inv : ℕ → Bytes → Prop,
      (∀ dir k, Inv 0 ((spqrV1SessionUniformCoins F K).init dir k)) ∧
      (∀ n st r st' salt msg, Inv n st →
        (spqrV1SessionUniformCoins F K).send st r = some (st', salt, msg) →
        Inv (n + 1) st') ∧
      (∀ n st msg st' salt, Inv n st →
        (spqrV1SessionUniformCoins F K).recv st msg = .ok (st', salt) →
        Inv n st') ∧
      (∀ n st r, n < q → Inv n st → ((spqrV1SessionUniformCoins F K).send st r).isSome) ∧
      (∀ n st r, n < q → Inv n st → (spqrV1SessionUniformCoins F K).sendPanics st r = false) :=
  CryptoVerification.SpqrV1Sync.SendTotal.sendCorrectQ_of F K h hK q hq

/-! ## Braid Component Statements (`BraidCodec`, `BraidPhi`, `BraidRecv*`, `BraidSendClosed`, `BraidSize`) -/

theorem st_bCodec (F : ShaCompress) : BCodecStmt F :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bCodec F

theorem st_bPhi (F : ShaCompress) (K : MlKem) : BPhiStmt F K :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bPhi F K

theorem st_bRecvCt (F : ShaCompress) (K : MlKem) (hDF : DecFreshStmt) (hDA : DecAddStmt)
    (hDM : DecMsgStmt) (hEN : EncNewStmt) : BRecvCtStmt F K :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bRecvCt F K hDF hDA hDM hEN

theorem st_bRecvEk (F : ShaCompress) (K : MlKem) (hDF : DecFreshStmt) (hDA : DecAddStmt)
    (hDM : DecMsgStmt) (hEN : EncNewStmt) : BRecvEkStmt F K :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bRecvEk F K hDF hDA hDM hEN

theorem st_bSendClosed (F : ShaCompress) (K : MlKem) (hEN : EncNewStmt) (hEX : EncNextStmt) :
    BSendClosedStmt F K :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bSendClosed F K hEN hEX

theorem st_bSize (F : ShaCompress) : BSizeStmt F :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bSize F

/-! ## Erasure Component Statements (`Erasure`, `ErasureDecAdd`, `ErasureDecMsg`) -/

theorem st_decFresh : DecFreshStmt :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_decFresh

theorem st_encNext : EncNextStmt :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_encNext

theorem st_encNew : EncNewStmt :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_encNew

theorem st_decAdd : DecAddStmt :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_decAdd

theorem st_decMsg : DecMsgStmt :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_decMsg

/-! ## Chain Component Statements (`ChainDir`, `ChainPrev`, `ChainRecv`, `ChainSmall`) -/

theorem st_recvDir (F : ShaCompress) : RecvDirStmt F :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvDir F

theorem st_recvPrev (F : ShaCompress) : RecvPrevStmt F :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvPrev F

theorem crcv_epochIdx_eq {ch : Chain} {e : Epoch} {i : ℕ}
    (hsend_le : ch.sendEpoch.toNat ≤ ch.currentEpoch.toNat)
    (hlen : ch.links.length = ch.currentEpoch.toNat - (ch.sendEpoch.toNat - 1) + 1)
    (hep : ch.epochIdx e = .ok i) :
    ch.sendEpoch.toNat - 1 ≤ e.toNat ∧ e.toNat ≤ ch.currentEpoch.toNat ∧
      i = e.toNat - (ch.sendEpoch.toNat - 1) :=
  CryptoVerification.SpqrV1Sync.SendTotal.crcv_epochIdx_eq hsend_le hlen hep

theorem st_chainRecv (F : ShaCompress) (hRD : RecvDirStmt F) (hRP : RecvPrevStmt F) :
    ChainRecvStmt F :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_chainRecv F hRD hRP

theorem st_recvSmallAdd : RecvSmallAddStmt :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvSmallAdd

theorem st_recvSmallSend : RecvSmallSendStmt :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvSmallSend

/-! ## Top Send, Receive, and Size Step Lemmas (`TopBytesSize`, `TopRecv`, `TopRecvEqual`, `TopSend`) -/

theorem tsz_link_le (F : ShaCompress) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) (hsp : SendPrevNil ch)
    (hsmall : RecvSmall ch) (l : ChainEpoch) (hmem : l ∈ ch.links) :
    rawEpochDir l.send.intoPb + rawEpochDir l.recv.intoPb + 200 ≤ 2 ^ 20 + 264 :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsz_link_le F authKey dir secret sendCtr recvSet ch h hsp
    hsmall l hmem

theorem st_chainFrom_ok (F : ShaCompress) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain) (chE : Chain)
    (hch : ch? = some chE ∨
      (ch? = none ∧ vn? = some (vnOf dir authKey) ∧
        chainFromVersionNegotiation (spqrHkdfWith F) (vnOf dir authKey) = .ok chE))
    (hok : ChainOk F authKey dir secret sendCtr recvSet chE) :
    chainFrom (spqrHkdfWith F) (ch?.map Chain.intoPb) vn? = .ok chE :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_chainFrom_ok F authKey dir secret sendCtr recvSet vn?
    ch? chE hch hok

theorem treq_recv_epoch_le (F : ShaCompress) (K : MlKem) (st st' : St F) (m : Msg)
    (key : Option EpochSecret) (h : st.recv K m = .ok { key := key, state := st' }) :
    st.epoch.toNat ≤ st'.epoch.toNat :=
  CryptoVerification.SpqrV1Sync.SendTotal.treq_recv_epoch_le F K st st' m key h

theorem treq_spqrDeps_statesFromPb (F : ShaCompress) (K : MlKem) (st : St F)
    (hcodec : States.from_pb spqrPolyApi (spqrAuthApi F) st.into_pb = .ok st) :
    (spqrDeps F K).statesFromPb st.into_pb = .ok st :=
  CryptoVerification.SpqrV1Sync.SendTotal.treq_spqrDeps_statesFromPb F K st hcodec

theorem treq_statesRecv_ok (F : ShaCompress) (K : MlKem) (st st' : St F)
    (m : Msg) (key : Option EpochSecret)
    (h : (spqrDeps F K).statesRecv st m = .ok (key, st')) :
    st.recv K m = .ok { key := key, state := st' } :=
  CryptoVerification.SpqrV1Sync.SendTotal.treq_statesRecv_ok F K st st' m key h

theorem tsnd_addEpoch_opt (hkdf : HkdfFn) (chE chain1 : Chain) (key : Option EpochSecret)
    (hs : SendPrevNil chE)
    (hadd : (match key with
      | some es => chE.addEpoch hkdf es
      | none => .ok chE) = .ok chain1) : SendPrevNil chain1 :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsnd_addEpoch_opt hkdf chE chain1 key hs hadd

theorem tsnd_keyAt_isEmpty (F : ShaCompress) (seed : Bytes) (n : ℕ) :
    (keyAt F seed n).isEmpty = false :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsnd_keyAt_isEmpty F seed n

theorem tsnd_messageKeyToSalt_keyAt (F : ShaCompress) (seed : Bytes) (n : ℕ) :
    messageKeyToSalt? (some (keyAt F seed n)) =
      some (some ⟨keyAt F seed n, length_keyAt F seed n⟩) :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsnd_messageKeyToSalt_keyAt F seed n

theorem tsnd_spqrDeps_msgEpoch (F : ShaCompress) (K : MlKem) :
    (spqrDeps F K).msgEpoch = Message.epoch :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsnd_spqrDeps_msgEpoch F K

theorem tsnd_sendAfterStates_ok (F : ShaCompress) (K : MlKem) (authKey : Bytes)
    (dir : Direction) (secret : ℕ → Bytes) (st st' : St F) (sendCtr : ℕ → ℕ)
    (recvSet : ℕ → Finset ℕ) (vn? : Option VersionNegotiationPB) (ch? : Option Chain)
    (chE chain1 chain2 : Chain)
    (hch : ch? = some chE ∨
      (ch? = none ∧ vn? = some (vnOf dir authKey) ∧
        chainFromVersionNegotiation (spqrHkdfWith F) (vnOf dir authKey) = .ok chE))
    (hok : ChainOk F authKey dir secret sendCtr recvSet chE)
    (m : Msg) (key : Option EpochSecret)
    (hadd : (match key with
      | some es => chE.addEpoch (spqrHkdfWith F) es
      | none => .ok chE) = .ok chain1)
    (he_ne0 : (m.epoch == 0#64) = false)
    (idx : BitVec 32) (n : ℕ) (seed : Bytes)
    (hsk : chain1.sendKey (spqrHkdfWith F) (m.epoch - 1#64) = .ok (chain2, (idx, keyAt F seed n))) :
    sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (topPb st vn? ch?) m key st' =
      .ok {
        state := topBytes F K st' vn? (some chain2)
        msg := Message.serialize m idx
        key := some (keyAt F seed n)
      } :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsnd_sendAfterStates_ok F K authKey dir secret st st'
    sendCtr recvSet vn? ch? chE chain1 chain2 hch hok m key hadd he_ne0 idx n seed hsk

theorem tsnd_send_addEpoch (F : ShaCompress) (K : MlKem) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (st st' : St F) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (chE : Chain) (hok : ChainOk F authKey dir secret sendCtr recvSet chE)
    (hcur : chE.currentEpoch.toNat = chainCur st) (hep_pos : 1 ≤ st.epoch.toNat)
    (tape tape' : Bytes) (m : Msg) (key : Option EpochSecret)
    (hsendB : st.send K tape = .ok ({ msg := m, key := key, state := st' }, tape'))
    (hsec : ∀ es, key = some es → es.secret = secret es.epoch.toNat) :
    ∃ chain1 : Chain,
      (match key with
       | some es => chE.addEpoch (spqrHkdfWith F) es
       | none => .ok chE) = .ok chain1 ∧
      ChainOk F authKey dir secret sendCtr recvSet chain1 ∧
      chain1.currentEpoch.toNat = chainCur st' ∧
      chain1.sendEpoch = chE.sendEpoch ∧
      chainCur st ≤ chain1.currentEpoch.toNat :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsnd_send_addEpoch F K authKey dir secret st st' sendCtr
    recvSet chE hok hcur hep_pos tape tape' m key hsendB hsec

/-! ## Tight State-Size Bounds (`TightSize`) -/

theorem RecvSmallTight.toRecvSmall {ch : Chain} (h : RecvSmallTight ch) : RecvSmall ch :=
  CryptoVerification.SpqrV1Sync.SendTotal.RecvSmallTight.toRecvSmall h

theorem st_recvSmallVN_tight (F : ShaCompress) {vn : VersionNegotiationPB} {ch : Chain}
    (h : chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch) : RecvSmallTight ch :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvSmallVN_tight F h

theorem st_recvSmallAdd_tight {hkdf : HkdfFn} {ch ch' : Chain} {es : EpochSecret}
    (hs : RecvSmallTight ch) (h : ch.addEpoch hkdf es = .ok ch') : RecvSmallTight ch' :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvSmallAdd_tight hs h

theorem st_recvSmallSend_tight {hkdf : HkdfFn} {ch ch' : Chain} {e : Epoch}
    {out : BitVec 32 × Bytes} (hs : RecvSmallTight ch)
    (h : ch.sendKey hkdf e = .ok (ch', out)) : RecvSmallTight ch' :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvSmallSend_tight hs h

theorem st_recvPrev_tight (F : ShaCompress) {seed : Bytes} {R : Finset ℕ}
    {d d' : ChainEpochDirection} {idx : BitVec 32} {out : Bytes}
    (hseed : seed.length = 32) (h : RecvDirOk F seed R d)
    (hsmall : d.prev.data.length ≤ 79236)
    (hkey : d.key (spqrHkdfWith F) idx dparams = .ok (d', out)) :
    d'.prev.data.length ≤ 79236 :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_recvPrev_tight F hseed h hsmall hkey

theorem st_chainRecv_tight (F : ShaCompress) {authKey : Bytes} {dir : Direction}
    {secret : ℕ → Bytes} {sendCtr : ℕ → ℕ} {recvSet : ℕ → Finset ℕ} {ch ch' : Chain}
    {e : Epoch} {idx : BitVec 32} {out : Bytes}
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
    (hrecv : ch.recvKey (spqrHkdfWith F) e idx = .ok (ch', out)) :
    ∃ recvSet', ChainOk F authKey dir secret sendCtr recvSet' ch' ∧ RecvSmallTight ch' ∧
      ch'.currentEpoch = ch.currentEpoch ∧ ch'.sendEpoch = ch.sendEpoch :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_chainRecv_tight F h hsmall hrecv

theorem tsz_rawChain_tight_le (F : ShaCompress) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) (hsp : SendPrevNil ch)
    (hsmall : RecvSmallTight ch) (hlinks_le : ch.links.length ≤ 3) :
    rawChain ch.intoPb ≤ 238532 :=
  CryptoVerification.SpqrV1Sync.SendTotal.tsz_rawChain_tight_le F authKey dir secret sendCtr recvSet
    ch h hsp hsmall hlinks_le

theorem st_bInit_tight (F : ShaCompress) {authKey : Bytes} {dir : Direction}
    (hlen : authKey.length = 32) :
    ∃ st : St F, initStates F authKey dir = .ok st ∧ BOkTight st ∧ phiB st = 0 :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bInit_tight F hlen

theorem st_bSendClosed_tight (F : ShaCompress) (K : MlKem) {st st' : St F}
    {tape tape' : Bytes} {m : Msg} {key : Option EpochSecret} (hbok : BOkTight st)
    (hsend : st.send K tape = .ok ({ msg := m, key := key, state := st' }, tape')) :
    BOkTight st' :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bSendClosed_tight F K hbok hsend

theorem st_bRecvEk_tight (F : ShaCompress) (K : MlKem) {st st' : St F} {m : Msg}
    {key : Option EpochSecret} (hek : isEkSide st = true) (hbok : BOkTight st)
    (hrecv : st.recv K m = .ok { key := key, state := st' }) : BOkTight st' :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bRecvEk_tight F K hek hbok hrecv

theorem st_bRecvCt_tight (F : ShaCompress) (K : MlKem) {st st' : St F} {m : Msg}
    {key : Option EpochSecret} (hside : isEkSide st = false) (hbok : BOkTight st)
    (hrecv : st.recv K m = .ok { key := key, state := st' }) : BOkTight st' :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bRecvCt_tight F K hside hbok hrecv

theorem st_bSize_tight (F : ShaCompress) (st : St F) (h : BOkTight st) :
    rawV1State st.into_pb ≤ 46880 :=
  CryptoVerification.SpqrV1Sync.SendTotal.st_bSize_tight F st h

end LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal
