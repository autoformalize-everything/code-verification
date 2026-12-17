/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieNormPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Grow.PqInit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1PureA
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.SHARED.HmacLen
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure

/-!
# SPQR Out-of-Order Bound for Bob's New Session Record

Proves `SpqrOooBounded` for the post-decrypt SPQR state and returned session record `sm.state` of
an accepting `session_recv_prekey` call.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.TRREF.MacFormBridge

open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Refinement (sha256CompressFunction)
open Symbolic.Swarm.SHARED

theorem spqrDepsWithMac_spqrSemOf_eq_hookAuth (F : ShaCompress) (K : MlKem)
    {mac : HookAuth.HmacFn} (hlen : ∀ k d t, mac k d = some t → t.length = 32) :
    SpqrSemOf.spqrDepsWithMac F K mac = HookAuth.spqrDepsWithMac F K mac := by
  have hhdr : SpqrSemOf.macHdrWithMac mac = HookAuth.macHdrWithMac mac := by
    funext s ep hdr; unfold SpqrSemOf.macHdrWithMac HookAuth.macHdrWithMac; dsimp only; split
    · rcases hmac : mac s.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr) with _ | tag
      · rfl
      · simp [hlen _ _ _ hmac]
    · rfl
  have hct : SpqrSemOf.macCtWithMac mac = HookAuth.macCtWithMac mac := by
    funext s ep ct; unfold SpqrSemOf.macCtWithMac HookAuth.macCtWithMac; dsimp only; split
    · rcases hmac : mac s.macKey (Authenticator.ctLabel ++ toBEBytes 8 ep ++ ct) with _ | tag
      · rfl
      · simp [hlen _ _ _ hmac]
    · rfl
  have hauth : SpqrSemOf.spqrAuthApiWithMac F mac = HookAuth.spqrAuthApiWithMac F mac := by
    unfold SpqrSemOf.spqrAuthApiWithMac HookAuth.spqrAuthApiWithMac
    have hv1 : SpqrSemOf.verifyHdrErrorWithMac mac = HookAuth.verifyHdrErrorWithMac mac := by
      funext s ep hdr m
      unfold SpqrSemOf.verifyHdrErrorWithMac HookAuth.verifyHdrErrorWithMac; rw [hhdr]
    have hv2 : SpqrSemOf.verifyCtErrorWithMac mac = HookAuth.verifyCtErrorWithMac mac := by
      funext s ep ct m
      unfold SpqrSemOf.verifyCtErrorWithMac HookAuth.verifyCtErrorWithMac; rw [hct]
    rw [hhdr, hct, hv1, hv2]
  rw [SpqrSemOf.spqrDepsWithMac_eq_ofAuth, HookAuth.spqrDepsWithMac_eq_ofAuth, hauth]

theorem spqrSendB_spqrSemOf_eq_spqrBytes (F : ShaCompress) (K : MlKem)
    {mac : HookAuth.HmacFn} (hlen : ∀ k d t, mac k d = some t → t.length = 32) (st coins : Bytes) :
    SpqrSemOf.spqrSendB F K mac st coins = SpqrBytes.spqrSendB F K mac st coins := by
  unfold SpqrSemOf.spqrSendB SpqrBytes.spqrSendB
    SpqrSemOf.spqrV1WithMac HookAuth.spqrV1WithMac
  rw [spqrDepsWithMac_spqrSemOf_eq_hookAuth F K hlen]
  rcases (toSpqrModel (HookAuth.spqrDepsWithMac F K mac) (spqrHkdfWith F)).send st coins with
    _ | ⟨_, _ | _, _⟩ <;> rfl

private theorem spqrRecvB_eq (F : ShaCompress) (K : MlKem)
    {mac : HookAuth.HmacFn} (hlen : ∀ k d t, mac k d = some t → t.length = 32) (st msg : Bytes) :
    SpqrSemOf.spqrRecvB F K mac st msg = SpqrBytes.spqrRecvB F K mac st msg := by
  unfold SpqrSemOf.spqrRecvB SpqrBytes.spqrRecvB
    SpqrSemOf.spqrV1RecvWithMac HookAuth.spqrV1RecvWithMac
  rw [spqrDepsWithMac_spqrSemOf_eq_hookAuth F K hlen]
  rcases (toSpqrRecvModel (HookAuth.spqrDepsWithMac F K mac) (spqrHkdfWith F)).recv st msg with
    _ | ⟨_, _⟩ <;> rfl

theorem spqrSendStateOf_spqrSemOf_eq_spqrBytes (i : ExternInterpretation)
    (hlen : ∀ k d t, HookAuth.hmacFnOf i k d = some t → t.length = 32) (st coins : Bytes) :
    SpqrSemOf.spqrSendStateOf i st coins =
      SpqrBytes.spqrSendStateB (sha256CompressFunction i) (HookAuth.mlkemOf i)
        (HookAuth.hmacFnOf i) st coins := by
  unfold SpqrSemOf.spqrSendStateOf SpqrSemOf.spqrSendStateB SpqrBytes.spqrSendStateB
  rw [spqrSendB_spqrSemOf_eq_spqrBytes _ _ hlen]
  cases SpqrBytes.spqrSendB (sha256CompressFunction i) (HookAuth.mlkemOf i)
    (HookAuth.hmacFnOf i) st coins <;> rfl

theorem spqrSendKeyOf_spqrSemOf_eq_spqrBytes (i : ExternInterpretation)
    (hlen : ∀ k d t, HookAuth.hmacFnOf i k d = some t → t.length = 32) (st coins : Bytes) :
    SpqrSemOf.spqrSendKeyOf i st coins =
      SpqrBytes.spqrSendKeyB (sha256CompressFunction i) (HookAuth.mlkemOf i)
        (HookAuth.hmacFnOf i) st coins := by
  unfold SpqrSemOf.spqrSendKeyOf SpqrSemOf.spqrSendKeyB SpqrBytes.spqrSendKeyB
  rw [spqrSendB_spqrSemOf_eq_spqrBytes _ _ hlen]
  cases SpqrBytes.spqrSendB (sha256CompressFunction i) (HookAuth.mlkemOf i)
    (HookAuth.hmacFnOf i) st coins <;> rfl

theorem spqrSendMsgOf_spqrSemOf_eq_spqrBytes (i : ExternInterpretation)
    (hlen : ∀ k d t, HookAuth.hmacFnOf i k d = some t → t.length = 32) (st coins : Bytes) :
    SpqrSemOf.spqrSendMsgOf i st coins =
      SpqrBytes.spqrSendMsgB (sha256CompressFunction i) (HookAuth.mlkemOf i)
        (HookAuth.hmacFnOf i) st coins := by
  unfold SpqrSemOf.spqrSendMsgOf SpqrSemOf.spqrSendMsgB SpqrBytes.spqrSendMsgB
  rw [spqrSendB_spqrSemOf_eq_spqrBytes _ _ hlen]
  cases SpqrBytes.spqrSendB (sha256CompressFunction i) (HookAuth.mlkemOf i)
    (HookAuth.hmacFnOf i) st coins <;> rfl

theorem spqrRecvStateOf_spqrSemOf_eq_spqrBytes (i : ExternInterpretation)
    (hlen : ∀ k d t, HookAuth.hmacFnOf i k d = some t → t.length = 32) (st msg : Bytes) :
    SpqrSemOf.spqrRecvStateOf i st msg =
      SpqrBytes.spqrRecvStateB (sha256CompressFunction i) (HookAuth.mlkemOf i)
        (HookAuth.hmacFnOf i) st msg := by
  unfold SpqrSemOf.spqrRecvStateOf SpqrSemOf.spqrRecvStateB SpqrBytes.spqrRecvStateB
  rw [spqrRecvB_eq _ _ hlen]
  cases SpqrBytes.spqrRecvB (sha256CompressFunction i) (HookAuth.mlkemOf i)
    (HookAuth.hmacFnOf i) st msg <;> rfl

theorem spqrRecvKeyOf_spqrSemOf_eq_spqrBytes (i : ExternInterpretation)
    (hlen : ∀ k d t, HookAuth.hmacFnOf i k d = some t → t.length = 32) (st msg : Bytes) :
    SpqrSemOf.spqrRecvKeyOf i st msg =
      SpqrBytes.spqrRecvKeyB (sha256CompressFunction i) (HookAuth.mlkemOf i)
        (HookAuth.hmacFnOf i) st msg := by
  unfold SpqrSemOf.spqrRecvKeyOf SpqrSemOf.spqrRecvKeyB SpqrBytes.spqrRecvKeyB
  rw [spqrRecvB_eq _ _ hlen]
  rcases SpqrBytes.spqrRecvB (sha256CompressFunction i) (HookAuth.mlkemOf i)
    (HookAuth.hmacFnOf i) st msg with _ | ⟨_, _ | _⟩ <;> rfl

end Symbolic.Swarm.TRREF.MacFormBridge

namespace Symbolic.Swarm.CREF.CliPure.AcceptD

cref_open
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoProofLib.Refinement
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (StateAndMessage)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.CREF (SpqrOooBounded pqStateOf is1StateRaw_encodeRaw_length_lt_2_32)
open Symbolic.Swarm.CREF.CliPure (AcceptSt0ModelInvs pureSpqrEmptyAsNone
  rpkT1_recordBytes_of_binSessionInv)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pureCoinsOf)

/-- `SpqrOooBounded` holds on `st'.pqRatchetState` after Bob's initial pre-key decrypt. -/
theorem spqrOoo_of_acceptDecrypt {interpretation : ExternInterpretation}
    (hCrypto : ExternCryptoLawsHold interpretation)
    {r : ProtocolSetup} {p : PreKeyFields} {st0 st' : SessionState HwBytes}
    {expected : Option HwBytes} {d pt : HwBytes} (hinv : AcceptSt0ModelInvs interpretation r p st0)
    (hdec : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interpretation) (interpW interpretation)
        (pureSpqrEmptyAsNone (sha256CompressFunction interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation))
        expected p.inner .preKey (pureCoinsOf d)) st0 = (.ok pt, st')) :
    SpqrOooBounded st'.pqRatchetState := by
  obtain ⟨_, _, _, hTr, hSt'⟩ := Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hdec
  obtain ⟨_, _, _, _, newPqrState, pqrKey, _, _, hspqr, _, _, hTrOut⟩ :=
    Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv hTr
  dsimp only at hspqr
  have hmac_len := Symbolic.Swarm.SHARED.HmacLen.hmacLen_of_ceh hCrypto
  obtain ⟨key?, hB⟩ : ∃ key? : Option HwBytes, Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvB
      (sha256CompressFunction interpretation) (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
      (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation) st0.pqRatchetState p.inner.pqRatchet =
      some (newPqrState, key?) := by
    unfold Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvB Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1RecvWithMac
    rw [Symbolic.Swarm.TRREF.MacFormBridge.spqrDepsWithMac_spqrSemOf_eq_hookAuth _ _ hmac_len]
    unfold pureSpqrEmptyAsNone Symbolic.Swarm.SHARED.HookAuth.spqrV1RecvWithMac
      CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel at hspqr
    unfold CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel; dsimp only at hspqr ⊢
    cases hraw : CryptoVerification.LibsignalSpqrV1.recv _ _ st0.pqRatchetState p.inner.pqRatchet with
    | error e => rw [hraw] at hspqr; cases e <;> contradiction
    | ok out =>
      rw [hraw] at hspqr; dsimp only at hspqr ⊢
      have := (Prod.mk.inj (Except.ok.inj hspqr)).1; subst this; exact ⟨out.key, rfl⟩
  rw [show st'.pqRatchetState = newPqrState by rw [hSt', hTrOut]]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hst0_pq⟩ := hinv
  refine (Symbolic.Swarm.TRREF.GrowthRecvPure.spqr_recv_growth _ _ _ _ _ _ _ ?_ ?_ hB).1
  · rw [hst0_pq, Grow.spqrInitOf_b2a_eq_is1StateRaw]
    exact Grow.spqrOooBounded_is1StateRaw _ .b2a _
      (by unfold TR.hkdfBlock3Bytes; rw [TR.length_hmacWith]; omega)
  · rw [hst0_pq, Grow.spqrInitOf_b2a_eq_is1StateRaw]
    exact is1StateRaw_encodeRaw_length_lt_2_32 _ .b2a _
      (by unfold TR.hkdfBlock3Bytes; rw [TR.length_hmacWith]; omega)

/-- `SpqrOooBounded` holds on `pqStateOf sm.state` for Bob's returned session record under
`AcceptTieD`. -/
theorem newOoo_of_acceptTieD {interpretation : ExternInterpretation}
    (hCrypto : ExternCryptoLawsHold interpretation) {r : ProtocolSetup} (_hwf : ProtocolSetupWF r)
    {p : PreKeyFields} {d pt : HwBytes} {sm : StateAndMessage}
    (_hbase : ((p.baseKey.take 33).drop 1).length = 32) (htie : AcceptTieD interpretation r p d pt sm) :
    SpqrOooBounded (pqStateOf sm.state) := by
  obtain ⟨_, _, _, ⟨_, _, _, hbin, hstate⟩, hinv, _, hdec⟩ := htie
  rw [rpkT1_recordBytes_of_binSessionInv hbin hstate, pqStateOf,
    DY.Libsignal.Rust.decodeRecordBytes?_recordBytes]
  exact spqrOoo_of_acceptDecrypt hCrypto hinv hdec

end Symbolic.Swarm.CREF.CliPure.AcceptD
