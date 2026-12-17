/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
public import Symbolic.Specifications.Refinement.Concretization
public import Symbolic.Specifications.Refinement.ModelTraces
public import Symbolic.Proofs.SpecLemmas.ImageSymbolsProofDefs
public import Symbolic.Proofs.Swarm.SHARED.HookAuthPure -- proof-setup: allow-public-import

/-!
# Concrete SPQR Symbol Semantics

Defines the concrete SPQR symbol semantics `spqrModelOf` and its byte-level send/receive
projections over an `ExternInterpretation`, together with `gamma` evaluation instances and
`spqrKeyBytes` lemmas.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.SpqrSemOf

open DY.Comparse DY.Libsignal DY.Libsignal.TripleRatchet DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement DY.Libsignal.Refinement
open CryptoGames.HMAC (hmacWith toBEBytes)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet (SpqrModel)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.SHARED

abbrev SpqrSem : Type := OpaqueSymbolSemantics

/-! ## Authenticator and SPQR Model Wrappers -/

export Symbolic.Swarm.SHARED.HookAuth (HmacFn hmacFnOfSha hmacFnOf bytesToVec mlkemOf)

local macro "mk_mac_checked(" label:term ", " shortMsg:term ", " noneMsg:term ", "
    mac:term ", " self:term ", " ep:term ", " msg:term ")" : term =>
  `(let body := $label ++ toBEBytes 8 $ep ++ $msg
    if ($self).macKey.length < 2 ^ 32 ∧ body.length < 2 ^ 32 then
      match ($mac) ($self).macKey body with
      | some tag => if 32 ≤ tag.length then Except.ok (tag.take 32) else Except.error (SpqrPanic.site $shortMsg)
      | none => Except.error (SpqrPanic.site $noneMsg)
    else Except.error hmacU32UnwrapPanic)

@[expose] def macCtWithMac (mac : HmacFn) (self : Authenticator) (ep : Epoch) (ct : Bytes) :
    Except SpqrPanic Bytes :=
  mk_mac_checked(Authenticator.ctLabel,
    "Authenticator::mac_ct: hmac tag shorter than 32 bytes",
    "Authenticator::mac_ct: libcrux_hmac::hmac returned none", mac, self, ep, ct)

@[scoped simp]
theorem macCtWithMac_hmacFnOfSha (F : ShaCompress) (self : Authenticator) (ep : Epoch)
    (ct : Bytes) : macCtWithMac (hmacFnOfSha F) self ep ct = self.macCt F ep ct := by
  simp [macCtWithMac, Authenticator.macCt, Authenticator.macCtUnchecked,
    Authenticator.macSize, hmacFnOfSha, length_hmacWith]

@[expose] def macHdrWithMac (mac : HmacFn) (self : Authenticator) (ep : Epoch) (hdr : Bytes) :
    Except SpqrPanic Bytes :=
  mk_mac_checked(Authenticator.hdrLabel,
    "Authenticator::mac_hdr: hmac tag shorter than 32 bytes",
    "Authenticator::mac_hdr: libcrux_hmac::hmac returned none", mac, self, ep, hdr)

@[scoped simp]
theorem macHdrWithMac_hmacFnOfSha (F : ShaCompress) (self : Authenticator) (ep : Epoch)
    (hdr : Bytes) : macHdrWithMac (hmacFnOfSha F) self ep hdr = self.macHdr F ep hdr := by
  simp [macHdrWithMac, Authenticator.macHdr, Authenticator.macHdrUnchecked,
    Authenticator.macSize, hmacFnOfSha, length_hmacWith]

@[expose] def verifyCtErrorWithMac (mac : HmacFn) (self : Authenticator) (ep : Epoch)
    (ct expectedMac : Bytes) : Except SpqrPanic (Except Error Unit) :=
  HookAuth.verifyMacRes (macCtWithMac mac self ep ct) expectedMac

@[scoped simp]
theorem verifyCtErrorWithMac_hmacFnOfSha (F : ShaCompress)
    (self : Authenticator) (ep : Epoch) (ct expectedMac : Bytes) :
    verifyCtErrorWithMac (hmacFnOfSha F) self ep ct expectedMac =
      self.verifyCtError F ep ct expectedMac :=
  HookAuth.verifyMacRes_eq_mapError (macCtWithMac_hmacFnOfSha F self ep ct)
    .invalidCtMac rfl expectedMac

@[expose] def verifyHdrErrorWithMac (mac : HmacFn) (self : Authenticator) (ep : Epoch)
    (hdr expectedMac : Bytes) : Except SpqrPanic (Except Error Unit) :=
  HookAuth.verifyMacRes (macHdrWithMac mac self ep hdr) expectedMac

@[scoped simp]
theorem verifyHdrErrorWithMac_hmacFnOfSha (F : ShaCompress)
    (self : Authenticator) (ep : Epoch) (hdr expectedMac : Bytes) :
    verifyHdrErrorWithMac (hmacFnOfSha F) self ep hdr expectedMac =
      self.verifyHdrError F ep hdr expectedMac :=
  HookAuth.verifyMacRes_eq_mapError (macHdrWithMac_hmacFnOfSha F self ep hdr)
    .invalidHdrMac rfl expectedMac

@[expose] def spqrAuthApiWithMac (F : ShaCompress) (mac : HmacFn := hmacFnOfSha F) : AuthApi where
  Authenticator := Authenticator
  new := fun rootKey ep => .ok (Authenticator.new F rootKey ep)
  update := fun auth ep k => .ok (auth.update F ep k)
  mac_hdr := macHdrWithMac mac
  mac_ct := macCtWithMac mac
  verify_hdr := verifyHdrErrorWithMac mac
  verify_ct := verifyCtErrorWithMac mac
  into_pb := Authenticator.intoPb
  from_pb := Authenticator.fromPb
  hkdf_to_vec := hkdfToVec F

@[scoped simp]
theorem spqrAuthApiWithMac_hmacFnOfSha (F : ShaCompress) :
    spqrAuthApiWithMac F (hmacFnOfSha F) = spqrAuthApi F := by
  unfold spqrAuthApiWithMac spqrAuthApi
  simp [funext_iff]

@[expose] def spqrDepsWithMac (F : ShaCompress) (K : MlKem) (mac : HmacFn := hmacFnOfSha F) :
    SpqrApiDeps :=
  HookAuth.spqrDepsOfAuth (spqrAuthApiWithMac F mac) K

theorem spqrDepsWithMac_eq_ofAuth (F : ShaCompress) (K : MlKem) (mac : HmacFn) :
    spqrDepsWithMac F K mac = HookAuth.spqrDepsOfAuth (spqrAuthApiWithMac F mac) K :=
  rfl

@[scoped simp]
theorem spqrDepsWithMac_hmacFnOfSha (F : ShaCompress) (K : MlKem) :
    spqrDepsWithMac F K (hmacFnOfSha F) = spqrDeps F K := by
  rw [spqrDepsWithMac_eq_ofAuth, HookAuth.spqrDeps_eq_ofAuth, spqrAuthApiWithMac_hmacFnOfSha]

@[expose] def spqrV1WithMac (F : ShaCompress) (K : MlKem) (mac : HmacFn := hmacFnOfSha F) :
    SpqrModel :=
  toSpqrModel (spqrDepsWithMac F K mac) (spqrHkdfWith F)

@[scoped simp]
theorem spqrV1WithMac_hmacFnOfSha (F : ShaCompress) (K : MlKem) :
    spqrV1WithMac F K (hmacFnOfSha F) = spqrV1 F K := by
  unfold spqrV1WithMac spqrV1 spqrV1Assembled
  rw [spqrDepsWithMac_hmacFnOfSha]

@[expose] def spqrV1RecvWithMac (F : ShaCompress) (K : MlKem) (mac : HmacFn := hmacFnOfSha F) :
    SpqrRecvModel :=
  toSpqrRecvModel (spqrDepsWithMac F K mac) (spqrHkdfWith F)

/-! ## Byte-Level Send and Receive Projections -/

/-- Convert `Salt = Option (List.Vector (BitVec 8) 32)` to `HwBytes`. -/
@[expose] def saltToBytes (s : Salt) : HwBytes :=
  match s with | some v => v.toList | none => []

@[expose] def spqrSendB (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st coins : Bytes) : Option (Bytes × Bytes × Bytes) :=
  match (spqrV1WithMac F K mac).send st coins with
  | some (st', salt?, msg) =>
    some (st', match salt? with | some v => v.toList | none => [], msg)
  | none => none

@[expose] def spqrSendStateB (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st coins : Bytes) :
    Bytes :=
  match spqrSendB F K mac st coins with | some (st', _, _) => st' | none => []

@[expose] def spqrSendKeyB (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st coins : Bytes) :
    Bytes :=
  match spqrSendB F K mac st coins with | some (_, key, _) => key | none => []

@[expose] def spqrSendMsgB (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st coins : Bytes) :
    Bytes :=
  match spqrSendB F K mac st coins with | some (_, _, msg) => msg | none => []

@[expose] def spqrRecvB (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st msg : Bytes) : Option (Bytes × Option Bytes) :=
  match (spqrV1RecvWithMac F K mac).recv st msg with
  | .ok (st', key?) => some (st', key?)
  | .error _ => none

@[expose] def spqrRecvStateB (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st msg : Bytes) :
    Bytes :=
  match spqrRecvB F K mac st msg with | some (st', _) => st' | none => []

@[expose] def spqrRecvKeyB (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st msg : Bytes) :
    Bytes :=
  match spqrRecvB F K mac st msg with | some (_, some k) => k | _ => []

@[expose] def spqrSendStateOf (i : ExternInterpretation) : Bytes → Bytes → Bytes :=
  spqrSendStateB (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)

@[expose] def spqrSendKeyOf (i : ExternInterpretation) : Bytes → Bytes → Bytes :=
  spqrSendKeyB (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)

@[expose] def spqrSendMsgOf (i : ExternInterpretation) : Bytes → Bytes → Bytes :=
  spqrSendMsgB (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)

@[expose] def spqrRecvStateOf (i : ExternInterpretation) : Bytes → Bytes → Bytes :=
  spqrRecvStateB (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)

@[expose] def spqrRecvKeyOf (i : ExternInterpretation) : Bytes → Bytes → Bytes :=
  spqrRecvKeyB (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)

/-! ## Interpretation-Parameterized SPQR Model -/

/-- SPQR model wrapping `i : ExternInterpretation`'s SHA-256, ML-KEM-768, and `libcrux_hmac`. -/
@[expose] def spqrModelOf (i : ExternInterpretation) : SpqrModel :=
  spqrV1WithMac (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)

/-- 4-byte little-endian encoding of `1 : UInt32`, matching `gamma i S g (DY.Spqr.spqrIdx 1)`. -/
@[expose] def spqrIdx1Bytes : HwBytes := [1#8, 0#8, 0#8, 0#8]

/-! ## Concretization Subfunction Instances -/

section GammaSpqr

variable (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)

local macro "decl_sub_concretize " nm:ident " : " fn:term : command =>
  `(unseal DY.Bytes in
    @[instance] theorem $nm:ident :
        DY.Bytes.SubFunction $fn (concretizeAll i S g) :=
      @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
        simp only [concretizeAll, allFuns, litFuns, spqrFuns, DY.Bytes.PartialFunction.combine_eq]
        rfl⟩)

decl_sub_concretize subLit : concretizeLit
decl_sub_concretize subRandom : concretizeRandom g
decl_sub_concretize subSpqrInit : concretizeSpqrInit S
decl_sub_concretize subSpqrSendState : concretizeSpqrSendState S
decl_sub_concretize subSpqrSendKey : concretizeSpqrSendKey S
decl_sub_concretize subSpqrSendMsg : concretizeSpqrSendMsg S
decl_sub_concretize subSpqrRecvState : concretizeSpqrRecvState S
decl_sub_concretize subSpqrRecvKey : concretizeSpqrRecvKey S
decl_sub_concretize subSpqrChainKey : concretizeSpqrChainKey S

theorem gamma_randTerm32 (t : Nat) : gamma i S g (randTerm t 32) = g.σ t 32 := by
  unfold gamma gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  rfl

end GammaSpqr

/-! ## Key Padding and Send Projection Lemmas -/

@[scoped simp]
theorem spqrKeyBytes_nil : spqrKeyBytes [] = List.replicate 32 0#8 := by
  simp [spqrKeyBytes]

theorem spqrKeyBytes_of_length_32 {k : HwBytes} (hk : k.length = 32) : spqrKeyBytes k = k := by
  unfold spqrKeyBytes
  rw [← hk, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

@[scoped simp]
theorem spqrKeyBytes_saltToBytes (s : Salt) :
    spqrKeyBytes (saltToBytes s) =
      match s with | some v => v.toList | none => List.replicate 32 0#8 := by
  cases s with
  | none => exact spqrKeyBytes_nil
  | some v => exact spqrKeyBytes_of_length_32 (List.Vector.toList_length v)

/-- Evaluates `spqrSendStateOf`, `spqrSendKeyOf`, and `spqrSendMsgOf` on a successful send. -/
theorem spqrSendOf_of_send_some (i : ExternInterpretation)
    {stBytes coinsBytes st' msg : HwBytes} {salt? : Salt}
    (hsend : (spqrModelOf i).send stBytes coinsBytes = some (st', salt?, msg)) :
    spqrSendStateOf i stBytes coinsBytes = st' ∧
    spqrSendKeyOf i stBytes coinsBytes = saltToBytes salt? ∧
    spqrSendMsgOf i stBytes coinsBytes = msg := by
  have hB : spqrSendB (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)
      stBytes coinsBytes = some (st', saltToBytes salt?, msg) := by
    unfold spqrSendB
    change (match (spqrModelOf i).send stBytes coinsBytes with
      | some (st', salt?, msg) => some (st', saltToBytes salt?, msg) | none => none) = _
    rw [hsend]
  simp only [spqrSendStateOf, spqrSendKeyOf, spqrSendMsgOf, spqrSendStateB, spqrSendKeyB,
    spqrSendMsgB, hB, and_self]

end Symbolic.Swarm.TRREF.SpqrSemOf
