/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir

/-!
# Independence of PQXDH CLI Models from `UnreachedPqxdhPrimitives`

Proves that `initiateState`, `recvPrekeyState`, `pqInitModel`, and `pqRecvPrekeyModel` are
independent of the `UnreachedPqxdhPrimitives` parameter.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli.SDet

open CryptoGames (Party)
open CryptoVerification.E2E (PreKeyBundleFields PreKeyMessageFields ResponderPreKeySecrets
  LocalIdentity UnreachedPqxdhPrimitives PEParams initiateTapeLen initiateState recvPrekeyState
  modelPrims blockLevelPrims)
open CryptoVerification.SignalSession (PqParty pqInitModel pqRecvPrekeyModel)

private theorem hkdfDerive96Ref_congr {Q Q' : SignalPqxdh.Primitives}
    (h : Q.sha256Compress = Q'.sha256Compress) :
    SignalPqxdh.hkdfDerive96Ref Q = SignalPqxdh.hkdfDerive96Ref Q' := by
  have hs : SignalPqxdh.sha256Step Q = SignalPqxdh.sha256Step Q' := by
    funext s blk; simp [SignalPqxdh.sha256Step, h]
  have hr : SignalPqxdh.sha256Ref Q = SignalPqxdh.sha256Ref Q' := by
    funext m; simp only [SignalPqxdh.sha256Ref, hs]
  have hh : SignalPqxdh.hmacSha256Ref Q = SignalPqxdh.hmacSha256Ref Q' := by
    funext k m; simp only [SignalPqxdh.hmacSha256Ref, hr]
  funext s; simp only [SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref,
    SignalPqxdh.hkdfExtractRef, hh]

private theorem modelPrims_hkdf_xindep (X X' : UnreachedPqxdhPrimitives) (P : PEParams) :
    (modelPrims X P).hkdfDerive96 = (modelPrims X' P).hkdfDerive96 :=
  hkdfDerive96Ref_congr rfl

private theorem modelPrims_sigVerify_xindep (X X' : UnreachedPqxdhPrimitives) (P : PEParams) :
    (modelPrims X P).sigVerify = (modelPrims X' P).sigVerify := by
  have h512 : SignalPqxdh.sha512Ref (blockLevelPrims X P) =
      SignalPqxdh.sha512Ref (blockLevelPrims X' P) := by
    have hs : SignalPqxdh.sha512Step (blockLevelPrims X P) =
        SignalPqxdh.sha512Step (blockLevelPrims X' P) := by funext s blk; rfl
    funext msg; simp only [SignalPqxdh.sha512Ref, hs]
  funext pk m sig
  simp only [modelPrims, SignalPqxdh.xeddsaVerifyRef, h512]; rfl

theorem initiateState_xindep (X X' : UnreachedPqxdhPrimitives) (P : PEParams) (party : Party)
    (me : LocalIdentity) (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    initiateState X P party me b t = initiateState X' P party me b t := by
  unfold initiateState SignalPqxdh.Model.initiateKeys
  rw [modelPrims_sigVerify_xindep X X' P, modelPrims_hkdf_xindep X X' P]; rfl

theorem recvPrekeyState_xindep (X X' : UnreachedPqxdhPrimitives) (P : PEParams) (party : Party)
    (me : LocalIdentity) (k : ResponderPreKeySecrets) (m : PreKeyMessageFields) (rc : BitVec 256) :
    recvPrekeyState X P party me k m rc = recvPrekeyState X' P party me k m rc := by
  have hcan : (modelPrims X P).isCanonical = (modelPrims X' P).isCanonical := by funext pk; rfl
  unfold recvPrekeyState SignalPqxdh.Model.acceptKeys
  rw [hcan, modelPrims_hkdf_xindep X X' P]; rfl

theorem pqInitModel_xindep (X X' : UnreachedPqxdhPrimitives) (P : PEParams) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitModel X P st b t = pqInitModel X' P st b t := by
  unfold pqInitModel; rw [initiateState_xindep X X' P]

theorem pqRecvPrekeyModel_xindep (X X' : UnreachedPqxdhPrimitives) (P : PEParams) (st : PqParty)
    (m : PreKeyMessageFields) (rc : BitVec 256) :
    pqRecvPrekeyModel X P st m rc = pqRecvPrekeyModel X' P st m rc := by
  simp only [pqRecvPrekeyModel, recvPrekeyState_xindep X X' P]

end DY.Libsignal.Composed.Refinement.Cli.SDet
