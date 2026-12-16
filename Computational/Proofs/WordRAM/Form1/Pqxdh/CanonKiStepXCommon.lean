/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXCore
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels

/-!
# Shared `KeyInd` Short Invariants & Dispatch Support Seam (`CanonKiStepXCommon`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon

export KiV2SigGdhCerts (
  DrKeyShort
  HdrValShort
  BundleValShort
  LegacyRespShort
  KeyIndRespShort
)

export KiV2SigGdhCerts (
  keyIndResp_encode_len_le_18000
)

open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open _root_.SignalPqxdh (KeyIndQuery Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (kiTSupp)

theorem kiTSupp_dispatchKeyIndQ {S : Setup} {w : ℕ} (hw : 0 < w)
    {σ R : Ty pqAtomicSig} (st : σ.denote) (t : KeyIndQuery S)
    (a1 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a2 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a3 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a4 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a5 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a6 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a7 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a8 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a9 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a10 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a11 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a12 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a13 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a14 : Comp pqAtomicOps pqSigAndDdhIface _ R) :
    kiTSupp w hw (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      match t with
      | .initPrin u => kiTSupp w hw a1 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .corruptIK u => kiTSupp w hw a2 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .genSPK u j =>
        kiTSupp w hw a3 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .genOPK u j o =>
        kiTSupp w hw a4 (.cons (u, (j, o)) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .initiateOPK u i bu =>
        kiTSupp w hw a5 (.cons (u, (i, _root_.ReductionDsl.bundleV bu))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .initiateNoOPK u i bu =>
        kiTSupp w hw a6 (.cons (u, (i, _root_.ReductionDsl.bundleV bu))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .acceptOPK k j o h =>
        kiTSupp w hw a7 (.cons (k, (j, (o, _root_.ReductionDsl.hdrV h)))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .acceptNoOPK k j l h =>
        kiTSupp w hw a8 (.cons (k, (j, (l, _root_.ReductionDsl.hdrV h)))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .testSession sid =>
        kiTSupp w hw a9 (.cons (_root_.ReductionDsl.sidV sid)
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .roQuery sec =>
        kiTSupp w hw a10 (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealDhSecrets =>
        kiTSupp w hw a11 (.cons () (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealSessionKey sid =>
        kiTSupp w hw a12 (.cons (_root_.ReductionDsl.sidV sid)
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .registerKey sk =>
        kiTSupp w hw a13 (.cons sk (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealSpkSk u j =>
        kiTSupp w hw a14 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
  KiV2SigGdhDXCore.kiTSupp_dispatchKeyIndQ hw st t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon
