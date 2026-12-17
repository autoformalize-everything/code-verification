/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf  -- proof-setup: allow-public-import

/-!
# Restated handshake arms for the hoisted single-stage Auth PRF kind reductions (`PqQueriesInAuthPrfH`)

Untrusted. Provides `ckSendArm`, `ckRecvArm`, `mkOnlineArm`, and `hmOnlineArm` matching the
`let`-bound locals of `AuthCoreKArmsH` for downstream canonical fuel/instance proofs.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH

set_option autoImplicit false

open _root_.ReductionDsl (Ty Var Comp pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (authHybridStateFixedTy prfCkStTy prfMkStTy idealShadowTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authSendQAtomicTy authRecvQAtomicTy syncRoBothC syncFixedShadowRespC
   fixedRoCacheE fixedRootRoCacheE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (authCkRecvKB authCkSendKB ckRebuildE hmPostRunC liftAuthPrim1 liftPrfHmac1 liftPrfMk1 mkPostRunC
   shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowBindC shadowBind2C)

/-- The `sendArm opk` local of `prfCkKindHandleC`, verbatim. -/
@[expose] def ckSendArm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, .prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA)) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

/-- The `recvArm opk` local of `prfCkKindHandleC`, verbatim. -/
@[expose] def ckRecvArm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authRecvQAtomicTy, .prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA)) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
         (authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r =>
       .ret (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r)
         (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh)))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

section PrfHandles

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (v letV bindV liftPrimComp)

/-- The `onlineArm preStep` local of `prfMkKindHandleC`, verbatim. -/
@[expose] def mkOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy → Var Γ₂ arg →
      Var Γ₃ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy idealShadowTy)) :
    Comp pqAtomicOps pqPrfMkIface
      [embedTy arg, .prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA)) :=
  shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy prfMkStTy))
    (liftPrfMk1
      (letV (.fst (.fst (.var .zero))) fun s =>
       letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       letV (.fst (v s)) fun _bud =>
       letV (.snd (v s)) fun core =>
       bindV (liftPrimComp (preStep core x sh)) fun preSh =>
       letV (.fst (v preSh)) fun _pre =>
       letV (.snd (v preSh)) fun _sh1 =>
       mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
         (.succ .zero) .zero)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

/-- The `onlineArm preStep` local of `prfHmacKindHandleC`, verbatim. -/
@[expose] def hmOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy → Var Γ₄ arg →
      Var Γ₅ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy) :
    Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, .prod (.prod (embedTy hmStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy hmStTy) roBothAvlTy) shA)) :=
  shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy hmStTy))
    (liftPrfHmac1
      (letV (.fst (.fst (.var .zero))) fun s =>
       letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       letV (.fst (v s)) fun jt =>
       letV (.fst (.snd (v s))) fun fhst =>
       letV (.snd (.snd (v s))) fun mst =>
       bindV (liftPrimComp (preStep jt fhst mst x sh)) fun _pre =>
       hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero)))))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

end PrfHandles

end Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
