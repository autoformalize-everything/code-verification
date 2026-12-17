/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInLift  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueryInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs  -- proof-setup: allow-public-import

/-!
# `RedQueriesIn (TagSmall w enc)` for the single-stage Auth PRF kind reductions (`PqQueriesInAuthPrf`)

Untrusted. For `64 ≤ w`: `ck` (`prfCk1KeyKindProg`, `pqAuthPrimTC`), `mk`
(`prfMsgKeys1KeyKindProg`, `pqPrfMkTC`) and `int` (`prfHmac1KeyKindProg`, `pqPrfHmacTC`).

The handles are 12-way `dispatchAuthQ` dispatches. To keep every declaration within the default
heartbeat budget, `qin_dispatchAuthQ` splits a dispatch into its arms, and each handshake arm (a
`let`-bound local of the handle definition, restated here verbatim as `ckSendArm` / … and matched
by definitional unfolding) gets its own lemma.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf

set_option autoImplicit false

open _root_.ReductionDsl
  (Ty Var Env Expr Comp Iface CostedReduction TwoStageCostedReduction
   pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy mapExpr mapComp exprRename compRename tlAuthPrim tlPrfMk tlPrfHmac
   aiAuthPrim aiPrfMk aiPrfHmac)
open _root_.SignalPqxdh (Setup QueryBudget authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (authHybridStateFixedTy prfCkStTy prfMkStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
   dispatchAuthQ initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB
   aNoneAtomicE roFixedShadowArmC roRootFixedShadowArmC syncRoBothC syncFixedShadowRespC
   fixedRoCacheE fixedRootRoCacheE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (authCkRecvKB
  authCkSendKB authMkRecvPreKB authMkSendPreKB ckRebuildE hmPostRunC hmRecvKC hmSendKC
  liftAuthPrim1 liftPrfHmac1 liftPrfMk1 mkPostRunC prfCk1KeyKindProg prfCkKindHandleC
  prfHmac1KeyKindProg prfHmacKindHandleC prfMkKindHandleC prfMsgKeys1KeyKindProg)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueriesInLift (qin_compRename)

/-! ## 1. Splitting a `dispatchAuthQ` -/

theorem qin_dispatchAuthQ {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out}
    {a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a9 : Comp pqAtomicOps I (PB 192 :: Γ) out}
    {a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out}
    {a11 : Comp pqAtomicOps I (.unit :: Γ) out}
    {a12 : Comp pqAtomicOps I (PB 32 :: Γ) out}
    (h1 : QueriesIn U a1) (h2 : QueriesIn U a2) (h3 : QueriesIn U a3) (h4 : QueriesIn U a4)
    (h5 : QueriesIn U a5) (h6 : QueriesIn U a6) (h7 : QueriesIn U a7) (h8 : QueriesIn U a8)
    (h9 : QueriesIn U a9) (h10 : QueriesIn U a10) (h11 : QueriesIn U a11)
    (h12 : QueriesIn U a12) :
    QueriesIn U (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) :=
  ⟨h1, qin_compRename h2, qin_compRename h3, qin_compRename h4, qin_compRename h5,
    qin_compRename h6, qin_compRename h7, qin_compRename h8, qin_compRename h9,
    qin_compRename h10, qin_compRename h11, qin_compRename h12⟩

/-! ## 2. The handshake arms, restated -/

/-- The `sendArm opk` local of `prfCkKindHandleC`, verbatim. -/
@[expose] def ckSendArm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy)) :=
  .bind (.bind (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x)
      (.pair (.fst .v1) .v0))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2)))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

/-- The `recvArm opk` local of `prfCkKindHandleC`, verbatim. -/
@[expose] def ckRecvArm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authRecvQAtomicTy, .prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy)) :=
  .bind (.bind (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x)
      (.pair (.fst .v1) .v0))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2)))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

section PrfHandles

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (v letV bindV caseSumV natEq aNone queryDeriveMk liftPrimComp prfMkStepPostC)

/-- The `onlineArm preStep` local of `prfMkKindHandleC`, verbatim. -/
@[expose] def mkOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy) :
    Comp pqAtomicOps pqPrfMkIface
      [embedTy arg, .prod (embedTy prfMkStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy prfMkStTy) roBothAvlTy)) :=
  .bind (liftPrfMk1
      (letV (.fst (.var .zero)) fun s =>
       letV (.snd (.var (.succ .zero))) fun x =>
       letV (.fst (v s)) fun _bud =>
       letV (.snd (v s)) fun core =>
       bindV (liftPrimComp (preStep core x)) fun _pre =>
       mkPostRunC S F.K_on (.succ (.succ .zero)) (.succ .zero) .zero)
      (.pair (.fst .v1) .v0))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

/-- The `onlineArm preStep` local of `prfHmacKindHandleC`, verbatim. -/
@[expose] def hmOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy → Var Γ₄ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreTy) :
    Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
  .bind (liftPrfHmac1
      (letV (.fst (.var .zero)) fun s =>
       letV (.snd (.var (.succ .zero))) fun x =>
       letV (.fst (v s)) fun jt =>
       letV (.fst (.snd (v s))) fun fhst =>
       letV (.snd (.snd (v s))) fun mst =>
       bindV (liftPrimComp (preStep jt fhst mst x)) fun _pre =>
       hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero)
      (.pair (.fst .v1) .v0))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

end PrfHandles

end Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
