/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.MacroLift -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Theorem1 -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.QuerySubsumes -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalBound -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.StatementComposed  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.CKA.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.PRNG.CostedTables -- proof-setup: allow-public-import

/-!
# Atomic `PureAuxBundle` and Adapter Infrastructure for Figure 8 Reductions

Constructs `PureAuxAdapters`, `PureAuxBundle`, and `fig8RedsInst` lowering shallow Figure 8 (`SM`)
and `DeliverForge` `CostedReduction` programs to `ReductionDsl.atomicFig8Ops`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction bits
  UniformSamplerTag AtomicUnifBase atomicSig atomicFig8Ops BV256 IdKey PlainT PtT
  ckaStT ckaStV fsSendStT fsSendStV fsRecvStT fsRecvStV lpubT lpubV lctT lctV
  fig8StT fig8StV fig8CtT fig8CtV smRrT fig8SmIface fig8SmIfaceDF fig8SmCodec fig8SmCodecDF
  ckaTargetIface prngTargetIface fsaeadHeaderIface)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal guardRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (CoinSimEquiv PureAuxAdapters
  PureAuxBundle callPureMacroAux compilePureAuxExpr compilePureAuxComp callAdaptR
  compilePureAuxRed)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB idKeyLitExpr
  eqPtExpr eqMExpr eqEExpr defaultEExpr lamIExpr smEqCtExpr smBlankExpr
  ckaInitAExpr ckaInitBExpr ckaSendExpr ckaRecvExpr prngInitExpr prngUpExpr
  fsInitSendExpr fsInitRecvExpr fsSendExpr fsRecvExpr)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASort ckaSig CKAOp ckaSchemeOps CKASamp ckaSamplers ckaIface
  ckaSMCodec ckaSMCodecDF)
open CryptoGames.PRFPRNG (prngSig prngIface fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.SM (SMSort smSig SMOp smOps SMSamp smIface smIfaceDF smCodec smCodecDF)
open CryptoVerification.LibsignalSession (Fig8CostedReds)

namespace Computational.Proofs.SessionCostedFig8.Bundles

local notation "FMsg" ℓ:arg => LibsignalMsgPublicPart × Plain ℓ
local notation "FCt" => ℕ × LibsignalCiphertextWithSalt32
local notation "FDDH" Pt:arg => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "FSS" => RatchetSenderState (BitVec 256)
local notation "FRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "SmSig" ℓ:arg Pt:arg => smSig Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt)
local notation "SmSpec" ℓ:arg Pt:arg => CryptoGames.SM.spec (Fig8St Pt) (FMsg ℓ) (BitVec 256) (Fig8C Pt)
local notation "SmSpecDF" ℓ:arg Pt:arg => CryptoGames.SM.specDF (Fig8St Pt) (FMsg ℓ) (BitVec 256) (Fig8C Pt)
local notation "SmIf" ℓ:arg Pt:arg => smIface Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt)
local notation "SmIfDF" ℓ:arg Pt:arg => smIfaceDF Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt)
local notation "SmCd" ℓ:arg Pt:arg => smCodec Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt)
local notation "SmCdDF" ℓ:arg Pt:arg => smCodecDF Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt)
local notation "CkaSig" ℓ:arg Pt:arg => ckaSig (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "PrngSig" ℓ:arg Pt:arg => prngSig (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "CkaSmp" ℓ:arg Pt:arg s:arg => ckaSamplers (Γ := FDDH Pt) (T := Pt) (RSt := BitVec 256)
  (SS := FSS) (RS := FRS) (M := FMsg ℓ) (E := FCt) s s s ($ᵗ Pt) s
local notation "CkaIf" ℓ:arg Pt:arg s:arg => ckaIface (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt s s s ($ᵗ Pt) s
local notation "PrngIf" ℓ:arg Pt:arg s:arg => prngIface (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt s s s ($ᵗ Pt) s
local notation "FsIf" ℓ:arg Pt:arg s:arg => fsaeadHeaderAdIface (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt s s s ($ᵗ Pt) s
local notation "CkaCd" ℓ:arg Pt:arg => ckaSMCodec (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "CkaCdDF" ℓ:arg Pt:arg => ckaSMCodecDF (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "PrngCd" ℓ:arg Pt:arg => CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (FDDH Pt) (BitVec 256)
  Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "PrngCdDF" ℓ:arg Pt:arg => CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (FDDH Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt

section SortAndAdapters

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "S₂" => atomicSig ℓ Pt
local notation "O₂" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

@[expose, reducible] def fig8MsgT : Ty S₂ := .prod lpubT PlainT

@[expose, reducible] def fSortSM : SMSort → Ty S₂
  | .key | .st2 | .rcoins => .unit
  | .st => fig8StT
  | .msg => fig8MsgT ℓ Pt
  | .coins => BV256
  | .ct => fig8CtT

@[expose] def toDenSM : (b : SMSort) → (SmSig ℓ Pt).den b → (fSortSM ℓ Pt b).denote
  | .key, () | .st2, () | .rcoins, () => ()
  | .st, s => fig8StV s
  | .msg, (pub, m) => (lpubV pub, m)
  | .coins, r => r
  | .ct, c => fig8CtV c

@[expose, reducible] def fSortCKA : CKASort → Ty S₂
  | .kc | .ccoins | .kr | .sig | .k => BV256
  | .γ => ckaStT
  | .t | .i => PtT
  | .ss => fsSendStT
  | .rs => fsRecvStT
  | .msg => fig8MsgT ℓ Pt
  | .ct => lctT

@[expose] def toDenCKA : (b : CKASort) → (CkaSig ℓ Pt).den b → (fSortCKA ℓ Pt b).denote
  | .kc, x | .ccoins, x | .kr, x | .sig, x | .k, x => x
  | .γ, γ => ckaStV γ
  | .t, x | .i, x => x
  | .ss, ss => fsSendStV ss
  | .rs, rs => fsRecvStV rs
  | .msg, (pub, m) => (lpubV pub, m)
  | .ct, c => lctV c

@[expose, reducible] def fig8SrcQT : Ty S₂ :=
  .sum (.sum (.sum (.sum
    (.prod .bool (.prod (fig8MsgT ℓ Pt) (.opt BV256)))
    (.prod .bool (.prod (fig8MsgT ℓ Pt) (.prod (fig8MsgT ℓ Pt) (.opt BV256)))))
    (.prod .bool fig8CtT)) (.prod .bool fig8CtT)) .bool

@[expose, reducible] def fig8SrcRT : Ty S₂ :=
  .sum (.sum (.sum (.sum (.opt fig8CtT) (.opt fig8CtT))
    (.opt (smRrT (fig8MsgT ℓ Pt)))) (.opt (smRrT (fig8MsgT ℓ Pt)))) (.opt fig8StT)

@[expose, reducible] def fig8SrcQDFT : Ty S₂ :=
  .sum (fig8SrcQT ℓ Pt) (.prod .bool (.prod fig8CtT fig8CtT))

@[expose, reducible] def fig8SrcRDFT : Ty S₂ :=
  .sum (fig8SrcRT ℓ Pt) (.opt (smRrT (fig8MsgT ℓ Pt)))

@[expose] def fig8SplitIn : Expr O₂ [.unit] (.prod .unit (.prod IdKey IdKey)) :=
  .pair .unit
    (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .A))
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .B)))

theorem fig8SplitIn_eval :
    (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam).eval (.cons () .nil) =
      ((), (idOf .A, idOf .B)) := by
  apply BundlesAdapters.fig8SplitIn_eval

theorem fig8SplitIn_cost : (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam).cost ≤ 200 := by
  apply BundlesAdapters.fig8SplitIn_cost

theorem fig8SplitIn_size : (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam).size ≤ 75 := by
  apply BundlesAdapters.fig8SplitIn_size

@[expose] def fig8AdaptQ : Expr O₂ [(fig8SmCodec ℓ Pt).Q] (fig8SrcQT ℓ Pt) :=
  .caseSum (.var .zero) (.inl (.inl (.inl (.inl (.var .zero)))))
    (.caseSum (.var .zero) (.inl (.inl (.inl (.inr (.var .zero)))))
      (.caseSum (.var .zero) (.inl (.inl (.inr (.var .zero))))
        (.caseSum (.var .zero) (.inl (.inr (.var .zero))) (.inr (.var .zero)))))

theorem fig8AdaptQ_cost : (fig8AdaptQ ℓ Pt C Dh encPt encT lam).cost ≤ 35 := by
  apply BundlesAdapters.fig8AdaptQ_cost

theorem fig8AdaptQ_size : (fig8AdaptQ ℓ Pt C Dh encPt encT lam).size ≤ 45 := by
  apply BundlesAdapters.fig8AdaptQ_size

@[expose] def fig8AdaptR : Expr O₂ [fig8SrcRT ℓ Pt, (fig8SmCodec ℓ Pt).Q] (fig8SmCodec ℓ Pt).R :=
  let r0 {Γ} : Expr O₂ (fig8SrcRT ℓ Pt :: Γ) (fig8SrcRT ℓ Pt) := .var .zero
  let onTr {Γ} : Expr O₂ (fig8SrcRT ℓ Pt :: Γ) (fig8SmCodec ℓ Pt).R :=
    .caseSum r0 (.caseSum (.var .zero) (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.inl (.var .zero)) (.inl .none)) (.inl .none)) (.inl .none))
      (.inl .none)
  let onCh {Γ} : Expr O₂ (fig8SrcRT ℓ Pt :: Γ) (fig8SmCodec ℓ Pt).R :=
    .caseSum r0 (.caseSum (.var .zero) (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.inl .none) (.inl (.var .zero))) (.inl .none)) (.inl .none))
      (.inl .none)
  let onDl {Γ} : Expr O₂ (fig8SrcRT ℓ Pt :: Γ) (fig8SmCodec ℓ Pt).R :=
    .caseSum r0 (.caseSum (.var .zero) (.caseSum (.var .zero) (.inr (.inl .none))
      (.inr (.inl (.var .zero)))) (.inr (.inl .none))) (.inr (.inl .none))
  let onIj {Γ} : Expr O₂ (fig8SrcRT ℓ Pt :: Γ) (fig8SmCodec ℓ Pt).R :=
    .caseSum r0 (.caseSum (.var .zero) (.inr (.inl .none)) (.inr (.inl (.var .zero))))
      (.inr (.inl .none))
  let onCr {Γ} : Expr O₂ (fig8SrcRT ℓ Pt :: Γ) (fig8SmCodec ℓ Pt).R :=
    .caseSum r0 (.inr (.inr .none)) (.inr (.inr (.var .zero)))
  .caseSum (.var (.succ .zero)) (.letE (.var (.succ .zero)) onTr)
    (.caseSum (.var .zero) (.letE (.var (.succ (.succ .zero))) onCh)
      (.caseSum (.var .zero) (.letE (.var (.succ (.succ (.succ .zero)))) onDl)
        (.caseSum (.var .zero) (.letE (.var (.succ (.succ (.succ (.succ .zero))))) onIj)
          (.letE (.var (.succ (.succ (.succ (.succ .zero))))) onCr))))

theorem fig8AdaptR_cost : (fig8AdaptR ℓ Pt C Dh encPt encT lam).cost ≤ 120 := by
  apply BundlesAdapters.fig8AdaptR_cost

theorem fig8AdaptR_size : (fig8AdaptR ℓ Pt C Dh encPt encT lam).size ≤ 150 := by
  apply BundlesAdapters.fig8AdaptR_size

@[expose] def fig8AdaptQDF : Expr O₂ [(fig8SmCodecDF ℓ Pt).Q] (fig8SrcQDFT ℓ Pt) :=
  .caseSum (.var .zero) (.inl (.inl (.inl (.inl (.inl (.var .zero))))))
    (.caseSum (.var .zero) (.inl (.inl (.inl (.inl (.inr (.var .zero))))))
      (.caseSum (.var .zero) (.inl (.inl (.inl (.inr (.var .zero)))))
        (.caseSum (.var .zero) (.inl (.inl (.inr (.var .zero))))
          (.caseSum (.var .zero) (.inl (.inr (.var .zero))) (.inr (.var .zero))))))

theorem fig8AdaptQDF_cost : (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).cost ≤ 45 := by
  apply BundlesAdapters.fig8AdaptQDF_cost

theorem fig8AdaptQDF_size : (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).size ≤ 60 := by
  apply BundlesAdapters.fig8AdaptQDF_size

@[expose] def fig8AdaptRDF :
    Expr O₂ [fig8SrcRDFT ℓ Pt, (fig8SmCodecDF ℓ Pt).Q] (fig8SmCodecDF ℓ Pt).R :=
  let rTop {Γ} : Expr O₂ (fig8SrcRDFT ℓ Pt :: Γ) (fig8SrcRDFT ℓ Pt) := .var .zero
  let onTr {Γ} : Expr O₂ (fig8SrcRDFT ℓ Pt :: Γ) (fig8SmCodecDF ℓ Pt).R :=
    .caseSum rTop (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.inl (.var .zero)) (.inl .none)) (.inl .none)) (.inl .none))
      (.inl .none)) (.inl .none)
  let onCh {Γ} : Expr O₂ (fig8SrcRDFT ℓ Pt :: Γ) (fig8SmCodecDF ℓ Pt).R :=
    .caseSum rTop (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.inl .none) (.inl (.var .zero))) (.inl .none)) (.inl .none))
      (.inl .none)) (.inl .none)
  let onDl {Γ} : Expr O₂ (fig8SrcRDFT ℓ Pt :: Γ) (fig8SmCodecDF ℓ Pt).R :=
    .caseSum rTop (.caseSum (.var .zero) (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.inr (.inl .none)) (.inr (.inl (.var .zero))))
      (.inr (.inl .none))) (.inr (.inl .none))) (.inr (.inl .none))
  let onIj {Γ} : Expr O₂ (fig8SrcRDFT ℓ Pt :: Γ) (fig8SmCodecDF ℓ Pt).R :=
    .caseSum rTop (.caseSum (.var .zero) (.caseSum (.var .zero) (.inr (.inl .none))
      (.inr (.inl (.var .zero)))) (.inr (.inl .none))) (.inr (.inl .none))
  let onCr {Γ} : Expr O₂ (fig8SrcRDFT ℓ Pt :: Γ) (fig8SmCodecDF ℓ Pt).R :=
    .caseSum rTop (.caseSum (.var .zero) (.inr (.inr .none)) (.inr (.inr (.var .zero))))
      (.inr (.inr .none))
  let onDf {Γ} : Expr O₂ (fig8SrcRDFT ℓ Pt :: Γ) (fig8SmCodecDF ℓ Pt).R :=
    .caseSum rTop (.inr (.inl .none)) (.inr (.inl (.var .zero)))
  .caseSum (.var (.succ .zero)) (.letE (.var (.succ .zero)) onTr)
    (.caseSum (.var .zero) (.letE (.var (.succ (.succ .zero))) onCh)
      (.caseSum (.var .zero) (.letE (.var (.succ (.succ (.succ .zero)))) onDl)
        (.caseSum (.var .zero) (.letE (.var (.succ (.succ (.succ (.succ .zero))))) onIj)
          (.caseSum (.var .zero) (.letE (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) onCr)
            (.letE (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) onDf)))))

theorem fig8AdaptRDF_cost : (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).cost ≤ 155 := by
  apply BundlesAdapters.fig8AdaptRDF_cost

theorem fig8AdaptRDF_size : (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).size ≤ 200 := by
  apply BundlesAdapters.fig8AdaptRDF_size

@[expose, reducible] def smToFig8Adapters :
    PureAuxAdapters (fSortSM ℓ Pt) O₂ (SmCd ℓ Pt) (fig8SmCodec ℓ Pt) (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitIn ℓ Pt C Dh encPt encT idOf lam
  adaptAIn := .unit
  adaptQ := fig8AdaptQ ℓ Pt C Dh encPt encT lam
  adaptR := fig8AdaptR ℓ Pt C Dh encPt encT lam
  adaptAOut := .var .zero
  adaptOut := .var .zero

@[expose, reducible] def smDFToFig8Adapters :
    PureAuxAdapters (fSortSM ℓ Pt) O₂ (SmCdDF ℓ Pt) (fig8SmCodecDF ℓ Pt) (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitIn ℓ Pt C Dh encPt encT idOf lam
  adaptAIn := .unit
  adaptQ := fig8AdaptQDF ℓ Pt C Dh encPt encT lam
  adaptR := fig8AdaptRDF ℓ Pt C Dh encPt encT lam
  adaptAOut := .var .zero
  adaptOut := .var .zero

@[expose, reducible] def ckaToFig8Adapters :
    PureAuxAdapters (fSortCKA ℓ Pt) O₂ (CkaCd ℓ Pt) (fig8SmCodec ℓ Pt) (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitIn ℓ Pt C Dh encPt encT idOf lam
  adaptAIn := .unit
  adaptQ := fig8AdaptQ ℓ Pt C Dh encPt encT lam
  adaptR := fig8AdaptR ℓ Pt C Dh encPt encT lam
  adaptAOut := .var .zero
  adaptOut := .var .zero

@[expose, reducible] def ckaDFToFig8Adapters :
    PureAuxAdapters (fSortCKA ℓ Pt) O₂ (CkaCdDF ℓ Pt) (fig8SmCodecDF ℓ Pt) (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitIn ℓ Pt C Dh encPt encT idOf lam
  adaptAIn := .unit
  adaptQ := fig8AdaptQDF ℓ Pt C Dh encPt encT lam
  adaptR := fig8AdaptRDF ℓ Pt C Dh encPt encT lam
  adaptAOut := .var .zero
  adaptOut := .var .zero

theorem fig8AdaptQ_eval_sm (t : (SmSpec ℓ Pt).Domain) :
    (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmCd ℓ Pt).Q ((SmCd ℓ Pt).qenc t) := by
  apply BundlesAdapters.fig8AdaptQ_eval_sm

theorem fig8AdaptR_eval_sm (t : (SmSpec ℓ Pt).Domain) (r₁ : (SmCd ℓ Pt).R.denote) :
    (fig8SmCodec ℓ Pt).rdec t ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmCd ℓ Pt).R r₁)
          (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) = (SmCd ℓ Pt).rdec t r₁ := by
  apply BundlesAdapters.fig8AdaptR_eval_sm

theorem fig8AdaptQDF_eval_sm (t : (SmSpecDF ℓ Pt).Domain) :
    (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmCdDF ℓ Pt).Q ((SmCdDF ℓ Pt).qenc t) := by
  apply BundlesAdapters.fig8AdaptQDF_eval_sm

theorem fig8AdaptRDF_eval_sm (t : (SmSpecDF ℓ Pt).Domain) (r₁ : (SmCdDF ℓ Pt).R.denote) :
    (fig8SmCodecDF ℓ Pt).rdec t ((fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmCdDF ℓ Pt).R r₁)
          (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))) = (SmCdDF ℓ Pt).rdec t r₁ := by
  apply BundlesAdapters.fig8AdaptRDF_eval_sm

theorem fig8AdaptQ_eval_cka (t : (SmSpec ℓ Pt).Domain) :
    (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) (CkaCd ℓ Pt).Q ((CkaCd ℓ Pt).qenc t) := by
  apply BundlesAdapters.fig8AdaptQ_eval_cka

theorem fig8AdaptR_eval_cka (t : (SmSpec ℓ Pt).Domain) (r₁ : (CkaCd ℓ Pt).R.denote) :
    (fig8SmCodec ℓ Pt).rdec t ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) (CkaCd ℓ Pt).R r₁)
          (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) = (CkaCd ℓ Pt).rdec t r₁ := by
  apply BundlesAdapters.fig8AdaptR_eval_cka

theorem fig8AdaptQDF_eval_cka (t : (SmSpecDF ℓ Pt).Domain) :
    (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) (CkaCdDF ℓ Pt).Q ((CkaCdDF ℓ Pt).qenc t) := by
  apply BundlesAdapters.fig8AdaptQDF_eval_cka

theorem fig8AdaptRDF_eval_cka (t : (SmSpecDF ℓ Pt).Domain) (r₁ : (CkaCdDF ℓ Pt).R.denote) :
    (fig8SmCodecDF ℓ Pt).rdec t ((fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) (CkaCdDF ℓ Pt).R r₁)
          (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))) = (CkaCdDF ℓ Pt).rdec t r₁ := by
  apply BundlesAdapters.fig8AdaptRDF_eval_cka

end SortAndAdapters

section Bundles

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "S₂" => atomicSig ℓ Pt
local notation "O₂" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

@[expose, reducible] def sampBV256Atomic : ProbComp (BitVec 256) :=
  ($ᵗ (BitVec 256) : ProbComp (BitVec 256))

@[expose, reducible] def fig8SmOpsShallow : Ops (SmSig ℓ Pt) :=
  smOps (Key := Unit) (St := Fig8St Pt) (St₂ := Unit) (Msg := FMsg ℓ) (Coins := BitVec 256)
    (RCoins := Unit) (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
    (receive := fun _ _ _ => none) (eqMsg := @BEq.beq (FMsg ℓ) instBEqOfDecidableEq)
    (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq) (blank := lBlank ℓ)
    (injOK := fun _ => true) (stOK := fun _ _ => true) (φ := fun _ => none)

@[expose] def smOpMacro :
    (o : SMOp) → Expr O₂ [mapTy (fSortSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o), .prod IdKey IdKey]
      (mapTy (fSortSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).cod o))
  | .init | .send | .receive _ | .relabelSt => .none
  | .eqMsg => eqMExpr ℓ Pt C Dh encPt encT lam
  | .eqCt => smEqCtExpr ℓ Pt C Dh encPt encT lam
  | .blank => smBlankExpr ℓ Pt C Dh encPt encT lam
  | .injOK | .stOK => .bool true

@[expose] def smSampMacro :
    (s : SMSamp) → Comp O₂ (fig8SmIface ℓ Pt)
      [mapTy (fSortSM ℓ Pt) ((SmIf ℓ Pt).smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortSM ℓ Pt) ((SmIf ℓ Pt).smp.sTy s))
  | .bit => Comp.sample (O := O₂) (I := fig8SmIface ℓ Pt) UniformSamplerTag.bool .unit
  | .key | .coins | .rcoins => .ret .none

@[expose] def smDFSampMacro :
    (s : SMSamp) → Comp O₂ (fig8SmIfaceDF ℓ Pt)
      [mapTy (fSortSM ℓ Pt) ((SmIfDF ℓ Pt).smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortSM ℓ Pt) ((SmIfDF ℓ Pt).smp.sTy s))
  | .bit => Comp.sample (O := O₂) (I := fig8SmIfaceDF ℓ Pt) UniformSamplerTag.bool .unit
  | .key | .coins | .rcoins => .ret .none

@[expose, reducible] def smPureAuxBundle :
    PureAuxBundle (SmSig ℓ Pt) S₂ (fig8SmOpsShallow ℓ Pt) O₂ (SmIf ℓ Pt) (fig8SmIface ℓ Pt)
      (.prod IdKey IdKey) where
  fSort := fSortSM ℓ Pt
  opMacro := smOpMacro ℓ Pt C Dh encPt encT lam
  sampMacro := smSampMacro ℓ Pt C Dh encPt encT lam
  queryMacro
    | .tr => Comp.query (O := O₂) (I := fig8SmIface ℓ Pt) ReductionDsl.SMTag.tr (.var .zero)
    | .ch => Comp.query (O := O₂) (I := fig8SmIface ℓ Pt) ReductionDsl.SMTag.ch (.var .zero)
    | .dl => Comp.query (O := O₂) (I := fig8SmIface ℓ Pt) ReductionDsl.SMTag.dl (.var .zero)
    | .ij => Comp.query (O := O₂) (I := fig8SmIface ℓ Pt) ReductionDsl.SMTag.ij (.var .zero)
    | .cr => Comp.query (O := O₂) (I := fig8SmIface ℓ Pt) ReductionDsl.SMTag.cr (.var .zero)

@[expose, reducible] def smDFPureAuxBundle :
    PureAuxBundle (SmSig ℓ Pt) S₂ (fig8SmOpsShallow ℓ Pt) O₂ (SmIfDF ℓ Pt) (fig8SmIfaceDF ℓ Pt)
      (.prod IdKey IdKey) where
  fSort := fSortSM ℓ Pt
  opMacro := smOpMacro ℓ Pt C Dh encPt encT lam
  sampMacro := smDFSampMacro ℓ Pt C Dh encPt encT lam
  queryMacro
    | .tr => Comp.query (O := O₂) (I := fig8SmIfaceDF ℓ Pt) ReductionDsl.SMTagDF.tr (.var .zero)
    | .ch => Comp.query (O := O₂) (I := fig8SmIfaceDF ℓ Pt) ReductionDsl.SMTagDF.ch (.var .zero)
    | .dl => Comp.query (O := O₂) (I := fig8SmIfaceDF ℓ Pt) ReductionDsl.SMTagDF.dl (.var .zero)
    | .ij => Comp.query (O := O₂) (I := fig8SmIfaceDF ℓ Pt) ReductionDsl.SMTagDF.ij (.var .zero)
    | .cr => Comp.query (O := O₂) (I := fig8SmIfaceDF ℓ Pt) ReductionDsl.SMTagDF.cr (.var .zero)
    | .df => Comp.query (O := O₂) (I := fig8SmIfaceDF ℓ Pt) ReductionDsl.SMTagDF.df (.var .zero)

@[expose, reducible] def fig8CkaOpsShallow (B0 : ℕ) : Ops (CkaSig ℓ Pt) :=
  ckaSchemeOps (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam

@[expose] def ckaOpMacro (B0 : ℕ) :
    (o : CKAOp) → Expr O₂
      [mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o),
       .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o))
  | .ckaInitA => ckaInitAExpr ℓ Pt C Dh encPt encT lam
  | .ckaInitB => ckaInitBExpr ℓ Pt C Dh encPt encT lam
  | .ckaSend => ckaSendExpr ℓ Pt C Dh encPt encT lam
  | .ckaReceive => ckaRecvExpr ℓ Pt C Dh encPt encT lam
  | .prngInit => prngInitExpr ℓ Pt C Dh encPt encT lam
  | .prngUp => prngUpExpr ℓ Pt C Dh encPt encT lam
  | .fsInitSender => fsInitSendExpr ℓ Pt C Dh encPt encT lam
  | .fsInitReceiver => fsInitRecvExpr ℓ Pt C Dh encPt encT lam
  | .fsSend => fsSendExpr ℓ Pt C Dh encPt encT lam
  | .fsReceive B => fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B
  | .eqT | .eqI => eqPtExpr ℓ Pt C Dh encPt encT lam
  | .eqM => eqMExpr ℓ Pt C Dh encPt encT lam
  | .eqE => eqEExpr ℓ Pt C Dh encPt encT lam
  | .lamI => lamIExpr ℓ Pt C Dh encPt encT lam
  | .defaultE => defaultEExpr ℓ Pt C Dh encPt encT lam

@[expose] def ckaSampMacro (sampBV : ProbComp (BitVec 256)) :
    (s : CKASamp) → Comp O₂ (ckaTargetIface ℓ Pt)
      [mapTy (fSortCKA ℓ Pt) ((CkaSmp ℓ Pt sampBV).sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) ((CkaSmp ℓ Pt sampBV).sTy s))
  | .bit => Comp.sample (O := O₂) (I := ckaTargetIface ℓ Pt) UniformSamplerTag.bool .unit
  | .kr | .kc | .ccoins | .k =>
      Comp.sample (O := O₂) (I := ckaTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit
  | .i =>
      Comp.sample (O := O₂) (I := ckaTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.pt) .unit

@[expose] def prngSampMacro (sampBV : ProbComp (BitVec 256)) :
    (s : CKASamp) → Comp O₂ (prngTargetIface ℓ Pt)
      [mapTy (fSortCKA ℓ Pt) ((CkaSmp ℓ Pt sampBV).sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) ((CkaSmp ℓ Pt sampBV).sTy s))
  | .bit => Comp.sample (O := O₂) (I := prngTargetIface ℓ Pt) UniformSamplerTag.bool .unit
  | .kr | .kc | .ccoins | .k =>
      Comp.sample (O := O₂) (I := prngTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit
  | .i =>
      Comp.sample (O := O₂) (I := prngTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.pt) .unit

@[expose] def fsSampMacro (sampBV : ProbComp (BitVec 256)) :
    (s : CKASamp) → Comp O₂ (fsaeadHeaderIface ℓ Pt)
      [mapTy (fSortCKA ℓ Pt) ((CkaSmp ℓ Pt sampBV).sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) ((CkaSmp ℓ Pt sampBV).sTy s))
  | .bit => Comp.sample (O := O₂) (I := fsaeadHeaderIface ℓ Pt) UniformSamplerTag.bool .unit
  | .kr | .kc | .ccoins | .k =>
      Comp.sample (O := O₂) (I := fsaeadHeaderIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit
  | .i =>
      Comp.sample (O := O₂) (I := fsaeadHeaderIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.pt) .unit

@[expose, reducible] def ckaPureAuxBundle (B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    PureAuxBundle (CkaSig ℓ Pt) S₂ (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂
      (CkaIf ℓ Pt sampBV) (ckaTargetIface ℓ Pt) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := ckaSampMacro ℓ Pt C Dh encPt encT lam sampBV
  queryMacro
    | .send => Comp.query (O := O₂) (I := ckaTargetIface ℓ Pt) ReductionDsl.CKATag.send (.var .zero)
    | .sendBad => Comp.query (O := O₂) (I := ckaTargetIface ℓ Pt) ReductionDsl.CKATag.sendBad (.var .zero)
    | .chall => Comp.query (O := O₂) (I := ckaTargetIface ℓ Pt) ReductionDsl.CKATag.chall (.var .zero)
    | .receive => Comp.query (O := O₂) (I := ckaTargetIface ℓ Pt) ReductionDsl.CKATag.receive (.var .zero)
    | .corr => Comp.query (O := O₂) (I := ckaTargetIface ℓ Pt) ReductionDsl.CKATag.corr (.var .zero)

@[expose, reducible] def prngPureAuxBundle (B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    PureAuxBundle (PrngSig ℓ Pt) S₂ (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂
      (PrngIf ℓ Pt sampBV) (prngTargetIface ℓ Pt) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := prngSampMacro ℓ Pt C Dh encPt encT lam sampBV
  queryMacro
    | .process => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.process (.var .zero)
    | .challPrng => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.challPrng (.var .zero)
    | .challPrf => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.challPrf (.var .zero)
    | .corr => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.corr (.var .zero)

@[expose, reducible] def fsPureAuxBundle (B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    PureAuxBundle (PrngSig ℓ Pt) S₂ (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂
      (FsIf ℓ Pt sampBV) (fsaeadHeaderIface ℓ Pt) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := fsSampMacro ℓ Pt C Dh encPt encT lam sampBV
  queryMacro
    | .tr => Comp.query (O := O₂) (I := fsaeadHeaderIface ℓ Pt) ReductionDsl.FSAEADTag.tr (.var .zero)
    | .ch => Comp.query (O := O₂) (I := fsaeadHeaderIface ℓ Pt) ReductionDsl.FSAEADTag.ch (.var .zero)
    | .cs => Comp.query (O := O₂) (I := fsaeadHeaderIface ℓ Pt) ReductionDsl.FSAEADTag.cs (.var .zero)
    | .cr => Comp.query (O := O₂) (I := fsaeadHeaderIface ℓ Pt) ReductionDsl.FSAEADTag.cr (.var .zero)
    | .dl => Comp.query (O := O₂) (I := fsaeadHeaderIface ℓ Pt) ReductionDsl.FSAEADTag.dl (.var .zero)
    | .ij => Comp.query (O := O₂) (I := fsaeadHeaderIface ℓ Pt) ReductionDsl.FSAEADTag.ij (.var .zero)

theorem sampBV256Atomic_evalDistEq :
    sampBV256Atomic =ᵈ ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) := by
  apply BundlesCompilers.sampBV256Atomic_evalDistEq

omit [SampleableType Pt] in
theorem smOpMacro_eval (o : SMOp) (z : ((fig8SmOpsShallow ℓ Pt).dom o).denote) :
    (smOpMacro ℓ Pt C Dh encPt encT lam o).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).cod o)
        ((fig8SmOpsShallow ℓ Pt).eval o z) := by
  apply BundlesCompilers.smOpMacro_eval

theorem smPureAuxBundle_samp_eval (s : SMSamp) (z : ((SmIf ℓ Pt).smp.sDom s).denote) :
    ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro s).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIf ℓ Pt).smp.sDom s) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIf ℓ Pt).smp.sTy s) <$>
        (SmIf ℓ Pt).liftP ((SmIf ℓ Pt).smp.samp s z) := by
  apply BundlesCompilers.smPureAuxBundle_samp_eval

theorem smDFPureAuxBundle_samp_eval (s : SMSamp) (z : ((SmIfDF ℓ Pt).smp.sDom s).denote) :
    ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro s).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfDF ℓ Pt).smp.sDom s) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfDF ℓ Pt).smp.sTy s) <$>
        (SmIfDF ℓ Pt).liftP ((SmIfDF ℓ Pt).smp.samp s z) := by
  apply BundlesCompilers.smDFPureAuxBundle_samp_eval

theorem smPureAuxBundle_query_eval (g : (SmIf ℓ Pt).Tag) (z : ((SmIf ℓ Pt).dom g).denote) :
    ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro g).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIf ℓ Pt).dom g) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIf ℓ Pt).cod g) <$>
        ((SmIf ℓ Pt).dec g z <$> (liftM (OracleSpec.query (spec := unifSpec + SmSpec ℓ Pt)
          ((SmIf ℓ Pt).enc g z)) : OracleComp (unifSpec + SmSpec ℓ Pt) _)) := by
  apply BundlesCompilers.smPureAuxBundle_query_eval

theorem smDFPureAuxBundle_query_eval (g : (SmIfDF ℓ Pt).Tag) (z : ((SmIfDF ℓ Pt).dom g).denote) :
    ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro g).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfDF ℓ Pt).dom g) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfDF ℓ Pt).cod g) <$>
        ((SmIfDF ℓ Pt).dec g z <$> (liftM (OracleSpec.query (spec := unifSpec + SmSpecDF ℓ Pt)
          ((SmIfDF ℓ Pt).enc g z)) : OracleComp (unifSpec + SmSpecDF ℓ Pt) _)) := by
  apply BundlesCompilers.smDFPureAuxBundle_query_eval

omit [SampleableType Pt] in
theorem ckaOpMacro_eval (B0 : ℕ) (o : CKAOp)
    (z : ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o).denote) :
    (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt)
        ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt)
        ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o)
        ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).eval o z) := by
  apply BundlesCompilers.ckaOpMacro_eval

theorem ckaPureAuxBundle_samp_eval_atomic (B0 : ℕ) (s : CKASamp)
    (z : ((CkaIf ℓ Pt sampBV256Atomic).smp.sDom s).denote) :
    ((ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic).sampMacro s).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((CkaIf ℓ Pt sampBV256Atomic).smp.sTy s) <$>
        (CkaIf ℓ Pt sampBV256Atomic).liftP ((CkaIf ℓ Pt sampBV256Atomic).smp.samp s z) := by
  apply BundlesCompilers.ckaPureAuxBundle_samp_eval_atomic

theorem ckaPureAuxBundle_samp_coinSimEquiv (B0 : ℕ) (s : CKASamp)
    (z : ((CkaIf ℓ Pt ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      (((ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((CkaIf ℓ Pt ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (CkaIf ℓ Pt ($ᵗ (BitVec 256))).liftP ((CkaIf ℓ Pt ($ᵗ (BitVec 256))).smp.samp s z)) := by
  apply BundlesCompilers.ckaPureAuxBundle_samp_coinSimEquiv

theorem prngPureAuxBundle_samp_eval_atomic (B0 : ℕ) (s : CKASamp)
    (z : ((PrngIf ℓ Pt sampBV256Atomic).smp.sDom s).denote) :
    ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic).sampMacro s).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((PrngIf ℓ Pt sampBV256Atomic).smp.sTy s) <$>
        (PrngIf ℓ Pt sampBV256Atomic).liftP ((PrngIf ℓ Pt sampBV256Atomic).smp.samp s z) := by
  apply BundlesCompilers.prngPureAuxBundle_samp_eval_atomic

theorem prngPureAuxBundle_samp_coinSimEquiv (B0 : ℕ) (s : CKASamp)
    (z : ((PrngIf ℓ Pt ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    CoinSimEquiv (prngTargetIface ℓ Pt).fwdU
      (((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((PrngIf ℓ Pt ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (PrngIf ℓ Pt ($ᵗ (BitVec 256))).liftP ((PrngIf ℓ Pt ($ᵗ (BitVec 256))).smp.samp s z)) := by
  apply BundlesCompilers.prngPureAuxBundle_samp_coinSimEquiv

theorem fsPureAuxBundle_samp_eval_atomic (B0 : ℕ) (s : CKASamp)
    (z : ((FsIf ℓ Pt sampBV256Atomic).smp.sDom s).denote) :
    ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic).sampMacro s).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((FsIf ℓ Pt sampBV256Atomic).smp.sTy s) <$>
        (FsIf ℓ Pt sampBV256Atomic).liftP ((FsIf ℓ Pt sampBV256Atomic).smp.samp s z) := by
  apply BundlesCompilers.fsPureAuxBundle_samp_eval_atomic

theorem fsPureAuxBundle_samp_coinSimEquiv (B0 : ℕ) (s : CKASamp)
    (z : ((FsIf ℓ Pt ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    CoinSimEquiv (fsaeadHeaderIface ℓ Pt).fwdU
      (((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((FsIf ℓ Pt ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (FsIf ℓ Pt ($ᵗ (BitVec 256))).liftP ((FsIf ℓ Pt ($ᵗ (BitVec 256))).smp.samp s z)) := by
  apply BundlesCompilers.fsPureAuxBundle_samp_coinSimEquiv

theorem ckaPureAuxBundle_query_eval (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (CkaIf ℓ Pt sampBV).Tag) (z : ((CkaIf ℓ Pt sampBV).dom g).denote) :
    ((ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((CkaIf ℓ Pt sampBV).dec g z <$> (liftM (OracleSpec.query
          (spec := unifSpec + CryptoGames.CKA.spec (FDDH Pt) (BitVec 256) Pt Pt)
          ((CkaIf ℓ Pt sampBV).enc g z)) :
          OracleComp (unifSpec + CryptoGames.CKA.spec (FDDH Pt) (BitVec 256) Pt Pt) _)) := by
  apply BundlesCompilers.ckaPureAuxBundle_query_eval

theorem prngPureAuxBundle_query_eval (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (PrngIf ℓ Pt sampBV).Tag) (z : ((PrngIf ℓ Pt sampBV).dom g).denote) :
    ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((PrngIf ℓ Pt sampBV).dec g z <$> (liftM (OracleSpec.query
          (spec := unifSpec + CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256))
          ((PrngIf ℓ Pt sampBV).enc g z)) :
          OracleComp (unifSpec + CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256)) _)) := by
  apply BundlesCompilers.prngPureAuxBundle_query_eval

theorem fsPureAuxBundle_query_eval (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (FsIf ℓ Pt sampBV).Tag) (z : ((FsIf ℓ Pt sampBV).dom g).denote) :
    ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((FsIf ℓ Pt sampBV).dec g z <$> (liftM (OracleSpec.query
          (spec := unifSpec + CryptoGames.FSAEAD.spec FSS FRS
            (CryptoGames.SM.Construction.Header Pt) (FMsg ℓ) FCt)
          ((FsIf ℓ Pt sampBV).enc g z)) :
          OracleComp (unifSpec + CryptoGames.FSAEAD.spec FSS FRS
            (CryptoGames.SM.Construction.Header Pt) (FMsg ℓ) FCt) _)) := by
  apply BundlesCompilers.fsPureAuxBundle_query_eval

@[expose] def compileSmAtomic
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt) (SmIf ℓ Pt) (SmSpec ℓ Pt) (SmCd ℓ Pt)
      .unit .unit .bool .bool) :
    CostedReduction O₂ (fig8SmIface ℓ Pt) (SmSpec ℓ Pt) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileSmDFAtomic
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt) (SmIfDF ℓ Pt) (SmSpecDF ℓ Pt) (SmCdDF ℓ Pt)
      .unit .unit .bool .bool) :
    CostedReduction O₂ (fig8SmIfaceDF ℓ Pt) (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileCkaAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CkaIf ℓ Pt ($ᵗ (BitVec 256))) (SmSpec ℓ Pt) (CkaCd ℓ Pt) .unit .unit .bool .bool) :
    CostedReduction O₂ (ckaTargetIface ℓ Pt) (SmSpec ℓ Pt) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileCkaDFAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CkaIf ℓ Pt ($ᵗ (BitVec 256))) (SmSpecDF ℓ Pt) (CkaCdDF ℓ Pt) .unit .unit .bool .bool) :
    CostedReduction O₂ (ckaTargetIface ℓ Pt) (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compilePrngAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (PrngIf ℓ Pt ($ᵗ (BitVec 256))) (SmSpec ℓ Pt) (PrngCd ℓ Pt) .unit .unit .bool .bool) :
    CostedReduction O₂ (prngTargetIface ℓ Pt) (SmSpec ℓ Pt) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compilePrngDFAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (PrngIf ℓ Pt ($ᵗ (BitVec 256))) (SmSpecDF ℓ Pt) (PrngCdDF ℓ Pt) .unit .unit .bool .bool) :
    CostedReduction O₂ (prngTargetIface ℓ Pt) (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileFsAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FsIf ℓ Pt ($ᵗ (BitVec 256))) (SmSpec ℓ Pt) (PrngCd ℓ Pt) .unit .unit .bool .bool) :
    CostedReduction O₂ (fsaeadHeaderIface ℓ Pt) (SmSpec ℓ Pt) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileFsDFAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FsIf ℓ Pt ($ᵗ (BitVec 256))) (SmSpecDF ℓ Pt) (PrngCdDF ℓ Pt) .unit .unit .bool .bool) :
    CostedReduction O₂ (fsaeadHeaderIface ℓ Pt) (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

end Bundles

section ConcreteInstances

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local instance : Inhabited Pt := ⟨0⟩

/-- Concrete atomic `Fig8CostedReds` bundle over `ReductionDsl.atomicFig8Ops`. -/
@[expose] def fig8RedsInst (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) :
    Fig8CostedReds Dh encPt C codec ℓ encT idOf lam :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  { challSim :=
      compileSmAtomic ℓ Pt C Dh encPt encT idOf lam (CryptoGames.SM.challSimProg q (2 + 1) qep)
    privRedB := fun i =>
      compileSmAtomic ℓ Pt C Dh encPt encT idOf lam (CryptoGames.SM.privRedBProg q (2 + 1) qep i)
    redCKAAuth := fun tL =>
      compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0
        (CryptoGames.SM.Construction.redCKAAuthBucketProg (q + 1) B0 1 qep maxForwardJumps tL)
    redPRNGAuth := fun tL t =>
      compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg
          (q + 1) B0 1 qep maxForwardJumps tL t)
    redFSAuth := fun stage la j tL t =>
      let _ : Inhabited Pt := ⟨0⟩
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiAtomic
        ℓ Pt C Dh encPt encT idOf lam stage la
        ((q + 1) * (t - CryptoGames.SM.Construction.healEpoch tL) + j) qep (min (2 * q) (q + 2)) B0
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
          (q + 1) B0 1 qep maxForwardJumps (decide (j = 0)) la tL
          (decide (CryptoGames.Party.senderOf t == .A)))
    redCKAPriv := fun tL i =>
      compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0
        (CryptoGames.SM.Construction.redCKAPrivProg (q + 1) B0 1 qep maxForwardJumps tL i)
    redCKAPrivU := fun tL i =>
      compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0
        (CryptoGames.SM.Construction.redCKAPrivUProg (q + 1) B0 1 qep maxForwardJumps tL i)
    redPRNGPriv := fun tL i =>
      compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0
        (CryptoGames.SM.Construction.redPRNGPrivProg (q + 1) B0 1 qep maxForwardJumps tL i)
    redFSPriv := fun i =>
      compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0
        (CryptoGames.SM.Construction.redFSPrivUniProg (q + 1) B0 1 qep maxForwardJumps i)
    redFSPrivCoin := fun i =>
      compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0
        (CryptoGames.SM.Construction.redFSPrivUniCoinProg (q + 1) B0 1 qep maxForwardJumps i) }

@[expose] def challSimDFAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIfaceDF ℓ Pt)
      (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam (CryptoGames.SM.challSimDFProg q (2 + 1) qep)

@[expose] def redCKAAuthDFAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redCKAAuthDFProg (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redPRNGAuthDFAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redPRNGAuthDFProg (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redFSAuthDFAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      (SmSpecDF ℓ Pt) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redFSAuthDFProg (q + 1) B0 1 qep maxForwardJumps j tL t)

end ConcreteInstances

section QuerySubsumesLiftP

theorem querySubsumes_liftP_of_support_subset {κ : Type} {G : OracleSpec.{0, 0} κ} {S₁' S₂' : Sig}
    (I₂ : Iface S₂' (unifSpec + G)) (I₁ : Iface S₁' (unifSpec + G))
    (hFwd₂ : ∀ n, I₂.fwdU n = liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)))
    (hFwd₁ : ∀ n, I₁.fwdU n = liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)))
    {β : Type} {p₁ p₂ : ProbComp β} (hsup : ∀ x ∈ support p₁, x ∈ support p₂) :
    QuerySubsumes (I₂.liftP p₁) ((fun x => x) <$> I₁.liftP p₂) :=
  BundlesAuxSize.querySubsumes_liftP_of_support_subset I₂ I₁ hFwd₂ hFwd₁ hsup

theorem fsPureAuxBundle_samp_querySubsumes (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (s : CKASamp)
    (z : ((FsIf ℓ Pt ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    QuerySubsumes
      (((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((FsIf ℓ Pt ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (FsIf ℓ Pt ($ᵗ (BitVec 256))).liftP ((FsIf ℓ Pt ($ᵗ (BitVec 256))).smp.samp s z)) := by
  apply BundlesAuxSize.fsPureAuxBundle_samp_querySubsumes

end QuerySubsumesLiftP

section PureAuxSize

@[simp] theorem callPureMacroAux_size {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (Γ : List (Ty S₁)) {O₂ : Ops S₂} {a b : Ty S₂} (e : Expr O₂ [a, auxT] b) :
    (callPureMacroAux f auxT Γ e).size = e.size := by
  apply BundlesAuxSize.callPureMacroAux_size

@[simp] theorem callAdaptR_size {S₂ : Sig} {O₂ : Ops S₂} {r₁T q₂T r₂T a b c d e : Ty S₂}
    (adR : Expr O₂ [r₁T, q₂T] r₂T) :
    (callAdaptR (a := a) (b := b) (c := c) (d := d) (e := e) adR).size = adR.size := by
  apply BundlesAuxSize.callAdaptR_size

@[expose] def exprSizeW {S : Sig} {O : Ops S} (opS : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 1
  | _, _, .nat n => bits n
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .tget a b | _, _, .letE a b => exprSizeW opS a + exprSizeW opS b + 1
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => exprSizeW opS a + bits k + 1
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprSizeW opS a + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    exprSizeW opS c + exprSizeW opS a + exprSizeW opS b + 1
  | _, _, .op o a => exprSizeW opS a + opS o
  | _, _, .appendL K a b => exprSizeW opS a + exprSizeW opS b + bits K + 1
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    exprSizeW opS l + exprSizeW opS p + bits K + 1
  | _, _, .foldrB K l z f =>
    exprSizeW opS l + exprSizeW opS z + exprSizeW opS f + bits K + 1

/-- Weighted AST node/bit size of `Comp O I Γ t` with custom op, sampler, and query size weights. -/
@[expose] def compSizeW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opS : O.Op → ℕ) (sS : I.smp.Samp → ℕ) (qS : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprSizeW opS e + 1
  | _, _, .bind c k => compSizeW opS sS qS c + compSizeW opS sS qS k + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprSizeW opS b + compSizeW opS sS qS c + compSizeW opS sS qS d + 1
  | _, _, .sample s e => exprSizeW opS e + sS s
  | _, _, .query g e => exprSizeW opS e + qS g
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body =>
    exprSizeW opS e + compSizeW opS sS qS body + bits n + 1
  | _, _, .consumeFirstM K l p mk =>
    exprSizeW opS l + compSizeW opS sS qS p + exprSizeW opS mk + bits K + 1
  | _, _, .foldM K l z f =>
    exprSizeW opS l + exprSizeW opS z + compSizeW opS sS qS f + bits K + 1

private theorem exprSizeW_eq_aux {S : Sig} {O : Ops S} (opS : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprSizeW opS e = BundlesAuxSize.exprSizeW opS e := by
  induction e <;> simp only [exprSizeW, BundlesAuxSize.exprSizeW, *]

private theorem compSizeW_eq_aux {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opS : O.Op → ℕ) (sS : I.smp.Samp → ℕ) (qS : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSizeW opS sS qS c = BundlesAuxSize.compSizeW opS sS qS c := by
  induction c <;> simp only [compSizeW, BundlesAuxSize.compSizeW, exprSizeW_eq_aux, *]

@[simp] theorem exprSizeW_renameM {S : Sig} {O : Ops S} (opS : O.Op → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
    {t : Ty S} (e : Expr O Γ t) :
    exprSizeW opS (Expr.renameM ξ e) = exprSizeW opS e := by
  simp only [exprSizeW_eq_aux]; exact BundlesAuxSize.exprSizeW_renameM opS ξ e

@[simp] theorem compSizeW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opS : O.Op → ℕ) (sS : I.smp.Samp → ℕ) (qS : I.Tag → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) :
    compSizeW opS sS qS (Comp.renameM ξ c) = compSizeW opS sS qS c := by
  simp only [compSizeW_eq_aux]; exact BundlesAuxSize.compSizeW_renameM opS sS qS ξ c

theorem compilePureAuxExpr_size_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opS : O₁.Op → ℕ)
    (hOp : ∀ o, (M.opMacro o).size + 1 ≤ opS o) {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    (compilePureAuxExpr M e).size ≤ exprSizeW opS e := by
  simp only [exprSizeW_eq_aux]; exact BundlesAuxSize.compilePureAuxExpr_size_le M opS hOp e

theorem compilePureAuxComp_size_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opS : O₁.Op → ℕ)
    (sS : I₁.smp.Samp → ℕ) (qS : I₁.Tag → ℕ) (hOp : ∀ o, (M.opMacro o).size + 1 ≤ opS o)
    (hSamp : ∀ s, (M.sampMacro s).size + 2 ≤ sS s) (hQuery : ∀ g, (M.queryMacro g).size + 2 ≤ qS g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    (compilePureAuxComp M c).size ≤ compSizeW opS sS qS c := by
  simp only [compSizeW_eq_aux]
  exact BundlesAuxSize.compilePureAuxComp_size_le M opS sS qS hOp hSamp hQuery c

theorem compilePureAuxRed_size_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {C₁ : ReductionDsl.GameCodec S₁ G} {C₂ : ReductionDsl.GameCodec S₂ G} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁) (opS : O₁.Op → ℕ)
    (sS : I₁.smp.Samp → ℕ) (qS : I₁.Tag → ℕ) (hOp : ∀ o, (M.opMacro o).size + 1 ≤ opS o)
    (hSamp : ∀ s, (M.sampMacro s).size + 2 ≤ sS s) (hQuery : ∀ g, (M.queryMacro g).size + 2 ≤ qS g) :
    (compilePureAuxRed M A R).size ≤
      compSizeW opS sS qS R.init + compSizeW opS sS qS R.handle + compSizeW opS sS qS R.finish +
        A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
        A.adaptAOut.size + A.adaptOut.size + 74 := by
  simp only [compSizeW_eq_aux]
  exact BundlesAuxSize.compilePureAuxRed_size_le M A R opS sS qS hOp hSamp hQuery

@[expose] def smOpS : SMOp → ℕ := fun _ => 125
@[expose] def smSampS : SMSamp → ℕ := fun _ => 10
@[expose] def smQueryS {Tag : Type} : Tag → ℕ := fun _ => 10

@[expose] def ckaOpS (B0 : ℕ) : CKAOp → ℕ
  | .fsReceive B => 3 * bits B0 + 2 * bits B + 1205
  | _ => 305

@[expose] def ckaSampS : CKASamp → ℕ := fun _ => 10
@[expose] def ckaQueryS {Tag : Type} : Tag → ℕ := fun _ => 10

theorem smOpMacro_size_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (lam : Pt) (o : SMOp) :
    (smOpMacro ℓ Pt C Dh encPt encT lam o).size + 1 ≤ smOpS o := by
  apply BundlesAuxSize.smOpMacro_size_le

theorem ckaOpMacro_size_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (o : CKAOp) :
    (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o).size + 1 ≤ ckaOpS B0 o := by
  apply BundlesAuxSize.ckaOpMacro_size_le

end PureAuxSize

end Computational.Proofs.SessionCostedFig8.Bundles
