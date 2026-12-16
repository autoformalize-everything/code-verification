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
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.QuerySubsumes -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalBound -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.StatementComposed -- proof-setup: allow-public-import

public import Computational.Proofs.SessionCostedFig8.BundlesAdapters -- proof-setup: allow-public-import

/-!
# Single-Session Atomic `PureAuxBundle` Compilers for Figure 8 (`SM`) Reductions
-/

namespace Computational.Proofs.SessionCostedFig8.BundlesCompilers

public section

set_option autoImplicit false
set_option linter.dupNamespace false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Env Expr Comp CostedReduction
  UniformSamplerTag AtomicUnifBase atomicSig atomicFig8Ops IdKey lpubV
  fig8SmIface fig8SmIfaceDF fig8SmCodec fig8SmCodecDF
  ckaTargetIface prngTargetIface fsaeadHeaderIface)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal guardRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (CoinSimEquiv PureAuxBundle
  coinSimEquiv_liftP compilePureAuxRed)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB
  boolToParty_eq_partyDec lpubOfV_lpubV lctOfV_lctV fig8CtOfV_fig8CtV
  eqPtExpr eqPtExpr_eval eqMExpr eqMExpr_eval eqEExpr eqEExpr_eval
  defaultEExpr defaultEExpr_eval lamIExpr lamIExpr_eval
  smEqCtExpr smEqCtExpr_eval smBlankExpr smBlankExpr_eval
  ckaInitAExpr ckaInitAExpr_eval ckaInitBExpr ckaInitBExpr_eval
  ckaSendExpr ckaSendExpr_eval ckaRecvExpr ckaRecvExpr_eval
  prngInitExpr prngInitExpr_eval prngUpExpr prngUpExpr_eval
  fsInitSendExpr fsInitRecvExpr fsInitRecvExpr_eval
  fsSendExpr fsSendExpr_eval fsRecvExpr fsRecvExpr_eval)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaSig CKAOp ckaOps ckaSchemeOps CKASamp ckaSamplers ckaIface
  ckaSMCodec ckaSMCodecDF)
open CryptoGames.PRFPRNG (prngSig prngIface fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.SM (smSig SMOp smOps SMSamp smIface smIfaceDF smCodec smCodecDF)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8MsgT fSortSM toDenSM fSortCKA
  toDenCKA smToFig8Adapters smDFToFig8Adapters ckaToFig8Adapters ckaDFToFig8Adapters)

section Bundles

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "S₂" => atomicSig ℓ Pt
local notation "O₂" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "FCt" => ℕ × LibsignalCiphertextWithSalt32
local notation "FDDH" => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "FSS" => RatchetSenderState (BitVec 256)
local notation "FRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "SmSig" => smSig Unit (Fig8St Pt) Unit FMsg (BitVec 256) Unit (Fig8C Pt)
local notation "SmSpec" => CryptoGames.SM.spec (Fig8St Pt) FMsg (BitVec 256) (Fig8C Pt)
local notation "SmSpecDF" => CryptoGames.SM.specDF (Fig8St Pt) FMsg (BitVec 256) (Fig8C Pt)
local notation "SmIface" => smIface Unit (Fig8St Pt) Unit FMsg (BitVec 256) Unit (Fig8C Pt)
local notation "SmIfaceDF" => smIfaceDF Unit (Fig8St Pt) Unit FMsg (BitVec 256) Unit (Fig8C Pt)
local notation "SmCodec" => smCodec Unit (Fig8St Pt) Unit FMsg (BitVec 256) Unit (Fig8C Pt)
local notation "SmCodecDF" => smCodecDF Unit (Fig8St Pt) Unit FMsg (BitVec 256) Unit (Fig8C Pt)
local notation "CkaSig" => ckaSig (BitVec 256) FDDH (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS FMsg FCt
local notation "PrngSig" => prngSig (BitVec 256) FDDH (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS FMsg FCt
local notation "CkaSmp" s => ckaSamplers (Γ := FDDH) (T := Pt) (RSt := BitVec 256)
  (SS := FSS) (RS := FRS) (M := FMsg) (E := FCt) s s s ($ᵗ Pt) s
local notation "CkaIf" s => ckaIface (BitVec 256) FDDH (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS FMsg FCt s s s ($ᵗ Pt) s
local notation "PrngIf" s => prngIface (BitVec 256) FDDH (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS FMsg FCt s s s ($ᵗ Pt) s
local notation "FsIf" s => fsaeadHeaderAdIface (BitVec 256) FDDH (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS FMsg FCt s s s ($ᵗ Pt) s
local notation "CkaCodec" => ckaSMCodec (BitVec 256) FDDH (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS FMsg FCt
local notation "CkaCodecDF" => ckaSMCodecDF (BitVec 256) FDDH (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS FMsg FCt
local notation "PrngCodec" => CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) FDDH (BitVec 256)
  Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) FSS FRS FMsg FCt
local notation "PrngCodecDF" => CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) FDDH (BitVec 256)
  Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) FSS FRS FMsg FCt

@[expose, reducible] def sampBV256Atomic : ProbComp (BitVec 256) :=
  ($ᵗ (BitVec 256) : ProbComp (BitVec 256))

@[expose, reducible] def fig8SmOpsShallow : Ops SmSig :=
  smOps (Key := Unit) (St := Fig8St Pt) (St₂ := Unit) (Msg := FMsg) (Coins := BitVec 256)
    (RCoins := Unit) (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
    (receive := fun _ _ _ => none) (eqMsg := @BEq.beq FMsg instBEqOfDecidableEq)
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
      [mapTy (fSortSM ℓ Pt) ((SmIface).smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortSM ℓ Pt) ((SmIface).smp.sTy s))
  | .bit => Comp.sample (O := O₂) (I := fig8SmIface ℓ Pt) UniformSamplerTag.bool .unit
  | .key | .coins | .rcoins => .ret .none

@[expose] def smDFSampMacro :
    (s : SMSamp) → Comp O₂ (fig8SmIfaceDF ℓ Pt)
      [mapTy (fSortSM ℓ Pt) ((SmIfaceDF).smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortSM ℓ Pt) ((SmIfaceDF).smp.sTy s))
  | .bit => Comp.sample (O := O₂) (I := fig8SmIfaceDF ℓ Pt) UniformSamplerTag.bool .unit
  | .key | .coins | .rcoins => .ret .none

@[expose, reducible] def smPureAuxBundle :
    PureAuxBundle SmSig S₂ (fig8SmOpsShallow ℓ Pt) O₂ SmIface (fig8SmIface ℓ Pt) (.prod IdKey IdKey) where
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
    PureAuxBundle SmSig S₂ (fig8SmOpsShallow ℓ Pt) O₂ SmIfaceDF (fig8SmIfaceDF ℓ Pt)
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

@[expose, reducible] def fig8CkaOpsShallow (B0 : ℕ) : Ops CkaSig :=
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
      [mapTy (fSortCKA ℓ Pt) ((CkaSmp sampBV).sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) ((CkaSmp sampBV).sTy s))
  | .bit => Comp.sample (O := O₂) (I := ckaTargetIface ℓ Pt) UniformSamplerTag.bool .unit
  | .kr | .kc | .ccoins | .k =>
      Comp.sample (O := O₂) (I := ckaTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit
  | .i =>
      Comp.sample (O := O₂) (I := ckaTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.pt) .unit

@[expose] def prngSampMacro (sampBV : ProbComp (BitVec 256)) :
    (s : CKASamp) → Comp O₂ (prngTargetIface ℓ Pt)
      [mapTy (fSortCKA ℓ Pt) ((CkaSmp sampBV).sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) ((CkaSmp sampBV).sTy s))
  | .bit => Comp.sample (O := O₂) (I := prngTargetIface ℓ Pt) UniformSamplerTag.bool .unit
  | .kr | .kc | .ccoins | .k =>
      Comp.sample (O := O₂) (I := prngTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit
  | .i =>
      Comp.sample (O := O₂) (I := prngTargetIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.pt) .unit

@[expose] def fsSampMacro (sampBV : ProbComp (BitVec 256)) :
    (s : CKASamp) → Comp O₂ (fsaeadHeaderIface ℓ Pt)
      [mapTy (fSortCKA ℓ Pt) ((CkaSmp sampBV).sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) ((CkaSmp sampBV).sTy s))
  | .bit => Comp.sample (O := O₂) (I := fsaeadHeaderIface ℓ Pt) UniformSamplerTag.bool .unit
  | .kr | .kc | .ccoins | .k =>
      Comp.sample (O := O₂) (I := fsaeadHeaderIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit
  | .i =>
      Comp.sample (O := O₂) (I := fsaeadHeaderIface ℓ Pt) (UniformSamplerTag.base AtomicUnifBase.pt) .unit

@[expose, reducible] def ckaPureAuxBundle (B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    PureAuxBundle CkaSig S₂ (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂
      (CkaIf sampBV) (ckaTargetIface ℓ Pt) (.prod IdKey IdKey) where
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
    PureAuxBundle PrngSig S₂ (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂
      (PrngIf sampBV) (prngTargetIface ℓ Pt) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := prngSampMacro ℓ Pt C Dh encPt encT lam sampBV
  queryMacro
    | .process => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.process (.var .zero)
    | .challPrng => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.challPrng (.var .zero)
    | .challPrf => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.challPrf (.var .zero)
    | .corr => Comp.query (O := O₂) (I := prngTargetIface ℓ Pt) ReductionDsl.PRNGTag.corr (.var .zero)

@[expose, reducible] def fsPureAuxBundle (B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    PureAuxBundle PrngSig S₂ (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) O₂
      (FsIf sampBV) (fsaeadHeaderIface ℓ Pt) (.prod IdKey IdKey) where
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

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem smRrEnc_eq_toVal_smRrEnc (rr : CryptoGames.SM.RecvResult FMsg) :
    ReductionDsl.smRrEnc (msgT := fig8MsgT ℓ Pt) (fun (pub, m) => (lpubV pub, m)) rr =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (CryptoGames.SM.smRrTy Unit (Fig8St Pt) Unit FMsg (BitVec 256) Unit (Fig8C Pt))
        (CryptoGames.SM.smRrEnc rr) := by
  rcases rr with _ | ⟨t, i, _ | ⟨pub, m⟩⟩ <;> rfl

theorem sampBV256Atomic_evalDistEq :
    sampBV256Atomic =ᵈ ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) := by
  simpa only [id_map] using
    @SampleableType.map_uniformSample_evalDistEq_of_bijective
      (BitVec 256) (BitVec 256) inferInstance inferInstance id Function.bijective_id

omit [Zero Pt] [SampleableType Pt] in
private theorem fig8C_beq_eq_dec (c1 c2 : Fig8C Pt) :
    (c1 == c2) = @BEq.beq (Fig8C Pt) instBEqOfDecidableEq c1 c2 :=
  Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)

omit [SampleableType Pt] in
theorem smOpMacro_eval (o : SMOp) (z : ((fig8SmOpsShallow ℓ Pt).dom o).denote) :
    (smOpMacro ℓ Pt C Dh encPt encT lam o).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).cod o)
        ((fig8SmOpsShallow ℓ Pt).eval o z) := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt => rfl
  | eqMsg => rcases z with ⟨⟨p1, m1⟩, ⟨p2, m2⟩⟩; exact eqMExpr_eval ℓ Pt C Dh encPt encT lam idOf (p1, m1) (p2, m2)
  | eqCt =>
    rcases z with ⟨c1, c2⟩
    dsimp only [smOpMacro, fig8SmOpsShallow, smOps, toVal, toDenSM]
    rw [smEqCtExpr_eval ℓ Pt C Dh encPt encT lam idOf c1 c2, fig8C_beq_eq_dec]
  | blank => rcases z with ⟨p, m⟩; exact smBlankExpr_eval ℓ Pt C Dh encPt encT lam idOf (p, m)

private theorem liftP_congr {ι : Type} {T : OracleSpec.{0, 0} ι} {S₁' S₂' : Sig}
    (I₂ : Iface S₂' T) (I₁ : Iface S₁' T) (hFwdU : ∀ n, I₂.fwdU n = I₁.fwdU n)
    {α : Type} (p : ProbComp α) : I₂.liftP p = I₁.liftP p := by
  unfold Iface.liftP; rw [funext hFwdU]

private theorem env_get_zero {S' : Sig} {a : Ty S'} {Γ : List (Ty S')}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ckaSamp_coinSimEquiv_bv {ι : Type} {T : OracleSpec.{0, 0} ι} {S₁' : Sig}
    (I₂ : Iface S₂ T) (I₁ : Iface S₁' T) (hFwd : ∀ n, I₂.fwdU n = I₁.fwdU n) :
    CoinSimEquiv I₂.fwdU (I₂.liftP sampBV256Atomic)
      ((id : BitVec 256 → BitVec 256) <$> I₁.liftP ($ᵗ (BitVec 256))) := by
  rw [id_map, ← liftP_congr I₂ I₁ hFwd]
  exact coinSimEquiv_liftP I₂ sampBV256Atomic_evalDistEq

theorem smPureAuxBundle_samp_eval (s : SMSamp) (z : ((SmIface).smp.sDom s).denote) :
    ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro s).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIface).smp.sDom s) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIface).smp.sTy s) <$>
        (SmIface).liftP ((SmIface).smp.samp s z) := by
  cases s with
  | bit =>
    change (fig8SmIface ℓ Pt).liftP ($ᵗ Bool) = (id : Bool → Bool) <$> _
    rw [id_map]; exact liftP_congr (fig8SmIface ℓ Pt) _ (fun _ => rfl) _
  | key | coins | rcoins => rfl

theorem smDFPureAuxBundle_samp_eval (s : SMSamp) (z : ((SmIfaceDF).smp.sDom s).denote) :
    ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro s).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfaceDF).smp.sDom s) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfaceDF).smp.sTy s) <$>
        (SmIfaceDF).liftP ((SmIfaceDF).smp.samp s z) := by
  cases s with
  | bit =>
    change (fig8SmIfaceDF ℓ Pt).liftP ($ᵗ Bool) = (id : Bool → Bool) <$> _
    rw [id_map]; exact liftP_congr (fig8SmIfaceDF ℓ Pt) _ (fun _ => rfl) _
  | key | coins | rcoins => rfl

theorem smPureAuxBundle_query_eval (g : (SmIface).Tag) (z : ((SmIface).dom g).denote) :
    ((smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro g).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIface).dom g) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIface).cod g) <$>
        ((SmIface).dec g z <$> (liftM (OracleSpec.query (spec := unifSpec + SmSpec)
          ((SmIface).enc g z)) : OracleComp (unifSpec + SmSpec) _)) := by
  cases g with
  | tr =>
    rcases z with ⟨p, ⟨pub, m⟩, _ | r⟩ <;>
      (dsimp only [smPureAuxBundle, Comp.eval, Expr.eval, Option.map, fig8SmIface, smIface, toVal, toDenSM]
       simp only [env_get_zero, Functor.map_map]; rw [boolToParty_eq_partyDec, lpubOfV_lpubV])
  | ch =>
    rcases z with ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, _ | r⟩ <;>
      (dsimp only [smPureAuxBundle, Comp.eval, Expr.eval, Option.map, fig8SmIface, smIface, toVal, toDenSM]
       simp only [env_get_zero, Functor.map_map]
       rw [boolToParty_eq_partyDec, lpubOfV_lpubV pub0, lpubOfV_lpubV pub1])
  | dl | ij =>
    rcases z with ⟨p, c⟩
    dsimp only [smPureAuxBundle, Comp.eval, Expr.eval, fig8SmIface, smIface, toVal, toDenSM]
    simp only [env_get_zero, Functor.map_map]; rw [boolToParty_eq_partyDec, fig8CtOfV_fig8CtV]
    congr 1; funext r; cases r <;> simp [toVal, toDenSM, smRrEnc_eq_toVal_smRrEnc]
  | cr =>
    dsimp only [smPureAuxBundle, Comp.eval, Expr.eval, fig8SmIface, smIface, toVal, toDenSM]
    simp only [env_get_zero, Functor.map_map]; rw [boolToParty_eq_partyDec]

theorem smDFPureAuxBundle_query_eval (g : (SmIfaceDF).Tag) (z : ((SmIfaceDF).dom g).denote) :
    ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro g).eval
      (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfaceDF).dom g) z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmIfaceDF).cod g) <$>
        ((SmIfaceDF).dec g z <$> (liftM (OracleSpec.query (spec := unifSpec + SmSpecDF)
          ((SmIfaceDF).enc g z)) : OracleComp (unifSpec + SmSpecDF) _)) := by
  cases g with
  | tr =>
    rcases z with ⟨p, ⟨pub, m⟩, _ | r⟩ <;>
      (dsimp only [smDFPureAuxBundle, Comp.eval, Expr.eval, Option.map, fig8SmIfaceDF, smIfaceDF, toVal, toDenSM]
       simp only [env_get_zero, Functor.map_map]; rw [boolToParty_eq_partyDec, lpubOfV_lpubV])
  | ch =>
    rcases z with ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, _ | r⟩ <;>
      (dsimp only [smDFPureAuxBundle, Comp.eval, Expr.eval, Option.map, fig8SmIfaceDF, smIfaceDF, toVal, toDenSM]
       simp only [env_get_zero, Functor.map_map]
       rw [boolToParty_eq_partyDec, lpubOfV_lpubV pub0, lpubOfV_lpubV pub1])
  | dl | ij =>
    rcases z with ⟨p, c⟩
    dsimp only [smDFPureAuxBundle, Comp.eval, Expr.eval, fig8SmIfaceDF, smIfaceDF, toVal, toDenSM]
    simp only [env_get_zero, Functor.map_map]; rw [boolToParty_eq_partyDec, fig8CtOfV_fig8CtV]
    congr 1; funext r; cases r <;> simp [toVal, toDenSM, smRrEnc_eq_toVal_smRrEnc]
  | cr =>
    dsimp only [smDFPureAuxBundle, Comp.eval, Expr.eval, fig8SmIfaceDF, smIfaceDF, toVal, toDenSM]
    simp only [env_get_zero, Functor.map_map]; rw [boolToParty_eq_partyDec]
  | df =>
    rcases z with ⟨p, c1, c2⟩
    dsimp only [smDFPureAuxBundle, Comp.eval, Expr.eval, fig8SmIfaceDF, smIfaceDF, toVal, toDenSM]
    simp only [env_get_zero, Functor.map_map]
    rw [boolToParty_eq_partyDec, fig8CtOfV_fig8CtV c1, fig8CtOfV_fig8CtV c2]
    congr 1; funext r; cases r <;> simp [toVal, toDenSM, smRrEnc_eq_toVal_smRrEnc]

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
  cases o with
  | ckaInitA => exact ckaInitAExpr_eval ℓ Pt C Dh encPt encT lam idOf z
  | ckaInitB => exact ckaInitBExpr_eval ℓ Pt C Dh encPt encT lam idOf z
  | prngInit => exact prngInitExpr_eval ℓ Pt C Dh encPt encT lam idOf z
  | lamI => exact lamIExpr_eval ℓ Pt C Dh encPt encT lam idOf
  | ckaSend => rcases z with ⟨γ, x⟩; exact ckaSendExpr_eval ℓ Pt C Dh encPt encT lam idOf γ x
  | ckaReceive => rcases z with ⟨γ, t⟩; exact ckaRecvExpr_eval ℓ Pt C Dh encPt encT lam idOf γ t
  | prngUp => rcases z with ⟨σ, I⟩; exact prngUpExpr_eval ℓ Pt C Dh encPt encT lam idOf σ I
  | fsInitSender => rfl
  | fsInitReceiver => exact fsInitRecvExpr_eval ℓ Pt C Dh encPt encT lam idOf B0 z
  | fsSend =>
    rcases z with ⟨ss, ⟨ep, _ | T⟩, p, m⟩ <;>
      exact fsSendExpr_eval ℓ Pt C Dh encPt encT lam idOf B0 ss (ep, _) p m
  | fsReceive B =>
    rcases z with ⟨rs, ⟨ep, ad?⟩, c⟩
    have hr := fsRecvExpr_eval ℓ Pt C Dh encPt encT lam idOf B0 B rs (ep, ad?) c
    cases ad? <;>
      (dsimp only [ckaOpMacro, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, toVal, toDenCKA, Option.map]
       rw [hr]
       generalize (fsAtomicB C ℓ encT idOf B0).receive rs _ c = res
       rcases res with _ | ⟨rs', idx, p, m⟩ <;> rfl)
  | eqT | eqI => rcases z with ⟨a, b⟩; exact eqPtExpr_eval ℓ Pt C Dh encPt encT lam idOf a b
  | eqM => rcases z with ⟨⟨p1, m1⟩, ⟨p2, m2⟩⟩; exact eqMExpr_eval ℓ Pt C Dh encPt encT lam idOf (p1, m1) (p2, m2)
  | eqE => rcases z with ⟨e1, e2⟩; exact eqEExpr_eval ℓ Pt C Dh encPt encT lam idOf e1 e2
  | defaultE => exact defaultEExpr_eval ℓ Pt C Dh encPt encT lam idOf

theorem ckaPureAuxBundle_samp_eval_atomic (B0 : ℕ) (s : CKASamp)
    (z : ((CkaIf sampBV256Atomic).smp.sDom s).denote) :
    ((ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic).sampMacro s).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((CkaIf sampBV256Atomic).smp.sTy s) <$>
        (CkaIf sampBV256Atomic).liftP ((CkaIf sampBV256Atomic).smp.samp s z) := by
  cases s <;> exact (liftP_congr (ckaTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm

theorem ckaPureAuxBundle_samp_coinSimEquiv (B0 : ℕ) (s : CKASamp)
    (z : ((CkaIf ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      (((ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((CkaIf ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (CkaIf ($ᵗ (BitVec 256))).liftP ((CkaIf ($ᵗ (BitVec 256))).smp.samp s z)) := by
  cases s with
  | bit | i => exact CoinSimEquiv.of_eq ((liftP_congr (ckaTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
  | kr | kc | ccoins | k => exact ckaSamp_coinSimEquiv_bv ℓ Pt (ckaTargetIface ℓ Pt) _ (fun _ => rfl)

theorem prngPureAuxBundle_samp_eval_atomic (B0 : ℕ) (s : CKASamp)
    (z : ((PrngIf sampBV256Atomic).smp.sDom s).denote) :
    ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic).sampMacro s).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((PrngIf sampBV256Atomic).smp.sTy s) <$>
        (PrngIf sampBV256Atomic).liftP ((PrngIf sampBV256Atomic).smp.samp s z) := by
  cases s <;> exact (liftP_congr (prngTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm

theorem prngPureAuxBundle_samp_coinSimEquiv (B0 : ℕ) (s : CKASamp)
    (z : ((PrngIf ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    CoinSimEquiv (prngTargetIface ℓ Pt).fwdU
      (((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((PrngIf ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (PrngIf ($ᵗ (BitVec 256))).liftP ((PrngIf ($ᵗ (BitVec 256))).smp.samp s z)) := by
  cases s with
  | bit | i => exact CoinSimEquiv.of_eq ((liftP_congr (prngTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
  | kr | kc | ccoins | k => exact ckaSamp_coinSimEquiv_bv ℓ Pt (prngTargetIface ℓ Pt) _ (fun _ => rfl)

theorem fsPureAuxBundle_samp_eval_atomic (B0 : ℕ) (s : CKASamp)
    (z : ((FsIf sampBV256Atomic).smp.sDom s).denote) :
    ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic).sampMacro s).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((FsIf sampBV256Atomic).smp.sTy s) <$>
        (FsIf sampBV256Atomic).liftP ((FsIf sampBV256Atomic).smp.samp s z) := by
  cases s <;> exact (liftP_congr (fsaeadHeaderIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm

theorem fsPureAuxBundle_samp_coinSimEquiv (B0 : ℕ) (s : CKASamp)
    (z : ((FsIf ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    CoinSimEquiv (fsaeadHeaderIface ℓ Pt).fwdU
      (((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((FsIf ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (FsIf ($ᵗ (BitVec 256))).liftP ((FsIf ($ᵗ (BitVec 256))).smp.samp s z)) := by
  cases s with
  | bit | i => exact CoinSimEquiv.of_eq ((liftP_congr (fsaeadHeaderIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
  | kr | kc | ccoins | k => exact ckaSamp_coinSimEquiv_bv ℓ Pt (fsaeadHeaderIface ℓ Pt) _ (fun _ => rfl)

theorem ckaPureAuxBundle_query_eval (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (CkaIf sampBV).Tag) (z : ((CkaIf sampBV).dom g).denote) :
    ((ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((CkaIf sampBV).dec g z <$> (liftM (OracleSpec.query
          (spec := unifSpec + CryptoGames.CKA.spec FDDH (BitVec 256) Pt Pt)
          ((CkaIf sampBV).enc g z)) :
          OracleComp (unifSpec + CryptoGames.CKA.spec FDDH (BitVec 256) Pt Pt) _)) := by
  cases g with
  | send | chall | receive =>
    dsimp only [ckaPureAuxBundle, Comp.eval, Expr.eval, ckaTargetIface, ckaIface, toVal, toDenCKA]
    simp only [env_get_zero, Functor.map_map]; congr 1; funext r; cases r <;> rfl
  | sendBad =>
    rcases z with ⟨p, r⟩
    dsimp only [ckaPureAuxBundle, Comp.eval, Expr.eval, ckaTargetIface, ckaIface, toVal, toDenCKA]
    simp only [env_get_zero, Functor.map_map]; congr 1; funext x; cases x <;> rfl
  | corr =>
    dsimp only [ckaPureAuxBundle, Comp.eval, Expr.eval, ckaTargetIface, ckaIface, toVal, toDenCKA]
    simp only [env_get_zero, Functor.map_map]; rw [boolToParty_eq_partyDec]

theorem prngPureAuxBundle_query_eval (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (PrngIf sampBV).Tag) (z : ((PrngIf sampBV).dom g).denote) :
    ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((PrngIf sampBV).dec g z <$> (liftM (OracleSpec.query
          (spec := unifSpec + CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256))
          ((PrngIf sampBV).enc g z)) :
          OracleComp (unifSpec + CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256)) _)) := by
  cases g with
  | process | challPrng =>
    cases z <;>
      (dsimp only [prngPureAuxBundle, Comp.eval, Expr.eval, Option.map, prngTargetIface,
         prngIface, toVal, toDenCKA]
       simp only [env_get_zero, Functor.map_map]; congr 1; funext r; cases r <;> rfl)
  | challPrf | corr =>
    dsimp only [prngPureAuxBundle, Comp.eval, Expr.eval, prngTargetIface, prngIface, toVal, toDenCKA]
    simp only [env_get_zero, Functor.map_map]; congr 1; funext r; cases r <;> rfl

theorem fsPureAuxBundle_query_eval (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (FsIf sampBV).Tag) (z : ((FsIf sampBV).dom g).denote) :
    ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((FsIf sampBV).dec g z <$> (liftM (OracleSpec.query
          (spec := unifSpec + CryptoGames.FSAEAD.spec FSS FRS
            (CryptoGames.SM.Construction.Header Pt) FMsg FCt)
          ((FsIf sampBV).enc g z)) :
          OracleComp (unifSpec + CryptoGames.FSAEAD.spec FSS FRS
            (CryptoGames.SM.Construction.Header Pt) FMsg FCt) _)) := by
  cases g with
  | tr =>
    rcases z with ⟨⟨ep, _ | T⟩, pub, m⟩ <;>
      (dsimp only [fsPureAuxBundle, Comp.eval, Expr.eval, Option.map, fsaeadHeaderIface,
         fsaeadHeaderAdIface, toVal, toDenCKA]
       simp only [env_get_zero, Functor.map_map]; rw [lpubOfV_lpubV])
  | ch =>
    rcases z with ⟨⟨ep, _ | T⟩, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩ <;>
      (dsimp only [fsPureAuxBundle, Comp.eval, Expr.eval, Option.map, fsaeadHeaderIface,
         fsaeadHeaderAdIface, toVal, toDenCKA]
       simp only [env_get_zero, Functor.map_map]; rw [lpubOfV_lpubV pub0, lpubOfV_lpubV pub1])
  | cs | cr =>
    dsimp only [fsPureAuxBundle, Comp.eval, Expr.eval, fsaeadHeaderIface,
      fsaeadHeaderAdIface, toVal, toDenCKA]
    simp only [Functor.map_map]
  | dl | ij =>
    rcases z with ⟨⟨ep, _ | T⟩, c⟩ <;>
      (dsimp only [fsPureAuxBundle, Comp.eval, Expr.eval, Option.map, fsaeadHeaderIface,
         fsaeadHeaderAdIface, toVal, toDenCKA]
       simp only [env_get_zero, Functor.map_map]; rw [lctOfV_lctV]
       congr 1; funext r; rcases r with _ | (_ | ⟨idx, _ | ⟨pub, m⟩⟩) <;> rfl)

@[expose] def compileSmAtomic
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt) SmIface SmSpec SmCodec .unit .unit .bool .bool) :
    CostedReduction O₂ (fig8SmIface ℓ Pt) SmSpec (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileSmDFAtomic
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt) SmIfaceDF SmSpecDF SmCodecDF .unit .unit .bool .bool) :
    CostedReduction O₂ (fig8SmIfaceDF ℓ Pt) SmSpecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileCkaAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CkaIf ($ᵗ (BitVec 256))) SmSpec CkaCodec .unit .unit .bool .bool) :
    CostedReduction O₂ (ckaTargetIface ℓ Pt) SmSpec (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileCkaDFAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CkaIf ($ᵗ (BitVec 256))) SmSpecDF CkaCodecDF .unit .unit .bool .bool) :
    CostedReduction O₂ (ckaTargetIface ℓ Pt) SmSpecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compilePrngAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (PrngIf ($ᵗ (BitVec 256))) SmSpec PrngCodec .unit .unit .bool .bool) :
    CostedReduction O₂ (prngTargetIface ℓ Pt) SmSpec (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compilePrngDFAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (PrngIf ($ᵗ (BitVec 256))) SmSpecDF PrngCodecDF .unit .unit .bool .bool) :
    CostedReduction O₂ (prngTargetIface ℓ Pt) SmSpecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileFsAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FsIf ($ᵗ (BitVec 256))) SmSpec PrngCodec .unit .unit .bool .bool) :
    CostedReduction O₂ (fsaeadHeaderIface ℓ Pt) SmSpec (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

@[expose] def compileFsDFAtomic (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FsIf ($ᵗ (BitVec 256))) SmSpecDF PrngCodecDF .unit .unit .bool .bool) :
    CostedReduction O₂ (fsaeadHeaderIface ℓ Pt) SmSpecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    .unit (.inl .none) (.bool false)

end Bundles

end

end Computational.Proofs.SessionCostedFig8.BundlesCompilers
