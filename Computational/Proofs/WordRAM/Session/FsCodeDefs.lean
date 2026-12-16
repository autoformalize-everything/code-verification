/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import FsPubG, SlotG, WireG, NatLeavesLt, sessQueryMaxSlot, and fsQ appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec  -- proof-setup: allow-public-import TSerI, oneStageGameCodecCode, singlePhaseCodecCode, nwTSerCode, fsPubRTSer, fsRatchetRTSer, and slotRTSer appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import SerNatOKP, initPCN, handlePCN, finishPCN, and nativeRC appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsEMF0, fsEMF, fsAdvSampCode, and fsCoinSampCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import sLayPtDesCodeCap and sLayPtDesLenCap appear in public signatures
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import atomicSignalMsgParseTbl appears in public signatures

/-!
# Concrete Word-RAM Code Bundle & Internal `WFits` for `FsSlice` (`Session/FsCodeDefs`, SC2)

**Not trusted.** Defines tag-indexed internal answer caps & `WFits` (`fsWF_slot`, `fsWF_pub`, §1),
native `fitBytesN 66` serializer & the 5 FS `QueryCode` tables (§2), and bit-exact `TSerI`
`SerNatOKP`, 2-stage `RedCode2`, and `fsCompileCodeInst` (§3).
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (idsOf)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SlotG WireG fsQ)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (BitCodec Fits OracleRangeCodec RAMCfg RAMInstr RAMMacros RAMProgram packBits
  wordsFor writeWords)
open ReductionDsl (B BV256 CostedReduction FSAEADTag GameCodec OTCCATag PlainT Sig
  TwoStageCostedReduction Ty U64 atomicFsOps atomicSig fsaeadPubCodec fsaeadPubTargetIface
  fsaeadRatchetCodec saltPrfTargetIface slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface
  wireSignalHdrT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)

namespace Computational.Proofs.WordRAM.Session.FsCodeDefs

open Compile.CompCompile (ExtCodeC compLen compReq)
open Compile.CompileCodec (CodecCode)
open Compile.CompileCodec2 (cdLoadCode finGlue preLoadCode resGlue)
open Compile.CompileRed (PhaseCode)
open Compile.CompileRed2 (RedCode2)
open Compile.ExprCompile (ExtCode Gen)
open Compile.ExtAssembleC (QueryCode asmExtCodeC concreteCompMapCfmCode)
open Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Compile.Interface (ValFitsW numRegs regFp regHp)
open Compile.MacroWord.Nav (fits_mono navCode rC rD rI rN rONE rSB rX rZ)
open Compile.MacroWord.Ser (iteC)
open Compile.Phase (finLoadCode pairLoadCode regC regLen regOut regSt regX serPreCode stStoreCode)
open Compile.PhaseSim (haltOut)
open Compile.PqQueryCodes (pqLenGuardBlk)
open Compile.QueryG (regQ unpackWords_writeWords_packBits writeWords_below)
open Compile.QueryGN (codeQueryN)
open Compile.ReSamp (reSampR reSampR2)
open DslWordCodecProofs (packBits_length)
open Native.Code (blobLen loopC putBit putBit_length rdBit rdBit_length)
open Native.DesCost (ndesTD)
open Native.PqLay (aEnc)
open Native.SerI (nwSerCode nwSerPost nwSerPre serKeepN_regFp_regQ serKeepN_regOut_regQ
  serKeepN_regSt_regQ wrConstSeq wrConstSeq_length)
open Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm sessCodTy slotOtccaCod_adm
  wireOtccaCod_adm)
open Native.SessLay (adm)
open Native.SessLayPt (sLayPt sLayPtDesCode sLayPtDesLen)
open Native.SessQuerySer (flatSer fsaeadPubChalSer regQ_ge13 saltPrfChalSer sessDomSer
  slotOtccaChalSer tyFlat)
open RamLib.Spec (BlockAt)
open Session.Fig8ChallCodecs (sLayPtDesCodeCap sLayPtDesLenCap)
open Session.FsAssembly (fsLiftRest1 fsLiftRest2 fsPadIface)
open Session.FsExtCode (fsAdvSampCode fsCoinSampCode fsEMF fsEMF0)
open Session.FsPhaseCodec (TSerI flatNSer fsPubQL_adm fsPubRTSer fsRatchetQL_adm fsRatchetRTSer
  nwTSerCode nwTSerCode_length nwTSer_serFOK ofNSerI oneStageGameCodecCode phaseDesAssoc6Code
  phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length phaseDesLen
  singlePhaseCodecCode slotQ_adm slotRTSer tserPrefixed tserUntaggedSum)
open Session.FsReSamp (FsCompileCodeR fsCoinPadIfaceR fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR
  saltPrfTargetIfaceR slotOtccaTargetIfaceR wireOtccaTargetIfaceR)
open Session.FsWireSurj (fsaeadPubWireBij slotOtccaWireBij)
open Session.LinkSlices (NatLeavesLt sessQueryMaxSlot)
open Session.SpkExtCode (SerNatOKP finishPCN handlePCN initPCN nativeRC regLen_eq_regQ)

/-! ## 1. Internal `FsSlice` answer caps and `WFits` (`fsWF_slot`, `fsWF_pub`) -/

@[expose] def fsSlotAnsCap (ℓ : ℕ) : OTCCATag → ℕ
  | .enc => 48 * ℓ + 2 ^ 23
  | .dec => 9 * ℓ + 2 ^ 12

@[expose] def fsPubAnsCap (ℓ q : ℕ) : FSAEADTag → ℕ
  | .cs => 2 ^ 12
  | .cr => 2 ^ 25 * (fsQ q + 1)
  | .tr | .ch => 48 * ℓ + 2 ^ 24
  | .dl | .ij => 9 * ℓ + 2 ^ 12

@[expose] def fsWireAnsCap (ℓ n : ℕ) : OTCCATag → ℕ
  | .enc => 48 * ℓ + 2 ^ 22
  | .dec => sessQueryMaxSlot ℓ n + 9 * ℓ + 2 ^ 20

@[expose] def fsPrimAnsCap (ℓ _n : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc | .sym .signalMsgEncode => 24 * ℓ + 2 ^ 16
  | .sym .aes256CbcDec => 9 * ℓ + 2 ^ 12
  | _ => 2 ^ 12

/-- **Internal `WF.slot` invariant (`SlotG Pt ℓ`)** for `FsSlice`. -/
@[expose] def fsWF_slot (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ w : ℕ)
    (t : (SlotG Pt ℓ).Domain) (y : (SlotG Pt ℓ).Range t) : Prop :=
  (∀ g x (h : t = (slotOtccaWireBij ℓ Pt).toQ g x),
    ValFitsW w (aEnc ℓ Pt) ((slotOtccaTargetIface ℓ Pt).cod g)
      ((slotOtccaWireBij ℓ Pt).ansBack g x (h ▸ y))) ∧
  ((OracleRangeCodec.codec (G := SlotG Pt ℓ) t).encode y).length ≤
    fsSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).ofQ t).1

/-- **Internal `WF.pub` invariant (`FsPubG Pt ℓ`)** for `FsSlice`. -/
@[expose] def fsWF_pub (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ w q : ℕ)
    (t : (FsPubG Pt ℓ).Domain) (y : (FsPubG Pt ℓ).Range t) : Prop :=
  (∀ g x (h : t = (fsaeadPubWireBij ℓ Pt).toQ g x),
    ValFitsW w (aEnc ℓ Pt) ((fsaeadPubTargetIface ℓ Pt).cod g)
      ((fsaeadPubWireBij ℓ Pt).ansBack g x (h ▸ y))) ∧
  ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) t).encode y).length ≤
    fsPubAnsCap ℓ q ((fsaeadPubWireBij ℓ Pt).ofQ t).1 ∧
  (∀ g x (h : t = (fsaeadPubWireBij ℓ Pt).toQ g x),
    NatLeavesLt (2 ^ 58) ((fsaeadPubTargetIface ℓ Pt).cod g)
      ((fsaeadPubWireBij ℓ Pt).ansBack g x (h ▸ y)))

/-! ## 2. Native `fitBytesN 66` serializer (`WireG ℓ`) and the 5 FS `QueryCode` tables -/

/-- Unrolled `k`-bit copy from `(rN, rSB)` into `(rC, lenR)` (`19 * k` instructions). -/
@[expose] def copyBitsFromBlob (lenR : Fin numRegs) : Nat → Nat → List (RAMInstr numRegs)
  | 0, _ => []
  | k + 1, o => rdBit rN rSB ++ (putBit rC lenR false (o + 8) ++ copyBitsFromBlob lenR k (o + 19))

theorem copyBitsFromBlob_length (lenR : Fin numRegs) :
    ∀ (k o : Nat), (copyBitsFromBlob lenR k o).length = 19 * k
  | 0, _ => rfl
  | k + 1, o => by
      simp [copyBitsFromBlob, rdBit_length, putBit_length, copyBitsFromBlob_length lenR k]; omega

/-- One byte step of `wireBytesVec66SerCode` (`255` instructions). -/
@[expose] def wireByte66Step (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  blobLen ++ [.bin .add rX rSB rONE] ++
    (iteC (.lt rX rD) (o + 3)
      (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
      (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1)) ++
     [.bin .sub rI rI rONE])

theorem wireByte66Step_length (lenR : Fin numRegs) (o : Nat) :
    (wireByte66Step lenR o).length = 255 := by
  simp [wireByte66Step, blobLen, iteC, wrConstSeq_length, copyBitsFromBlob_length]

/-- Path-based native serializer code for `B 66` emitting `528` raw bits at navigation path `π`. -/
@[expose] def wireBytesVec66SerCode (π : List Bool) (lenR : Fin numRegs) (o : Nat) :
    List (RAMInstr numRegs) :=
  navCode π ++
    ([.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] ++
      loopC (.eq rI rZ) (o + (navCode π).length + 4) (wireByte66Step lenR))

theorem wireBytesVec66SerCode_length (π : List Bool) (lenR : Fin numRegs) (o : Nat) :
    (wireBytesVec66SerCode π lenR o).length = (navCode π).length + 261 := by
  simp [wireBytesVec66SerCode, loopC, wireByte66Step_length]

/-- Wrapped `nwSerPre`/`nwSerPost` root serializer block for `.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x)`. -/
@[expose] def wireOtccaChalSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag)
    (o : Nat) : List (RAMInstr numRegs) :=
  let preBits : List Bool := match g₀ with | .enc => [true, false] | .dec => [true, true]
  let tailCode : Nat → List (RAMInstr numRegs) := match g₀ with
    | .enc => (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).code
    | .dec => (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).code
  let o1 := o + 5 + 12 * preBits.length
  let o2 := o1 + ([false] : List Bool).length * 2 + 261
  nwSerPre w regX regQ ++
    (wrConstSeq regQ preBits (o + 5) ++
      (wireBytesVec66SerCode [false] regQ o1 ++ (tailCode o2 ++ nwSerPost regQ)))

/-- Instruction length of `wireOtccaChalSerCode`. -/
@[expose] def wireOtccaChalSerLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag) :
    Nat :=
  let tailLen : Nat := match g₀ with
    | .enc => (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).len
    | .dec => (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).len
  5 + 24 + (2 + 261) + tailLen + 5

theorem wireOtccaChalSerCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag)
    (o : Nat) :
    (wireOtccaChalSerCode ℓ Pt w g₀ o).length = wireOtccaChalSerLen ℓ Pt w g₀ := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  cases g₀
  · have htl := (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).code_length (o + 5 + 24 + 2 + 261)
    simp [wireOtccaChalSerCode, wireOtccaChalSerLen, nwSerPre, nwSerPost, wrConstSeq_length,
      wireBytesVec66SerCode_length, hnav]; omega
  · have htl := (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).code_length (o + 5 + 24 + 2 + 261)
    simp [wireOtccaChalSerCode, wireOtccaChalSerLen, nwSerPre, nwSerPost, wrConstSeq_length,
      wireBytesVec66SerCode_length, hnav]; omega

local macro "mkPrimEntry" ℓ:term:max Pt:term:max w:term:max hw:term:max n:term:max pre:term:max
    op:term:max hadm:term:max : term => `(
  let S0 := sessDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pre $op rfl
  let cap := fsPrimAnsCap $ℓ $n $op
  let hnt := adm_noTbl (sessCodTy $ℓ $Pt $op) $hadm
  let lS := 5 + S0.len + 5
  let lD := sLayPtDesLen $w $hw (sessCodTy $ℓ $Pt $op) hnt
  (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
    (sLayPtDesCode $w $hw (sessCodTy $ℓ $Pt $op) hnt) lS 5,
   lS + 5 + lD + 12,
   1,
   fun x =>
     let Lx := (S0.bits x).length + cap
     2 * (5 + S0.time x + 5) + Lx + 4 + (66 * cap + 2 ^ 16) + 12))

/-- Shared `.inl (.inl o)` (`fsTbl` primitive call) query-code entry on any `fsPadIface` or
`fsCoinPadIfaceR`. -/
@[expose] def fsCovPrimCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (w : Nat) (hw : 0 < w) (n : Nat) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    (Gen × Nat × Nat × (((atomicFsOps ℓ Pt C encT).dom o.1).denote → Nat)) :=
  match o with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr (.inl .ptEncPk), _⟩ => mkPrimEntry ℓ Pt w hw n pre .ptEnc rfl
  | ⟨.inr (.inr symOp), _⟩ =>
      mkPrimEntry ℓ Pt w hw n pre (.sym symOp) (by cases symOp <;> rfl)

local macro "mkPadQC" ℓ:term:max Pt:term:max w:term:max hw:term:max n:term:max pre:term:max
    gChal:term:max lChal:term:max xChal:term:max : term => `({
  gQ := fun
    | .inl (.inl o) => (fsCovPrimCode $ℓ $Pt $w $hw $n $pre o).1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => $gChal g₀
    | .inr _ => fun _ _ _ => []
  lQ := fun
    | .inl (.inl o) => (fsCovPrimCode $ℓ $Pt $w $hw $n $pre o).2.1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => $lChal g₀
    | .inr _ => 0
  rQ := fun
    | .inl (.inl _) => 1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr _)) => 1
    | .inr _ => 1
  XQ := fun
    | .inl (.inl o) => (fsCovPrimCode $ℓ $Pt $w $hw $n $pre o).2.2.2
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => $xChal g₀
    | .inr _ => fun _ => 0 })

local macro "mkStdPadQC" ℓ:term:max Pt:term:max w:term:max hw:term:max n:term:max
    serF:term:max capF:term:max desCodeF:term:max desLenF:term:max desTimeF:term:max : term => `(
  mkPadQC $ℓ $Pt $w $hw $n [false]
    (fun g₀ =>
      let S0 := $serF g₀; let cap := $capF g₀
      codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap) ($desCodeF g₀) (5 + S0.len + 5) 5)
    (fun g₀ =>
      let S0 := $serF g₀
      (5 + S0.len + 5) + 5 + $desLenF g₀ + 12)
    (fun g₀ x =>
      let S0 := $serF g₀; let cap := $capF g₀
      let Lx := (S0.bits x).length + cap
      2 * (5 + S0.time x + 5) + Lx + 4 + $desTimeF g₀ cap + 12))

/-- Native `QueryCode` for `pubRed`, clamping `FsPubG` `.nat` leaves at `2 ^ 58 - 1`. -/
@[expose] def fsaeadPubQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n q : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)) :=
  mkStdPadQC ℓ Pt w hw n
    (fun g₀ => fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (fun g₀ => fsPubAnsCap ℓ q g₀)
    (fun g₀ => sLayPtDesCodeCap w hw (2 ^ 58 - 1) ((fsaeadPubTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))
    (fun g₀ => sLayPtDesLenCap w hw (2 ^ 58 - 1) ((fsaeadPubTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))
    (fun g₀ cap => ndesTD (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) w cap)

/-- Native `QueryCode` for `multiRed`, `multiRedAuth`, `slotSaltRed`, and `slotWireRed`. -/
@[expose] def slotOtccaQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)) :=
  mkStdPadQC ℓ Pt w hw n
    (fun g₀ => slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (fun g₀ => fsSlotAnsCap ℓ g₀)
    (fun g₀ => sLayPtDesCode w hw ((slotOtccaTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))
    (fun g₀ => sLayPtDesLen w hw ((slotOtccaTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))
    (fun _ cap => 66 * cap + 2 ^ 16)

/-- Native `QueryCode` for `lSaltRed`. -/
@[expose] def saltPrfQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)) :=
  mkStdPadQC ℓ Pt w hw n
    (fun _ => saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
    (fun _ => 2048)
    (fun g₀ => sLayPtDesCode w hw ((saltPrfTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt))))
    (fun g₀ => sLayPtDesLen w hw ((saltPrfTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt))))
    (fun _ cap => 66 * cap + 2 ^ 16)

/-- Native `QueryCode` for `lWireRed`. -/
@[expose] def wireOtccaQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)) :=
  mkPadQC ℓ Pt w hw n [false]
    (fun g₀ =>
      let lS := wireOtccaChalSerLen ℓ Pt w g₀; let cap := fsWireAnsCap ℓ n g₀
      codeQueryN (wireOtccaChalSerCode ℓ Pt w g₀) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw ((wireOtccaTargetIface ℓ Pt).cod g₀)
          (adm_noTbl _ (wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) lS 5)
    (fun g₀ => wireOtccaChalSerLen ℓ Pt w g₀ + 5 +
      sLayPtDesLen w hw ((wireOtccaTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)) + 12)
    (fun g₀ =>
      let cap := fsWireAnsCap ℓ n g₀
      let tailBits : ((wireOtccaTargetIface ℓ Pt).dom g₀).denote → Nat := match g₀ with
        | .enc => fun (_, hm) => ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
            (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).bits hm).length
        | .dec => fun (_, wc) => ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
            (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).bits wc).length
      fun x =>
        let qLen := 2 + 528 + tailBits x
        2 * (48 * qLen + 2 ^ 15) + (qLen + cap) + 4 + (66 * cap + 2 ^ 16) + 12)

/-- Native `QueryCode` for `prgRedZero` and `prgRedAuth`. -/
@[expose] def fsCoinQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsCoinPadIfaceR ℓ Pt C encT w hw) :=
  mkPadQC ℓ Pt w hw n [] (fun g₀ => nomatch g₀) (fun g₀ => nomatch g₀) (fun g₀ => nomatch g₀)

/-! ## 3. Bit-exact `TSerI` `SerNatOKP`, 2-stage native `RedCode2`, and `fsCompileCodeInst` -/

/-- **`nwTSerCode S0 regX` meets `SpkExtCode.SerNatOKP` with exact bit output `bs = S0.bits v`**. -/
theorem serNatOKP_of_nwTSerCode {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSerI w enc regQ t [])
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + S0.time v + 5) ≤ tS)
    (hc : BlockAt p o (nwTSerCode S0 regX o)) :
    SerNatOKP (spec := spec) w M enc p o (5 + S0.len + 5) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  have hFOK := nwTSer_serFOK (spec := spec) hw regQ_ge13 S0 M p o HB regX hc
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_⟩
  obtain ⟨g, hg⟩ := hFOK v
  have hvB : 5 + S0.time v + 5 ≤ tS / 2 := by have := htS v hvP; omega
  refine ⟨g, hg.mono ?_ ?_ hvB⟩
  · rintro c ⟨hpc, hR, -, hC, -, hHmax, hFit, -⟩
    exact ⟨hpc, hR, by omega, fits_mono hFit (by dsimp only; omega)⟩
  · rintro c c' ⟨_, -, hOut, hC, -, hHmax, hFit, -⟩
      ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
    have hKOut := hK regOut serKeepN_regOut_regQ
    have hKFp := hK regFp serKeepN_regFp_regQ
    have hKSt := hK regSt serKeepN_regSt_regQ
    subst hws
    have hpkLen := packBits_length hw (S0.bits v)
    dsimp only at hwlen; rw [hpkLen] at hwlen
    have hlen' : c'.data.regs regLen = (S0.bits v).length := by rwa [regLen_eq_regQ]
    refine ⟨hpc', ?_, ?_, by rw [hlen']; omega, hHp, hKFp, hKSt,
      fun a ha => by rw [hmem, hC, writeWords_below c.data.mem _ _ ha]⟩
    · simp only [haltOut]; rw [hmem, hKOut, hOut, hC, hlen']
      exact unpackWords_writeWords_packBits hw c.data.mem (c.data.regs regHp) (S0.bits v)
    · rw [hKOut, hOut, hlen']; exact fits_mono hFit (by omega)

/-- 1-bit stage-1 tagged serializer for `(.sum (fsaeadRatchetCodec ℓ Pt).R .unit)`. -/
@[expose] def fsRatchetPreBitTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    TSerI w (aEnc ℓ Pt) regQ (.sum (fsaeadRatchetCodec ℓ Pt).R .unit) [] :=
  tserUntaggedSum regQ_ge13
    (tserPrefixed regQ_ge13 [false] (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]))
    (tserPrefixed regQ_ge13 [true]
      (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [true])))

theorem fsRatchetPreBitTSer_bits_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) :
    (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl r) =
      false :: (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits r := rfl

theorem fsRatchetPreBitTSer_bits_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr ()) = [true] := rfl

local macro "mkPCN" pre:term:max suf:term:max offs:term:max dst:term:max room:term:max
    tPre:term:max tSuf:term:max xMax:term:max : term => `({
  pre := $pre, suf := $suf, ptr := regOut, len := regLen,
  offs := $offs, dst := $dst, room := $room, tPre := $tPre, tSuf := $tSuf, xMax := $xMax })

@[expose] def cdPCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Bt Ot : Ty S) : PhaseCode :=
  mkPCN (cc.des Bt 0 ++ stStoreCode FB)
    (cdLoadCode dst ++ (serPreCode ++ cc.ser Ot (cc.desLen Bt + 5 + lB + 4 + 2)))
    [0, 1] dst room (cc.tD + 5) (4 + (2 + cc.tS)) xMax

@[expose] def resPCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Yt Rt : Ty S) : PhaseCode :=
  mkPCN (cc.des Yt 0 ++ resGlue FB)
    (pairLoadCode dst ++ (serPreCode ++ cc.ser Rt (cc.desLen Yt + 11 + lB + 7 + 2)))
    [0, 1, 2] dst room (cc.tD + 11) (7 + (2 + cc.tS)) xMax

@[expose] def fin2PCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Bt Yt Ot : Ty S) : PhaseCode :=
  mkPCN (cc.des (.prod Bt Yt) 0 ++ finGlue FB)
    (finLoadCode dst ++ (serPreCode ++ cc.ser Ot (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2)))
    [0, 1, 2] dst room (cc.tD + 11) (3 + (2 + cc.tS)) xMax

@[expose] def prePCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Qt Rt Ct : Ty S) : PhaseCode :=
  mkPCN (cc.des Qt 0 ++ stStoreCode FB)
    (preLoadCode dst ++ (serPreCode ++ cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2)))
    [0, 1] dst room (cc.tD + 5) (15 + (2 + cc.tS)) xMax

/-- Bit-exact 6-phase `RedCode2`. -/
@[expose] def nativeRC2 {S : Sig} {O : ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : ReductionDsl.Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) : RedCode2 where
  init := initPCN ccI FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePCN ccP FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) Cd.Q Cd.R ch
  cd := cdPCN ccC FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPCN ccR FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R
  post := handlePCN ccO FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost) Cd.Q Cd.R
  fin := fin2PCN ccF FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

/-! ### Explicit frame/heap bases and `< 1024 * n`-slope phase budgets -/

@[expose] def fsFB (ℓ n : ℕ) : ℕ := sessQueryMaxSlot ℓ n + 64
@[expose] def fsHB (ℓ n : ℕ) : ℕ := fsFB ℓ n + 2 ^ 15
@[expose] def fsDst : ℕ := 4

@[expose] def fsPubTD (ℓ n : ℕ) : ℕ := 160 * n + 2 ^ 16 * ℓ + 2 ^ 32
@[expose] def fsPubXMax (ℓ n q : ℕ) : ℕ := 480 * n + 2 ^ 20 * ℓ + 2 ^ 37 * (fsQ q + 1)
@[expose] def fsPubTS (ℓ n q : ℕ) : ℕ := 220 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1)

@[expose] def fsOtherTD (ℓ n : ℕ) : ℕ := 280 * n + 2 ^ 16 * ℓ + 2 ^ 32
@[expose] def fsOtherXMax (ℓ n q : ℕ) : ℕ := 2048 * n + 2 ^ 21 * ℓ + 2 ^ 37 * (fsQ q + 1)
@[expose] def fsOtherTS (ℓ q : ℕ) : ℕ := 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1)

/-- 1-stage `CodecCode` for `pubRed` (`FsG Pt ℓ`, `fsaeadPubCodec`). -/
@[expose] def fsPubCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hnt := adm_noTbl _ (fsPubQL_adm (ℓ := ℓ) (Pt := Pt))
  oneStageGameCodecCode w hw
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (.inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w [])) (fsPubTD ℓ n) (fsPubTS ℓ n q)

/-- 1-stage `CodecCode` for `slotSaltRed`, `lSaltRed`, `slotWireRed`, and `lWireRed`. -/
@[expose] def fsSlotCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hnt := adm_noTbl _ (slotQ_adm (ℓ := ℓ) (Pt := Pt))
  oneStageGameCodecCode w hw
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (.inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w)) (fsOtherTD ℓ n) (fsOtherTS ℓ q)

/-- Assemble the 6 per-phase `CodecCode`s of a 2-stage `FsPubG` reduction. -/
@[expose] def fsRatchet2StageRC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (w : ℕ) (hw : 0 < w) (n q : ℕ)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : RedCode2 :=
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  let sPre := fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  let tD0 : ℕ := 2 ^ 20
  let tS0 : ℕ := 2 ^ 16
  let mkFlat {t₁ t₂} (ht₁ : t₁.NoTbl) (s : TSerI w (aEnc ℓ Pt) regQ t₂ []) (tD tS : ℕ) :=
    singlePhaseCodecCode (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t₁ ht₁)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw t₁ ht₁)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw t₁ ht₁)
      (nwTSerCode s regX) (5 + s.len + 5) (nwTSerCode_length s regX) tD tS
  let mkAssoc {t₂} (s : TSerI w (aEnc ℓ Pt) regQ t₂ []) (tD tS : ℕ) :=
    singlePhaseCodecCode (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
      (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
      (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
      (nwTSerCode s regX) (5 + s.len + 5) (nwTSerCode_length s regX) tD tS
  let xM := fsOtherXMax ℓ n q
  nativeRC2 E EC R
    (mkFlat hrIn sUnit tD0 tS0) (mkAssoc sPre (fsOtherTD ℓ n) (fsOtherTS ℓ q))
    (mkFlat (t₁ := .bool) trivial sUnit tD0 tS0)
    (mkFlat (t₁ := .unit) trivial sR tD0 (fsOtherTS ℓ q))
    (mkAssoc sR (fsOtherTD ℓ n) (fsOtherTS ℓ q))
    (mkFlat (t₁ := .prod .bool .unit) ⟨trivial, trivial⟩ sBool tD0 tS0)
    (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM xM xM xM

local macro "mkFs1" E:term:max EC:term:max W:term:max iface:term:max red:term:max
    cc:term:max FB:term:max HB:term:max xM:term:max ℓ:term:max Pt:term:max C:term:max
    encT:term:max w:term:max hw:term:max : term => `(
  let RL := fsLiftRest1 $ℓ $Pt $C $encT $W ($iface $ℓ $Pt $w $hw)
    (reSampR (fsSampFn $ℓ $Pt $w $hw) $red)
  { B := 35, E := $E, EC := $EC, rc := nativeRC $E $EC RL $cc $FB $HB fsDst $xM $xM $xM })

/-- **Concrete `FsCompileCodeR` bundle for `LinkSlices.FsSlice.fs`** across all 9 FS reductions. -/
@[expose] def fsCompileCodeInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (w : ℕ) (hw : 0 < w) (n q : ℕ) : FsCompileCodeR ℓ Pt C encT w hw :=
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
  let E_full := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let E_wire := fsEMF0 ℓ Pt C encT w
  let EC_pub := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw)
    (fsaeadPubQC ℓ Pt C encT w hw n q) concreteCompMapCfmCode
  let EC_slot := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw)
    (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_salt := asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw)
    (saltPrfQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_wire := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw)
    (wireOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_coin := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw)
    (fsCoinQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let FB := fsFB ℓ n; let HB := fsHB ℓ n
  let ccPub := fsPubCC ℓ Pt w hw n q; let ccSlot := fsSlotCC ℓ Pt w hw n q
  let xPub := fsPubXMax ℓ n q; let xOth := fsOtherXMax ℓ n q
  let mkCoin2 R :=
    let RL := fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)
    { B := 35, E := E_full, EC := EC_coin,
      rc := fsRatchet2StageRC (.prod BV256 BV256) ⟨trivial, trivial⟩ w hw n q E_full EC_coin RL }
  let mkSlot2 R :=
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) R)
    { B := 35, E := E_full, EC := EC_slot,
      rc := fsRatchet2StageRC .unit trivial w hw n q E_full EC_slot RL }
  { pubRed := mkFs1 E_full EC_pub (FsPubG Pt ℓ) fsaeadPubTargetIfaceR R0.pubRed
      ccPub FB HB xPub ℓ Pt C encT w hw
    prgRedZero := fun m => mkCoin2 (R0.prgRedZero m)
    multiRed := fun la => mkSlot2 (R0.multiRed la)
    slotSaltRed := fun m => mkFs1 E_full EC_slot (SlotG Pt ℓ) slotOtccaTargetIfaceR
      (R0.slotSaltRed m) ccSlot FB HB xOth ℓ Pt C encT w hw
    lSaltRed := mkFs1 E_full EC_salt SaltPrfG saltPrfTargetIfaceR R0.lSaltRed
      ccSlot FB HB xOth ℓ Pt C encT w hw
    slotWireRed := fun m => mkFs1 E_full EC_slot (SlotG Pt ℓ) slotOtccaTargetIfaceR
      (R0.slotWireRed m) ccSlot FB HB xOth ℓ Pt C encT w hw
    lWireRed := mkFs1 E_wire EC_wire (WireG ℓ) wireOtccaTargetIfaceR R0.lWireRed
      ccSlot FB HB xOth ℓ Pt C encT w hw
    prgRedAuth := fun m => mkCoin2 (R0.prgRedAuth m)
    multiRedAuth := fun la => mkSlot2 (R0.multiRedAuth la) }

end Computational.Proofs.WordRAM.Session.FsCodeDefs
