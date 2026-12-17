/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftCompilePad  -- proof-setup: allow-public-import statements mention padIface/padWireSurj/fsCover/coinWireBij
public import Computational.Proofs.WordRAM.Session.FsWireSurj  -- proof-setup: allow-public-import statements mention fsaeadPubWireBij/slotOtccaWireBij/saltPrfWireBij/wireOtccaSurj
public import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound  -- proof-setup: allow-public-import statements mention FsCostedReds/evalTwoStage1

/-!
# Word-RAM Session FS family padded interfaces, code bundles, and DSL maps (`FsAssembly`, SC2)

Untrusted, proofs only. Defines the padded FS assumption/coin tables, interfaces, wire surjections,
lifting helpers (`fsLiftRest1`, `fsLiftRest2`, `fsLiftCoin2`), compiler code witnesses
(`FsAdv1Code`, `FsAdv2Code`), and plain DSL adversary maps `fsDslMaps`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsAssembly

open OracleComp OracleSpec
open _root_.MainSecurity (OracleRAMTransducer TwoStageRAMTransducer)
open _root_.ReductionDsl (Ty Iface GameCodec CostedReduction TwoStageCostedReduction atomicSig
  atomicFsOps coinOnlyBaseIface)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsCostedReds evalTwoStage1)
open _root_.CryptoVerification.E2E (FsMaps)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl fsTbl)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov fsCover padRestL padIface coinEmb
  primEmbR padRestC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (padWireSurj)

section Defs

variable (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey)

/-- `fsTbl` through the middle assumption-target embedding `TEmbed.primL`. -/
abbrev fsTblAdv {ιW : Type} (W : OracleSpec ιW) :=
  fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT

/-- `fsCover` through `TEmbed.primL`. -/
abbrev fsCovAdv {ιW : Type} (W : OracleSpec ιW) :=
  fsCover ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT

/-- Padded lifted interface for an FS assumption-target reduction over `I`. -/
abbrev fsPadIface {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  padIface ℓ Pt W (fsCovAdv ℓ Pt C encT W) I

/-- Padded wire surjection for an FS assumption-target reduction over `I`. -/
@[expose] def fsPadSurj {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireSurj W I) :
    WireSurj (sessPrimSpec ℓ Pt + W) (fsPadIface ℓ Pt C encT W I) :=
  padWireSurj ℓ Pt W (fsCovAdv ℓ Pt C encT W) I hI

/-- Padded single-stage lift of an FS assumption-target reduction. -/
@[expose, reducible] def fsLiftRest1 {ιW κ : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .bool) :=
  liftRestRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I)
    (padRestL ℓ Pt W fsCov) R

/-- Padded two-stage lift of an FS assumption-target reduction. -/
@[expose, reducible] def fsLiftRest2 {ιW κ : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .unit .unit .bool) :=
  liftRestRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I)
    (padRestL ℓ Pt W fsCov) R

/-- `fsTbl` through `primEmbR` for coin-target FS reductions. -/
abbrev fsTblCoin := fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT

/-- `fsCover` through `primEmbR` for coin-target FS reductions. -/
abbrev fsCovCoin := fsCover ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT

/-- Padded two-stage lift of a coin-target FS reduction over `coinOnlyBaseIface`. -/
@[expose, reducible] def fsLiftCoin2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) G Cd rIn aIn
      .bool .unit .unit .bool) :=
  liftRestRed2 (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
    (noStbl (coinOnlyBaseIface ℓ Pt)) (padRestC ℓ Pt fsCov) R

/-- Compiler hole-code witness for a single-stage FS assumption-target reduction. -/
structure FsAdv1Code {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  B : Nat
  E : ExtCode (atomicFsOps ℓ Pt C encT)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
  rc : RedCode

/-- Compile a single-stage FS assumption-target reduction with `cd` at word width `w`. -/
@[expose] def FsAdv1Code.compile {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (cd : FsAdv1Code ℓ Pt C encT W I) (w : Nat)
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .bool) :
    OracleRAMTransducer :=
  compileRedB cd.B w cd.E cd.EC (fsLiftRest1 ℓ Pt C encT W I R) cd.rc

/-- Compiler hole-code witness for a two-stage FS assumption-target reduction. -/
structure FsAdv2Code {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  B : Nat
  E : ExtCode (atomicFsOps ℓ Pt C encT)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
  rc : RedCode2

/-- Compile a two-stage FS assumption-target reduction with `cd` at word width `w`. -/
@[expose] def FsAdv2Code.compile {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (cd : FsAdv2Code ℓ Pt C encT W I) (w : Nat)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .unit .unit .bool) :
    TwoStageRAMTransducer :=
  compileRed2B cd.B w cd.E cd.EC (fsLiftRest2 ℓ Pt C encT W I R) cd.rc

end Defs

/-- Plain DSL adversary maps of an `FsCostedReds` bundle at FS query fuel `qR`
(definitionally identical to `DslMaps.fsDslMaps`). -/
@[expose] def fsDslMaps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} (qR : ℕ)
    (R : FsCostedReds C protoSignalCodec ℓ encT idOf) : FsMaps Pt ℓ where
  pubRed A := R.pubRed.eval (fun _ => A) ()
  prgRedZero m A := fun mt => evalTwoStage1 (R.prgRedZero m) qR false (fun _ => A) mt
  multiRed la A := evalTwoStage1 (R.multiRed la) qR false (fun _ => A) ()
  slotSaltRed m A := (R.slotSaltRed m).eval (fun _ => A) ()
  lSaltRed A := R.lSaltRed.eval (fun _ => A) ()
  slotWireRed m A := (R.slotWireRed m).eval (fun _ => A) ()
  lWireRed A := R.lWireRed.eval (fun _ => A) ()
  prgRedAuth m A := fun mt => evalTwoStage1 (R.prgRedAuth m) qR false (fun _ => A) mt
  multiRedAuth la A := evalTwoStage1 (R.multiRedAuth la) qR false (fun _ => A) ()

end Computational.Proofs.WordRAM.Session.FsAssembly
