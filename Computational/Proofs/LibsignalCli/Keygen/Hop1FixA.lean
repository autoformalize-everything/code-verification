/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
-- proof-setup: allow-public-import (CliToModelAdapterProg, CliToModelAdapterProgHonest, BhG in exposed defs)
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
-- proof-setup: allow-public-import (TargetAdvPerInstanceBounded in exported theorem statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1

/-!
# `keygen` Hop-1 Word-RAM DSL Adapter

Extends `Hop1AdapterList.cliAdapterHop1Prog` on the existing `e2eAdapterOps` and `e2eBhAdapterIface`
without introducing new `E2EPureOp` constructors:
1. **RFC 7748 2-byte scalar clamping (`clampScalar25519Expr`)** on `.corrResp` and `.spkSkResp`
   (`b0' = 8 * (b0 / 8)`, `b31' = (b31 % 64) + 64` via `byte1ToNatE` and `u32BeBytes`).
2. **Exact 1-based ↔ 0-based `UInt32` pre-key ID bijection (`±1 mod 2^32`)** across `.genSPK`,
   `.initiateOPK`/`.initiateNoOPK`, `.acceptOPK`/`.acceptNoOPK`, and `PreKeySignalMessage` headers,
   keeping `S` verbatim on the RHS of `CliAbstractKeygenConclusion`.
3. **Uninitialized-principal `.genOPK` guard:** returns `.noneResp` locally (0 `BhG` queries) when
   `u` has not yet been initialized via `.initPrin u`, matching `cliDrvKeygenKiM`.
4. **Uniform `randRegId_u` and field-5 `PreKeySignalMessage` rewrite:** on `.initPrin u`, samples
   `BitVec 256` via `Comp.sample E2EUnifBase.bv256` (compiled macro-free to `RAMInstr.rand` by
   `UnifSampRandAtomic`, preserving `Q_step = ⟨0, 1, 0, 0⟩`), extracts its uniform low 32 bits,
   records `(randRegIdA, randRegIdB, hdr1)` in `adapterInstMetaT` (so `adapterCrArm`, `tr`, `ch`
   work verbatim) and `(origRegIdA, hdr0)` in `origInstMetaTbl`, and rewrites partnered Bob
   `PreKeySignalMessage`s back to `wrapPreKeyWire (origRegIdA, hdr0, inner)` before forwarding to
   unchanged `BhG S ℓ`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1FixA

open scoped BigOperators
open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Expr Ty Var)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (
  BHDRCtlQuery CliGameAdversary CliGameAdversaryPerInstanceBounded CliToModelAdapterProg
  SetupMatchesKeygen cliGameAdversaryReassoc
)
open CryptoVerification.E2E.RAM (BhG)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (
  B BV256 BV512 E2EAdapterTag E2EUnifBase FinT PB PU32 PlainT U32 bundleT e2eAdapterOps e2eSig hdrT
  keyIndQT keyIndRT recvResultT sidT smQT
)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (
  adapterCodecHom adapterIfaceHom adapterOpsHom mapCostedReduction
)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (
  opkOkPredExpr sidEqExpr
)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (
  CliToModelAdapterProgHonest bhCtlUnStart byte1ToNatE capOkBytesExpr cliQuery e2eBhAdapterCodec
  e2eBhAdapterIface initRegIdExpr isEmptyBytesExpr
)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (
  adapterCrArm adapterInstMetaT adapterNoneSmRespExpr adapterPureOp adapterStateTy
)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (
  M_id_on M_opk_on M_send_on M_spk_on
)

/-! ## 1. Pure DSL helpers: clamping, `BV256 → U32`, and `±1` `UInt32` pre-key ID shifts -/

/-- Extract byte `k` (`k < 32`) of a `B 32` expression as a `Nat ∈ [0..255]` using `byte1ToNatE`. -/
@[expose] def byteAt32ToNatExpr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (bs : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (k : ℕ) :
    Expr (e2eAdapterOps ℓ decT encT) Γ .nat :=
  byte1ToNatE
    (adapterPureOp (.bytesTakeK 32 1)
      (adapterPureOp (.bytesDrop 32) (.pair (.nat k) bs)))

/-- Encode a `Nat` (`< 256`) as a 1-byte `B 1` expression via `u32BeBytes`. -/
@[expose] def natToByte1Expr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (e2eAdapterOps ℓ decT encT) Γ .nat) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (B 1) :=
  adapterPureOp (.bytesTakeK 4 1)
    (adapterPureOp (.bytesDrop 4)
      (.pair (.nat 3) (adapterPureOp .u32BeBytes (adapterPureOp .u32OfNat n))))

/-- RFC 7748 2-byte scalar clamping (`b0' = b0 &&& 0xF8`, `b31' = (b31 &&& 0x7F) ||| 0x40`) on
32-byte `PB 32` values using only existing `e2eAdapterOps` (leaves non-32-byte inputs unchanged). -/
@[expose] def clampScalar25519Expr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (sk : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 32)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (PB 32) :=
  .letE sk
    (.letE (adapterPureOp (.pbytesToBytes 32) .v0)
      (.ite (.eqN (adapterPureOp (.bytesLen 32) .v0) (.nat 32))
        (let b0 := byteAt32ToNatExpr .v0 0
         let b0' := Expr.mulK 8 (.divK 8 b0)
         let b0Byte := natToByte1Expr b0'
         let mid := adapterPureOp (.bytesTakeK 32 30)
           (adapterPureOp (.bytesDrop 32) (.pair (.nat 1) .v0))
         let b31 := byteAt32ToNatExpr .v0 31
         let b31' := Expr.add (.modK 64 b31) (.nat 64)
         let b31Byte := natToByte1Expr b31'
         adapterPureOp (.bytesToPbytes 32)
           (adapterPureOp (.bytesCat 31 1)
             (.pair (adapterPureOp (.bytesCat 1 30) (.pair b0Byte mid)) b31Byte)))
        .v1))

/-- Extract the uniform little-endian 32-bit `U32` from the first 4 bytes of a uniform `BV256`. -/
@[expose] def bv256LowU32Expr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (r : Expr (e2eAdapterOps ℓ decT encT) Γ BV256) :
    Expr (e2eAdapterOps ℓ decT encT) Γ U32 :=
  .letE (adapterPureOp .bv256ToBytes32 r)
    (let b0 := byteAt32ToNatExpr .v0 0
     let b1 := byteAt32ToNatExpr .v0 1
     let b2 := byteAt32ToNatExpr .v0 2
     let b3 := byteAt32ToNatExpr .v0 3
     adapterPureOp .u32OfNat
       (.add b0 (.mulK 256 (.add b1 (.mulK 256 (.add b2 (.mulK 256 b3)))))))

/-- Shift a `PU32` pre-key ID up by `+1 mod 2^32` (0-based model → 1-based `keygen`). -/
@[expose] def shiftPu32UpExpr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ decT encT) Γ PU32) :
    Expr (e2eAdapterOps ℓ decT encT) Γ PU32 :=
  adapterPureOp .u32ToPu32
    (adapterPureOp .u32Add (.pair (adapterPureOp .pu32ToU32 x) (adapterPureOp (.u32Lit 1#32) .unit)))

/-- Shift a `PU32` pre-key ID down by `-1 mod 2^32` (1-based `keygen` → 0-based model). -/
@[expose] def shiftPu32DownExpr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ decT encT) Γ PU32) :
    Expr (e2eAdapterOps ℓ decT encT) Γ PU32 :=
  adapterPureOp .u32ToPu32
    (adapterPureOp .u32Sub (.pair (adapterPureOp .pu32ToU32 x) (adapterPureOp (.u32Lit 1#32) .unit)))

/-- Shift `spkId`, `pqspkId`, and `opkB?` IDs in a `bundleT` up by `+1`. -/
@[expose] def shiftBundleUpExpr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ decT encT) Γ bundleT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ bundleT :=
  .letE b
    (.pair (.fst .v0)
      (.pair (shiftPu32UpExpr (.fst (.snd .v0)))
        (.pair (.fst (.snd (.snd .v0)))
          (.pair (.fst (.snd (.snd (.snd .v0))))
            (.pair
              (.caseOpt (.fst (.snd (.snd (.snd (.snd .v0)))))
                .none
                (.some (.pair (shiftPu32UpExpr (.fst .v0)) (.snd .v0))))
              (.pair (shiftPu32UpExpr (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))))
                (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))))))

/-- Shift `spkId`, `pqspkId`, and `opkB?` IDs in a `bundleT` down by `-1`. -/
@[expose] def shiftBundleDownExpr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ decT encT) Γ bundleT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ bundleT :=
  .letE b
    (.pair (.fst .v0)
      (.pair (shiftPu32DownExpr (.fst (.snd .v0)))
        (.pair (.fst (.snd (.snd .v0)))
          (.pair (.fst (.snd (.snd (.snd .v0))))
            (.pair
              (.caseOpt (.fst (.snd (.snd (.snd (.snd .v0)))))
                .none
                (.some (.pair (shiftPu32DownExpr (.fst .v0)) (.snd .v0))))
              (.pair (shiftPu32DownExpr (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))))
                (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))))))

/-- Shift `spkId`, `opkId?`, and `pqspkId` in a `hdrT` up by `+1`. -/
@[expose] def shiftHdrUpExpr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ decT encT) Γ hdrT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ hdrT :=
  .letE h
    (.pair (.fst .v0)
      (.pair (.fst (.snd .v0))
        (.pair (shiftPu32UpExpr (.fst (.snd (.snd .v0))))
          (.pair
            (.caseOpt (.fst (.snd (.snd (.snd .v0))))
              .none
              (.some (shiftPu32UpExpr .v0)))
            (.pair (shiftPu32UpExpr (.fst (.snd (.snd (.snd (.snd .v0))))))
              (.snd (.snd (.snd (.snd (.snd .v0))))))))))

/-- Shift `spkId`, `opkId?`, and `pqspkId` in a `hdrT` down by `-1`. -/
@[expose] def shiftHdrDownExpr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ decT encT) Γ hdrT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ hdrT :=
  .letE h
    (.pair (.fst .v0)
      (.pair (.fst (.snd .v0))
        (.pair (shiftPu32DownExpr (.fst (.snd (.snd .v0))))
          (.pair
            (.caseOpt (.fst (.snd (.snd (.snd .v0))))
              .none
              (.some (shiftPu32DownExpr .v0)))
            (.pair (shiftPu32DownExpr (.fst (.snd (.snd (.snd (.snd .v0))))))
              (.snd (.snd (.snd (.snd (.snd .v0))))))))))

/-- Translate a 1-based `KeyIndQuery` from `A` into the 0-based `KeyIndQuery` expected by `BhG`. -/
@[expose] def translateKeyIndQDownExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S) :=
  .caseSum kq (.inl .v0)
    (.caseSum .v0 (.inr (.inl .v0))
      (.caseSum .v0 (.inr (.inr (.inl .v0)))
        (.caseSum .v0 (.inr (.inr (.inr (.inl .v0))))
          (.caseSum .v0
            (.inr (.inr (.inr (.inr (.inl
              (.pair (.fst .v0) (.pair (.fst (.snd .v0))
                (shiftBundleDownExpr (.snd (.snd .v0))))))))))
            (.caseSum .v0
              (.inr (.inr (.inr (.inr (.inr (.inl
                (.pair (.fst .v0) (.pair (.fst (.snd .v0))
                  (shiftBundleDownExpr (.snd (.snd .v0)))))))))))
              (.caseSum .v0
                (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                  (.pair (.fst .v0) (.pair (.fst (.snd .v0))
                    (.pair (.fst (.snd (.snd .v0)))
                      (shiftHdrDownExpr (.snd (.snd (.snd .v0))))))))))))))
                (.caseSum .v0
                  (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                    (.pair (.fst .v0) (.pair (.fst (.snd .v0))
                      (.pair (.fst (.snd (.snd .v0)))
                        (shiftHdrDownExpr (.snd (.snd (.snd .v0)))))))))))))))
                  (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .v0)))))))))))))))

/-- Translate a 0-based `KeyIndResponse` from `BhG` into the 1-based clamped `KeyIndResponse`
observed by `A` in `cliPqExpWithKeygen`. -/
@[expose] def translateKeyIndRUpExpr {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT :=
  .caseSum kr (.inl .v0)
    (.caseSum .v0 (.inr (.inl .v0))
      (.caseSum .v0 (.inr (.inr (.inl .v0)))
        (.caseSum .v0
          (.inr (.inr (.inr (.inl
            (.pair (clampScalar25519Expr (.fst .v0)) (clampScalar25519Expr (.snd .v0)))))))
          (.caseSum .v0
            (.inr (.inr (.inr (.inr (.inl (shiftBundleUpExpr .v0))))))
            (.caseSum .v0
              (.inr (.inr (.inr (.inr (.inr (.inl (shiftHdrUpExpr .v0)))))))
              (.caseSum .v0
                (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                  (.pair (.fst .v0) (shiftHdrUpExpr (.snd .v0))))))))))
                (.caseSum .v0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .v0))))))))
                  (.caseSum .v0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .v0)))))))))
                    (.caseSum .v0
                      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .v0))))))))))
                      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                        (clampScalar25519Expr .v0))))))))))))))))))))

/-! ## 2. Extended mirror state (`drvMirrorKeygenTy`) and `startDR` guard -/

/-- Extended `keygen` mirror state:
`(prinsWithRegId, (bundles, (opks, (sends0Based, origInstMetaTbl))))`. -/
@[expose, reducible] def drvMirrorKeygenTy (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (.list (.prod (FinT S.N_id) (.prod (PB 32) U32)))
    (.prod (.list (.prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568))))
      (.prod
        (.list (.prod (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) (PB 32)))
        (.prod
          (.list (.prod (sidT S) (.prod bundleT hdrT)))
          (.tbl (.opt (.prod U32 hdrT))))))

/-- Full state of `cliAdapterHop1KeygenProg`, keeping `adapterStateTy` layout so `adapterCrArm`
is reused verbatim. -/
@[expose, reducible] def cliAdapterKeygenStateTy (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  adapterStateTy (drvMirrorKeygenTy S ℓ)

/-- True iff `kq` is `.genOPK u j o` for a principal `u` not yet present in `prins`. -/
@[expose] def isUninitGenOpkExpr (S : Setup) (b : QueryBudget) {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ .bool :=
  .letE drv
    (.caseSum (kq.rename Var.succ) (.bool false)
      (.caseSum .v0 (.bool false)
        (.caseSum .v0 (.bool false)
          (.caseSum .v0
            (.not (.anyB (M_id_on S b) (.fst .v4)
              (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) (.fst .v1)))))
            (.bool false)))))

/-- Extract the initiator principal `Fin S.N_id` from a `sendOPK`/`sendNoOPK` `sidT S` (returns
`none` on responder session IDs). -/
@[expose] def sidInitPrinExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (.opt (FinT S.N_id)) :=
  .caseSum sid (.some (.fst .v0))
    (.caseSum .v0 (.some (.fst .v0)) .none)

/-- Mirror update on non-`.initPrin` online `KeyInd` queries (`bundles`, `opks`, `sends`),
clamped at `M_*_on S b` and preserving `prins` and `origInstMetaTbl`. -/
@[expose] def stepBaseMirrorKeygenNonInitExpr (S : Setup) (b : QueryBudget) {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorKeygenTy S ℓ) :=
  .letE (.pair drv (.pair kq kr))
    (.caseSum (.fst (.snd .v0))
      (.fst .v1)
      (.caseSum .v0
        (.fst .v2)
        (.caseSum .v0
          (.caseSum (.snd (.snd .v3))
            (.fst .v4)
            (.caseSum .v0
              (.fst .v5)
              (.caseSum .v0
                (.fst .v6)
                (.caseSum .v0
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorKeygenTy S ℓ) :=
                       .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                     let spkB := .fst (.snd (.snd .v0))
                     let pqspkB := .fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
                     .pair (.fst dE)
                       (.pair
                         (.take (.nat (M_spk_on S b))
                           (.cons (.pair .v5 (.pair spkB pqspkB)) (.fst (.snd dE))))
                         (.snd (.snd dE))))
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
          (.caseSum .v0
            (.caseSum (.snd (.snd .v4))
              (.fst .v5)
              (.caseSum .v0
                (.fst .v6)
                (.caseSum .v0
                  (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorKeygenTy S ℓ) :=
                     .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
                   .pair (.fst dE)
                     (.pair (.fst (.snd dE))
                       (.pair
                         (.take (.nat (M_opk_on S b))
                           (.cons (.pair .v3 .v0) (.fst (.snd (.snd dE)))))
                         (.snd (.snd (.snd dE))))))
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.caseSum .v0
              (.caseSum (.snd (.snd .v5))
                (.fst .v6)
                (.caseSum .v0
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                    (.caseSum .v0
                      (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                      (.caseSum .v0
                        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                          (.succ .zero))))))))))))
                        (.caseSum .v0
                          (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorKeygenTy S ℓ) :=
                             .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                               (.succ .zero))))))))))))
                           let uib := .v6
                           let sidE : Expr (e2eAdapterOps ℓ decT encT) _ (sidT S) :=
                             .inl (.pair (.fst uib) (.fst (.snd uib)))
                           let bndE := .snd (.snd uib)
                           .pair (.fst dE)
                             (.pair (.fst (.snd dE))
                               (.pair (.fst (.snd (.snd dE)))
                                 (.pair
                                   (.take (.nat (M_send_on S b))
                                     (.cons (.pair sidE (.pair bndE .v0))
                                       (.fst (.snd (.snd (.snd dE))))))
                                   (.snd (.snd (.snd (.snd dE))))))))
                          (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                            (.succ .zero)))))))))))))))))))
              (.caseSum .v0
                (.caseSum (.snd (.snd .v6))
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                    (.caseSum .v0
                      (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                      (.caseSum .v0
                        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                          (.succ .zero))))))))))))
                        (.caseSum .v0
                          (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                            (.succ .zero)))))))))))))
                          (.caseSum .v0
                            (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorKeygenTy S ℓ) :=
                               .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                                 (.succ (.succ .zero)))))))))))))
                             let uib := .v6
                             let sidE : Expr (e2eAdapterOps ℓ decT encT) _ (sidT S) :=
                               .inr (.inl (.pair (.fst uib) (.fst (.snd uib))))
                             let bndE := .snd (.snd uib)
                             .pair (.fst dE)
                               (.pair (.fst (.snd dE))
                                 (.pair (.fst (.snd (.snd dE)))
                                   (.pair
                                     (.take (.nat (M_send_on S b))
                                       (.cons (.pair sidE (.pair bndE .v0))
                                         (.fst (.snd (.snd (.snd dE))))))
                                     (.snd (.snd (.snd (.snd dE))))))))
                            (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                              (.succ (.succ .zero))))))))))))))))))))
                (.fst .v6)))))))

/-- `startDR` promotion guard returning both the 1-based `keygen` `adapterInstMetaT` (with
`(randRegIdA, randRegIdB, hdr1)`) and the 0-based `BhG` `(origRegIdA, hdr0)`. -/
@[expose] def guardPromoteKeygenExpr (S : Setup) (b : QueryBudget) {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (.opt (.prod adapterInstMetaT (.prod U32 hdrT))) :=
  .letE (.pair drv sid)
    (.caseOpt
      (.findB (M_send_on S b) (.fst (.snd (.snd (.snd (.fst .v0)))))
        (sidEqExpr (.fst .v0) (.snd .v1)))
      .none
      (.caseOpt
        (.findB (M_spk_on S b) (.fst (.snd (.fst .v1)))
          (let bnd := .fst (.snd .v1)
           let hdr := .snd (.snd .v1)
           let bndSpkB := .fst (.snd (.snd bnd))
           let bndPqspkB := .fst (.snd (.snd (.snd (.snd (.snd (.snd bnd))))))
           let hdrSpkId := .fst (.snd (.snd hdr))
           let hdrPqspkId := .fst (.snd (.snd (.snd (.snd hdr))))
           let jU32 := adapterPureOp .pu32OfNat (adapterPureOp (.finVal S.N_recv) (.snd (.fst .v0)))
           .and (adapterPureOp (.pbytesEq 32 32) (.pair (.fst (.snd .v0)) bndSpkB))
             (.and (adapterPureOp (.pbytesEq 1568 1568) (.pair (.snd (.snd .v0)) bndPqspkB))
               (.and (adapterPureOp .pu32Eq (.pair hdrSpkId jU32))
                     (adapterPureOp .pu32Eq (.pair hdrPqspkId jU32))))))
        .none
        (.caseOpt
          (.findB (M_id_on S b) (.fst (.fst .v2))
            (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) (.fst (.fst .v1))))
                  (adapterPureOp (.pbytesEq 32 32)
                    (.pair (.fst (.snd .v0)) (.fst (.fst (.snd .v2)))))))
          .none
          (let bndOpkOpt := .fst (.snd (.snd (.snd (.snd (.fst (.snd .v2))))))
           let opkOk : Expr (e2eAdapterOps ℓ decT encT) _ .bool :=
             .caseOpt bndOpkOpt
               (.bool true)
               (.anyB (M_opk_on S b) (.fst (.snd (.snd (.fst .v4))))
                 (let u' := .fst (.fst .v0)
                  let j' := .fst (.snd (.fst .v0))
                  let o := .snd (.snd (.fst .v0))
                  let pk := .snd .v0
                  let opkId := .fst .v1
                  let opkPk := .snd .v1
                  let u_resp := .fst (.fst .v3)
                  let j_resp := .snd (.fst .v3)
                  let oVal := adapterPureOp (.finVal S.N_opk) o
                  .and (adapterPureOp (.finEq S.N_id) (.pair u' u_resp))
                    (.and (adapterPureOp (.finEq S.N_recv) (.pair j' j_resp))
                      (.and (adapterPureOp .pu32Eq (.pair (adapterPureOp .pu32OfNat oVal) opkId))
                        (.and (.eqN oVal (adapterPureOp .pu32ToNat opkId))
                              (adapterPureOp (.pbytesEq 32 32) (.pair pk opkPk)))))))
           .ite opkOk
             (let randRegIdB := .snd (.snd .v0)
              let origRegIdA := initRegIdExpr (.snd .v3)
              let randRegIdA : Expr (e2eAdapterOps ℓ decT encT) _ U32 :=
                .caseOpt (sidInitPrinExpr (.snd .v3))
                  origRegIdA
                  (.caseOpt
                    (.findB (M_id_on S b) (.fst (.fst .v4))
                      (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) .v1)))
                    (origRegIdA.rename Var.succ)
                    (.snd (.snd .v0)))
              let hdr0 := .snd (.snd .v2)
              let hdr1 := shiftHdrUpExpr hdr0
              .some (.pair
                (.pair (.pair randRegIdA (.pair randRegIdB (.pair randRegIdA hdr1))) (.bool false))
                (.pair origRegIdA hdr0)))
             .none))))

/-! ## 3. Handler arms: `.ki`/`.ctl`, `.tr`, `.ch`, `.dl`, `.ij`, `.cr` -/

/-- `.ki` / `.ctl` arm of `cliAdapterHop1KeygenProg`:
* `.roQuery` fast path (zero mirror cost);
* uninitialized `.genOPK u j o` returns `.noneResp` locally (zero `BhG` queries);
* `.initPrin u` samples uniform `randRegId_u` via `Comp.sample E2EUnifBase.bv256`;
* translates `KeyIndQuery` `1 → 0` down and `KeyIndResponse` `0 → 1` + RFC 7748 clamping up;
* `.startDR` populates both `σ.1[idx]` (`randRegIdA, randRegIdB, hdr1`) and `origInstMetaTbl[idx]`
  (`origRegIdA, hdr0`). -/
@[expose] def cliAdapterKiOrCtlArmHop1Keygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)) :=
  .caseSum .v0
    (.ite (isRoQueryExpr .v0)
      (.bind (cliQuery E2EAdapterTag.ki .v0)
        (.ret (.pair (.inl (.inl .v0)) .v3)))
      (.ite (isUninitGenOpkExpr S b (.snd (.snd .v2)) .v0)
        (.ret (.pair (.inl (.inl (.inl .unit))) .v2))
        (.caseSum .v0
          -- `.initPrin u`: forward, and on `.initPrinResp ik s` sample `randRegId_u`
          (.bind (cliQuery E2EAdapterTag.ki (.inl .v0))
            (.caseSum .v0
              (.ret (.pair (.inl (.inl (.inl .v0))) .v5))
              (.caseSum .v0
                (.bind (.sample (I := e2eBhAdapterIface S ℓ) (.base E2EUnifBase.bv256) .unit)
                  (let randReg := bv256LowU32Expr .v0
                   let ikPk := Expr.fst .v1
                   let uVar := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ (.succ (.succ .zero))))
                   let σVar := Expr.var (O :=
                     e2eAdapterOps ℓ decT encT) (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
                   let drv := Expr.snd (.snd σVar)
                   let drv' := Expr.pair
                     (.take (.nat (M_id_on S b)) (.cons (.pair uVar (.pair ikPk randReg)) (.fst drv)))
                     (.snd drv)
                   .ret (.pair (.inl (.inl (.inr (.inl .v1))))
                     (.pair (.fst σVar) (.pair (.fst (.snd σVar)) drv')))))
                (.ret (.pair (.inl (.inl (translateKeyIndRUpExpr .v2)))
                  (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          -- all other online `KeyInd` queries: shift query down, mirror, shift/clamp response up
          (.bind (cliQuery E2EAdapterTag.ki (translateKeyIndQDownExpr (.inr .v0)))
            (.ret (.pair (.inl (.inl (translateKeyIndRUpExpr .v0)))
              (.pair (.fst .v4)
                (.pair (.fst (.snd .v4))
                  (stepBaseMirrorKeygenNonInitExpr S b (.snd (.snd .v4))
                    (translateKeyIndQDownExpr (.inr .v1)) .v0)))))))))
    -- `.startDR sid`
    (.bind (cliQuery E2EAdapterTag.ctl .v0)
      (.caseOpt .v0
        (.ret (.pair (.inl (.inr .none)) .v3))
        (.caseOpt (guardPromoteKeygenExpr S b (.snd (.snd .v4)) .v2)
          (.ret (.pair (.inl (.inr (.some .v0))) .v4))
          (let σE := Expr.v5
           let idxE := Expr.v1
           let metaE := Expr.fst .v0
           let origE := Expr.snd .v0
           let drv := Expr.snd (.snd σE)
           let drv' := Expr.pair (.fst drv)
             (.pair (.fst (.snd drv))
               (.pair (.fst (.snd (.snd drv)))
                 (.pair (.fst (.snd (.snd (.snd drv))))
                   (.tset (.snd (.snd (.snd (.snd drv)))) idxE (.some origE)))))
           .ret (.pair (.inl (.inr (.some idxE)))
             (.pair (.tset (.fst σE) idxE (.some metaE))
               (.pair (.fst (.snd σE)) drv')))))))

/-- Update `bobRemoteRegId` (on first Bob accept) and `bobAccepted := true` in `σ.1[idx]`. -/
@[expose] def cliBobUpdateStateKeygenExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (instIdxVar : Var (.opt recvResultT :: Γ) .nat)
    (instVar : Var (.opt recvResultT :: Γ) adapterInstMetaT)
    (mRegIdVar : Var (.opt recvResultT :: Γ) U32) :
    Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ) :=
  .caseOpt .v0 (.var σVar)
    (.caseSum .v0 (.var (.succ (.succ σVar)))
      (let σE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ σVar))
       let idxE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ instIdxVar))
       let instE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ instVar))
       let mRegE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ mRegIdVar))
       let regIdA := Expr.fst (.fst instE)
       let regIdB := Expr.fst (.snd (.fst instE))
       let oldBobRem := Expr.fst (.snd (.snd (.fst instE)))
       let instHdr := Expr.snd (.snd (.snd (.fst instE)))
       let bobAcc := Expr.snd instE
       let newBobRem := Expr.ite (.not bobAcc) mRegE oldBobRem
       let newInst := Expr.pair (.pair regIdA (.pair regIdB (.pair newBobRem instHdr))) (.bool true)
       .pair (.tset (.fst σE) idxE (.some newInst)) (.snd σE)))

/-- Mark `aliceAcked[idx] := true` in `σ.2.1` upon Alice accepting a message. -/
@[expose] def cliAliceUpdateStateKeygenExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (instIdxVar : Var (.opt recvResultT :: Γ) .nat) :
    Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ) :=
  .caseOpt .v0 (.var σVar)
    (.caseSum .v0 (.var (.succ (.succ σVar)))
      (let σE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ σVar))
       let idxE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ instIdxVar))
       .pair (.fst σE) (.pair (.tset (.fst (.snd σE)) idxE (.bool true)) (.snd (.snd σE)))))

/-- `.tr` arm over `cliAdapterKeygenStateTy`, wrapping Alice's pre-ack ciphertexts with
`(randRegIdA, hdr1)`. -/
@[expose] def cliAdapterTrArmKeygen (S : Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (.prod PlainT (.opt BV512)),
       .prod .nat smQT, cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)) :=
  .caseOpt (.tget (.fst .v2) (.fst .v1))
    (.ret (.pair adapterNoneSmRespExpr .v2))
    (.bind (cliQuery E2EAdapterTag.tr (.pair (.fst .v2) .v1))
      (.caseOpt .v0
        (.ret (.pair adapterNoneSmRespExpr .v4))
        (let regIdA := Expr.fst (.fst .v2)
         let instHdr := Expr.snd (.snd (.snd (.fst .v2)))
         let wire :=
           Expr.ite (.fst .v3)
             (adapterPureOp .wrapWhisperWire .v0)
             (.ite (.tget (.fst (.snd .v5)) (.fst .v4))
               (adapterPureOp .wrapWhisperWire .v0)
               (adapterPureOp .wrapPreKeyWire (.pair regIdA (.pair instHdr .v0))))
         .ret (.pair (.inr (.pair (.some wire) (.pair .none .none))) .v5))))

/-- `.ch` arm over `cliAdapterKeygenStateTy`, wrapping Alice's pre-ack ciphertexts with
`(randRegIdA, hdr1)`. -/
@[expose] def cliAdapterChArmKeygen (S : Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))),
       .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
         (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)),
       .prod .nat smQT, cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)) :=
  .caseOpt (.tget (.fst .v3) (.fst .v2))
    (.ret (.pair adapterNoneSmRespExpr .v3))
    (.bind (cliQuery E2EAdapterTag.ch (.pair (.fst .v3) .v1))
      (.caseOpt .v0
        (.ret (.pair adapterNoneSmRespExpr .v5))
        (let regIdA := Expr.fst (.fst .v2)
         let instHdr := Expr.snd (.snd (.snd (.fst .v2)))
         let wire :=
           Expr.ite (.fst .v3)
             (adapterPureOp .wrapWhisperWire .v0)
             (.ite (.tget (.fst (.snd .v6)) (.fst .v5))
               (adapterPureOp .wrapWhisperWire .v0)
               (adapterPureOp .wrapPreKeyWire (.pair regIdA (.pair instHdr .v0))))
         .ret (.pair (.inr (.pair (.some wire) (.pair .none .none))) .v6))))

/-- `.dl` arm over `cliAdapterKeygenStateTy`: validates Bob's `PreKeySignalMessage` against
`(randRegIdA, hdr1)` via `partneredInnerBytes`, rewrites field-5 `regId` + `hdr` back to
`wrapPreKeyWire (origRegIdA, hdr0, inner)` before forwarding to `BhG`, and records `mRegId`
(`randRegIdA`) in `bobRemoteRegId`. -/
@[expose] def cliAdapterDlArmKeygen (S : Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (B 32),
       .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool),
       .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
         (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)),
       .prod .nat smQT, cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)) :=
  .ite (.fst .v0)
    -- Bob deliver
    (.caseOpt (.tget (.fst .v4) (.fst .v3))
      (.ret (.pair adapterNoneSmRespExpr .v4))
      (.caseOpt (.tget (.snd (.snd (.snd (.snd (.snd (.snd .v5)))))) (.fst .v4))
        (.ret (.pair adapterNoneSmRespExpr .v5))
        (.caseOpt (adapterPureOp .parsePreKeyWire (.snd .v2))
          -- Not a PreKeySignalMessage: whisper fallback (identical to `cliAdapterDlArmTbl`)
          (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v2))
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v5) (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v2)))))
              (.ret (.pair adapterNoneSmRespExpr
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.caseOpt (adapterPureOp .parsePreKeyWire .v0)
              (.ite (isEmptyBytesExpr .v0)
                (.bind (cliQuery E2EAdapterTag.ij
                    (.pair (.fst .v6) (.pair (.bool true) (adapterPureOp .wrapWhisperWire .v0))))
                  (.ret (.pair adapterNoneSmRespExpr
                    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                (.bind (cliQuery E2EAdapterTag.dl (.pair (.fst .v6) (.pair (.bool true) .v0)))
                  (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
              (.bind (cliQuery E2EAdapterTag.ij
                  (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                    (.pair (.bool true) (.snd .v4))))
                (.ret (.pair adapterNoneSmRespExpr
                  (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
          -- PreKeySignalMessage `(mRegId, mHdr, inner)`: check partnership at `(randRegIdA, hdr1)`
          -- and rewrite to `wrapPreKeyWire (origRegIdA, hdr0, inner')` for `BhG`
          (.ite (isEmptyBytesExpr (.snd (.snd .v0)))
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v6)
                  (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd (.snd .v0))))))
              (.ret (.pair adapterNoneSmRespExpr
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (let bobAcc := Expr.snd .v2
             let randRegIdA := Expr.fst (.fst .v2)
             let hdr1 := Expr.snd (.snd (.snd (.fst .v2)))
             let origRegIdA := Expr.fst .v1
             let hdr0 := Expr.snd .v1
             .caseOpt
               (adapterPureOp .partneredInnerBytes
                 (.pair bobAcc (.pair randRegIdA (.pair hdr1 (.snd .v3)))))
               (.bind (cliQuery E2EAdapterTag.ij
                   (.pair (.fst .v6)
                     (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v3)))))
                 (.ret (.pair adapterNoneSmRespExpr
                   (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
               (let c0 := adapterPureOp .wrapPreKeyWire
                  (.pair (origRegIdA.rename Var.succ) (.pair (hdr0.rename Var.succ) .v0))
                .bind (.ret (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                  (.bind (.ret (.fst .v2))
                    (.bind (cliQuery E2EAdapterTag.dl (.pair .v1 (.pair (.bool true) (c0.rename (Var.succ ∘ Var.succ)))))
                      (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                        (cliBobUpdateStateKeygenExpr
                          (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                          (.succ (.succ .zero))
                          (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
                          (.succ .zero))))))))))))
    -- Alice deliver (unchanged from `cliAdapterDlArmTbl`)
    (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v0))
      (.ite (isEmptyBytesExpr (.snd .v0))
        (.bind (cliQuery E2EAdapterTag.dl (.pair (.fst .v3) .v0))
          (.ret (.pair (.inr (.pair .none (.pair .v0 .none))) .v5)))
        (.ret (.pair adapterNoneSmRespExpr .v4)))
      (.ite (isEmptyBytesExpr .v0)
        (.ret (.pair adapterNoneSmRespExpr .v5))
        (.bind (.ret (.fst .v4))
          (.bind (cliQuery E2EAdapterTag.dl (.pair .v0 (.pair (.bool false) .v1)))
            (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
              (cliAliceUpdateStateKeygenExpr
                (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
                (.succ .zero))))))))

/-- `.ij` arm over `cliAdapterKeygenStateTy`: validates Bob's post-accept `PreKeySignalMessage`
injections against `(randRegIdA, hdr1)` and forwards bare `inner` (or `wrapWhisperWire inner` when
`parsePreKeyWire inner = some _`) to `BhG`, avoiding `wrapPreKeyWire` truncation. -/
@[expose] def cliAdapterIjArmKeygen (S : Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (B 32),
       .sum (.prod .bool (B 32)) .bool,
       .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool),
       .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
         (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)),
       .prod .nat smQT, cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)) :=
  .ite (.fst .v0)
    -- Bob inject
    (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v0))
      (.caseOpt (adapterPureOp .parsePreKeyWire (.snd .v0))
        (.bind (cliQuery E2EAdapterTag.ij
            (.pair (.fst .v4) (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v0)))))
          (.ret (.pair adapterNoneSmRespExpr .v6)))
        (.ite (.and (capOkBytesExpr (.snd .v1))
            (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) (.some (.snd (.snd .v0))))))
          (.caseOpt (.tget (.fst .v6) (.fst .v5))
            (.ret (.pair adapterNoneSmRespExpr .v6))
            (.caseOpt (.tget (.snd (.snd (.snd (.snd (.snd (.snd
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) (.fst .v6))
              (.ret (.pair adapterNoneSmRespExpr
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
              (let bobAcc := Expr.snd .v1
               let randRegIdA := Expr.fst (.fst .v1)
               let hdr1 := Expr.snd (.snd (.snd (.fst .v1)))
               .ite (.not bobAcc)
                 (.bind (cliQuery E2EAdapterTag.ij
                     (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                       (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v3)))))
                   (.ret (.pair adapterNoneSmRespExpr
                     (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                 (.caseOpt
                   (adapterPureOp .partneredInnerBytes
                     (.pair (.bool true) (.pair randRegIdA (.pair hdr1 (.snd .v3)))))
                   (.bind (cliQuery E2EAdapterTag.ij
                       (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                         (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v3)))))
                     (.ret (.pair adapterNoneSmRespExpr
                       (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                   (.ite (isEmptyBytesExpr .v0)
                     (.bind (cliQuery E2EAdapterTag.ij
                         (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                           (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v4)))))
                       (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                         (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
                     (.caseOpt (adapterPureOp .parsePreKeyWire .v0)
                       (.bind (cliQuery E2EAdapterTag.ij
                           (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                             (.pair (.bool true) .v0)))
                         (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                           (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
                       (.bind (cliQuery E2EAdapterTag.ij
                           (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                             (.pair (.bool true) (adapterPureOp .wrapWhisperWire .v1))))
                         (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                           (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))
          (.bind (cliQuery E2EAdapterTag.ij
              (.pair (.fst .v5)
                (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
            (.ret (.pair adapterNoneSmRespExpr
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.ite (.and (capOkBytesExpr (.snd .v1))
          (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none)))
        (.caseOpt (adapterPureOp .parsePreKeyWire .v0)
          (.ite (isEmptyBytesExpr .v0)
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v5)
                  (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v5) (.pair (.bool true) .v0)))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          (.bind (cliQuery E2EAdapterTag.ij
              (.pair (.fst .v6)
                (.pair (.bool true) (adapterPureOp .wrapWhisperWire .v1))))
            (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
        (.bind (cliQuery E2EAdapterTag.ij
            (.pair (.fst .v5)
              (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
          (.ret (.pair adapterNoneSmRespExpr
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    -- Alice inject (unchanged from `cliAdapterIjArmTbl`)
    (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v0))
      (.ret (.pair adapterNoneSmRespExpr .v5))
      (.ite (.and (capOkBytesExpr (.snd .v1))
          (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none)))
        (.caseOpt (adapterPureOp .parsePreKeyWire .v0)
          (.ite (isEmptyBytesExpr .v0)
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v5)
                  (.pair (.bool false) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.bind (.ret (.fst .v5))
              (.bind (cliQuery E2EAdapterTag.ij (.pair .v0 (.pair (.bool false) .v1)))
                (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                  (cliAliceUpdateStateKeygenExpr
                    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
                    (.succ .zero)))))))
          (.bind (.ret (.fst .v6))
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair .v0 (.pair (.bool false) (adapterPureOp .wrapWhisperWire .v2))))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (cliAliceUpdateStateKeygenExpr
                  (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.succ .zero)))))))
        (.ret (.pair adapterNoneSmRespExpr .v6))))

/-- Inner `.sm` dispatch (`tr` / `ch` / `dl` / `ij` / `cr`) over `cliAdapterKeygenStateTy`,
reusing `adapterCrArm` verbatim. -/
@[expose] def cliAdapterSmDispatchKeygen (S : Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .nat smQT, cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)) :=
  .caseSum (.snd .v0)
    (cliAdapterTrArmKeygen S ℓ decT encT)
    (.caseSum .v0
      (cliAdapterChArmKeygen S ℓ decT encT)
      (.caseSum .v0
        (cliAdapterDlArmKeygen S ℓ decT encT)
        (.caseSum .v0
          (cliAdapterIjArmKeygen S ℓ decT encT)
          (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT
            (drvMirrorKeygenTy S ℓ)))))

/-- `handle` computation of `cliAdapterHop1KeygenProg`, guarding `.sm (idx, sq)` by `idx < qStart`. -/
@[expose] def cliAdapterHop1KeygenHandle (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)) :=
  .caseSum (.var (.succ .zero))
    (cliAdapterKiOrCtlArmHop1Keygen S ℓ b decT encT)
    (.ite (.lt (.fst .v0) (.nat qStart))
      (cliAdapterSmDispatchKeygen S ℓ decT encT)
      (.ret (.pair adapterNoneSmRespExpr .v1)))

/-- `w = 64`-safe Fix-A `(b, qStart)`-indexed `keygen` Hop-1 DSL CLI adapter on `e2eAdapterOps`. -/
@[expose] def cliAdapterHop1KeygenProg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    CliToModelAdapterProgHonest S ℓ decT encT where
  σ := cliAdapterKeygenStateTy S ℓ
  init :=
    .ret (.pair .unit
      (.pair (.tconst .none)
        (.pair (.tconst (.bool false))
          (.pair .nil (.pair .nil (.pair .nil (.pair .nil (.tconst .none))))))))
  handle := cliAdapterHop1KeygenHandle S ℓ b qStart decT encT
  finish := .ret (.var (.succ .zero))

/-- `cliAdapterHop1KeygenProg` lifted onto `atomicAdapterOps` via `AtomicLiftDefs`. -/
@[expose] def cliAdapterHop1KeygenAtomic (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    CliToModelAdapterProg S ℓ decT encT :=
  mapCostedReduction
    (adapterOpsHom ℓ decT encT)
    (adapterIfaceHom S ℓ Pt)
    (adapterCodecHom S ℓ Pt)
    (cliAdapterHop1KeygenProg S ℓ b qStart decT encT)

/-- Target `BhG S ℓ` computation induced by `cliAdapterHop1KeygenAtomic` on `A` at `X25519Pt`. -/
@[expose] noncomputable def cliDslBA_hop1Keygen (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).eval
    (fun _ => cliGameAdversaryReassoc A) ()


/-! ## 4. Pure-expression evaluation, query-bound, and cost proofs -/

private theorem msgPreamble_byte_1_0_keygen (b : BitVec 8) :
    (match CryptoVerification.LibsignalSpqrV1.msgPreamble [b, 1#8, 0#8] with
      | .ok p => some (p.version, (p.epoch, (p.index, p.remaining.take [b, 1#8, 0#8].length)))
      | .error _ => none) = some (b, (1#64, (0, []))) := by revert b; decide

private theorem eval_byteAt32ToNatExpr {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (bs : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : _root_.ReductionDsl.Env Γ)
    (v : List (BitVec 8)) (hv : bs.eval ρ = v) (k : ℕ) (hk : k < v.length) :
    (byteAt32ToNatExpr bs k).eval ρ = (v[k]'hk).toNat := by
  have he : (adapterPureOp (decT := decT) (encT := encT) (.bytesTakeK 32 1)
      (adapterPureOp (.bytesDrop 32) (.pair (.nat k) bs))).eval ρ = [v[k]'hk] := by
    rw [Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp,
      Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp]
    change ((bs.eval ρ).drop k).take 1 = [v[k]'hk]
    rw [hv, List.take_one_drop_eq_of_lt_length hk, List.get_eq_getElem]
  have h1 : (adapterPureOp (decT := decT) (encT := encT) (.bytesLit 2 [1#8, 0#8]) (Γ := Γ) .unit).eval ρ = [1#8, 0#8] :=
    Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _
  have h3 : (adapterPureOp (decT := decT) (encT := encT) (.bytesWiden 3 29)
      (adapterPureOp (.bytesCat 1 2) (.pair (adapterPureOp (.bytesTakeK 32 1) (adapterPureOp (.bytesDrop 32)
        (.pair (.nat k) bs)))
        (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit)))).eval ρ = [v[k]'hk, 1#8, 0#8] := by
    refine (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans
      ((Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans ?_)
    change _ ++ _ = _
    rw [he, h1]
    rfl
  have h4 : (adapterPureOp (decT := decT) (encT := encT) .spqrParsePreamble _).eval ρ = some (v[k]'hk, (1#64,
    (0, []))) :=
    (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans
      ((congrArg (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval ℓ
        .spqrParsePreamble) h3).trans
        (msgPreamble_byte_1_0_keygen _))
  unfold byteAt32ToNatExpr byte1ToNatE
  rw [Expr.eval, h4]
  rfl

private theorem toBEBytes4_drop3_take1_bv (x : BitVec 8) :
    ((_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 x.toNat)).drop 3).take 1 = [x] := by
      revert x
      decide

private theorem eval_natToByte1Expr {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ .nat) (ρ : _root_.ReductionDsl.Env Γ) (hlt : e.eval ρ < 256) :
    (natToByte1Expr e).eval ρ = [BitVec.ofNat 8 (e.eval ρ)] := by
  unfold natToByte1Expr
  rw [Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp,
    Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp, Expr.eval,
    Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp,
    Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp]
  change ((_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (e.eval ρ))).drop 3).take 1 = [BitVec.ofNat 8 (e.eval ρ)]
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using toBEBytes4_drop3_take1_bv (BitVec.ofNat 8 (e.eval ρ))

private theorem clampLowByte_bv (x : BitVec 8) : BitVec.ofNat 8 (8 * (x.toNat / 8)) = x &&& 0xF8#8 := by
  revert x
  decide
private theorem clampHighByte_bv (x : BitVec 8) : BitVec.ofNat 8 (x.toNat % 64 + 64) = (x &&& 0x7F#8) ||| 0x40#8 := by
  revert x
  decide

/-- `clampScalar25519Expr` evaluates identically to `SignalPqxdh.clampScalar25519` on 32-byte keys. -/
theorem eval_clampScalar25519Expr {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 32)) (ρ : _root_.ReductionDsl.Env Γ)
    (hlen : (e.eval ρ).length = 32) :
    (clampScalar25519Expr e).eval ρ = _root_.SignalPqxdh.clampScalar25519 (e.eval ρ) := by
  let sk : List UInt8 := e.eval ρ
  have hskLen : sk.length = 32 := hlen
  let bs : List (BitVec 8) := CryptoVerification.E2E.ofU8 sk
  have hbsLen : bs.length = 32 := by simp [bs, CryptoVerification.E2E.ofU8, hskLen]
  have h0lt : 0 < bs.length := by omega
  have h31lt : 31 < bs.length := by omega
  have h0sk : 0 < sk.length := by omega
  have h31sk : 31 < sk.length := by omega
  have hbs0 : bs[0]'h0lt = (sk[0]'h0sk).toBitVec := by simp [bs, CryptoVerification.E2E.ofU8]
  have hbs31 : bs[31]'h31lt = (sk[31]'h31sk).toBitVec := by simp [bs, CryptoVerification.E2E.ofU8]
  have hb0Lt : 8 * ((bs[0]'h0lt).toNat / 8) < 256 := by
    have := (bs[0]'h0lt).isLt
    omega
  have hb31Lt : (bs[31]'h31lt).toNat % 64 + 64 < 256 := by omega
  let ρ' : _root_.ReductionDsl.Env (B 32 :: PB 32 :: Γ) := .cons bs (.cons sk ρ)
  have hb0Eval : (byteAt32ToNatExpr (decT := decT) (encT := encT) (Γ := B 32 :: PB 32 :: Γ) .v0 0).eval ρ' =
    (bs[0]'h0lt).toNat :=
    eval_byteAt32ToNatExpr .v0 ρ' bs rfl 0 h0lt
  have hb31Eval : (byteAt32ToNatExpr (decT := decT) (encT := encT) (Γ := B 32 :: PB 32 :: Γ) .v0 31).eval ρ' =
    (bs[31]'h31lt).toNat :=
    eval_byteAt32ToNatExpr .v0 ρ' bs rfl 31 h31lt
  have hLowByte : (natToByte1Expr (decT := decT) (encT := encT) (Γ :=
    B 32 :: PB 32 :: Γ) (.mulK 8 (.divK 8 (byteAt32ToNatExpr .v0 0)))).eval ρ' =
      [BitVec.ofNat 8 (8 * ((bs[0]'h0lt).toNat / 8))] := by
    have hlt' : (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr (decT := decT) (encT := encT) (Γ :=
      B 32 :: PB 32 :: Γ) .v0 0))).eval ρ' < 256 := by
      dsimp only [Expr.eval]
      rw [hb0Eval]
      exact hb0Lt
    rw [eval_natToByte1Expr _ ρ' hlt']
    dsimp only [Expr.eval]
    rw [hb0Eval]
  have hHighByte : (natToByte1Expr (decT := decT) (encT := encT) (Γ :=
    B 32 :: PB 32 :: Γ) (.add (.modK 64 (byteAt32ToNatExpr .v0 31)) (.nat 64))).eval ρ' =
      [BitVec.ofNat 8 ((bs[31]'h31lt).toNat % 64 + 64)] := by
    have hlt' : (Expr.add (.modK 64 (byteAt32ToNatExpr (decT := decT) (encT := encT) (Γ :=
      B 32 :: PB 32 :: Γ) .v0 31)) (.nat 64)).eval ρ' < 256 := by
      dsimp only [Expr.eval]
      rw [hb31Eval]
      exact hb31Lt
    rw [eval_natToByte1Expr _ ρ' hlt']
    dsimp only [Expr.eval]
    rw [hb31Eval]
  have hStep : (clampScalar25519Expr e).eval ρ =
      CryptoVerification.E2E.toU8 (([BitVec.ofNat 8 (8 * ((bs[0]'h0lt).toNat / 8))] ++ (bs.drop 1).take 30) ++
        [BitVec.ofNat 8 ((bs[31]'h31lt).toNat % 64 + 64)]) := by
    unfold clampScalar25519Expr
    rw [Expr.eval, Expr.eval]
    change (Expr.ite _ _ _).eval ρ' = _
    rw [Expr.eval]
    have hLen : (Expr.eqN (adapterPureOp (decT := decT) (encT := encT) (.bytesLen 32) (Expr.v0 (Γ :=
      PB 32 :: Γ))) (.nat 32)).eval ρ' = true := by
      change decide ((adapterPureOp (decT := decT) (encT := encT) (.bytesLen 32) (Expr.v0 (Γ :=
        PB 32 :: Γ))).eval ρ' = 32) = true
      have hL : (adapterPureOp (decT := decT) (encT := encT) (.bytesLen 32) (Expr.v0 (Γ := PB 32 :: Γ))).eval ρ' = 32 :=
        (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans hbsLen
      rw [hL]
      rfl
    rw [hLen]
    simp only [↓reduceIte]
    refine (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans
      (congrArg CryptoVerification.E2E.toU8 ?_)
    refine (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans (congrArg₂ (· ++ ·) ?_ hHighByte)
    refine (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans (congrArg₂ (· ++ ·) hLowByte ?_)
    exact (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _).trans
      (congrArg (List.take 30) (Computational.Proofs.E2E.Dsl.TablesHonest.eval_adapterPureOp _ _ _))
  rw [hStep]
  change _ = _root_.SignalPqxdh.clampScalar25519 sk
  unfold _root_.SignalPqxdh.clampScalar25519
  rw [show _root_.SignalPqxdh.fitBytesRef 32 sk = sk by unfold _root_.SignalPqxdh.fitBytesRef; simp [hskLen]]
  dsimp only
  have htake0 : sk.take 1 = [sk[0]'h0sk] := by
    simpa [List.get_eq_getElem] using List.take_one_drop_eq_of_lt_length h0sk
  have htake31 : (sk.drop 31).take 1 = [sk[31]'h31sk] := by
    simpa [List.get_eq_getElem] using List.take_one_drop_eq_of_lt_length h31sk
  rw [htake0, htake31, hbs0, hbs31]
  have hid : (UInt8.ofBitVec ∘ UInt8.toBitVec) = id := funext UInt8.ofBitVec_toBitVec
  change List.map UInt8.ofBitVec (([BitVec.ofNat 8 (8 * ((sk[0]'h0sk).toBitVec.toNat / 8))] ++
    ((List.map UInt8.toBitVec sk).drop 1).take 30) ++ [BitVec.ofNat 8 ((sk[31]'h31sk).toBitVec.toNat % 64 + 64)]) = _
  rw [List.map_append, List.map_append, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
    ← List.map_drop, ← List.map_take, List.map_map, hid, List.map_id,
    clampLowByte_bv, clampHighByte_bv, List.map_cons, List.map_nil, List.map_cons, List.map_nil]; rfl

/-- `cliAdapterHop1KeygenAtomic` has identical oracle evaluation to `cliAdapterHop1KeygenProg`. -/
theorem cliAdapterHop1KeygenAtomic_eval_eq {S : Setup} {ℓ : ℕ} (b : QueryBudget) (qStart : ℕ)
    {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    (cliAdapterHop1KeygenAtomic S ℓ b qStart decT encT).eval =
      (cliAdapterHop1KeygenProg S ℓ b qStart decT encT).eval :=
  Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction_eval
    (adapterOpsHom ℓ decT encT) (adapterIfaceHom S ℓ Pt) (adapterCodecHom S ℓ Pt)
    (cliAdapterHop1KeygenProg S ℓ b qStart decT encT)

/-- Pure semantic translation of `KeyIndQuery` matching `translateKeyIndQDownExpr`. -/
@[expose] def shiftBundleDownPure (b : _root_.SignalPqxdh.PreKeyBundleInput) :
    _root_.SignalPqxdh.PreKeyBundleInput :=
  { b with spkId := b.spkId - 1, opkB? := b.opkB?.map fun (id, pk) => (id - 1, pk), pqspkId := b.pqspkId - 1 }

/-- Pure semantic translation of `HandshakeHdr` matching `shiftHdrDownExpr`. -/
@[expose] def shiftHdrDownPure (h : _root_.SignalPqxdh.HandshakeHdr) :
    _root_.SignalPqxdh.HandshakeHdr :=
  { h with spkId := h.spkId - 1, opkId? := h.opkId?.map (· - 1), pqspkId := h.pqspkId - 1 }

/-- Pure semantic translation of `KeyIndQuery` matching `translateKeyIndQDownExpr`. -/
@[expose] def translateKeyIndQDownPure {S : Setup} :
    _root_.SignalPqxdh.KeyIndQuery S → _root_.SignalPqxdh.KeyIndQuery S
  | .initiateOPK u i b => .initiateOPK u i (shiftBundleDownPure b)
  | .initiateNoOPK u i b => .initiateNoOPK u i (shiftBundleDownPure b)
  | .acceptOPK k j o h => .acceptOPK k j o (shiftHdrDownPure h)
  | .acceptNoOPK k j l h => .acceptNoOPK k j l (shiftHdrDownPure h)
  | q => q

private theorem eval_shiftBundleDownExpr {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (bE : Expr (e2eAdapterOps ℓ decT encT) Γ bundleT) (ρ : _root_.ReductionDsl.Env Γ)
    (b : _root_.SignalPqxdh.PreKeyBundleInput)
    (hb : bE.eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ := ℓ) b) :
    (shiftBundleDownExpr bE).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ :=
        ℓ) (shiftBundleDownPure b) := by
  rcases b with ⟨_, _, _, _, opkB?, _, _, _⟩
  unfold shiftBundleDownExpr shiftBundleDownPure
  rcases opkB? with _ | ⟨_, _⟩ <;> (dsimp only [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get]; rw [hb]; rfl)

private theorem eval_shiftHdrDownExpr {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (hE : Expr (e2eAdapterOps ℓ decT encT) Γ hdrT) (ρ : _root_.ReductionDsl.Env Γ)
    (h : _root_.SignalPqxdh.HandshakeHdr)
    (hh : hE.eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ) h) :
    (shiftHdrDownExpr hE).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ) (shiftHdrDownPure h) := by
  rcases h with ⟨_, _, _, opkId?, _, _⟩
  unfold shiftHdrDownExpr shiftHdrDownPure
  rcases opkId? with _ | _ <;> (dsimp only [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get]; rw [hh]; rfl)

private theorem eval_translateKeyIndQDownExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S)) (ρ : _root_.ReductionDsl.Env Γ)
    (kq : _root_.SignalPqxdh.KeyIndQuery S)
    (he : e.eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc (ℓ := ℓ) kq) :
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQdec (ℓ := ℓ)
      ((translateKeyIndQDownExpr e).eval ρ) = translateKeyIndQDownPure kq := by
  cases kq with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | revealDhSecrets | registerKey _ | revealSpkSk _ _ =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    rfl
  | testSession sid =>
    rw [show (translateKeyIndQDownExpr e).eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc (ℓ := ℓ) (.testSession sid) by unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.testSession sid)
  | revealSessionKey sid =>
    rw [show (translateKeyIndQDownExpr e).eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc (ℓ := ℓ) (.revealSessionKey sid) by unfold translateKeyIndQDownExpr; rw [Expr.eval, he]; rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.revealSessionKey sid)
  | initiateOPK u i b =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc, Expr.eval,
      Expr.v0, _root_.ReductionDsl.Env.get]
    rw [eval_shiftBundleDownExpr (b := b) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.initiateOPK u i (shiftBundleDownPure b))
  | initiateNoOPK u i b =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc, Expr.eval,
      Expr.v0, _root_.ReductionDsl.Env.get]
    rw [eval_shiftBundleDownExpr (b := b) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.initiateNoOPK u i (shiftBundleDownPure b))
  | acceptOPK k j o h =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc, Expr.eval,
      Expr.v0, _root_.ReductionDsl.Env.get]
    rw [eval_shiftHdrDownExpr (h := h) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.acceptOPK k j o (shiftHdrDownPure h))
  | acceptNoOPK k j l h =>
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    simp only [Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc, Expr.eval,
      Expr.v0, _root_.ReductionDsl.Env.get]
    rw [eval_shiftHdrDownExpr (h := h) _ _ rfl]
    exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc (.acceptNoOPK k j l (shiftHdrDownPure h))

section QueryBoundsKeygen

private theorem qb0_ret {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {t : Ty Sig₀} {e : Expr O Γ t}
      {ρ : _root_.ReductionDsl.Env Γ} :
    ((Comp.ret e : Comp O I Γ t).eval ρ).IsQueryBoundP P 0 := isQueryBoundP_pure P (e.eval ρ) 0

private theorem qb0_ite {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {t : Ty Sig₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
      {ρ : _root_.ReductionDsl.Env Γ}
    (hc : (c.eval ρ).IsQueryBoundP P 0) (hd : (d.eval ρ).IsQueryBoundP P 0) :
    ((Comp.ite b c d).eval ρ).IsQueryBoundP P 0 := by
      simp only [Comp.eval]
      split_ifs <;> assumption

private theorem qb0_caseOpt {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {a t : Ty Sig₀} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t}
      {s : Comp O I (a :: Γ) t} {ρ : _root_.ReductionDsl.Env Γ}
    (hn : (n.eval ρ).IsQueryBoundP P 0) (hs : ∀ x, (s.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseOpt e n s).eval ρ).IsQueryBoundP P 0 := by
      simp only [Comp.eval]
      cases e.eval ρ with | none => exact hn | some x => exact hs x

private theorem qb0_caseSum {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀} {e : Expr O Γ (.sum a b)}
      {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : _root_.ReductionDsl.Env Γ}
    (hl : ∀ x, (l.eval (.cons x ρ)).IsQueryBoundP P 0) (hr : ∀ y, (r.eval (.cons y ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
      simp only [Comp.eval]
      cases e.eval ρ with | inl x => exact hl x | inr y => exact hr y

private theorem qb0_caseSum_inl {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀} {e : Expr O Γ (.sum a b)}
      {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : _root_.ReductionDsl.Env Γ} {x : a.denote}
    (he : e.eval ρ = .inl x) (hl : (l.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
      simp only [Comp.eval, he]
      exact hl

private theorem qb0_caseSum_inr {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀} {e : Expr O Γ (.sum a b)}
      {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : _root_.ReductionDsl.Env Γ} {y : b.denote}
    (he : e.eval ρ = .inr y) (hr : (r.eval (.cons y ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
      simp only [Comp.eval, he]
      exact hr

private theorem qb0_bind_ret {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {a t : Ty Sig₀} {e : Expr O Γ a} {k : Comp O I (a :: Γ) t}
      {ρ : _root_.ReductionDsl.Env Γ}
    (hk : (k.eval (.cons (e.eval ρ) ρ)).IsQueryBoundP P 0) :
    ((Comp.bind (.ret e) k).eval ρ).IsQueryBoundP P 0 := by simpa [Comp.eval] using hk

private theorem qb0_bind {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {a t : Ty Sig₀} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
      {ρ : _root_.ReductionDsl.Env Γ}
    (hc : (c.eval ρ).IsQueryBoundP P 0) (hk : ∀ x, (k.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.bind c k).eval ρ).IsQueryBoundP P 0 := by
      simpa [Comp.eval] using isQueryBoundP_bind hc (fun x _ => hk x)

private theorem qb0_query {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} {g : I.Tag} {e : Expr O Γ (I.dom g)}
      {ρ : _root_.ReductionDsl.Env Γ}
    (hg : ¬ P (I.enc g (e.eval ρ))) :
    ((Comp.query g e : Comp O I Γ (I.cod g)).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
  exact fun h => False.elim (hg h)

private theorem qb0_sample {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : _root_.ReductionDsl.Ops Sig₀} {I : _root_.ReductionDsl.Iface Sig₀ T}
    (P : ι → Prop) [DecidablePred P] {Γ : List (Ty Sig₀)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
      (ρ : _root_.ReductionDsl.Env Γ)
    (hU0 : ∀ m, (I.fwdU m).IsQueryBoundP P 0) :
    ((Comp.sample s e : Comp O I Γ (I.smp.sTy s)).eval ρ).IsQueryBoundP P 0 :=
  Comp.queryBound_eval P (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU0 (.sample s e) ρ

/-- Each invocation of `cliAdapterHop1KeygenHandle` makes at most `1` target `BhG` oracle query
(`Comp.sample` draws only from `unifSpec` with weight `0`). -/
theorem cliAdapterHop1KeygenHandle_queries_eq_one {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    (cliAdapterHop1KeygenHandle S ℓ b qStart decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := by
  have hKi : (cliAdapterKiOrCtlArmHop1Keygen S ℓ b decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := rfl
  have hTr : (cliAdapterTrArmKeygen S ℓ decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := rfl
  have hCh : (cliAdapterChArmKeygen S ℓ decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := rfl
  have hDl : (cliAdapterDlArmKeygen S ℓ decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := rfl
  have hIj : (cliAdapterIjArmKeygen S ℓ decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := rfl
  have hCr : (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S :=
    S)) decT encT (drvMirrorKeygenTy S ℓ)).queries (fun _ => 1) (fun _ => 0) = 1 := rfl
  have h2 : (cliAdapterSmDispatchKeygen S ℓ decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := by
    simp only [cliAdapterSmDispatchKeygen, Comp.queries, hTr, hCh, hDl, hIj, hCr, max_self]
  simp only [cliAdapterHop1KeygenHandle, Comp.queries, hKi, h2]
  rfl

private theorem isQueryBoundP_cliAdapterHop1KeygenHandle_dl {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (P_tgt : (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_tgt]
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (i : ℕ) (p : _root_.CryptoGames.Party) (c : CryptoVerification.E2E.Bytes)
    (hdl' : ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inr (p', c')))⟩)))
    (hij' : ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))) :
    ((cliAdapterHop1KeygenHandle S ℓ b qStart decT encT).eval (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc (.inr ⟨i,
      .inl (.inl (.inr (p, c)))⟩)) .nil))).IsQueryBoundP P_tgt 0 := by
  unfold cliAdapterHop1KeygenHandle
  refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
  unfold cliAdapterSmDispatchKeygen
  refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_))
  unfold cliAdapterDlArmKeygen cliQuery
  cases p <;>
  · repeat' first
      | with_reducible exact qb0_ret P_tgt
      | with_reducible apply qb0_ite P_tgt
      | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
      | with_reducible apply qb0_bind_ret P_tgt
      | refine qb0_bind P_tgt (qb0_query P_tgt
          (by dsimp only [e2eBhAdapterIface, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface, Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6, _root_.ReductionDsl.Env.get]; first | exact hdl' _ _ | exact hij' _ _)) fun _ =>
        ?_

private theorem isQueryBoundP_cliAdapterHop1KeygenHandle_ij {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (P_tgt : (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_tgt]
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (i : ℕ) (p : _root_.CryptoGames.Party) (c : CryptoVerification.E2E.Bytes)
    (hij' : ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))) :
    ((cliAdapterHop1KeygenHandle S ℓ b qStart decT encT).eval (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc (.inr ⟨i,
      .inl (.inr (p, c))⟩)) .nil))).IsQueryBoundP P_tgt 0 := by
  unfold cliAdapterHop1KeygenHandle
  refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
  unfold cliAdapterSmDispatchKeygen
  refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt
    rfl ?_)))
  unfold cliAdapterIjArmKeygen cliQuery
  cases p <;>
  · repeat' first
      | with_reducible exact qb0_ret P_tgt
      | with_reducible apply qb0_ite P_tgt
      | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
      | with_reducible apply qb0_bind_ret P_tgt
      | refine qb0_bind P_tgt (qb0_query P_tgt
          (by dsimp only [e2eBhAdapterIface, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, _root_.ReductionDsl.Env.get]; exact hij' _ _)) fun _ =>
        ?_

private theorem isQueryBoundP_cliAdapterHop1KeygenProg_eval_gen {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (p_src_only : (CryptoVerification.E2E.bhGameSpec S ℓ (BitVec 512)).Domain → Bool)
    (P_tgt : (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_tgt]
    (hU : ∀ u, ¬ P_tgt (.inl u))
    (hKi : ∀ kq, p_src_only (.inl (.inl kq)) = false → ¬ P_tgt (.inr (.inl (.inl kq))) ∧
      ¬ P_tgt (.inr (.inl (.inl (translateKeyIndQDownPure kq)))))
    (hCtl : ∀ sid, p_src_only (.inl (.inr (.startDR sid))) = false → ¬ P_tgt (.inr (.inl (.inr (.startDR sid)))))
    (hTr : ∀ i p m r, p_src_only (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩) = false → ¬ P_tgt (.inr (.inr ⟨i,
      .inl (.inl (.inl (.inl (p, m, r))))⟩)))
    (hCh : ∀ i p m0 m1 r, p_src_only (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1,
      r))))⟩) = false → ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩)))
    (hDl : ∀ i p c, p_src_only (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩) = false → (∀ p' c', ¬ P_tgt (.inr (.inr ⟨i,
      .inl (.inl (.inr (p', c')))⟩))) ∧ (∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))))
    (hIj : ∀ i p c, p_src_only (.inr ⟨i, .inl (.inr (p, c))⟩) = false → ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i,
      .inl (.inr (p', c'))⟩)))
    (hCr : ∀ i p, p_src_only (.inr ⟨i, .inr p⟩) = false → ¬ P_tgt (.inr (.inr ⟨i, .inr p⟩)))
    {A : CliGameAdversary S ℓ (BitVec 512)} {m : ℕ}
    (hReassoc : (cliGameAdversaryReassoc A).IsQueryBoundP (fun q =>
      (match q with | .inl _ => false | .inr t => p_src_only t) = true) m) :
    ((cliAdapterHop1KeygenProg S ℓ b qStart decT encT).eval (fun _ =>
      cliGameAdversaryReassoc A) ()).IsQueryBoundP P_tgt m := by
  have hU0 : ∀ u, ((e2eBhAdapterIface S ℓ).fwdU u).IsQueryBoundP P_tgt 0 := fun u =>
    (isQueryBoundP_query_iff (spec := unifSpec +
      CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) P_tgt (.inl u) 0).2 (fun h => False.elim (hU u h))
  have hHandle : ∀ s t,
    ((cliAdapterHop1KeygenHandle S ℓ b qStart decT encT).eval (.cons s (.cons
    ((e2eBhAdapterCodec S ℓ).qenc t) .nil))).IsQueryBoundP P_tgt (if p_src_only t = true then 1 else 0) := by
    intro s t
    cases hp : p_src_only t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases t with (kq | cq) | ⟨i, (((⟨p, msg, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
      · unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inl P_tgt rfl ?_
        unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
        refine qb0_caseSum_inl P_tgt rfl ?_
        refine qb0_ite P_tgt (qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
          qb0_ret P_tgt) (qb0_ite P_tgt (qb0_ret P_tgt) ?_)
        · simpa [e2eBhAdapterIface,
            Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface,
            e2eBhAdapterCodec, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterCodec,
            Expr.eval, Expr.v0, Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc] using (hKi kq hp).1
        · cases hkq : kq with
          | initPrin u =>
            refine qb0_caseSum_inl P_tgt rfl (qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ => qb0_caseSum P_tgt (fun _ =>
              qb0_ret P_tgt) fun _ =>
              qb0_caseSum P_tgt (fun _ => qb0_bind P_tgt (qb0_sample P_tgt _ _ _ hU0) fun _ => qb0_ret P_tgt) fun _ =>
              qb0_ret P_tgt)
            subst hkq
            simpa [e2eBhAdapterIface,
              Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface,
              Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQdec, Expr.eval,
              Expr.v0] using (hKi (.initPrin u) hp).1
          | _ =>
            refine qb0_caseSum_inr P_tgt (by subst hkq; rfl) (qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
              qb0_ret P_tgt)
            dsimp only [e2eBhAdapterIface,
              Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface]
            rw [eval_translateKeyIndQDownExpr (.inr .v0) _ kq (by subst hkq; rfl)]
            exact (hKi kq hp).2
      · cases cq with | startDR sid =>
        unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inl P_tgt rfl ?_
        unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
        refine qb0_caseSum_inr P_tgt rfl ?_
        refine qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ => qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ =>
          qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt
        simpa [e2eBhAdapterIface,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface, e2eBhAdapterCodec,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterCodec, bhCtlUnStart,
          Expr.eval, Expr.v0, Computational.Proofs.E2E.Dsl.TablesHonest.sidOfV_sidV] using hCtl sid hp
      · unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
        unfold cliAdapterSmDispatchKeygen
        refine qb0_caseSum_inl P_tgt rfl ?_
        unfold cliAdapterTrArmKeygen cliQuery
        refine qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
          qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt
        have h' := hTr i p msg r hp
        cases p <;> cases r <;> simpa [e2eBhAdapterIface,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface, e2eBhAdapterCodec,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterCodec,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.smQenc, Expr.eval, Expr.v1,
          Expr.v2, _root_.ReductionDsl.Env.get] using h'
      · unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
        unfold cliAdapterSmDispatchKeygen
        refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_)
        unfold cliAdapterChArmKeygen cliQuery
        refine qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
          qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt
        have h' := hCh i p m0 m1 r hp
        cases p <;> cases r <;> simpa [e2eBhAdapterIface,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface, e2eBhAdapterCodec,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterCodec,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.smQenc, Expr.eval, Expr.v1,
          Expr.v3, _root_.ReductionDsl.Env.get] using h'
      · exact isQueryBoundP_cliAdapterHop1KeygenHandle_dl b qStart decT encT P_tgt s i p c (hDl i p c hp).1
          (hDl i p c hp).2
      · exact isQueryBoundP_cliAdapterHop1KeygenHandle_ij b qStart decT encT P_tgt s i p c (hIj i p c hp)
      · unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
        unfold cliAdapterSmDispatchKeygen
        refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr
          P_tgt rfl ?_)))
        unfold adapterCrArm
        refine qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
          qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt
        have h' := hCr i p hp
        cases p <;> simpa [e2eBhAdapterIface,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterIface, e2eBhAdapterCodec,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eAdapterCodec,
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.smQenc, Expr.eval, Expr.v0,
          Expr.v1, Expr.v5, _root_.ReductionDsl.Env.get] using h'
    · simp only [↓reduceIte]
      rw [← cliAdapterHop1KeygenHandle_queries_eq_one b qStart decT encT]
      exact Comp.queryBound_eval P_tgt (fun _ => 1) (fun _ => 0) (fun _ _ _ =>
        le_rfl) hU0 (cliAdapterHop1KeygenHandle S ℓ b qStart decT encT) _
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec +
    CryptoVerification.E2E.bhGameSpec S ℓ (BitVec 512)) α) (n : ℕ) s,
      oa.IsQueryBoundP (fun q => (match q with | .inl _ => false | .inr t => p_src_only t) = true) n →
      ((simulateQ (_root_.ReductionDsl.CostedReduction.impl
        (cliAdapterHop1KeygenProg S ℓ b qStart decT encT)) oa).run s).IsQueryBoundP P_tgt n := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _ _ _
      simp [simulateQ_pure]
    | query_bind q cont ih =>
      intro n s hoa
      rw [isQueryBoundP_query_bind_iff] at hoa
      rw [simulateQ_query_bind, StateT.run_bind]
      rcases q with u | t
      · have hStepU :
          ((_root_.ReductionDsl.CostedReduction.impl (cliAdapterHop1KeygenProg S ℓ b qStart decT encT)
          (.inl u)).run s).IsQueryBoundP P_tgt 0 :=
          isQueryBoundP_bind (n := 0) (m := 0) (hU0 u) fun a _ => isQueryBoundP_pure P_tgt (a, s) 0
        exact (isQueryBoundP_bind hStepU fun z _ => ih z.1 n z.2 (by simpa using hoa.2 z.1)).mono (by omega)
      · have hStep :
          ((_root_.ReductionDsl.CostedReduction.impl (cliAdapterHop1KeygenProg S ℓ b qStart decT encT)
          (.inr t)).run s).IsQueryBoundP P_tgt (if p_src_only t = true then 1 else 0) := by
          rw [← Nat.add_zero (if p_src_only t = true then 1 else 0)]
          exact isQueryBoundP_bind (hHandle s t) fun _ _ => isQueryBoundP_pure P_tgt _ 0
        cases hp : p_src_only t
        · exact (isQueryBoundP_bind hStep fun z _ => ih z.1 n z.2 (by simpa [hp] using hoa.2 z.1)).mono (by simp [hp])
        · have hpos : 0 < n := hoa.1.resolve_left (by simp [hp])
          exact (isQueryBoundP_bind hStep fun z _ =>
            ih z.1 (n - 1) z.2 (by simpa [hp] using hoa.2 z.1)).mono (by simp [hp]; omega)
  unfold _root_.ReductionDsl.CostedReduction.eval
  dsimp only [cliAdapterHop1KeygenProg, Comp.eval]
  rw [pure_bind]
  exact isQueryBoundP_bind (m := 0) (hSim _ m _ hReassoc) fun _ _ => isQueryBoundP_pure P_tgt _ 0

private theorem isQueryBoundP_congr_src_keygen {ι α : Type} {spec : OracleSpec ι}
    {p q : ι → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ x, q x ↔ p x)
    {oa : OracleComp spec α} {n : ℕ} (h : oa.IsQueryBoundP p n) : oa.IsQueryBoundP q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1.imp (mt (hpq t).mp) id, fun u => ?_⟩
    by_cases ht : p t <;> [have hqt := (hpq t).mpr ht; have hqt := mt (hpq t).mp ht] <;>
      simpa [ht, hqt] using ih u (by simpa [ht] using h.2 u)

private theorem isQueryBoundP_cliAdapterHop1KeygenProg_classify {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (pKi : _root_.SignalPqxdh.KeyIndQuery S → Bool) (hpKi : ∀ kq, pKi (translateKeyIndQDownPure kq) = pKi kq)
    (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool) {A : CliGameAdversary S ℓ (BitVec 512)} {m : ℕ}
    (hA : A.run.IsQueryBoundP (fun q => CryptoVerification.E2E.bhClassifyComposed pKi pCtl pInst q = true) m) :
    ((cliAdapterHop1KeygenProg S ℓ b qStart decT encT).eval (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
      (fun q => Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget pKi pCtl pInst q = true) m :=
  isQueryBoundP_cliAdapterHop1KeygenProg_eval_gen b qStart decT encT
    (CryptoVerification.E2E.bhClassifyGameOnly pKi pCtl pInst)
    (fun q => Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget pKi pCtl pInst q = true)
    (fun _ => by simp [Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget])
    (fun kq h => by simp [CryptoVerification.E2E.bhClassifyGameOnly, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly, hpKi] at h ⊢; exact h)
    (fun _ h => by simpa [CryptoVerification.E2E.bhClassifyGameOnly, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] using h)
    (fun _ _ _ _ h => by simpa [CryptoVerification.E2E.bhClassifyGameOnly, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] using h)
    (fun _ _ _ _ _ h => by simpa [CryptoVerification.E2E.bhClassifyGameOnly, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] using h)
    (fun _ _ _ h => by simp [CryptoVerification.E2E.bhClassifyGameOnly, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h ⊢; exact fun _ => h)
    (fun _ _ _ h _ _ => by simpa [CryptoVerification.E2E.bhClassifyGameOnly, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] using h)
    (fun _ _ h => by simpa [CryptoVerification.E2E.bhClassifyGameOnly, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] using h)
    (isQueryBoundP_congr_src_keygen (q := fun q =>
      (match q with | .inl _ => false | .inr t => CryptoVerification.E2E.bhClassifyGameOnly pKi pCtl pInst t) =
      true) (fun q => by cases q <;> simp [CryptoVerification.E2E.bhClassifyGame])
      (CryptoVerification.E2E.isQueryBoundP_bhAdvRun pKi pCtl pInst A m hA))

end QueryBoundsKeygen

/-- `cliDslBA_hop1Keygen` preserves all per-instance query bounds of `A` (never exceeding `b`,
`qStart`, `qs`, since uninitialized `.genOPK` returns locally and every other query forwards at
most 1 `BhG` query). -/
theorem cliDslBA_hop1Keygen_perInstanceQueryBounds (S : Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    TargetAdvPerInstanceBounded (cliDslBA_hop1Keygen S ℓ b qStart A) b qStart qs := by
  unfold cliDslBA_hop1Keygen
  rw [cliAdapterHop1KeygenAtomic_eval_eq]
  obtain ⟨⟨hRo, hInit, hAcc, hTot, hOn, hStartTot, hDr⟩, hStart, hPerInst⟩ := hA
  have hC := @isQueryBoundP_cliAdapterHop1KeygenProg_classify S ℓ b qStart _ x25519DecT x25519EncT
  refine ⟨hC _ (fun kq => by cases kq <;> rfl) _ _ (isQueryBoundP_congr_src_keygen
    (by rintro (((_ | kq) | _) | _) <;> [simp [CryptoVerification.E2E.bhClassifyComposed]; (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed]); simp [CryptoVerification.E2E.bhClassifyComposed]; simp [CryptoVerification.E2E.bhClassifyComposed]]) hRo),
    hC _ (fun kq => by cases kq <;> rfl) _ _
      (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | kq) | _) | _) <;> [simp [CryptoVerification.E2E.bhClassifyComposed]; (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed]); simp [CryptoVerification.E2E.bhClassifyComposed]; simp [CryptoVerification.E2E.bhClassifyComposed]]) hInit),
    hC _ (fun kq => by cases kq <;> rfl) _ _
      (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | kq) | _) | _) <;> [simp [CryptoVerification.E2E.bhClassifyComposed]; (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed]); simp [CryptoVerification.E2E.bhClassifyComposed]; simp [CryptoVerification.E2E.bhClassifyComposed]]) hAcc),
    hC _ (fun _ => rfl) _ _
      (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | _) | _) | _) <;> simp [CryptoVerification.E2E.bhClassifyComposed]) hTot),
    hC _ (fun kq => by cases kq <;> rfl) _ _
      (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | kq) | _) | _) <;> [simp [CryptoVerification.E2E.bhClassifyComposed]; (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed]); simp [CryptoVerification.E2E.bhClassifyComposed]; simp [CryptoVerification.E2E.bhClassifyComposed]]) hOn),
    hC _ (fun _ => rfl) _ _
      (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | _) | _) | _) <;> simp [CryptoVerification.E2E.bhClassifyComposed]) hStartTot),
    hC _ (fun _ => rfl) _ _
      (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | _) | _) | _) <;> simp [CryptoVerification.E2E.bhClassifyComposed]) hStart),
    hC _ (fun _ => rfl) _ _
      (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | _) | _) | _) <;> simp [CryptoVerification.E2E.bhClassifyComposed]) hDr),
    fun k hk => hC _ (fun _ =>
      rfl) _ _ (isQueryBoundP_congr_src_keygen
      (by rintro (((_ | _) | _) | ⟨i, _⟩) <;> simp [CryptoVerification.E2E.bhClassifyComposed, CryptoVerification.E2E.bhIsInstQueryWithSpqr]) (hPerInst k hk))⟩

/-- Honest-send-coin preservation through the `keygen` Hop-1 CLI adapter (`cliDslBA_hop1Keygen`):
if `A` never supplies SPQR V1 send coins (`CliHonestSendCoins A`), then
`cliDslBA_hop1Keygen S ℓ b qStart A` never supplies SPQR V1 send coins to the target multi-session
game (`TargetHonestSendCoins`). -/
theorem targetHonestSendCoins_cliDslBA_hop1Keygen (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hHC : CryptoVerification.E2E.CliHonestSendCoins A) :
    Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.TargetHonestSendCoins
      (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  unfold cliDslBA_hop1Keygen
  rw [cliAdapterHop1KeygenAtomic_eval_eq]
  let p_only : (CryptoVerification.E2E.bhGameSpec S ℓ (BitVec 512)).Domain → Bool := fun t =>
    match t with | .inr ⟨_, sq⟩ => CryptoVerification.E2E.smSpecChoosesCoins sq | _ => false
  have hReassoc : (cliGameAdversaryReassoc A).IsQueryBoundP (fun q =>
    (match q with | .inl _ => false | .inr t => p_only t) = true) 0 := by
    have haux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α),
        oa.IsQueryBoundP (fun q => CryptoVerification.E2E.composedChoosesCoins q = true) 0 →
        (simulateQ (CryptoVerification.E2E.bhAdvToGameImpl S ℓ (BitVec 512)) oa).IsQueryBoundP (fun q =>
          (match q with | .inl _ => false | .inr t => p_only t) = true) 0 := by
      intro α oa
      induction oa using OracleComp.inductionOn with
      | pure _ =>
        intro _
        simp [simulateQ_pure]
      | query_bind q mx ih =>
        intro h
        rw [isQueryBoundP_query_bind_iff] at h
        have h0 : ¬ CryptoVerification.E2E.composedChoosesCoins q = true := by simpa using h.1
        rw [simulateQ_query_bind]
        refine isQueryBoundP_bind (n := 0) (m := 0) ?_ fun u _ => ih u (by simpa [h0] using h.2 u)
        rcases q with ((n | kq) | cq) | ⟨i, sq⟩
        · exact (isQueryBoundP_query_iff (spec := unifSpec +
            CryptoVerification.E2E.bhGameSpec S ℓ (BitVec 512)) _ (.inl n) 0).2 (by simp)
        · exact (isQueryBoundP_query_iff (spec := unifSpec +
            CryptoVerification.E2E.bhGameSpec S ℓ (BitVec 512)) _ (.inr (.inl (.inl kq))) 0).2 (by simp [p_only])
        · exact (isQueryBoundP_query_iff (spec := unifSpec +
            CryptoVerification.E2E.bhGameSpec S ℓ (BitVec 512)) _ (.inr (.inl (.inr cq))) 0).2 (by simp [p_only])
        · exact (isQueryBoundP_query_iff (spec := unifSpec +
            CryptoVerification.E2E.bhGameSpec S ℓ (BitVec 512)) _ (.inr (.inr ⟨i, sq⟩)) 0).2 (by
            rcases sq with (((⟨_, _, r⟩ | ⟨_, _, _, r⟩) | _) | _) | _ <;>
              first
              | (simp [p_only, CryptoVerification.E2E.smSpecChoosesCoins]; done)
              | simpa [p_only, CryptoVerification.E2E.composedChoosesCoins, CryptoVerification.E2E.smSpecChoosesCoins] using h0)
    exact haux A.run hHC
  exact isQueryBoundP_cliAdapterHop1KeygenProg_eval_gen b qStart x25519DecT x25519EncT p_only
    (fun q => Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins q = true)
    (fun _ => by simp [Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins])
    (fun _ _ => by simp [Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins])
    (fun _ _ => by simp [Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins])
    (fun _ _ _ _ h => by simpa [p_only, Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins, CryptoVerification.E2E.smSpecChoosesCoins] using h)
    (fun _ _ _ _ _ h => by simpa [p_only, Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins, CryptoVerification.E2E.smSpecChoosesCoins] using h)
    (fun _ _ _ _ => ⟨fun _
      _ => by simp [Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins, CryptoVerification.E2E.smSpecChoosesCoins], fun _ _ => by simp [Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins, CryptoVerification.E2E.smSpecChoosesCoins]⟩)
    (fun _ _ _ _ _ _ => by simp [Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins, CryptoVerification.E2E.smSpecChoosesCoins])
    (fun _ _ _ => by simp [Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound.bhTargetChoosesCoins, CryptoVerification.E2E.smSpecChoosesCoins])
    hReassoc

end Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
