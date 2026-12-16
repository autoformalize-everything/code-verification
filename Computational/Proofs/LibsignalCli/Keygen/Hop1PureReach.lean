/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Reachable State Invariant & Word-Width Fits for `keygen` Hop-1

Untrusted, proofs only (`Computational/Proofs/`).

Keygen mirror of `CliHop1PureBoundsReach` for `Hop1PureLift.cliAdapterHop1KeygenPureSat`:
1. Extended reachable-state invariant `Hop1KeygenReach` (`DrvKeygenMirrorBounded`,
   `DrvKeygenBytesBounded`, `InstTblBytesBounded`, and `OrigInstTblBytesBounded` for the 5th
   mirror field `origInstMetaTbl : .tbl (.opt (.prod U32 hdrT))`).
2. `exprFitsW` for all 13 new `E2EPureOp`s and all keygen pure expressions.
3. `compFitsW` on `init`, `finish`, and `handle` (`hop1Keygen_compFitsW_{init,finish,handle}`).
4. `Hop1KeygenReach` preservation on `init` and `handle` (`hop1KeygenReach_{init,step}`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (KeyIndResponse QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery Bytes bhCtlUnStart e2eBhAdapterCodec e2eBhAdapterIface
  ofU8 toU8)
open CryptoVerification.E2E.Abstract (BhCliGA sessionIOBound)
open CryptoVerification.E2E.Costed (B BV256 BinStT E2EAdapterTag E2EPureOp E2EUnifBase FinT PB
  PU32 U8 U32 bundleOfV bundleT bundleV e2eAdapterCodec e2eAdapterIface e2eAdapterOps e2ePureOps
  e2eSig hdrOfV hdrT hdrV keyIndQT keyIndRT sidT smQT)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicPureOps atomicSig bits binStIo
  e2eEncodeSessionRecord ghostStIo keyIndRdec)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (castDen mapEnv mapTy toAtomicVal toDen ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  initRegIdExpr isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT
  adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (mem_gsupp_bind_iff
  mem_gsupp_pure_iff valFitsW_castDen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1AnsPredSpec Hop1WidthCore InstTblBytesBounded IsPureLeftOp e2eEnc hop1ActiveAns_valFitsW
  ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR e2eBhAdapterCodecSat
  hop1ActiveTag)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_on M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (bv256LowU32Expr byteAt32ToNatExpr
  clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenHandle
  cliAdapterHop1KeygenProg cliAdapterIjArmKeygen cliAdapterKeygenStateTy
  cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen
  cliAliceUpdateStateKeygenExpr cliBobUpdateStateKeygenExpr drvMirrorKeygenTy
  guardPromoteKeygenExpr isUninitGenOpkExpr natToByte1Expr shiftBundleDownExpr shiftBundleUpExpr
  shiftHdrDownExpr shiftHdrUpExpr shiftPu32DownExpr shiftPu32UpExpr sidInitPrinExpr
  stepBaseMirrorKeygenNonInitExpr translateKeyIndQDownExpr translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (SimpleCompWithSamp
  binStIo_e2eEncodeSessionRecord_three_mul_le bits_lt_256_of_lt_two_pow_192 clampSatGq
  cliAdapterHop1KeygenPureSat compFitsW_fullLiftC_samp_iff compFitsW_gsupp_valFitsW_samp
  compOps_cliAdapterHop1KeygenProg e2eAnsPred e2eAnsPred_ch_iff e2eAnsPred_cr_iff
  e2eAnsPred_ki_iff e2eAnsPred_tr_iff encode_bytes_length encode_e2eEncodeSessionRecord_length_le
  fullLiftC ghostStIo_three_mul_le gsupp_fullLiftC_samp_iff hdr_io_le_of_bounded
  hop1WidthCore_bounds ofAtomicVal_toAtomicVal pSatKeygen_finish_eq_fullLiftC
  pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC parsePreKeyWire_out_props
  partneredInnerBytes_length_le qenc_clampSatGq_props qenc_sat_eq_toAtomicVal
  simpleCompWithSamp_cliAdapterHop1KeygenProg splitWhisperWire_length_le toAtomicVal_ofAtomicVal
  toCompTag toCompTag_cod_eq valFitsW_toAtomicVal_iff wrapPreKeyWire_length_le
  wrapWhisperWire_length_le)

/-! ## §1. Keygen State Reachability Invariant (`Hop1KeygenReach`) -/

section ReachDefs

private theorem fits_of_lt_64 {w k : ℕ} (hwWin : RAMWordWindow w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.1)

private theorem e2eEnc_bytes_length {ℓ : ℕ} (k : ℕ+) (bs : Bytes) :
    (e2eEnc ℓ (.bytes k) bs).length = 9 * bs.length + 1 := encode_bytes_length bs

private theorem e2eEnc_pbytes_length {ℓ : ℕ} (k : ℕ+) (pb : SignalPqxdh.Bytes) :
    (e2eEnc ℓ (.pbytes k) pb).length = 9 * pb.length + 1 := bytes_encode_length pb

/-- List-length caps on the 4 online mirror lists inside `drvMirrorKeygenTy S ℓ`. -/
@[expose] def DrvKeygenMirrorBounded {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (d : (drvMirrorKeygenTy S ℓ).denote) : Prop :=
  d.1.length ≤ M_id_on S b ∧ d.2.1.length ≤ M_spk_on S b ∧
  d.2.2.1.length ≤ M_opk_on S b ∧ d.2.2.2.1.length ≤ M_send_on S b

/-- Byte-length bounds on the 4 online mirror lists inside `drvMirrorKeygenTy S ℓ`. -/
@[expose] def DrvKeygenBytesBounded (w : ℕ) {S : Setup} {ℓ : ℕ}
    (d : (drvMirrorKeygenTy S ℓ).denote) : Prop :=
  (∀ e ∈ d.1, e.2.1.length ≤ 15000) ∧
  (∀ e ∈ d.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.1, e.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.2.1, BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)

/-- Byte-length bound on every `some (origRegIdA, hdr0)` entry in `origInstMetaTbl`. -/
@[expose] def OrigInstTblBytesBounded (w : ℕ) {ℓ : ℕ}
    (m : ℕ → Option ((U32 (ℓ := ℓ)).denote × (hdrT (ℓ := ℓ)).denote)) : Prop :=
  ∀ i, Fits w i → ∀ om, m i = some om → HdrBytesBounded 15000 om.2

/-- Atomic-signature state type of `cliAdapterHop1KeygenPureSat`. -/
abbrev hop1KeygenSatStateTy (S : Setup) (ℓ : ℕ) : Ty (atomicSig ℓ X25519Pt) :=
  mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterKeygenStateTy S ℓ)

theorem pSatKeygen_σ_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ = hop1KeygenSatStateTy S ℓ := rfl

/-- Reachable state invariant over `hop1KeygenSatStateTy S ℓ`. -/
@[expose] def Hop1KeygenReachState (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) : Prop :=
  let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ) s ∧
  DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
  DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧
  InstTblBytesBounded w (ℓ := ℓ) s₀.1 ∧
  OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2

theorem hop1KeygenReachState_iff_e2e (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) :
    Hop1KeygenReachState S ℓ b w s ↔
      let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
      ValFitsW w (e2eEnc ℓ) (cliAdapterKeygenStateTy S ℓ) s₀ ∧
      DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
      DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s₀.1 ∧
      OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2 := by
  dsimp only [Hop1KeygenReachState]
  have h1 : ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ) s =
      ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (hop1KeygenSatStateTy S ℓ)
        (toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)
          (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)) := by
    rw [toAtomicVal_ofAtomicVal]
  rw [h1]
  exact and_congr_left' (valFitsW_toAtomicVal_iff ℓ w (cliAdapterKeygenStateTy S ℓ) _)

/-- Step-indexed reachable state invariant for `cliAdapterHop1KeygenPureSat`. -/
@[expose] def Hop1KeygenReach (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
    (_m : ℕ) (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) : Prop :=
  Hop1KeygenReachState S ℓ b w (castDen (pSatKeygen_σ_eq S ℓ b qStart w hw0) s)

theorem hop1KeygenReach_valFitsW {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart w : ℕ} {hw0 : 0 < w}
    {m : ℕ} {s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote}
    (h : Hop1KeygenReach S ℓ b qStart w hw0 m s) :
    ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ s :=
  (valFitsW_castDen (pSatKeygen_σ_eq S ℓ b qStart w hw0) s).2 h.1

theorem rho_finish_keygen_state_eq_mapEnv (S : Setup) (ℓ : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) (bOut : Bool) :
    (Env.cons s (.cons bOut .nil) : Env [hop1KeygenSatStateTy S ℓ, .bool]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) (.cons bOut .nil) :
        Env [cliAdapterKeygenStateTy S ℓ, .bool]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s).symm rfl

theorem rho_handle_keygen_state_eq_mapEnv (S : Setup) (ℓ w : ℕ)
    (s : (hop1KeygenSatStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
      Env [hop1KeygenSatStateTy S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
        (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil) :
        Env [cliAdapterKeygenStateTy S ℓ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s).symm
    (congrArg₂ Env.cons (qenc_sat_eq_toAtomicVal S ℓ w gq) rfl)

end ReachDefs

/-! ## §2. Pure-Op & Expression `exprFitsW` Helpers (Old + 13 Keygen Ops) -/

section OpAndExprFits

variable {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}

private theorem fits_pbytesEq_headroom {a b : ℕ} (hwWin : RAMWordWindow w)
    (ha : a ≤ 15000) (hb : b ≤ 2 ^ (w - 20)) :
    Fits w (opFitsK * w * (1 + ((a + 31) / 32 + 1) + ((b + 31) / 32 + 1) + 1 + 1)) := by
  show opFitsK * w * (1 + ((a + 31) / 32 + 1) + ((b + 31) / 32 + 1) + 1 + 1) < 2 ^ w
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have hpow20 : 2 ^ w = 1048576 * 2 ^ (w - 20) := by
    have hwEq : w = 20 + (w - 20) := by omega
    have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    conv_lhs => rw [hwEq, Nat.pow_add, h20]
  have h44_le : 1500000 ≤ 2 ^ (w - 20) :=
    (by norm_num : 1500000 ≤ 2 ^ 44).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hkw : opFitsK * w ≤ 3072 := by
    unfold opFitsK
    omega
  have hinner : 1 + ((a + 31) / 32 + 1) + ((b + 31) / 32 + 1) + 1 + 1 ≤ 475 + 2 ^ (w - 20) / 32 := by
    generalize 2 ^ (w - 20) = P at hb
    omega
  have hmul := Nat.mul_le_mul hkw hinner
  generalize 2 ^ (w - 20) = P at hpow20 h44_le hmul
  omega

private theorem fits_small_op_io {io : ℕ} (hwWin : RAMWordWindow w) (hio : io ≤ 1024) :
    Fits w (opFitsK * w * (io + 1)) := by
  have hw192 : w ≤ 192 := hwWin.2
  have h1 : opFitsK * w * (io + 1) ≤ 16 * 192 * 1025 := by
    unfold opFitsK
    exact Nat.mul_le_mul (by omega) (by omega)
  exact fits_of_lt_64 hwWin (lt_of_le_of_lt h1 (by norm_num))

private theorem valFitsW_u32 (hwWin : RAMWordWindow w) (x : (U32 (ℓ := ℓ)).denote) :
    ValFitsW w (e2eEnc ℓ) U32 x := fits_of_lt_64 hwWin (by change 32 < 2 ^ 64; norm_num)

private theorem valFitsW_pu32 (hwWin : RAMWordWindow w) (x : (PU32 (ℓ := ℓ)).denote) :
    ValFitsW w (e2eEnc ℓ) PU32 x := fits_of_lt_64 hwWin (by change 32 < 2 ^ 64; norm_num)

private theorem valFitsW_u8 (hwWin : RAMWordWindow w) (x : (U8 (ℓ := ℓ)).denote) :
    ValFitsW w (e2eEnc ℓ) U8 x := fits_of_lt_64 hwWin (by change 8 < 2 ^ 64; norm_num)

local macro "small_io_tac" hwWin:term : tactic => `(tactic| (
  refine fits_small_op_io ($hwWin:term) ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io];
  omega))

private theorem valFitsW_bytes_15000 (hwWin : RAMWordWindow w) {k : ℕ+} {bs : Bytes}
    (h : bs.length ≤ 15000) : ValFitsW w (e2eEnc ℓ) (B k) bs := by
  change Fits w (e2eEnc ℓ (.bytes k) bs).length
  rw [e2eEnc_bytes_length]
  exact fits_of_lt_64 hwWin (by omega)

private theorem valFitsW_pbytes_15000 (hwWin : RAMWordWindow w) {k : ℕ+} {pb : SignalPqxdh.Bytes}
    (h : pb.length ≤ 15000) : ValFitsW w (e2eEnc ℓ) (PB k) pb := by
  change Fits w (e2eEnc ℓ (.pbytes k) pb).length
  rw [e2eEnc_pbytes_length]
  exact fits_of_lt_64 hwWin (by omega)

private theorem valFitsW_hdr_of_bounded (hwWin : RAMWordWindow w)
    {h : (hdrT (ℓ := ℓ)).denote} (hh : HdrBytesBounded 15000 h) : ValFitsW w (e2eEnc ℓ) hdrT h := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  refine ⟨valFitsW_pbytes_15000 hwWin hh.1, valFitsW_pbytes_15000 hwWin hh.2.1, f32, ?_, f32,
    valFitsW_pbytes_15000 hwWin hh.2.2⟩
  cases h.2.2.2.1 with | none => trivial | some _ => exact f32

private theorem bundleBytesBounded_of_encode_le {K : ℕ} (b : SignalPqxdh.PreKeyBundleInput)
    (hLen : (BitCodec.encode b).length ≤ 9 * K + 1) : BundleBytesBounded K (bundleV (ℓ := ℓ) b) := by
  have henc : (BitCodec.encode b).length = (BitCodec.encode b.ikB).length +
      (BitCodec.encode b.spkId).length + (BitCodec.encode b.spkB).length +
      (BitCodec.encode b.spkSig).length + (BitCodec.encode b.opkB?).length +
      (BitCodec.encode b.pqspkId).length + (BitCodec.encode b.pqspkB).length +
      (BitCodec.encode b.pqspkSig).length := by
    change (BitCodec.encode b.ikB ++ BitCodec.encode b.spkId ++ BitCodec.encode b.spkB ++
      BitCodec.encode b.spkSig ++ BitCodec.encode b.opkB? ++ BitCodec.encode b.pqspkId ++
      BitCodec.encode b.pqspkB ++ BitCodec.encode b.pqspkSig).length = _
    simp only [List.length_append]
  rw [bytes_encode_length, bytes_encode_length, bytes_encode_length,
    bytes_encode_length, bytes_encode_length] at henc
  dsimp only [BundleBytesBounded, bundleV]
  refine ⟨by omega, by omega, by omega, fun p hp => ?_, by omega, by omega⟩
  rw [hp] at henc
  have hopk_len : (BitCodec.encode (some p)).length = 1 + 32 + (9 * p.2.length + 1) := by
    change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length = _
    simp only [List.length_cons, List.length_append]
    rw [bytes_encode_length p.2]
    have hp1 : (BitCodec.encode p.1).length = 32 := rfl
    omega
  rw [hopk_len] at henc
  omega

private theorem hdrBytesBounded_of_encode_le {K : ℕ} (h : SignalPqxdh.HandshakeHdr)
    (hLen : (BitCodec.encode h).length ≤ 9 * K + 1) : HdrBytesBounded K (hdrV (ℓ := ℓ) h) := by
  have henc : (BitCodec.encode h).length = (BitCodec.encode h.ikAPk).length +
      (BitCodec.encode h.ekAPk).length + (BitCodec.encode h.spkId).length +
      (BitCodec.encode h.opkId?).length + (BitCodec.encode h.pqspkId).length +
      (BitCodec.encode h.kemCt).length := by
    change (BitCodec.encode h.ikAPk ++ BitCodec.encode h.ekAPk ++ BitCodec.encode h.spkId ++
      BitCodec.encode h.opkId? ++ BitCodec.encode h.pqspkId ++ BitCodec.encode h.kemCt).length = _
    simp only [List.length_append]
  rw [bytes_encode_length, bytes_encode_length, bytes_encode_length] at henc
  dsimp only [HdrBytesBounded, hdrV]
  exact ⟨by omega, by omega, by omega⟩

/-- Extended byte-length bounds on `keyIndRdec kr` (adds `.corrResp` and `.spkSkResp` for
`clampScalar25519Expr` in `translateKeyIndRUpExpr`). -/
theorem keyIndRdec_bytes_le_15000_keygen {ℓ : ℕ}
    (kr : (keyIndRT (ℓ := ℓ)).denote)
    (hkr : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr)).length ≤ 2 ^ 17) :
    (∀ ik s, kr = .inr (.inl (ik, s)) → ik.length ≤ 15000) ∧
    (∀ pk, kr = .inr (.inr (.inl pk)) → pk.length ≤ 15000) ∧
    (∀ ik s, kr = .inr (.inr (.inr (.inl (ik, s)))) → ik.length ≤ 15000 ∧ s.length ≤ 15000) ∧
    (∀ bnd, kr = .inr (.inr (.inr (.inr (.inl bnd)))) →
      bnd.2.2.1.length ≤ 15000 ∧ bnd.2.2.2.2.2.2.1.length ≤ 15000) ∧
    (∀ h, kr = .inr (.inr (.inr (.inr (.inr (.inl h))))) → HdrBytesBounded 15000 h) ∧
    (∀ sk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
      sk.length ≤ 15000) := by
  have h15k : 2 ^ 17 ≤ 9 * 15000 + 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ik s rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.initPrinResp ik s)).length =
        (BitCodec.encode (1 : ℕ)).length + (9 * ik.length + 1) + (9 * s.length + 1) := by
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length = _
      simp only [List.length_append]
      rw [bytes_encode_length ik, bytes_encode_length s]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega
  · rintro pk rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.pkResp pk)).length =
        (BitCodec.encode (2 : ℕ)).length + (9 * pk.length + 1) := by
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length = _
      simp only [List.length_append]
      rw [bytes_encode_length pk]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega
  · rintro ik s rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.corrResp ik s)).length =
        (BitCodec.encode (3 : ℕ)).length + (9 * ik.length + 1) + (9 * s.length + 1) := by
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length = _
      simp only [List.length_append]
      rw [bytes_encode_length ik, bytes_encode_length s]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega
  · rintro bnd rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.bundleResp (bundleOfV (ℓ := ℓ) bnd))).length =
        (BitCodec.encode (4 : ℕ)).length + (BitCodec.encode (bundleOfV (ℓ := ℓ) bnd)).length := by
      change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode _).length = _
      simp only [List.length_append]
    have hkr' : (BitCodec.encode (KeyIndResponse.bundleResp (bundleOfV (ℓ := ℓ) bnd))).length ≤ 2 ^ 17 := hkr
    rw [henc] at hkr'
    have hbnd := bundleBytesBounded_of_encode_le (ℓ := ℓ) (K := 15000) (bundleOfV (ℓ := ℓ) bnd) (by omega)
    exact ⟨hbnd.2.1, hbnd.2.2.2.2.1⟩
  · rintro h rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.hdrResp (hdrOfV (ℓ := ℓ) h))).length =
        (BitCodec.encode (5 : ℕ)).length + (BitCodec.encode (hdrOfV (ℓ := ℓ) h)).length := by
      change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode _).length = _
      simp only [List.length_append]
    have hkr' : (BitCodec.encode (KeyIndResponse.hdrResp (hdrOfV (ℓ := ℓ) h))).length ≤ 2 ^ 17 := hkr
    rw [henc] at hkr'
    exact hdrBytesBounded_of_encode_le (ℓ := ℓ) (K := 15000) (hdrOfV (ℓ := ℓ) h) (by omega)
  · rintro sk rfl
    dsimp only [keyIndRdec] at hkr
    have henc : (BitCodec.encode (KeyIndResponse.spkSkResp sk)).length =
        (BitCodec.encode (10 : ℕ)).length + (9 * sk.length + 1) := by
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length = _
      simp only [List.length_append]
      rw [bytes_encode_length sk]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hkr
    omega

private theorem exprFitsW_caseSum_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Δ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
    {e : Expr O Δ (.sum t₁ t₂)} {l : Expr O (t₁ :: Δ) u} {r : Expr O (t₂ :: Δ) u} {ρ : Env Δ}
    (he : exprFitsW w enc e ρ) (hl : ∀ x, exprFitsW w enc l (.cons x ρ))
    (hr : ∀ y, exprFitsW w enc r (.cons y ρ)) : exprFitsW w enc (.caseSum e l r) ρ :=
  ⟨he, by cases e.eval ρ with | inl x => exact hl x | inr y => exact hr y⟩

private theorem exprFitsW_caseSum_eq {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Δ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
    {e : Expr O Δ (.sum t₁ t₂)} {l : Expr O (t₁ :: Δ) u} {r : Expr O (t₂ :: Δ) u} {ρ : Env Δ}
    (he : exprFitsW w enc e ρ) (hl : ∀ x, e.eval ρ = .inl x → exprFitsW w enc l (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr y → exprFitsW w enc r (.cons y ρ)) :
    exprFitsW w enc (.caseSum e l r) ρ :=
  ⟨he, by cases h : e.eval ρ with | inl x => exact hl x h | inr y => exact hr y h⟩

private theorem exprFitsW_caseOpt_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Δ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Δ (.opt t)} {n : Expr O Δ u} {s : Expr O (t :: Δ) u} {ρ : Env Δ}
    (he : exprFitsW w enc e ρ) (hn : exprFitsW w enc n ρ) (hs : ∀ x, exprFitsW w enc s (.cons x ρ)) :
    exprFitsW w enc (.caseOpt e n s) ρ :=
  ⟨he, by cases e.eval ρ with | none => exact hn | some x => exact hs x⟩

private theorem exprFitsW_caseOpt_eq {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Δ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Δ (.opt t)} {n : Expr O Δ u} {s : Expr O (t :: Δ) u} {ρ : Env Δ}
    (he : exprFitsW w enc e ρ) (hn : exprFitsW w enc n ρ)
    (hs : ∀ x, e.eval ρ = some x → exprFitsW w enc s (.cons x ρ)) :
    exprFitsW w enc (.caseOpt e n s) ρ :=
  ⟨he, by cases h : e.eval ρ with | none => exact hn | some x => exact hs x h⟩

private theorem exprFitsW_ite_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Δ : List (Ty S₀)} {u : Ty S₀}
    {c : Expr O Δ .bool} {a b : Expr O Δ u} {ρ : Env Δ}
    (hc : exprFitsW w enc c ρ) (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ := ⟨hc, by cases c.eval ρ <;> [exact hb; exact ha]⟩

private theorem exprFitsW_ite_eq {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Δ : List (Ty S₀)} {u : Ty S₀}
    {c : Expr O Δ .bool} {a b : Expr O Δ u} {ρ : Env Δ}
    (hc : exprFitsW w enc c ρ) (ha : c.eval ρ = true → exprFitsW w enc a ρ)
    (hb : c.eval ρ = false → exprFitsW w enc b ρ) : exprFitsW w enc (.ite c a b) ρ :=
  ⟨hc, by cases h : c.eval ρ <;> [exact hb h; exact ha h]⟩

private theorem exprFitsW_letE_of {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b₀ : S₀.Base) → S₀.den b₀ → List Bool} {Δ : List (Ty S₀)} {t u : Ty S₀}
    {a : Expr O Δ t} {b : Expr O (t :: Δ) u} {ρ : Env Δ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b (.cons (a.eval ρ) ρ)) :
    exprFitsW w enc (.letE a b) ρ := ⟨ha, hb⟩

private theorem exprFitsW_adapterPureOp (p : E2EPureOp)
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ)
    (ha : exprFitsW w (e2eEnc ℓ) a ρ)
    (hVal : ValFitsW w (e2eEnc ℓ) ((e2ePureOps ℓ).cod p) ((e2ePureOps ℓ).eval p (a.eval ρ)))
    (hIo : Fits w (opFitsK * w * ((e2ePureOps ℓ).ioW p (a.eval ρ) + 1))) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp p a) ρ := ⟨ha, hVal, hIo⟩

-- Small-op `exprFitsW` helpers
private theorem op_fits_finEq {m : ℕ} (hwWin : RAMWordWindow w) (hm : m ≤ 2 ^ 32)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (FinT m) (FinT m))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp (.finEq m) a) ρ := by
  refine exprFitsW_adapterPureOp (.finEq m) a ρ ha trivial ?_
  rcases a.eval ρ with ⟨x, y⟩
  have hx := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x.isLt (hm.trans (by norm_num)))
  have hy := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le y.isLt (hm.trans (by norm_num)))
  small_io_tac hwWin

private theorem op_fits_finVal {m : ℕ} (hwWin : RAMWordWindow w) (hm : m ≤ 2 ^ 32)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (FinT m)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.finVal m) a) ρ ∧ Fits w (a.eval ρ).val := by
  have hxFit : Fits w (a.eval ρ).val :=
    fits_of_lt_64 hwWin (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  have hx := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  refine ⟨exprFitsW_adapterPureOp (.finVal m) a ρ ha hxFit ?_, hxFit⟩
  small_io_tac hwWin

private theorem op_fits_pu32OfNat (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hv : Fits w (a.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32OfNat a) ρ := by
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine exprFitsW_adapterPureOp .pu32OfNat a ρ ha (valFitsW_pu32 hwWin _) ?_
  small_io_tac hwWin

private theorem op_fits_u32OfNat (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hv : Fits w (a.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32OfNat a) ρ := by
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine exprFitsW_adapterPureOp .u32OfNat a ρ ha (valFitsW_u32 hwWin _) ?_
  small_io_tac hwWin

private theorem op_fits_pu32ToNat (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32ToNat a) ρ := by
  have hu : (a.eval ρ).toNat < 2 ^ 32 := (a.eval ρ).toBitVec.isLt
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hu (by norm_num))
  refine exprFitsW_adapterPureOp .pu32ToNat a ρ ha
    (fits_of_lt_64 hwWin (lt_of_lt_of_le hu (by norm_num))) ?_
  small_io_tac hwWin

private theorem op_fits_pu32Eq (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod PU32 PU32)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32Eq a) ρ := by
  refine exprFitsW_adapterPureOp .pu32Eq a ρ ha trivial ?_
  small_io_tac hwWin

private theorem op_fits_u32Lit (hwWin : RAMWordWindow w) (v : BitVec 32) {ρ : Env Γ} :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.u32Lit v) .unit) ρ := by
  refine exprFitsW_adapterPureOp (.u32Lit v) .unit ρ trivial (valFitsW_u32 hwWin _) ?_
  small_io_tac hwWin

private theorem op_fits_pbytesEq (hwWin : RAMWordWindow w) (m₁ m₂ : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (PB m₁) (PB m₂))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (h1 : (a.eval ρ).1.length ≤ 15000) (h2 : (a.eval ρ).2.length ≤ 2 ^ (w - 20)) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.pbytesEq m₁ m₂) a) ρ := by
  refine exprFitsW_adapterPureOp (.pbytesEq m₁ m₂) a ρ ha trivial ?_
  rcases h : a.eval ρ with ⟨x, y⟩
  rw [h] at h1 h2
  simpa only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io] using fits_pbytesEq_headroom hwWin h1 h2

private theorem op_fits_pu32ToU32 (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .pu32ToU32 a) ρ := by
  refine exprFitsW_adapterPureOp .pu32ToU32 a ρ ha (valFitsW_u32 hwWin _) ?_
  small_io_tac hwWin

private theorem op_fits_u32ToPu32 (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ U32} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32ToPu32 a) ρ := by
  refine exprFitsW_adapterPureOp .u32ToPu32 a ρ ha (valFitsW_pu32 hwWin _) ?_
  small_io_tac hwWin

private theorem op_fits_u32Add (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod U32 U32)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32Add a) ρ := by
  refine exprFitsW_adapterPureOp .u32Add a ρ ha (valFitsW_u32 hwWin _) ?_
  small_io_tac hwWin

private theorem op_fits_u32Sub (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod U32 U32)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32Sub a) ρ := by
  refine exprFitsW_adapterPureOp .u32Sub a ρ ha (valFitsW_u32 hwWin _) ?_
  small_io_tac hwWin

private theorem op_fits_u8ToNat (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ U8} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .u8ToNat a) ρ := by
  have hu : (a.eval ρ).toNat < 256 := (a.eval ρ).isLt
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hu (by norm_num))
  refine exprFitsW_adapterPureOp .u8ToNat a ρ ha (fits_of_lt_64 hwWin (lt_of_lt_of_le hu (by norm_num))) ?_
  small_io_tac hwWin

private theorem op_fits_u32BeBytes (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ U32} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .u32BeBytes a) ρ := by
  have hlen : (_root_.ByteSpecs.toBEBytes 4 (a.eval ρ)).length = 4 := by
    simp [_root_.ByteSpecs.toBEBytes]
  refine exprFitsW_adapterPureOp .u32BeBytes a ρ ha
    (valFitsW_bytes_15000 hwWin (by change (_root_.ByteSpecs.toBEBytes 4 (a.eval ρ)).length ≤ 15000; omega)) ?_
  small_io_tac hwWin

private theorem op_fits_bv256ToBytes32 (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ BV256} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) : exprFitsW w (e2eEnc ℓ) (adapterPureOp .bv256ToBytes32 a) ρ := by
  have hlen : (_root_.CryptoGames.HMAC.keyToBytes32 (a.eval ρ)).length = 32 := by
    simp [_root_.CryptoGames.HMAC.keyToBytes32]
  refine exprFitsW_adapterPureOp .bv256ToBytes32 a ρ ha
    (valFitsW_bytes_15000 hwWin (by change (_root_.CryptoGames.HMAC.keyToBytes32 (a.eval ρ)).length ≤ 15000; omega)) ?_
  small_io_tac hwWin

private theorem op_fits_bytesLit_small (hwWin : RAMWordWindow w) (m : ℕ+) (v : Bytes)
    (hv : v.length ≤ 32) {ρ : Env Γ} :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesLit m v) .unit) ρ := by
  refine exprFitsW_adapterPureOp (.bytesLit m v) .unit ρ trivial
    (valFitsW_bytes_15000 hwWin (by change v.length ≤ 15000; omega)) ?_
  small_io_tac hwWin

private theorem op_fits_bytesWiden_small (hwWin : RAMWordWindow w) (m d : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesWiden m d) a) ρ := by
  refine exprFitsW_adapterPureOp (.bytesWiden m d) a ρ ha
    (valFitsW_bytes_15000 hwWin (by change (a.eval ρ).length ≤ 15000; omega)) ?_
  small_io_tac hwWin

private theorem op_fits_bytesDrop_small (hwWin : RAMWordWindow w) (m : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod .nat (B m))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hk : (a.eval ρ).1 ≤ 32) (hlen : (a.eval ρ).2.length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesDrop m) a) ρ := by
  have hd : ((a.eval ρ).2.drop (a.eval ρ).1).length ≤ 32 := by
    simp
    omega
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_le_of_lt hk (by norm_num))
  refine exprFitsW_adapterPureOp (.bytesDrop m) a ρ ha
    (valFitsW_bytes_15000 hwWin (by change ((a.eval ρ).2.drop (a.eval ρ).1).length ≤ 15000; omega)) ?_
  rcases h : a.eval ρ with ⟨k, bs⟩
  rw [h] at hk hlen hd hb
  dsimp only at hk hlen hd hb
  small_io_tac hwWin

private theorem op_fits_bytesTakeK_small (hwWin : RAMWordWindow w) (m k : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesTakeK m k) a) ρ := by
  have ht : ((a.eval ρ).take k).length ≤ 32 := (List.length_take_le' _ _).trans hlen
  refine exprFitsW_adapterPureOp (.bytesTakeK m k) a ρ ha
    (valFitsW_bytes_15000 hwWin (by change ((a.eval ρ).take k).length ≤ 15000; omega)) ?_
  small_io_tac hwWin

private theorem op_fits_bytesCat_small (hwWin : RAMWordWindow w) (m n : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B m) (B n))} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (h1 : (a.eval ρ).1.length ≤ 32) (h2 : (a.eval ρ).2.length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesCat m n) a) ρ := by
  have hc : ((a.eval ρ).1 ++ (a.eval ρ).2).length ≤ 64 := by
    rw [List.length_append]
    omega
  refine exprFitsW_adapterPureOp (.bytesCat m n) a ρ ha
    (valFitsW_bytes_15000 hwWin (by change ((a.eval ρ).1 ++ (a.eval ρ).2).length ≤ 15000; omega)) ?_
  rcases h : a.eval ρ with ⟨x, y⟩
  rw [h] at h1 h2 hc
  dsimp only at h1 h2 hc
  small_io_tac hwWin

private theorem op_fits_spqrParsePreamble_small (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .spqrParsePreamble a) ρ := by
  have f8 : Fits w 8 := fits_of_lt_64 hwWin (by norm_num)
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f64 : Fits w 64 := fits_of_lt_64 hwWin (by norm_num)
  refine exprFitsW_adapterPureOp .spqrParsePreamble a ρ ha ?_ (fits_small_op_io hwWin ?_)
  · dsimp only [e2ePureOps, E2EPureOp.eval]
    cases CryptoVerification.LibsignalSpqrV1.msgPreamble (a.eval ρ) with
    | error _ => trivial
    | ok p =>
      have hr : (p.remaining.take (a.eval ρ).length).length ≤ 32 := (List.length_take_le _ _).trans hlen
      exact ⟨f8, f64, f32, valFitsW_bytes_15000 hwWin (by dsimp only; omega)⟩
  · change ((e2ePureOps ℓ).dom .spqrParsePreamble).io (a.eval ρ) +
      ((e2ePureOps ℓ).cod .spqrParsePreamble).io ((e2ePureOps ℓ).eval .spqrParsePreamble (a.eval ρ)) ≤ 1024
    have hdom : ((e2ePureOps ℓ).dom .spqrParsePreamble).io (a.eval ρ) = ((a.eval ρ).length + 31) / 32 + 1 := rfl
    rw [hdom]
    dsimp only [e2ePureOps, E2EPureOp.eval]
    cases CryptoVerification.LibsignalSpqrV1.msgPreamble (a.eval ρ) with
    | error _ =>
      change _ + 1 ≤ 1024
      omega
    | ok p =>
      have hr : (p.remaining.take (a.eval ρ).length).length ≤ 32 := (List.length_take_le _ _).trans hlen
      change _ + (1 + (1 + 1 + (1 + 1 + (1 + 1 + (((p.remaining.take (a.eval ρ).length).length + 31) / 32 + 1))))) ≤
        1024
      omega

private theorem op_fits_pbytesToBytes_15000 (hwWin : RAMWordWindow w) (m : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (PB m)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 15000) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.pbytesToBytes m) a) ρ := by
  have hou : (ofU8 (a.eval ρ)).length = (a.eval ρ).length := by simp [ofU8]
  refine exprFitsW_adapterPureOp (.pbytesToBytes m) a ρ ha
    (valFitsW_bytes_15000 hwWin (by change (ofU8 (a.eval ρ)).length ≤ 15000; omega)) ?_
  refine fits_small_op_io hwWin ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]; rw [hou]; omega

private theorem op_fits_bytesToPbytes_small (hwWin : RAMWordWindow w) (m : ℕ+)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B m)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesToPbytes m) a) ρ := by
  have htu : (toU8 (a.eval ρ)).length = (a.eval ρ).length := by simp [toU8]
  refine exprFitsW_adapterPureOp (.bytesToPbytes m) a ρ ha
    (valFitsW_pbytes_15000 hwWin (by change (toU8 (a.eval ρ)).length ≤ 15000; omega)) ?_
  refine fits_small_op_io hwWin ?_
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]; rw [htu]; omega

private theorem op_fits_bytesLen_15000 (hwWin : RAMWordWindow w)
    {a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (ha : exprFitsW w (e2eEnc ℓ) a ρ) (hlen : (a.eval ρ).length ≤ 15000) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesLen 32) a) ρ := by
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_le_of_lt hlen (by norm_num))
  refine exprFitsW_adapterPureOp (.bytesLen 32) a ρ ha
    (fits_of_lt_64 hwWin (by change (a.eval ρ).length < 2 ^ 64; omega)) ?_
  small_io_tac hwWin

-- Keygen pure expression `exprFitsW` helpers
private theorem exprFitsW_byte1ToNatE (hwWin : RAMWordWindow w)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 1)) (ρ : Env Γ)
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ 1) :
    exprFitsW w (e2eEnc ℓ) (byte1ToNatE e) ρ ∧ ((byte1ToNatE e).eval ρ : ℕ) < 256 := by
  let eCat := adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesCat 1 2)
    (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit))
  have hCat : exprFitsW w (e2eEnc ℓ) eCat ρ :=
    op_fits_bytesCat_small hwWin 1 2 ⟨he, op_fits_bytesLit_small hwWin 2 [1#8, 0#8] (by decide)⟩
      (by change (e.eval ρ).length ≤ 32; omega) (by change ([1#8, 0#8] : Bytes).length ≤ 32; decide)
  have hCatLen : (eCat.eval ρ).length ≤ 32 := by
    change (e.eval ρ ++ [1#8, 0#8]).length ≤ 32
    rw [List.length_append]
    simp
    omega
  unfold byte1ToNatE
  refine ⟨exprFitsW_caseOpt_of
      (op_fits_spqrParsePreamble_small hwWin (op_fits_bytesWiden_small hwWin 3 29 hCat hCatLen) hCatLen)
      (fits_of_lt_64 hwWin (by norm_num)) (fun _ => op_fits_u8ToNat hwWin trivial), ?_⟩
  dsimp only [Expr.eval]
  cases (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .spqrParsePreamble
      (adapterPureOp (.bytesWiden 3 29) eCat)).eval ρ with
  | none => norm_num
  | some p => exact p.1.isLt

private theorem exprFitsW_byteAt32ToNatExpr (hwWin : RAMWordWindow w)
    (bs : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)) (ρ : Env Γ)
    (k : ℕ) (hk : k ≤ 32) (hbs : exprFitsW w (e2eEnc ℓ) bs ρ) (hlen : (bs.eval ρ).length ≤ 32) :
    exprFitsW w (e2eEnc ℓ) (byteAt32ToNatExpr bs k) ρ ∧ ((byteAt32ToNatExpr bs k).eval ρ : ℕ) < 256 := by
  have hDrop := op_fits_bytesDrop_small hwWin 32 (a := .pair (.nat k) bs) (ρ := ρ)
    ⟨fits_of_lt_64 hwWin (by omega), hbs⟩ hk hlen
  have hDropLen : ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesDrop 32)
      (.pair (.nat k) bs)).eval ρ).length ≤ 32 := by change ((bs.eval ρ).drop k).length ≤ 32; simp; omega
  exact exprFitsW_byte1ToNatE hwWin _ ρ (op_fits_bytesTakeK_small hwWin 32 1 hDrop hDropLen)
    (List.length_take_le _ _)

private theorem exprFitsW_natToByte1Expr (hwWin : RAMWordWindow w)
    (n : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ)
    (hn : exprFitsW w (e2eEnc ℓ) n ρ) (hv : Fits w (n.eval ρ)) :
    exprFitsW w (e2eEnc ℓ) (natToByte1Expr n) ρ ∧ ((natToByte1Expr n).eval ρ).length ≤ 1 := by
  have hBe := op_fits_u32BeBytes hwWin (op_fits_u32OfNat hwWin hn hv)
  have hBeLen : (_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).length ≤ 32 := by
    simp [_root_.ByteSpecs.toBEBytes]
  have hDrop := op_fits_bytesDrop_small hwWin 4
    (a := .pair (.nat 3) (adapterPureOp .u32BeBytes (adapterPureOp .u32OfNat n))) (ρ := ρ)
    ⟨fits_of_lt_64 hwWin (by norm_num), hBe⟩ (show (3 : ℕ) ≤ 32 by decide) hBeLen
  have hDropLen : ((_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).length ≤ 32 := by
    simp [_root_.ByteSpecs.toBEBytes]
  exact ⟨op_fits_bytesTakeK_small hwWin 4 1 hDrop hDropLen, List.length_take_le _ _⟩

private theorem exprFitsW_clampScalar25519Expr (hwWin : RAMWordWindow w)
    (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (PB 32)) (ρ : Env Γ)
    (hsk : exprFitsW w (e2eEnc ℓ) sk ρ) (hlen : (sk.eval ρ).length ≤ 15000) :
    exprFitsW w (e2eEnc ℓ) (clampScalar25519Expr sk) ρ := by
  have f1 : Fits w 1 := fits_of_lt_64 hwWin (by norm_num)
  have f8 : Fits w 8 := fits_of_lt_64 hwWin (by norm_num)
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f64 : Fits w 64 := fits_of_lt_64 hwWin (by norm_num)
  unfold clampScalar25519Expr
  refine exprFitsW_letE_of hsk (exprFitsW_letE_of (op_fits_pbytesToBytes_15000 hwWin 32 trivial hlen) ?_)
  let bs : Bytes := ofU8 (sk.eval ρ)
  let ρ2 : Env (B 32 :: PB 32 :: Γ) := .cons bs (.cons (sk.eval ρ) ρ)
  refine exprFitsW_ite_eq ⟨op_fits_bytesLen_15000 hwWin (a := .v0) (ρ := ρ2) trivial
      (by change bs.length ≤ 15000; simpa [bs, ofU8] using hlen), f32⟩
    (fun hEq => ?_) (fun _ => trivial)
  have hbsLe32 : bs.length ≤ 32 := by
    have h0 : bs.length = 32 := of_decide_eq_true hEq
    omega
  obtain ⟨hb0Fit, hb0Lt⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ2) 0 (by omega) trivial hbsLe32
  have hb0'Fit : Fits w (8 * ((byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ2 / 8)) :=
    fits_of_lt_64 hwWin ((Nat.lt_of_le_of_lt (Nat.mul_div_le _ 8) hb0Lt).trans (by norm_num))
  obtain ⟨hB0Byte, hB0Len⟩ := exprFitsW_natToByte1Expr hwWin (.mulK 8 (.divK 8 (byteAt32ToNatExpr .v0 0)))
    ρ2 ⟨f8, ⟨f8, hb0Fit⟩, hb0'Fit⟩ hb0'Fit
  have hDrop1 := op_fits_bytesDrop_small hwWin 32 (a := .pair (.nat 1) .v0) (ρ := ρ2)
    ⟨f1, trivial⟩ (show (1 : ℕ) ≤ 32 by decide) hbsLe32
  have hMid := op_fits_bytesTakeK_small hwWin 32 30 hDrop1 (by change (bs.drop 1).length ≤ 32; simp; omega)
  have hMidLen : ((bs.drop 1).take 30).length ≤ 30 := List.length_take_le _ _
  obtain ⟨hb31Fit, _⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ2) 31 (by omega) trivial hbsLe32
  have hb31'Fit : Fits w ((byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 31).eval ρ2 % 64 + 64) :=
    fits_of_lt_64 hwWin ((Nat.add_lt_add_right (Nat.mod_lt _ (by decide)) 64).trans (by norm_num))
  obtain ⟨hB31Byte, hB31Len⟩ := exprFitsW_natToByte1Expr hwWin (.add (.modK 64 (byteAt32ToNatExpr .v0 31)) (.nat 64))
    ρ2 ⟨⟨f64, hb31Fit⟩, f64, hb31'Fit⟩ hb31'Fit
  let eB0 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 1) :=
    natToByte1Expr (.mulK 8 (.divK 8 (byteAt32ToNatExpr .v0 0)))
  let eMid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 30) :=
    adapterPureOp (.bytesTakeK 32 30) (adapterPureOp (.bytesDrop 32) (.pair (.nat 1) .v0))
  let eB31 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) (B 32 :: PB 32 :: Γ) (B 1) :=
    natToByte1Expr (.add (.modK 64 (byteAt32ToNatExpr .v0 31)) (.nat 64))
  have hB0Len' : (eB0.eval ρ2).length ≤ 1 := hB0Len
  have hB31Len' : (eB31.eval ρ2).length ≤ 1 := hB31Len
  have hCat1 := op_fits_bytesCat_small hwWin 1 30 (a := .pair eB0 eMid) (ρ := ρ2)
    ⟨hB0Byte, hMid⟩ (hB0Len'.trans (by decide)) (hMidLen.trans (by decide))
  have hCat1Len : (eB0.eval ρ2 ++ ((bs.drop 1).take 30)).length ≤ 31 := by
    rw [List.length_append]
    omega
  have hCat2 := op_fits_bytesCat_small hwWin 31 1
    (a := .pair (adapterPureOp (.bytesCat 1 30) (.pair eB0 eMid)) eB31) (ρ := ρ2)
    ⟨hCat1, hB31Byte⟩ (by change (eB0.eval ρ2 ++ ((bs.drop 1).take 30)).length ≤ 32; omega) (hB31Len'.trans (by decide))
  exact op_fits_bytesToPbytes_small hwWin 32 hCat2
    (by change ((eB0.eval ρ2 ++ ((bs.drop 1).take 30)) ++ eB31.eval ρ2).length ≤ 32; rw [List.length_append]; omega)

private theorem exprFitsW_bv256LowU32Expr (hwWin : RAMWordWindow w)
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ BV256) (ρ : Env Γ)
    (hr : exprFitsW w (e2eEnc ℓ) r ρ) : exprFitsW w (e2eEnc ℓ) (bv256LowU32Expr r) ρ := by
  have f256 : Fits w 256 := fits_of_lt_64 hwWin (by norm_num)
  unfold bv256LowU32Expr
  refine exprFitsW_letE_of (op_fits_bv256ToBytes32 hwWin hr) ?_
  let ρ1 : Env (B 32 :: Γ) := .cons (_root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)) ρ
  have hbs32 : (_root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)).length ≤ 32 := by
    simp [_root_.CryptoGames.HMAC.keyToBytes32]
  obtain ⟨hb0, h0⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 0 (by omega) trivial hbs32
  obtain ⟨hb1, h1⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 1 (by omega) trivial hbs32
  obtain ⟨hb2, h2⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 2 (by omega) trivial hbs32
  obtain ⟨hb3, h3⟩ := exprFitsW_byteAt32ToNatExpr hwWin (bs := .v0) (ρ := ρ1) 3 (by omega) trivial hbs32
  let n0 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ1
  let n1 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 1).eval ρ1
  let n2 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 2).eval ρ1
  let n3 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 3).eval ρ1
  have hn0 : n0 < 256 := h0
  have hn1 : n1 < 256 := h1
  have hn2 : n2 < 256 := h2
  have hn3 : n3 < 256 := h3
  have hM3 : Fits w (256 * n3) := fits_of_lt_64 hwWin (show 256 * n3 < 2 ^ 64 by omega)
  have hA2 : Fits w (n2 + 256 * n3) := fits_of_lt_64 hwWin (show n2 + 256 * n3 < 2 ^ 64 by omega)
  have hM2 : Fits w (256 * (n2 + 256 * n3)) := fits_of_lt_64 hwWin (show 256 * (n2 + 256 * n3) < 2 ^ 64 by omega)
  have hA1 : Fits w (n1 + 256 * (n2 + 256 * n3)) :=
    fits_of_lt_64 hwWin (show n1 + 256 * (n2 + 256 * n3) < 2 ^ 64 by omega)
  have hM1 : Fits w (256 * (n1 + 256 * (n2 + 256 * n3))) :=
    fits_of_lt_64 hwWin (show 256 * (n1 + 256 * (n2 + 256 * n3)) < 2 ^ 64 by omega)
  have hA0 : Fits w (n0 + 256 * (n1 + 256 * (n2 + 256 * n3))) :=
    fits_of_lt_64 hwWin (show n0 + 256 * (n1 + 256 * (n2 + 256 * n3)) < 2 ^ 64 by omega)
  exact op_fits_u32OfNat hwWin ⟨hb0, ⟨f256, ⟨hb1, ⟨f256, ⟨hb2, ⟨f256, hb3, hM3⟩, hA2⟩, hM2⟩, hA1⟩, hM1⟩, hA0⟩ hA0

private theorem exprFitsW_shiftPu32UpExpr (hwWin : RAMWordWindow w)
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32) (ρ : Env Γ) (hx : exprFitsW w (e2eEnc ℓ) x ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftPu32UpExpr x) ρ :=
  op_fits_u32ToPu32 hwWin (op_fits_u32Add hwWin ⟨op_fits_pu32ToU32 hwWin hx, op_fits_u32Lit hwWin 1#32⟩)

private theorem exprFitsW_shiftPu32DownExpr (hwWin : RAMWordWindow w)
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ PU32) (ρ : Env Γ) (hx : exprFitsW w (e2eEnc ℓ) x ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftPu32DownExpr x) ρ :=
  op_fits_u32ToPu32 hwWin (op_fits_u32Sub hwWin ⟨op_fits_pu32ToU32 hwWin hx, op_fits_u32Lit hwWin 1#32⟩)

private theorem exprFitsW_shiftBundleUpExpr (hwWin : RAMWordWindow w)
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ) (hb : exprFitsW w (e2eEnc ℓ) b ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftBundleUpExpr b) ρ :=
  exprFitsW_letE_of hb ⟨trivial, exprFitsW_shiftPu32UpExpr hwWin _ _ trivial, trivial, trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => ⟨exprFitsW_shiftPu32UpExpr hwWin _ _ trivial, trivial⟩),
    exprFitsW_shiftPu32UpExpr hwWin _ _ trivial, trivial⟩

private theorem exprFitsW_shiftBundleDownExpr (hwWin : RAMWordWindow w)
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ) (hb : exprFitsW w (e2eEnc ℓ) b ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftBundleDownExpr b) ρ :=
  exprFitsW_letE_of hb ⟨trivial, exprFitsW_shiftPu32DownExpr hwWin _ _ trivial, trivial, trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => ⟨exprFitsW_shiftPu32DownExpr hwWin _ _ trivial, trivial⟩),
    exprFitsW_shiftPu32DownExpr hwWin _ _ trivial, trivial⟩

private theorem exprFitsW_shiftHdrUpExpr (hwWin : RAMWordWindow w)
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ) (hh : exprFitsW w (e2eEnc ℓ) h ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftHdrUpExpr h) ρ :=
  exprFitsW_letE_of hh ⟨trivial, trivial, exprFitsW_shiftPu32UpExpr hwWin _ _ trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => exprFitsW_shiftPu32UpExpr hwWin _ _ trivial),
    exprFitsW_shiftPu32UpExpr hwWin _ _ trivial, trivial⟩

private theorem exprFitsW_shiftHdrDownExpr (hwWin : RAMWordWindow w)
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ) (hh : exprFitsW w (e2eEnc ℓ) h ρ) :
    exprFitsW w (e2eEnc ℓ) (shiftHdrDownExpr h) ρ :=
  exprFitsW_letE_of hh ⟨trivial, trivial, exprFitsW_shiftPu32DownExpr hwWin _ _ trivial,
    exprFitsW_caseOpt_of trivial trivial (fun _ => exprFitsW_shiftPu32DownExpr hwWin _ _ trivial),
    exprFitsW_shiftPu32DownExpr hwWin _ _ trivial, trivial⟩

theorem shiftHdrUpExpr_preserves_hdrBytes {ℓ K : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ hdrT) (ρ : Env Γ)
    (hh : HdrBytesBounded K (h.eval ρ)) : HdrBytesBounded K ((shiftHdrUpExpr h).eval ρ) := hh

theorem shiftBundleDownExpr_preserves_bundleBytes {ℓ K : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ bundleT) (ρ : Env Γ)
    (hb : BundleBytesBounded K (b.eval ρ)) : BundleBytesBounded K ((shiftBundleDownExpr b).eval ρ) := by
  unfold shiftBundleDownExpr
  dsimp only [BundleBytesBounded, Expr.eval, Expr.v0]
  simp only [Env.get]
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun p hp => ?_, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  cases hop : (b.eval ρ).2.2.2.2.1 with
  | none =>
    rw [hop] at hp
    exact nomatch hp
  | some q =>
    rw [hop] at hp
    injection hp with hEq
    rw [← hEq]
    exact hb.2.2.2.1 q hop

private theorem exprFitsW_translateKeyIndQDownExpr (hwWin : RAMWordWindow w)
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hkq : exprFitsW w (e2eEnc ℓ) kq ρ) : exprFitsW w (e2eEnc ℓ) (translateKeyIndQDownExpr kq) ρ := by
  unfold translateKeyIndQDownExpr
  refine exprFitsW_caseSum_of hkq (fun _ => trivial) fun _ => ?_
  repeat (first
    | exact trivial
    | exact ⟨trivial, trivial, exprFitsW_shiftBundleDownExpr hwWin _ _ trivial⟩
    | exact ⟨trivial, trivial, trivial, exprFitsW_shiftHdrDownExpr hwWin _ _ trivial⟩
    | refine exprFitsW_caseSum_of trivial (fun _ => ?_) (fun _ => ?_))

private theorem exprFitsW_translateKeyIndRUpExpr (hwWin : RAMWordWindow w)
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hkr : exprFitsW w (e2eEnc ℓ) kr ρ)
    (hLen : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    exprFitsW w (e2eEnc ℓ) (translateKeyIndRUpExpr kr) ρ := by
  obtain ⟨_, _, hCorr, _, _, hSpk⟩ := keyIndRdec_bytes_le_15000_keygen (kr.eval ρ) hLen
  unfold translateKeyIndRUpExpr
  refine exprFitsW_caseSum_eq hkr (fun _ _ => trivial) fun r1 hr1 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r2 hr2 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r3 hr3 =>
    exprFitsW_caseSum_eq trivial (fun p hp => ?_) fun r4 hr4 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => exprFitsW_shiftBundleUpExpr hwWin _ _ trivial) fun r5 hr5 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => exprFitsW_shiftHdrUpExpr hwWin _ _ trivial) fun r6 hr6 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => ⟨trivial, exprFitsW_shiftHdrUpExpr hwWin _ _ trivial⟩) fun r7 hr7 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r8 hr8 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun r9 hr9 =>
    exprFitsW_caseSum_eq trivial (fun _ _ => trivial) fun sk hsk => ?_
  · dsimp only [Expr.eval, Expr.v0] at hr2 hr3 hp
    simp only [Env.get] at hr2 hr3 hp
    obtain ⟨h1, h2⟩ := hCorr p.1 p.2 (by rw [hr1, hr2, hr3, hp])
    exact ⟨exprFitsW_clampScalar25519Expr hwWin (.fst .v0) _ trivial h1,
           exprFitsW_clampScalar25519Expr hwWin (.snd .v0) _ trivial h2⟩
  · dsimp only [Expr.eval, Expr.v0] at hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hsk
    simp only [Env.get] at hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hsk
    exact exprFitsW_clampScalar25519Expr hwWin .v0 _ trivial
      (hSpk sk (by rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hsk]))

private theorem exprFitsW_isRoQueryExpr
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (he : exprFitsW w (e2eEnc ℓ) e ρ) : exprFitsW w (e2eEnc ℓ) (isRoQueryExpr e) ρ := by
  unfold isRoQueryExpr
  refine exprFitsW_caseSum_of he (fun _ => trivial) fun _ => ?_
  repeat (first | exact trivial | refine exprFitsW_caseSum_of trivial (fun _ => ?_) (fun _ => ?_))

private theorem exprFitsW_isUninitGenOpkExpr (b : QueryBudget) (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ)
    (hkqRen : exprFitsW w (e2eEnc ℓ) (kq.rename Var.succ) (.cons (drv.eval ρ) ρ))
    (hbqFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (isUninitGenOpkExpr S b drv kq) ρ := by
  have fId : Fits w (M_id_on S b) := by
    show M_id_on S b < 2 ^ w
    unfold M_id_on M_on
    omega
  unfold isUninitGenOpkExpr
  refine exprFitsW_letE_of hdrv (exprFitsW_caseSum_of hkqRen (fun _ => trivial) fun _ => ?_)
  repeat (first
    | exact trivial
    | exact ⟨fId, trivial, fun _ _ => op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩⟩
    | refine exprFitsW_caseSum_of trivial (fun _ => ?_) (fun _ => ?_))

private theorem exprFitsW_sidEqExpr (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) (ρ : Env Γ)
    (hs₁ : exprFitsW w (e2eEnc ℓ) s₁ ρ) (hs₂ : exprFitsW w (e2eEnc ℓ) s₂ ρ) :
    exprFitsW w (e2eEnc ℓ) (sidEqExpr s₁ s₂) ρ := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  unfold sidEqExpr
  refine ⟨⟨hs₁, hs₂⟩, ?_⟩
  repeat (first
    | exact trivial
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hSOpk ⟨trivial, trivial⟩⟩
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hSNo ⟨trivial, trivial⟩⟩
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hRecv ⟨trivial, trivial⟩,
        op_fits_finEq hwWin hOpk ⟨trivial, trivial⟩⟩
    | exact ⟨op_fits_finEq hwWin hId ⟨trivial, trivial⟩, op_fits_finEq hwWin hRecv ⟨trivial, trivial⟩,
        op_fits_finEq hwWin hNoOpk ⟨trivial, trivial⟩⟩
    | refine exprFitsW_caseSum_of trivial (fun _ => ?_) (fun _ => ?_))

private theorem exprFitsW_initRegIdExpr (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) (ρ : Env Γ)
    (hs : exprFitsW w (e2eEnc ℓ) s ρ) : exprFitsW w (e2eEnc ℓ) (initRegIdExpr s) ρ := by
  unfold initRegIdExpr
  refine exprFitsW_caseSum_of hs
    (fun x => by obtain ⟨hf, hv⟩ := op_fits_finVal hwWin hS.1 (a := .fst .v0) (ρ := .cons x ρ) trivial; exact op_fits_u32OfNat hwWin hf hv)
    (fun y => exprFitsW_caseSum_of trivial
      (fun x => by obtain ⟨hf, hv⟩ := op_fits_finVal hwWin hS.1 (a := .fst .v0) (ρ := .cons x (.cons y ρ)) trivial; exact op_fits_u32OfNat hwWin hf hv)
      (fun _ => op_fits_u32Lit hwWin 0#32))

private theorem exprFitsW_sidInitPrinExpr
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) (ρ : Env Γ)
    (hs : exprFitsW w (e2eEnc ℓ) s ρ) : exprFitsW w (e2eEnc ℓ) (sidInitPrinExpr s) ρ :=
  exprFitsW_caseSum_of hs (fun _ => trivial)
    (fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial) (fun _ => trivial))

private theorem translateKeyIndQDownExpr_preserves_sendBundles {K : ℕ}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) (ρ : Env Γ)
    (hkq1 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded K bnd)
    (hkq2 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded K bnd) :
    (∀ u i bnd, (translateKeyIndQDownExpr kq).eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i,
      bnd)))))) → BundleBytesBounded K bnd) ∧
    (∀ u i bnd, (translateKeyIndQDownExpr kq).eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i,
      bnd))))))) → BundleBytesBounded K bnd) := by
  unfold translateKeyIndQDownExpr
  dsimp only [Expr.eval, Expr.v0]
  simp only [Env.get]
  rcases hq : kq.eval ρ with _ | (_ | (_ | (_ | (⟨u0, i0, b0⟩ | (⟨u0, i0, b0⟩ | (_ | (_ | _))))))) <;>
    dsimp only <;> try (constructor <;> (intro _ _ _ h; simp at h; done))
  · refine ⟨fun u i bnd h => ?_, fun _ _ _ h => by simp at h⟩
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]
    exact shiftBundleDownExpr_preserves_bundleBytes (.snd (.snd .v0)) _ (hkq1 u0 i0 b0 hq)
  · refine ⟨fun _ _ _ h => by simp at h, fun u i bnd h => ?_⟩
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]
    exact shiftBundleDownExpr_preserves_bundleBytes (.snd (.snd .v0)) _ (hkq2 u0 i0 b0 hq)

private theorem exprFitsW_stepBaseMirrorKeygenNonInitExpr (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ) (hkq : exprFitsW w (e2eEnc ℓ) kq ρ)
    (hkr : exprFitsW w (e2eEnc ℓ) kr ρ)
    (hBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b (drv.eval ρ))
    (hqTotFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ρ := by
  have fSpk : Fits w (M_spk_on S b) := by
    show M_spk_on S b < 2 ^ w
    unfold M_spk_on M_on
    omega
  have fOpk : Fits w (M_opk_on S b) := by
    show M_opk_on S b < 2 ^ w
    unfold M_opk_on M_on
    omega
  have fSend : Fits w (M_send_on S b) := by
    show M_send_on S b < 2 ^ w
    unfold M_send_on M_on
    omega
  have c2 : Fits w ((drv.eval ρ).2.1.length + 1) := by
    have := hBnd.2.1
    unfold M_spk_on M_on at this
    show _ < 2 ^ w
    omega
  have c3 : Fits w ((drv.eval ρ).2.2.1.length + 1) := by
    have := hBnd.2.2.1
    unfold M_opk_on M_on at this
    show _ < 2 ^ w
    omega
  have c4 : Fits w ((drv.eval ρ).2.2.2.1.length + 1) := by
    have := hBnd.2.2.2
    unfold M_send_on M_on at this
    show _ < 2 ^ w
    omega
  unfold stepBaseMirrorKeygenNonInitExpr
  refine ⟨⟨hdrv, hkq, hkr⟩, ?_⟩
  repeat (first
    | exact trivial
    | exact ⟨trivial, ⟨fSpk, ⟨trivial, trivial, trivial⟩, trivial, c2⟩, trivial⟩
    | exact ⟨trivial, trivial, ⟨fOpk, ⟨trivial, trivial⟩, trivial, c3⟩, trivial⟩
    | exact ⟨trivial, trivial, trivial, ⟨fSend, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial, c4⟩, trivial⟩
    | refine exprFitsW_caseSum_of trivial (fun _ => ?_) (fun _ => ?_))

private theorem stepBaseMirrorKeygenNonInitExpr_preserves_bounded (b : QueryBudget)
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b (drv.eval ρ)) :
    DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b ((stepBaseMirrorKeygenNonInitExpr S b drv kq kr).eval ρ) := by
  unfold stepBaseMirrorKeygenNonInitExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  simp only [Env.get]
  rcases kq.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> try exact hBnd
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | _)))) <;>
      first | exact hBnd | exact ⟨hBnd.1, List.length_take_le _ _, hBnd.2.2.1, hBnd.2.2.2⟩
  · rcases kr.eval ρ with _ | (_ | (_ | _)) <;>
      first | exact hBnd | exact ⟨hBnd.1, hBnd.2.1, List.length_take_le _ _, hBnd.2.2.2⟩
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;>
      first | exact hBnd | exact ⟨hBnd.1, hBnd.2.1, hBnd.2.2.1, List.length_take_le _ _⟩
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;>
      first | exact hBnd | exact ⟨hBnd.1, hBnd.2.1, hBnd.2.2.1, List.length_take_le _ _⟩

private theorem stepBaseMirrorKeygenNonInitExpr_preserves_origTbl (b : QueryBudget)
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ) :
    ((stepBaseMirrorKeygenNonInitExpr S b drv kq kr).eval ρ).2.2.2.2 = (drv.eval ρ).2.2.2.2 := by
  unfold stepBaseMirrorKeygenNonInitExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  simp only [Env.get]
  rcases kq.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> try rfl
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | _)))) <;> rfl
  · rcases kr.eval ρ with _ | (_ | (_ | _)) <;> rfl
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> rfl
  · rcases kr.eval ρ with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> rfl

private theorem stepBaseMirrorKeygenNonInitExpr_preserves_bytes (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (ρ : Env Γ)
    (hdrv : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) (drv.eval ρ))
    (hkq1 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inl (u, (i,
      bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd)
    (hkq2 : ∀ u i bnd, kq.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl (u, (i,
      bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd)
    (hkr : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) ((stepBaseMirrorKeygenNonInitExpr S b drv kq kr).eval ρ) := by
  obtain ⟨_, r2, _, r3, r4, _⟩ := keyIndRdec_bytes_le_15000_keygen (kr.eval ρ) hkr
  unfold stepBaseMirrorKeygenNonInitExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  simp only [Env.get]
  rcases hq : kq.eval ρ with _ | (_ | (_ | (_ | (uib | (uib | _))))) <;> try exact hdrv
  · rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (bnd | _)))) <;> try exact hdrv
    exact ⟨hdrv.1, fun e
      he => by rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | h0 <;> [exact r3 bnd hr; exact hdrv.2.1 e h0], hdrv.2.2⟩
  · rcases hr : kr.eval ρ with _ | (_ | (pk | _)) <;> try exact hdrv
    exact ⟨hdrv.1, hdrv.2.1,
      fun e he => by rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | h0 <;> [exact r2 pk hr; exact hdrv.2.2.1 e h0], hdrv.2.2.2⟩
  · rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (_ | (hdr | _))))) <;> try exact hdrv
    exact ⟨hdrv.1, hdrv.2.1, hdrv.2.2.1,
      fun e he => by rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | h0 <;> [exact ⟨hkq1 uib.1 uib.2.1 uib.2.2 hq, r4 hdr hr⟩; exact hdrv.2.2.2 e h0]⟩
  · rcases hr : kr.eval ρ with _ | (_ | (_ | (_ | (_ | (hdr | _))))) <;> try exact hdrv
    exact ⟨hdrv.1, hdrv.2.1, hdrv.2.2.1,
      fun e he => by rcases List.mem_cons.1 (List.mem_of_mem_take he) with rfl | h0 <;> [exact ⟨hkq2 uib.1 uib.2.1 uib.2.2 hq, r4 hdr hr⟩; exact hdrv.2.2.2 e h0]⟩

private theorem eval_caseOpt_none_eq_some {S₀ : Sig} {O : Ops S₀} {Δ : List (Ty S₀)}
    {t u : Ty S₀} {e : Expr O Δ (.opt t)} {s : Expr O (t :: Δ) (.opt u)} {ρ : Env Δ} {y : u.denote}
    (h : (Expr.caseOpt e .none s).eval ρ = some y) : ∃ x, e.eval ρ = some x ∧ s.eval (.cons x ρ) = some y := by
  dsimp only [Expr.eval] at h
  cases h1 : e.eval ρ with
  | none =>
    rw [h1] at h
    cases h
  | some x =>
    rw [h1] at h
    exact ⟨x, rfl, h⟩

private theorem eval_ite_some_none_eq_some {S₀ : Sig} {O : Ops S₀} {Δ : List (Ty S₀)}
    {u : Ty S₀} {c : Expr O Δ .bool} {a : Expr O Δ u} {ρ : Env Δ} {y : u.denote}
    (h : (Expr.ite c (.some a) .none).eval ρ = some y) : a.eval ρ = y := by
  dsimp only [Expr.eval] at h
  cases hc : c.eval ρ <;> simp [hc] at h
  exact h

private theorem guardPromoteKeygenExpr_fits_and_hdr (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) (ρ : Env Γ)
    (hdrv : exprFitsW w (e2eEnc ℓ) drv ρ) (hsid : exprFitsW w (e2eEnc ℓ) sid ρ)
    (hBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) (drv.eval ρ))
    (hqTotFit : b.q_total + 1 < 2 ^ w) :
    exprFitsW w (e2eEnc ℓ) (guardPromoteKeygenExpr S b drv sid) ρ ∧
    (∀ res, (guardPromoteKeygenExpr S b drv sid).eval ρ = some res →
      HdrBytesBounded 15000 res.1.1.2.2.2 ∧ HdrBytesBounded 15000 res.2.2) := by
  have fId : Fits w (M_id_on S b) := by
    show M_id_on S b < 2 ^ w
    unfold M_id_on M_on
    omega
  have fSpk : Fits w (M_spk_on S b) := by
    show M_spk_on S b < 2 ^ w
    unfold M_spk_on M_on
    omega
  have fOpk : Fits w (M_opk_on S b) := by
    show M_opk_on S b < 2 ^ w
    unfold M_opk_on M_on
    omega
  have fSend : Fits w (M_send_on S b) := by
    show M_send_on S b < 2 ^ w
    unfold M_send_on M_on
    omega
  unfold guardPromoteKeygenExpr
  refine ⟨?_, ?_⟩
  · refine exprFitsW_letE_of ⟨hdrv, hsid⟩ ?_
    let ρ0 : Env (.prod (drvMirrorKeygenTy S ℓ) (sidT S) :: Γ) := .cons (drv.eval ρ, sid.eval ρ) ρ
    refine exprFitsW_caseOpt_eq ⟨fSend, trivial,
      fun _ _ => exprFitsW_sidEqExpr hwWin hS (.fst .v0) (.snd .v1) _ trivial trivial⟩
      trivial fun sbh hSend => ?_
    dsimp only [Expr.eval, Expr.v0] at hSend
    simp only [Env.get] at hSend
    obtain ⟨hbndB, _⟩ := hBytes.2.2.2 sbh (List.mem_of_mem_take (List.mem_of_find?_eq_some hSend))
    refine exprFitsW_caseOpt_eq ⟨fSpk, trivial, fun be hbe => ?_⟩ trivial fun ujSpk _ => ?_
    · dsimp only [Expr.eval, Expr.v1] at hbe
      simp only [Env.get] at hbe
      obtain ⟨hbe1, hbe2⟩ := hBytes.2.1 be (List.mem_of_mem_take hbe)
      obtain ⟨hfJ, hvJ⟩ := op_fits_finVal hwWin hS.2.1 (a := .snd (.fst .v0))
        (ρ := .cons be (.cons sbh ρ0)) trivial
      have hjU32 := op_fits_pu32OfNat hwWin hfJ hvJ
      exact ⟨op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩ hbe1 hbndB.2.1,
        op_fits_pbytesEq hwWin 1568 1568 ⟨trivial, trivial⟩ hbe2 hbndB.2.2.2.2.1,
        op_fits_pu32Eq hwWin ⟨trivial, hjU32⟩, op_fits_pu32Eq hwWin ⟨trivial, hjU32⟩⟩
    · refine exprFitsW_caseOpt_eq ⟨fId, trivial, fun pe hpe => ?_⟩ trivial fun idEntry _ => ?_
      · dsimp only [Expr.eval, Expr.v2] at hpe
        simp only [Env.get] at hpe
        exact ⟨op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩,
          op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩ (hBytes.1 pe (List.mem_of_mem_take hpe)) hbndB.1⟩
      · let ρ3 := Env.cons idEntry (.cons ujSpk (.cons sbh ρ0))
        have hOrigRegA := exprFitsW_initRegIdExpr hwWin hS (.snd .v3) ρ3 trivial
        refine exprFitsW_ite_of (exprFitsW_caseOpt_eq trivial trivial fun opkPair hop => ?_)
          ⟨⟨⟨exprFitsW_caseOpt_of (exprFitsW_sidInitPrinExpr (.snd .v3) ρ3 trivial) hOrigRegA
              fun uA => exprFitsW_caseOpt_of ⟨fId, trivial, fun _ _ => op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩⟩
                (exprFitsW_initRegIdExpr hwWin hS (.snd .v4) (.cons uA ρ3) trivial) (fun _ => trivial),
            trivial,
            exprFitsW_caseOpt_of (exprFitsW_sidInitPrinExpr (.snd .v3) ρ3 trivial) hOrigRegA
              fun uA => exprFitsW_caseOpt_of ⟨fId, trivial, fun _ _ => op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩⟩
                (exprFitsW_initRegIdExpr hwWin hS (.snd .v4) (.cons uA ρ3) trivial) (fun _ => trivial),
            exprFitsW_shiftHdrUpExpr hwWin (.snd (.snd .v2)) ρ3 trivial⟩, trivial⟩,
            hOrigRegA, trivial⟩ trivial
        dsimp only [ρ3, Expr.eval, Expr.v2, Env.get] at hop
        refine ⟨fOpk, trivial, fun oe hoe => ?_⟩
        dsimp only [ρ3, Expr.eval, Expr.v4, Env.get] at hoe
        obtain ⟨hfO, hvO⟩ := op_fits_finVal hwWin hS.2.2.1 (a := .snd (.snd (.fst .v0)))
          (ρ := .cons oe (.cons opkPair ρ3)) trivial
        exact ⟨op_fits_finEq hwWin hS.1 ⟨trivial, trivial⟩,
          op_fits_finEq hwWin hS.2.1 ⟨trivial, trivial⟩,
          op_fits_pu32Eq hwWin ⟨op_fits_pu32OfNat hwWin hfO hvO, trivial⟩,
          ⟨hfO, op_fits_pu32ToNat hwWin trivial⟩,
          op_fits_pbytesEq hwWin 32 32 ⟨trivial, trivial⟩
            (hBytes.2.2.1 oe (List.mem_of_mem_take hoe)) (hbndB.2.2.2.1 opkPair hop)⟩
  · intro res hEv
    obtain ⟨sbh, hSend, hEv1⟩ := eval_caseOpt_none_eq_some hEv
    obtain ⟨_, _, hEv2⟩ := eval_caseOpt_none_eq_some hEv1
    obtain ⟨_, _, hEv3⟩ := eval_caseOpt_none_eq_some hEv2
    rw [← eval_ite_some_none_eq_some hEv3]
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2] at hSend ⊢
    simp only [Env.get] at hSend ⊢
    have hhdr0 := (hBytes.2.2.2 sbh (List.mem_of_mem_take (List.mem_of_find?_eq_some hSend))).2
    exact ⟨shiftHdrUpExpr_preserves_hdrBytes (.snd (.snd .v2)) _ hhdr0, hhdr0⟩

-- Large-op `exprFitsW` helpers
private theorem op_fits_bytesLen {nIO : ℕ} (hwWin : RAMWordWindow w) (hnIOFit : Fits w nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp (.bytesLen 32) e) ρ := by
  have hv : Fits w (e.eval ρ).length := lt_of_le_of_lt hlen hnIOFit
  have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwWin.2))
  refine exprFitsW_adapterPureOp (.bytesLen 32) e ρ he hv (hOpHead _ ?_)
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]; omega

private theorem op_fits_wrapWhisperWire {nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ 2 * nIO + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .wrapWhisperWire e) ρ := by
  have hout := wrapWhisperWire_length_le (ℓ := ℓ) (e.eval ρ)
  refine exprFitsW_adapterPureOp .wrapWhisperWire e ρ he
    (by change Fits w (e2eEnc ℓ (.bytes 32) _).length; rw [e2eEnc_bytes_length]; exact hBlob _ (by omega))
    (hOpHead _ ?_)
  change ((e.eval ρ).length + 31) / 32 + 1 +
    ((((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)).length + 31) / 32 + 1) ≤ _
  have h26_28 : (2 : ℕ) ^ 26 + 10 ≤ 2 ^ 28 := by norm_num
  generalize (2 : ℕ) ^ 26 = P26 at hlen h26_28
  generalize (2 : ℕ) ^ 28 = P28 at h26_28 ⊢
  omega

private theorem op_fits_wrapPreKeyWire {nIO : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .wrapPreKeyWire)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.1)
    (hinner : (e.eval ρ).2.2.length ≤ 2 * nIO + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .wrapPreKeyWire e) ρ := by
  have hout := wrapPreKeyWire_length_le (ℓ := ℓ) (e.eval ρ)
  have h28_num : 2 * 10 ^ 6 + 2688 ≤ 2 ^ 28 := by norm_num
  have hhio := hdr_io_le_of_bounded hhdr
  refine exprFitsW_adapterPureOp .wrapPreKeyWire e ρ he
    (by change Fits w (e2eEnc ℓ (.bytes 32) _).length; rw [e2eEnc_bytes_length]
        refine hBlob _ ?_; generalize (2 : ℕ) ^ 28 = P28 at h28_num ⊢; omega) (hOpHead _ ?_)
  rcases hx : e.eval ρ with ⟨regIdA, hdr, inner⟩
  rw [hx] at hhio hinner hout
  dsimp only at hhio hinner
  change (1 + 1 + (1 + hdrT.io hdr + ((inner.length + 31) / 32 + 1))) +
    ((((e2ePureOps ℓ).eval .wrapPreKeyWire (regIdA, hdr, inner)).length + 31) / 32 + 1) ≤ _
  have h26_28 : (2 : ℕ) ^ 26 + 5000000 ≤ 2 ^ 28 := by norm_num
  generalize (2 : ℕ) ^ 26 = P26 at hinner h26_28
  generalize (2 : ℕ) ^ 28 = P28 at h26_28 ⊢
  omega

private theorem op_fits_splitWhisperWire {nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .splitWhisperWire e) ρ := by
  refine exprFitsW_adapterPureOp .splitWhisperWire e ρ he ?_ (hOpHead _ ?_)
  · cases hout : (e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ) with
    | none => trivial
    | some body =>
      have hbl := splitWhisperWire_length_le (e.eval ρ) body hout
      change Fits w (e2eEnc ℓ (.bytes 32) body).length
      rw [e2eEnc_bytes_length]
      exact hBlob _ (by omega)
  · change ((e.eval ρ).length + 31) / 32 + 1 +
      ((e2ePureOps ℓ).cod .splitWhisperWire).io ((e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ)) ≤ _
    cases hout : (e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ) with
    | none =>
      change _ + 1 ≤ _
      omega
    | some body =>
      have hbl := splitWhisperWire_length_le (e.eval ρ) body hout
      change _ + (1 + ((body.length + 31) / 32 + 1)) ≤ _
      omega

private theorem op_fits_parsePreKeyWire {nIO : ℕ} (hwWin : RAMWordWindow w)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hlen : (e.eval ρ).length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .parsePreKeyWire e) ρ := by
  refine exprFitsW_adapterPureOp .parsePreKeyWire e ρ he ?_ (hOpHead _ ?_)
  · cases hout : (e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ) with
    | none => trivial
    | some out =>
      obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
      refine ⟨valFitsW_u32 hwWin _, valFitsW_hdr_of_bounded hwWin hhdr, ?_⟩
      change Fits w (e2eEnc ℓ (.bytes 32) out.2.2).length
      rw [e2eEnc_bytes_length]
      exact hBlob _ (by omega)
  · change ((e.eval ρ).length + 31) / 32 + 1 +
      ((e2ePureOps ℓ).cod .parsePreKeyWire).io ((e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ)) ≤ _
    cases hout : (e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ) with
    | none =>
      change _ + 1 ≤ _
      omega
    | some out =>
      obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
      have hhio := hdr_io_le_of_bounded hhdr
      change _ + (1 + (1 + 1 + (1 + hdrT.io out.2.1 + ((out.2.2.length + 31) / 32 + 1)))) ≤ _
      omega

private theorem op_fits_checkShortCiphertext {nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (B 32) (.opt (B 32)))} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hc : (e.eval ρ).1.length ≤ nIO)
    (hi : ∀ inner, (e.eval ρ).2 = some inner → inner.length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .checkShortCiphertext e) ρ := by
  refine exprFitsW_adapterPureOp .checkShortCiphertext e ρ he trivial (hOpHead _ ?_)
  have h28 : (10 : ℕ) ≤ 2 ^ 28 := by norm_num
  rcases hx : e.eval ρ with ⟨c, _ | inner⟩ <;> rw [hx] at hc hi <;> dsimp only at hc hi
  · change (1 + ((c.length + 31) / 32 + 1) + 1) + 1 ≤ _
    generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
    omega
  · have hin := hi inner rfl
    change (1 + ((c.length + 31) / 32 + 1) + (1 + ((inner.length + 31) / 32 + 1))) + 1 ≤ _
    generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
    omega

private theorem op_fits_partneredInnerBytes {nIO : ℕ}
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.2.1)
    (hc : (e.eval ρ).2.2.2.length ≤ nIO) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .partneredInnerBytes e) ρ := by
  have hhio := hdr_io_le_of_bounded hhdr
  have h28 : (2000 : ℕ) ≤ 2 ^ 28 := by norm_num
  refine exprFitsW_adapterPureOp .partneredInnerBytes e ρ he ?_ (hOpHead _ ?_)
  · cases hout : (e2ePureOps ℓ).eval .partneredInnerBytes (e.eval ρ) with
    | none => trivial
    | some out =>
      have hbl := partneredInnerBytes_length_le (e.eval ρ) out hout
      change Fits w (e2eEnc ℓ (.bytes 32) out).length
      rw [e2eEnc_bytes_length]
      refine hBlob _ ?_
      generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
      omega
  · rcases hx : e.eval ρ with ⟨bobAcc, regIdA, hdr, c⟩
    rw [hx] at hhio hc
    dsimp only at hhio hc
    change (1 + 1 + (1 + 1 + (1 + hdrT.io hdr + ((c.length + 31) / 32 + 1)))) +
      ((e2ePureOps ℓ).cod .partneredInnerBytes).io
        ((e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c)) ≤ _
    cases hout : (e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c) with
    | none =>
      change _ + 1 ≤ _
      generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
      omega
    | some out =>
      have hbl := partneredInnerBytes_length_le (bobAcc, regIdA, hdr, c) out hout
      dsimp only at hbl
      change _ + (1 + ((out.length + 31) / 32 + 1)) ≤ _
      generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢
      omega

private theorem op_fits_encodeSessionRecord {nIO : ℕ} (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .encodeSessionRecord)} {ρ : Env Γ}
    (he : exprFitsW w (e2eEnc ℓ) e ρ) (hhdr : HdrBytesBounded 15000 (e.eval ρ).1.2.2.2)
    (hg : (BitCodec.encode (e.eval ρ).2).length ≤ 18 * ℓ + 2 ^ 26) :
    exprFitsW w (e2eEnc ℓ) (adapterPureOp .encodeSessionRecord e) ρ := by
  let inp := e.eval ρ
  have hbs_len := encode_e2eEncodeSessionRecord_length_le (ℓ := ℓ) (Pt := X25519Pt) inp
  have hg_num : 18 * ℓ + 2 ^ 26 ≤ 85108864 := by
    have : 18 * 10 ^ 6 + 2 ^ 26 ≤ 85108864 := by norm_num
    generalize (2 : ℕ) ^ 26 = P26 at this ⊢
    omega
  have hg' : (BitCodec.encode inp.2).length ≤ 85108864 := hg.trans hg_num
  have hhio := hdr_io_le_of_bounded hhdr
  have hgio := ghostStIo_three_mul_le inp.2
  have hbio := binStIo_e2eEncodeSessionRecord_three_mul_le (ℓ := ℓ) (Pt := X25519Pt) inp
  refine exprFitsW_adapterPureOp .encodeSessionRecord e ρ he ?_ (hOpHead _ ?_)
  · change Fits w (BitCodec.encode (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) inp)).length
    have hlt93m : (BitCodec.encode (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) inp)).length < 2 ^ 64 :=
      lt_of_le_of_lt (hbs_len.trans (by omega : _ ≤ 92020866)) (by norm_num)
    exact fits_of_lt_64 hwWin hlt93m
  dsimp only [inp] at hgio hbio hg'
  generalize hx : e.eval ρ = v at hhio hg' hgio hbio ⊢
  rcases v with ⟨⟨regA, regB, bobR, hdr⟩, g⟩
  dsimp only at hhio hg' hgio hbio
  change (1 + (1 + 1 + (1 + 1 + (1 + 1 + hdrT.io hdr))) + ghostStIo g) +
    binStIo (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) ((regA, (regB, (bobR, hdr))), g)) ≤ _
  have hpow28 : (60000000 : ℕ) ≤ 2 ^ 28 := by norm_num
  generalize (2 : ℕ) ^ 28 = P28 at hpow28 ⊢
  omega

end OpAndExprFits

/-! ## §3. `compFitsW` & `Hop1KeygenReach` Preservation (`init`, `finish`, `handle`) -/

section ReachAndFits

private theorem rho_init_eq_mapEnv (ℓ : ℕ) :
    (Env.cons () .nil : Env (S := atomicSig ℓ X25519Pt) [.unit]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (Env.cons () .nil : Env (S := e2eSig ℓ) [.unit]) := rfl

theorem hop1Keygen_compFitsW_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil) := by
  rw [pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_init_eq_mapEnv ℓ]
  exact (compFitsW_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (.cons () .nil)).2
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem hop1Keygen_compFitsW_finish_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {qTot : ℕ} (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {finC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [σ, .bool] .bool}
    {ReachP : ℕ → σ.denote → Prop} (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hFin : finC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [τ, .bool] .bool)
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish) hσ.symm) :
    ∀ m s bOut, m ≤ qTot → ReachP m s →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A finC (.cons s (.cons bOut .nil)) := by
  cases hσ
  rw [hFin]
  intro m s bOut _ _
  rw [rho_finish_keygen_state_eq_mapEnv S ℓ s bOut]
  exact (compFitsW_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).2 trivial

theorem hop1Keygen_compFitsW_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {qTot : ℕ} (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    ∀ m s bOut, m ≤ qTot → Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) m s →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
        (.cons s (.cons bOut .nil)) :=
  hop1Keygen_compFitsW_finish_of S ℓ b qStart w hwWin A rfl
    (pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem compFitsW_ite_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hb : exprFitsW w enc b ρ) (hc : b.eval ρ = true → compFitsW w enc A c ρ)
    (hd : b.eval ρ = false → compFitsW w enc A d ρ) : compFitsW w enc A (.ite b c d) ρ :=
  ⟨hb, by cases h : b.eval ρ <;> [exact hd h; exact hc h]⟩

private theorem compFitsW_caseOpt_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ (.opt u)}
    {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) (hn : e.eval ρ = none → compFitsW w enc A n ρ)
    (hs : ∀ x, e.eval ρ = some x → compFitsW w enc A s (.cons x ρ)) :
    compFitsW w enc A (.caseOpt e n s) ρ :=
  ⟨he, by cases h : e.eval ρ with | none => exact hn h | some x => exact hs x h⟩

private theorem compFitsW_caseSum_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) (hl : ∀ x, e.eval ρ = .inl x → compFitsW w enc A l (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr y → compFitsW w enc A r (.cons y ρ)) :
    compFitsW w enc A (.caseSum e l r) ρ :=
  ⟨he, by cases h : e.eval ρ with | inl x => exact hl x h | inr y => exact hr y h⟩

private theorem compFitsW_bind_query_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ} (he : exprFitsW w enc e ρ)
    (hAns : ∀ y, A g (e.eval ρ) y → ValFitsW w enc (I.cod g) y)
    (hk : ∀ y, A g (e.eval ρ) y → compFitsW w enc A k (.cons y ρ)) :
    compFitsW w enc A (.bind (.query g e) k) ρ :=
  ⟨⟨he, hAns⟩, fun y hy => ⟨hAns y (gsupp_query_inr_subset _ g (e.eval ρ) hy),
    hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy)⟩⟩

private theorem compFitsW_bind_ret_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) (hv : ValFitsW w enc u (e.eval ρ))
    (hk : compFitsW w enc A k (.cons (e.eval ρ) ρ)) : compFitsW w enc A (.bind (.ret e) k) ρ :=
  ⟨he, fun x hx => by rw [(mem_gsupp_pure_iff _ _).1 hx]; exact ⟨hv, hk⟩⟩

private theorem compFitsW_bind_sample_bv256_of {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (e2eAdapterIface S ℓ BHDRCtlQuery.startDR)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {k : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (BV256 :: Γ) t}
    {ρ : Env Γ} (hk : ∀ x : BitVec 256, compFitsW w (e2eEnc ℓ) A k (.cons x ρ)) :
    compFitsW w (e2eEnc ℓ) A
      (.bind (.sample (I := e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (.base E2EUnifBase.bv256) .unit) k) ρ := by
  have f256 : ∀ x : BitVec 256, ValFitsW w (e2eEnc ℓ) BV256 x := fun x => by
    change Fits w (BitCodec.encode x).length
    rw [encode_bitVec_length]
    exact fits_of_lt_64 hwWin (by norm_num)
  exact ⟨⟨trivial, fun x _ => f256 x⟩, fun x _ => ⟨f256 x, hk x⟩⟩

private theorem exprFitsW_noneSm_pair {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) {ρ : Env Γ} (he : exprFitsW w (e2eEnc ℓ) e ρ) :
    exprFitsW w (e2eEnc ℓ)
      (Expr.pair (t := (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R)
        adapterNoneSmRespExpr e) ρ := ⟨⟨trivial, trivial, trivial⟩, he⟩

private theorem exprFitsW_someRr_pair {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.opt CryptoVerification.E2E.Costed.recvResultT))
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) {ρ : Env Γ}
    (hr : exprFitsW w (e2eEnc ℓ) r ρ) (he : exprFitsW w (e2eEnc ℓ) e ρ) :
    exprFitsW w (e2eEnc ℓ)
      (Expr.pair (t := (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R)
        (.inr (.pair .none (.pair r .none))) e) ρ := ⟨⟨trivial, hr, trivial⟩, he⟩

private theorem exprFitsW_cliBobUpdateStateKeygenExpr {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (instIdxVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) .nat)
    (instVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) (adapterInstMetaT (ℓ := ℓ)))
    (mRegIdVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) U32)
    (ρ : Env (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ)) :
    exprFitsW w (e2eEnc ℓ)
      (cliBobUpdateStateKeygenExpr (decT := x25519DecT) (encT := x25519EncT) σVar instIdxVar instVar mRegIdVar) ρ :=
  exprFitsW_caseOpt_of trivial trivial fun _ => exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ =>
    ⟨⟨trivial, trivial, ⟨⟨trivial, trivial,
      exprFitsW_ite_of (c := .not (.snd (.var (.succ (.succ instVar))))) trivial trivial trivial,
      trivial⟩, trivial⟩⟩, trivial⟩

private theorem exprFitsW_cliAliceUpdateStateKeygenExpr {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (instIdxVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) .nat)
    (ρ : Env (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ)) :
    exprFitsW w (e2eEnc ℓ)
      (cliAliceUpdateStateKeygenExpr (decT := x25519DecT) (encT := x25519EncT) σVar instIdxVar) ρ :=
  exprFitsW_caseOpt_of trivial trivial fun _ =>
    exprFitsW_caseSum_of trivial (fun _ => trivial) fun _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩

private theorem mem_gsupp_wireEval_ite {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.ite b c d) ρ)) :
    (b.eval ρ = true ∧ y ∈ gsupp I A (wireEval c ρ)) ∨ (b.eval ρ = false ∧ y ∈ gsupp I A (wireEval d ρ)) := by
  dsimp only [wireEval] at hy
  cases h : b.eval ρ <;> simp [h] at hy <;> [exact Or.inr ⟨rfl, hy⟩; exact Or.inl ⟨rfl, hy⟩]

private theorem mem_gsupp_wireEval_caseOpt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.caseOpt e n s) ρ)) :
    (e.eval ρ = none ∧ y ∈ gsupp I A (wireEval n ρ)) ∨ ∃ x, e.eval ρ = some x ∧
      y ∈ gsupp I A (wireEval s (.cons x ρ)) := by
  dsimp only [wireEval] at hy
  cases h : e.eval ρ with
  | none =>
    rw [h] at hy
    exact Or.inl ⟨rfl, hy⟩
  | some x =>
    rw [h] at hy
    exact Or.inr ⟨x, rfl, hy⟩

private theorem mem_gsupp_wireEval_caseSum {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.caseSum e l r) ρ)) :
    (∃ x, e.eval ρ = .inl x ∧ y ∈ gsupp I A (wireEval l (.cons x ρ))) ∨
    (∃ x, e.eval ρ = .inr x ∧ y ∈ gsupp I A (wireEval r (.cons x ρ))) := by
  dsimp only [wireEval] at hy
  cases h : e.eval ρ with
  | inl x =>
    rw [h] at hy
    exact Or.inl ⟨x, rfl, hy⟩
  | inr x =>
    rw [h] at hy
    exact Or.inr ⟨x, rfl, hy⟩

private theorem eq_of_mem_gsupp_wireEval_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {e : Expr O Γ t} {ρ : Env Γ} {y : t.denote} (hy : y ∈ gsupp I A (wireEval (.ret e) ρ)) : y = e.eval ρ :=
  (mem_gsupp_pure_iff _ _).1 hy

private theorem mem_gsupp_wireEval_bind_query {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {g : I.Tag} {e : Expr O Γ (I.dom g)} {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.query g e) k) ρ)) :
    ∃ r, A g (e.eval ρ) r ∧ y ∈ gsupp I A (wireEval k (.cons r ρ)) := by
  obtain ⟨r, hr, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  exact ⟨r, gsupp_query_inr_subset _ g (e.eval ρ) hr, hyk⟩

private theorem mem_gsupp_wireEval_bind_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.ret e) k) ρ)) : y ∈ gsupp I A (wireEval k (.cons (e.eval ρ) ρ)) := by
  obtain ⟨x, hx, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  rwa [(mem_gsupp_pure_iff _ _).1 hx] at hyk

private theorem mem_gsupp_wireEval_bind_sample {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.sample s e) k) ρ)) :
    ∃ x : (I.smp.sTy s).denote, y ∈ gsupp I A (wireEval k (.cons x ρ)) := by
  obtain ⟨x, _, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  exact ⟨x, hyk⟩

private theorem ct_len_of_bits_le {ℓ nIO : ℕ} (hℓ : ℓ < 10 ^ 6) (h28_le_nIO : 2 ^ 28 ≤ nIO)
    {ct : Bytes} (hct_bits : (BitCodec.encode (some ct)).length ≤ 18 * ℓ + 2 ^ 26) :
    ct.length ≤ 2 * nIO + 2 ^ 26 := by
  have hs : (BitCodec.encode (some ct)).length = 9 * ct.length + 2 := by
    change (true :: BitCodec.encode ct).length = _
    rw [List.length_cons, encode_bytes_length]
  have h2 : 18 * ℓ ≤ 2 * nIO :=
    (Nat.mul_le_mul_left _ (le_of_lt hℓ)).trans
      ((by norm_num : 18 * 10 ^ 6 ≤ 2 * 2 ^ 28).trans (Nat.mul_le_mul_left _ h28_le_nIO))
  generalize (2 : ℕ) ^ 26 = P26 at hct_bits ⊢
  omega

private theorem compFitsW_kiOrCtlArmKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y, e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (kc : (Ty.sum (keyIndQT S) (sidT S)).denote)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2) (hbqFit : b.q_total + 1 < 2 ^ w) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT)
      (.cons kc (.cons s (.cons qv .nil))) := by
  let hw0 := hwPos hwWin
  have fId : Fits w (M_id_on S b) := by
    show M_id_on S b < 2 ^ w
    unfold M_id_on M_on
    omega
  have c1 : Fits w (s.2.2.1.length + 1) := by
    have := hMirBnd.1
    unfold M_id_on M_on at this
    show _ < 2 ^ w
    omega
  unfold cliAdapterKiOrCtlArmHop1Keygen
  refine compFitsW_caseSum_of trivial (fun kq _ => ?_) (fun sid _ => ?_)
  · refine compFitsW_ite_of (exprFitsW_isRoQueryExpr (.v0) _ trivial)
      (fun _ => compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ki _ y hy) (fun _ _ => ⟨trivial, trivial⟩))
      fun _ => compFitsW_ite_of
        (exprFitsW_isUninitGenOpkExpr b hwWin hS (.snd (.snd .v2)) .v0 _ trivial trivial hbqFit)
        (fun _ => ⟨trivial, trivial⟩) fun _ => compFitsW_caseSum_of trivial (fun u _ => ?_) (fun kqRest _ => ?_)
    · refine compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ki _ y hy) fun kr hkr_e2e => ?_
      have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      refine compFitsW_caseSum_of trivial (fun _ _ => ⟨trivial, trivial⟩) fun _ _ =>
        compFitsW_caseSum_of trivial
          (fun _ _ => compFitsW_bind_sample_bv256_of hwWin fun _ =>
            ⟨trivial, trivial, trivial, ⟨fId, ⟨trivial, trivial, exprFitsW_bv256LowU32Expr hwWin .v0 _ trivial⟩,
              trivial, c1⟩, trivial⟩)
          (fun _ _ => ⟨exprFitsW_translateKeyIndRUpExpr hwWin .v2 _ trivial hkr_len, trivial⟩)
    · refine compFitsW_bind_query_of (exprFitsW_translateKeyIndQDownExpr hwWin (.inr .v0) _ trivial)
        (fun y hy => hE2EAnsV .ki _ y hy) fun kr hkr_e2e => ?_
      have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
      exact ⟨exprFitsW_translateKeyIndRUpExpr hwWin .v0 _ trivial hkr_len, trivial, trivial,
        exprFitsW_stepBaseMirrorKeygenNonInitExpr S ℓ b w (.snd (.snd .v4))
          (translateKeyIndQDownExpr (.inr .v1)) .v0 _ trivial
          (exprFitsW_translateKeyIndQDownExpr hwWin (.inr .v1) _ trivial) trivial hMirBnd hbqFit⟩
  · refine compFitsW_bind_query_of trivial (fun y hy => hE2EAnsV .ctl _ y hy) fun y _ =>
      compFitsW_caseOpt_of trivial (fun _ => ⟨trivial, trivial⟩) fun idx _ =>
        compFitsW_caseOpt_of
          (guardPromoteKeygenExpr_fits_and_hdr S ℓ b w hwWin hS (.snd (.snd .v4)) .v2
            (.cons idx (.cons y (.cons _ (.cons kc (.cons s (.cons qv .nil)))))) trivial trivial
            (by simpa only [Expr.eval, Expr.v4, Env.get] using hDrvBytes) hbqFit).1
          (fun _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial,
            trivial, trivial, trivial, trivial, trivial, trivial⟩)

private theorem compFitsW_dlArmKeygen (S : Setup) (ℓ w nIO : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hnIOFit : Fits w nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y, e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote) (rest1 rest2 : _) (dlP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1) (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2) (hc_le : dlP.2.length ≤ nIO) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))) := by
  have fZero : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have hc_le_w : dlP.2.length ≤ 2 * nIO + 2 ^ 26 := by
    generalize (2 : ℕ) ^ 26 = P26
    omega
  unfold cliAdapterDlArmKeygen
  refine compFitsW_ite_of trivial (fun _ => ?_) (fun _ => ?_)
  · refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial) fun inst hInst => ?_
    dsimp only [Expr.eval, Expr.v3, Expr.v4] at hInst
    simp only [Env.get] at hInst
    have hhdr1B := hInstBytes isq.1 hisqFit inst hInst
    refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial) fun origMeta hOrig => ?_
    dsimp only [Expr.eval, Expr.v4, Expr.v5] at hOrig
    simp only [Env.get] at hOrig
    have hhdr0B := hOrigBytes isq.1 hisqFit origMeta hOrig
    refine compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial hc_le) (fun _ =>
      ?_) (fun out hPPK => ?_)
    · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le)
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial)) fun body hSW => ?_
      dsimp only [Expr.eval, Expr.v2] at hSW
      have hb_le := splitWhisperWire_length_le dlP.2 body hSW
      refine compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial (hb_le.trans hc_le))
        (fun _ => compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
          (fun _ => compFitsW_bind_query_of ⟨trivial, trivial,
            op_fits_wrapWhisperWire hOpHead hBlob trivial (hb_le.trans hc_le_w)⟩
            (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial))
          (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩ (fun y hy => hE2EAnsV .dl _ y hy)
            (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial)))
        (fun _ _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩ (fun y hy => hE2EAnsV .ij _ y hy)
          (fun _ _ => exprFitsW_noneSm_pair _ trivial))
    · dsimp only [Expr.eval, Expr.v2] at hPPK
      obtain ⟨_, hin_le⟩ := parsePreKeyWire_out_props dlP.2 out hPPK
      refine compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hin_le.trans hc_le), fZero⟩
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial,
          op_fits_wrapWhisperWire hOpHead hBlob trivial (hin_le.trans hc_le_w)⟩
          (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial))
        fun _ => compFitsW_caseOpt_of (op_fits_partneredInnerBytes hOpHead hBlob ⟨trivial, trivial, trivial,
          trivial⟩ hhdr1B hc_le)
          (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
            (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial))
          fun inner' hPIB => by
            dsimp only [adapterPureOp, Expr.eval, Expr.v1, Expr.v2, Expr.v3] at hPIB
            simp only [Env.get] at hPIB
            have hinner'_le := partneredInnerBytes_length_le (inst.2, (inst.1.1, (inst.1.2.2.2, dlP.2))) inner' hPIB
            exact compFitsW_bind_ret_of trivial hisqFit (compFitsW_bind_ret_of trivial f32
              (compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapPreKeyWire hℓ hOpHead hBlob ⟨trivial,
                trivial, trivial⟩ hhdr0B (hinner'_le.trans hc_le_w)⟩
                (fun y hy => hE2EAnsV .dl _ y hy) fun _ _ =>
                  exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliBobUpdateStateKeygenExpr _ _ _ _ _)))
  · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le)
      (fun _ => compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le, fZero⟩
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial⟩ (fun y hy => hE2EAnsV .dl _ y hy)
          (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
        (fun _ => exprFitsW_noneSm_pair _ trivial)) fun body hSW => ?_
    dsimp only [Expr.eval, Expr.v0] at hSW
    have hb_le := splitWhisperWire_length_le dlP.2 body hSW
    exact compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
      (fun _ => exprFitsW_noneSm_pair _ trivial)
      fun _ => compFitsW_bind_ret_of trivial hisqFit (compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
        (fun y hy => hE2EAnsV .dl _ y hy) fun _ _ =>
          exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliAliceUpdateStateKeygenExpr _ _ _))

private theorem compFitsW_ijArmKeygen (S : Setup) (ℓ w nIO : ℕ) (hwWin : RAMWordWindow w) (hnIOFit : Fits w nIO)
    (hOpHead : ∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1)))
    (hBlob : ∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1))
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hE2EAnsV : ∀ (g : E2EAdapterTag) x y, e2eAnsPred S ℓ w (hwPos hwWin) A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y)
    (s : (cliAdapterKeygenStateTy S ℓ).denote)
    (qv : (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q.denote)
    (isq : (Ty.prod .nat smQT).denote) (rest1 rest2 rest3 : _) (ijP : (Ty.prod .bool (B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1) (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1) (hc_le : ijP.2.length ≤ nIO) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil))))))) := by
  have fCap : Fits w stdinCapBytes := fits_of_lt_64 hwWin (by unfold stdinCapBytes; norm_num)
  have fZero : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  have hc_le_w : ijP.2.length ≤ 2 * nIO + 2 ^ 26 := by
    generalize (2 : ℕ) ^ 26 = P26
    omega
  unfold cliAdapterIjArmKeygen
  refine compFitsW_ite_of trivial (fun _ => ?_) (fun _ => ?_)
  · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le) (fun _ =>
      ?_) (fun body hSW => ?_)
    · refine compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial hc_le)
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial)) fun out hPPK => ?_
      dsimp only [Expr.eval, Expr.v0] at hPPK
      obtain ⟨_, hin_le⟩ := parsePreKeyWire_out_props ijP.2 out hPPK
      refine compFitsW_ite_of
        ⟨⟨fCap, op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le⟩,
          op_fits_checkShortCiphertext hOpHead ⟨trivial, trivial⟩ hc_le (fun _ h => by
            dsimp only [Expr.eval, Expr.v0] at h; simp only [Env.get] at h; rw [← Option.some.inj h]; exact hin_le.trans hc_le)⟩
        (fun _ => compFitsW_caseOpt_of ⟨trivial,
          trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial) fun inst hInst => by
          dsimp only [Expr.eval, Expr.v5, Expr.v6] at hInst
          simp only [Env.get] at hInst
          have hhdr1B := hInstBytes isq.1 hisqFit inst hInst
          refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial) fun _ _ =>
            compFitsW_ite_of trivial
              (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
                (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial))
              fun _ => compFitsW_caseOpt_of (op_fits_partneredInnerBytes hOpHead hBlob ⟨trivial, trivial,
                trivial, trivial⟩ hhdr1B hc_le)
                (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
                  (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial))
                fun inner' hPIB => by
                  dsimp only [adapterPureOp, Expr.eval, Expr.v1, Expr.v3] at hPIB
                  simp only [Env.get] at hPIB
                  have hinner'_le := partneredInnerBytes_length_le (true, (inst.1.1, (inst.1.2.2.2, ijP.2))) inner' hPIB
                  exact compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hinner'_le.trans hc_le),
                    fZero⟩
                    (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
                      (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
                    fun _ => compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob
                      trivial (hinner'_le.trans hc_le))
                      (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩ (fun y hy => hE2EAnsV .ij _ y hy)
                        (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
                      (fun _ _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial (hinner'_le.trans hc_le_w)⟩
                        (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial)))
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial))
    · dsimp only [Expr.eval, Expr.v0] at hSW
      have hb_le := splitWhisperWire_length_le ijP.2 body hSW
      exact compFitsW_ite_of ⟨⟨fCap, op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le⟩,
          op_fits_checkShortCiphertext hOpHead ⟨trivial, trivial⟩ hc_le (fun _ h => nomatch h)⟩
        (fun _ => compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial (hb_le.trans hc_le))
          (fun _ => compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
            (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
              (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
            (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩ (fun y hy => hE2EAnsV .ij _ y hy)
              (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial)))
          (fun _ _ => compFitsW_bind_query_of ⟨trivial, trivial,
            op_fits_wrapWhisperWire hOpHead hBlob trivial (hb_le.trans hc_le_w)⟩
            (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial)))
        (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
          (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_noneSm_pair _ trivial))
  · refine compFitsW_caseOpt_of (op_fits_splitWhisperWire hOpHead hBlob trivial hc_le)
      (fun _ => exprFitsW_noneSm_pair _ trivial) fun body hSW => ?_
    dsimp only [Expr.eval, Expr.v0] at hSW
    have hb_le := splitWhisperWire_length_le ijP.2 body hSW
    exact compFitsW_ite_of ⟨⟨fCap, op_fits_bytesLen hwWin hnIOFit hOpHead trivial hc_le⟩,
        op_fits_checkShortCiphertext hOpHead ⟨trivial, trivial⟩ hc_le (fun _ h => nomatch h)⟩
      (fun _ => compFitsW_caseOpt_of (op_fits_parsePreKeyWire hwWin hOpHead hBlob trivial (hb_le.trans hc_le))
        (fun _ => compFitsW_ite_of ⟨op_fits_bytesLen hwWin hnIOFit hOpHead trivial (hb_le.trans hc_le), fZero⟩
          (fun _ => compFitsW_bind_query_of ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial hc_le_w⟩
            (fun y hy => hE2EAnsV .ij _ y hy) (fun _ _ => exprFitsW_someRr_pair _ _ trivial trivial))
          fun _ => compFitsW_bind_ret_of trivial hisqFit (compFitsW_bind_query_of ⟨trivial, trivial, trivial⟩
            (fun y hy => hE2EAnsV .ij _ y hy) fun _ _ =>
              exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliAliceUpdateStateKeygenExpr _ _ _)))
        (fun _ _ => compFitsW_bind_ret_of trivial hisqFit (compFitsW_bind_query_of
          ⟨trivial, trivial, op_fits_wrapWhisperWire hOpHead hBlob trivial (hb_le.trans hc_le_w)⟩
          (fun y hy => hE2EAnsV .ij _ y hy) fun _ _ =>
            exprFitsW_someRr_pair _ _ trivial (exprFitsW_cliAliceUpdateStateKeygenExpr _ _ _))))
      (fun _ => exprFitsW_noneSm_pair _ trivial)

private theorem compFitsW_e2e_handleKeygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2)
    {gq : (BhCliGA S ℓ).Domain} (hlen : (BitCodec.encode gq).length ≤ n) :
    compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨_, hnIOFit, hqTotFit, hn_le_nIO, h28_le_nIO, hnIO_sub20, hOpHead, hBlob⟩ := hop1WidthCore_bounds hwWin hWC
  have hqStartFit : Fits w qStart := by
    show qStart < 2 ^ w
    omega
  have hbqFit : b.q_total + 1 < 2 ^ w := by omega
  have hE2EAnsV : ∀ (g : E2EAdapterTag) x y, e2eAnsPred S ℓ w hw0 A g x y →
      ValFitsW w (e2eEnc ℓ) ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) y := fun g x y hy =>
    (valFitsW_toAtomicVal_iff ℓ w _ y).1 ((valFitsW_castDen (toCompTag_cod_eq S ℓ w hw0 g) _).1
      (hop1ActiveAns_valFitsW hwWin hS hℓ hA (toCompTag S ℓ w hw0 g) _ _ trivial hy))
  obtain ⟨hKiA, _, hTr, hCh, _, _, hCr⟩ := hA
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  let qv := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  change compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A)
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) (.cons s₀ (.cons qv .nil))
  unfold cliAdapterHop1KeygenHandle
  refine compFitsW_caseSum_of trivial
    (fun kc _ => compFitsW_kiOrCtlArmKeygen S ℓ b w hwWin hS hKiA hE2EAnsV s₀ qv kc hMirBnd hDrvBytes hbqFit)
    fun isq hisq => ?_
  dsimp only [Expr.eval, Expr.v1] at hisq
  simp only [Env.get] at hisq
  refine compFitsW_ite_of ⟨trivial, hqStartFit⟩ (fun hlt_b => ?_) (fun _ => exprFitsW_noneSm_pair _ trivial)
  dsimp only [Expr.eval, Expr.v0] at hlt_b
  simp only [Env.get] at hlt_b
  have hisqFit : Fits w isq.1 := lt_trans (of_decide_eq_true hlt_b) hqStartFit
  obtain ⟨idx, sq, hgq_eq, hisq_eq⟩ : ∃ idx sq, gq = .inr ⟨idx, sq⟩ ∧
      isq = (min idx (2 ^ (w - 2)), CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq) := by
    rcases gq with (_ | _) | ⟨idx, sq⟩ <;> dsimp only [qv, clampSatGq, e2eAdapterCodec] at hisq
    · cases hisq
    · cases hisq
    · exact ⟨idx, sq, rfl, Sum.inr.inj hisq.symm⟩
  obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq hgq_eq
  unfold cliAdapterSmDispatchKeygen
  refine compFitsW_caseSum_of trivial (fun trP _ => ?_) fun rest1 hsq1 => ?_
  · unfold cliAdapterTrArmKeygen
    refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial) fun inst hInst => ?_
    dsimp only [Expr.eval, Expr.v1, Expr.v2] at hInst
    simp only [Env.get] at hInst
    refine compFitsW_bind_query_of ⟨trivial, trivial⟩ (fun y hy => hE2EAnsV .tr _ y hy) fun y hy =>
      compFitsW_caseOpt_of trivial (fun _ => exprFitsW_noneSm_pair _ trivial) fun ct hct => by
        dsimp only [Expr.eval, Expr.v0] at hct
        simp only [Env.get] at hct
        subst hct
        have hct_len :=
          ct_len_of_bits_le hℓ h28_le_nIO (hTr _ (some ct) ((e2eAnsPred_tr_iff S ℓ w hw0 A _ (some ct)).1 hy))
        exact ⟨⟨exprFitsW_ite_of trivial (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
          (exprFitsW_ite_of ⟨trivial, trivial⟩ (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
            (op_fits_wrapPreKeyWire hℓ hOpHead hBlob ⟨trivial, trivial,
              trivial⟩ (hInstBytes isq.1 hisqFit inst hInst) hct_len)),
          trivial, trivial⟩, trivial⟩
  · dsimp only [Expr.eval, Expr.v0] at hsq1
    simp only [Env.get] at hsq1
    refine compFitsW_caseSum_of trivial (fun chP _ => ?_) fun rest2 hsq2 => ?_
    · unfold cliAdapterChArmKeygen
      refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial) fun inst hInst => ?_
      dsimp only [Expr.eval, Expr.v2, Expr.v3] at hInst
      simp only [Env.get] at hInst
      refine compFitsW_bind_query_of ⟨trivial, trivial⟩ (fun y hy => hE2EAnsV .ch _ y hy) fun y hy =>
        compFitsW_caseOpt_of trivial (fun _ => exprFitsW_noneSm_pair _ trivial) fun ct hct => by
          dsimp only [Expr.eval, Expr.v0] at hct
          simp only [Env.get] at hct
          subst hct
          have hct_len :=
            ct_len_of_bits_le hℓ h28_le_nIO (hCh _ (some ct) ((e2eAnsPred_ch_iff S ℓ w hw0 A _ (some ct)).1 hy))
          exact ⟨⟨exprFitsW_ite_of trivial (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
            (exprFitsW_ite_of ⟨trivial, trivial⟩ (op_fits_wrapWhisperWire hOpHead hBlob trivial hct_len)
              (op_fits_wrapPreKeyWire hℓ hOpHead hBlob ⟨trivial, trivial,
                trivial⟩ (hInstBytes isq.1 hisqFit inst hInst) hct_len)),
            trivial, trivial⟩, trivial⟩
    · dsimp only [Expr.eval, Expr.v0] at hsq2
      simp only [Env.get] at hsq2
      refine compFitsW_caseSum_of trivial (fun dlP hsq3 => ?_) fun rest3 hsq3 => ?_
      · dsimp only [Expr.eval, Expr.v0] at hsq3
        simp only [Env.get] at hsq3
        have hc_le_n :=
          hdl_c dlP.1 dlP.2 (by have h := congrArg Prod.snd hisq_eq; dsimp only at h; rw [← h, hsq1, hsq2, hsq3])
        exact compFitsW_dlArmKeygen S ℓ w nIO hwWin hℓ hnIOFit hOpHead hBlob hE2EAnsV
          s₀ qv isq rest1 rest2 dlP hisqFit hInstBytes hOrigBytes (by omega)
      · dsimp only [Expr.eval, Expr.v0] at hsq3
        simp only [Env.get] at hsq3
        refine compFitsW_caseSum_of trivial (fun ijP hsq4 => ?_) fun crP _ => ?_
        · dsimp only [Expr.eval, Expr.v0] at hsq4
          simp only [Env.get] at hsq4
          have hc_le_n :=
            hij_c ijP.1 ijP.2
            (by have h := congrArg Prod.snd hisq_eq; dsimp only at h; rw [← h, hsq1, hsq2, hsq3, hsq4])
          exact compFitsW_ijArmKeygen S ℓ w nIO hwWin hnIOFit hOpHead hBlob hE2EAnsV
            s₀ qv isq rest1 rest2 rest3 ijP hisqFit hInstBytes (by omega)
        · unfold adapterCrArm
          refine compFitsW_caseOpt_of ⟨trivial, trivial⟩ (fun _ => exprFitsW_noneSm_pair _ trivial) fun inst hInst => ?_
          dsimp only [Expr.eval, Expr.v4, Expr.v5] at hInst
          simp only [Env.get] at hInst
          refine compFitsW_bind_query_of ⟨trivial, trivial⟩ (fun y hy => hE2EAnsV .cr _ y hy) fun y hy =>
            compFitsW_caseOpt_of trivial (fun _ => exprFitsW_noneSm_pair _ trivial) fun gSt hgSt => by
              dsimp only [Expr.eval, Expr.v0] at hgSt
              simp only [Env.get] at hgSt
              subst hgSt
              have hg_bits := hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w hw0 A _ (some gSt)).1 hy)
              have hs : (BitCodec.encode (some gSt)).length = (BitCodec.encode gSt).length + 1 := by
                change (true :: BitCodec.encode gSt).length = _
                exact List.length_cons
              exact ⟨⟨trivial, trivial, op_fits_encodeSessionRecord hwWin hℓ hOpHead ⟨trivial, trivial⟩
                (hInstBytes isq.1 hisqFit inst hInst)
                (by change (BitCodec.encode gSt).length ≤ 18 * ℓ + 2 ^ 26
                    generalize (2 : ℕ) ^ 26 = P26 at hg_bits ⊢; omega)⟩, trivial⟩

private theorem hop1Keygen_compFitsW_handle_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {hdlC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hHdl : hdlC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), m < b.q_total + qStart + qDR →
      Hop1KeygenReachState S ℓ b w (castDen hσ s) → (BitCodec.encode gq).length ≤ n →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A hdlC
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) := by
  cases hσ
  rw [hHdl]
  intro m s gq _ hReach hlen
  obtain ⟨_, hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ := hReach
  rw [rho_handle_keygen_state_eq_mapEnv S ℓ w s gq]
  exact (compFitsW_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2
    (compFitsW_e2e_handleKeygen S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA _ hMirBnd hDrvBytes hInstBytes
      hOrigBytes hlen)

theorem hop1Keygen_compFitsW_handle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), m < b.q_total + qStart + qDR →
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) :=
  hop1Keygen_compFitsW_handle_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

theorem hop1KeygenReach_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w qTot : ℕ)
    (hwWin : RAMWordWindow w) (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)),
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) qTot v.2 := by
  intro v hv
  rw [pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin), rho_init_eq_mapEnv ℓ] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 (.cons () .nil) v).1 hv
  have hy_eq : y = ((), ((fun _ => none), ((fun _ => false), ([], ([], ([], ([], (fun _ => none)))))))) :=
    (mem_gsupp_pure_iff _ _).1 hy
  have hv2 : ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) v.2 = y.2 :=
    (congrArg (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)) (congrArg Prod.snd hv_eq)).trans
      (ofAtomicVal_toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2)
  have hFit0 : Fits w 0 := fits_of_lt_64 hwWin (by norm_num)
  refine (hop1KeygenReachState_iff_e2e S ℓ b w v.2).2 ?_
  dsimp only
  rw [hv2, hy_eq]
  exact ⟨⟨fun _ _ => trivial, fun _ _ => trivial, ⟨hFit0, (fun _ h => nomatch h)⟩,
    ⟨hFit0, (fun _ h => nomatch h)⟩, ⟨hFit0, (fun _ h => nomatch h)⟩, ⟨hFit0, (fun _ h => nomatch h)⟩,
    fun _ _ => trivial⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

section WireEvalIrred
attribute [local irreducible] wireEval gsupp

local macro "ru" hy:ident "," h:ident : tactic =>
  `(tactic| (rw [eq_of_mem_gsupp_wireEval_ret $hy]; exact $h))
local macro "qru" hy:ident "," h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _h⟩ := mem_gsupp_wireEval_bind_query $hy; rw [eq_of_mem_gsupp_wireEval_ret _h]; exact $h))
local macro "au" hy:ident "," h:ident : tactic =>
  `(tactic| (obtain ⟨_rr, _, _h⟩ := mem_gsupp_wireEval_bind_query (mem_gsupp_wireEval_bind_ret $hy)
             rw [eq_of_mem_gsupp_wireEval_ret _h]; exact $h _ _ _rr _ rfl))
local macro "send_arm_unch" hy:ident "," h:ident : tactic =>
  `(tactic| (rcases mem_gsupp_wireEval_caseOpt $hy with ⟨_, _h⟩ | ⟨_, _, _h⟩
             · rw [eq_of_mem_gsupp_wireEval_ret _h]
               exact $h
             · obtain ⟨_, _, _h⟩ := mem_gsupp_wireEval_bind_query _h
               rcases mem_gsupp_wireEval_caseOpt _h with ⟨_, _h⟩ | ⟨_, _, _h⟩ <;>
                 (rw [eq_of_mem_gsupp_wireEval_ret _h]; exact $h)))

private abbrev ReachInv4 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (s : (cliAdapterKeygenStateTy S ℓ).denote) : Prop :=
  DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s.2.2 ∧
  DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s.2.2 ∧
  InstTblBytesBounded w (ℓ := ℓ) s.1 ∧
  OrigInstTblBytesBounded w (ℓ := ℓ) s.2.2.2.2.2.2

private theorem reach_inv_aliceUpd {S : Setup} {ℓ : ℕ} {b : QueryBudget} {w : ℕ}
    {s₀ : (cliAdapterKeygenStateTy S ℓ).denote} (hUnch : ReachInv4 S ℓ b w s₀)
    {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) (cliAdapterKeygenStateTy S ℓ))
    (idxVar : Var (.opt CryptoVerification.E2E.Costed.recvResultT :: Γ) .nat)
    (rr : Option CryptoVerification.E2E.Costed.recvResultT.denote) (ρ : Env Γ)
    (hσ : Env.get (.cons rr ρ) σVar = s₀) :
    ReachInv4 S ℓ b w
      ((cliAliceUpdateStateKeygenExpr (decT := x25519DecT) (encT := x25519EncT) σVar idxVar).eval (.cons rr ρ)) := by
  dsimp only [cliAliceUpdateStateKeygenExpr, Expr.eval, Expr.v0]
  simp only [Env.get]
  cases rr with | none => simpa [hσ] using hUnch | some rv => cases rv <;> simpa [hσ] using hUnch

private theorem reach_inv_dl_kg {S : Setup} {ℓ : ℕ} {b : QueryBudget} {w : ℕ}
    {hwWin : RAMWordWindow w} {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {s₀ : (cliAdapterKeygenStateTy S ℓ).denote} {qv isq rest1 rest2 dlP : _}
    (hisqFit : Fits w isq.1) (hUnch : ReachInv4 S ℓ b w s₀)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s₀ (.cons qv .nil)))))))) :
    ReachInv4 S ℓ b w y.2 := by
  have hAU := @reach_inv_aliceUpd S ℓ b w s₀ hUnch
  unfold cliAdapterDlArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy6⟩ | ⟨_, hy6⟩
  · rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨inst, hInst, hy7⟩
    · ru hy7, hUnch
    · dsimp only [Expr.eval, Expr.v3, Expr.v4] at hInst
      simp only [Env.get] at hInst
      have hhdr1B := hUnch.2.2.1 isq.1 hisqFit inst hInst
      rcases mem_gsupp_wireEval_caseOpt hy7 with ⟨_, hy8⟩ | ⟨_, _, hy8⟩
      · ru hy8, hUnch
      · rcases mem_gsupp_wireEval_caseOpt hy8 with ⟨_, hy9⟩ | ⟨_, _, hy9⟩
        · rcases mem_gsupp_wireEval_caseOpt hy9 with ⟨_, hy10⟩ | ⟨_, _, hy10⟩
          · qru hy10, hUnch
          · rcases mem_gsupp_wireEval_caseOpt hy10 with ⟨_, hy11⟩ | ⟨_, _, hy11⟩
            · rcases mem_gsupp_wireEval_ite hy11 with ⟨_, hy12⟩ | ⟨_, hy12⟩ <;> qru hy12, hUnch
            · qru hy11, hUnch
        · rcases mem_gsupp_wireEval_ite hy9 with ⟨_, hy10⟩ | ⟨_, hy10⟩
          · qru hy10, hUnch
          · rcases mem_gsupp_wireEval_caseOpt hy10 with ⟨_, hy11⟩ | ⟨_, _, hy11⟩
            · qru hy11, hUnch
            · obtain ⟨rr, _,
                hy12⟩ := mem_gsupp_wireEval_bind_query (mem_gsupp_wireEval_bind_ret (mem_gsupp_wireEval_bind_ret hy11))
              rw [eq_of_mem_gsupp_wireEval_ret hy12]
              dsimp only [cliBobUpdateStateKeygenExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                Expr.v5, Expr.v6, Expr.v7]
              simp only [Env.get]
              cases rr with
              | none => exact hUnch
              | some rrVal =>
                cases rrVal with
                | inl _ => exact hUnch
                | inr _ =>
                  refine ⟨hUnch.1, hUnch.2.1, fun j hj inst0 hset => ?_, hUnch.2.2.2⟩
                  dsimp only at hset
                  by_cases hji : j = isq.1
                  · simp only [hji, ↓reduceIte] at hset
                    injection hset with hEq
                    rw [← hEq]
                    exact hhdr1B
                  · simp only [hji, ↓reduceIte] at hset
                    exact hUnch.2.2.1 j hj inst0 hset
  · rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨_, _, hy7⟩
    · rcases mem_gsupp_wireEval_ite hy7 with ⟨_, hy8⟩ | ⟨_, hy8⟩
      · qru hy8, hUnch
      · ru hy8, hUnch
    · rcases mem_gsupp_wireEval_ite hy7 with ⟨_, hy8⟩ | ⟨_, hy8⟩
      · ru hy8, hUnch
      · au hy8, hAU

private theorem reach_inv_ij_bob_kg {S : Setup} {ℓ : ℕ} {b : QueryBudget} {w : ℕ}
    {hwWin : RAMWordWindow w} {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {s₀ : (cliAdapterKeygenStateTy S ℓ).denote} {qv isq rest1 rest2 rest3 ijP : _}
    (hb : ijP.1 = true) (hUnch : ReachInv4 S ℓ b w s₀)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s₀ (.cons qv .nil))))))))) :
    ReachInv4 S ℓ b w y.2 := by
  unfold cliAdapterIjArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy7⟩ | ⟨hF, _⟩
  · rcases mem_gsupp_wireEval_caseOpt hy7 with ⟨_, hy8⟩ | ⟨_, _, hy8⟩
    · rcases mem_gsupp_wireEval_caseOpt hy8 with ⟨_, hy9⟩ | ⟨_, _, hy9⟩
      · qru hy9, hUnch
      · rcases mem_gsupp_wireEval_ite hy9 with ⟨_, hy10⟩ | ⟨_, hy10⟩
        · rcases mem_gsupp_wireEval_caseOpt hy10 with ⟨_, hy11⟩ | ⟨_, _, hy11⟩
          · ru hy11, hUnch
          · rcases mem_gsupp_wireEval_caseOpt hy11 with ⟨_, hy12⟩ | ⟨_, _, hy12⟩
            · ru hy12, hUnch
            · rcases mem_gsupp_wireEval_ite hy12 with ⟨_, hy13⟩ | ⟨_, hy13⟩
              · qru hy13, hUnch
              · rcases mem_gsupp_wireEval_caseOpt hy13 with ⟨_, hy14⟩ | ⟨_, _, hy14⟩
                · qru hy14, hUnch
                · rcases mem_gsupp_wireEval_ite hy14 with ⟨_, hy15⟩ | ⟨_, hy15⟩
                  · qru hy15, hUnch
                  · rcases mem_gsupp_wireEval_caseOpt hy15 with ⟨_, hy16⟩ | ⟨_, _, hy16⟩ <;> qru hy16, hUnch
        · qru hy10, hUnch
    · rcases mem_gsupp_wireEval_ite hy8 with ⟨_, hy9⟩ | ⟨_, hy9⟩
      · rcases mem_gsupp_wireEval_caseOpt hy9 with ⟨_, hy10⟩ | ⟨_, _, hy10⟩
        · rcases mem_gsupp_wireEval_ite hy10 with ⟨_, hy11⟩ | ⟨_, hy11⟩ <;> qru hy11, hUnch
        · qru hy10, hUnch
      · qru hy9, hUnch
  · exfalso
    dsimp only [Expr.eval, Expr.v0] at hF
    simp only [Env.get, hb] at hF
    cases hF

private theorem reach_inv_ij_alice_kg {S : Setup} {ℓ : ℕ} {b : QueryBudget} {w : ℕ}
    {hwWin : RAMWordWindow w} {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {s₀ : (cliAdapterKeygenStateTy S ℓ).denote} {qv isq rest1 rest2 rest3 ijP : _}
    (hb : ijP.1 = false) (hUnch : ReachInv4 S ℓ b w s₀)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s₀ (.cons qv .nil))))))))) :
    ReachInv4 S ℓ b w y.2 := by
  have hAU := @reach_inv_aliceUpd S ℓ b w s₀ hUnch
  unfold cliAdapterIjArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨hT, _⟩ | ⟨_, hy7⟩
  · exfalso
    dsimp only [Expr.eval, Expr.v0] at hT
    simp only [Env.get, hb] at hT
    cases hT
  · rcases mem_gsupp_wireEval_caseOpt hy7 with ⟨_, hy8⟩ | ⟨_, _, hy8⟩
    · ru hy8, hUnch
    · rcases mem_gsupp_wireEval_ite hy8 with ⟨_, hy9⟩ | ⟨_, hy9⟩
      · rcases mem_gsupp_wireEval_caseOpt hy9 with ⟨_, hy10⟩ | ⟨_, _, hy10⟩
        · rcases mem_gsupp_wireEval_ite hy10 with ⟨_, hy11⟩ | ⟨_, hy11⟩
          · qru hy11, hUnch
          · au hy11, hAU
        · au hy10, hAU
      · ru hy9, hUnch

private theorem reach_inv_kiCtl_kg {S : Setup} {ℓ : ℕ} {b : QueryBudget} {w : ℕ}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain)
    (qv : (e2eAdapterCodec S ℓ bhCtlUnStart).Q.denote) (kc : _)
    (hqv_def : (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq) = qv)
    (hqv : qv = .inl kc)
    (hKiBnd : ∀ q_ki, gq = .inl (.inl q_ki) →
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd))
    (hbqFit : b.q_total + 1 < 2 ^ w) (hUnch : ReachInv4 S ℓ b w s₀)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy1 : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT)
        (.cons kc (.cons s₀ (.cons qv .nil))))) :
    ReachInv4 S ℓ b w y.2 := by
  let hw0 := hwPos hwWin
  have ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ := hUnch
  unfold cliAdapterKiOrCtlArmHop1Keygen at hy1
  rcases mem_gsupp_wireEval_caseSum hy1 with ⟨kq, hkc, hy2⟩ | ⟨sid, _, hy2⟩
  · dsimp only [Expr.eval, Expr.v0] at hkc
    simp only [Env.get] at hkc
    obtain ⟨q_ki, hgq_eq, hkq_eq⟩ : ∃ q_ki, gq = .inl (.inl q_ki) ∧
        kq = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki := by
      rw [← hqv_def, hkc] at hqv
      rcases gq with (q_ki | _) | _ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hqv
      · exact ⟨q_ki, rfl, Sum.inl.inj (Sum.inl.inj hqv.symm)⟩
      · cases hqv
      · cases hqv
    obtain ⟨hkq1, hkq2⟩ := hKiBnd q_ki hgq_eq
    rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
    · qru hy3, hUnch
    · rcases mem_gsupp_wireEval_ite hy3 with ⟨_, hy4⟩ | ⟨_, hy4⟩
      · ru hy4, hUnch
      · rcases mem_gsupp_wireEval_caseSum hy4 with ⟨u, _, hy5⟩ | ⟨kqRest, hkq_inr, hy5⟩
        · obtain ⟨kr, hkr_e2e, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
          have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
          rcases mem_gsupp_wireEval_caseSum hy6 with ⟨_, _, hy7⟩ | ⟨r1, hr1, hy7⟩
          · ru hy7, hUnch
          · rcases mem_gsupp_wireEval_caseSum hy7 with ⟨iks, hiks, hy8⟩ | ⟨_, _, hy8⟩
            · dsimp only [Expr.eval, Expr.v0] at hr1 hiks
              simp only [Env.get] at hr1 hiks
              have hik_le := (keyIndRdec_bytes_le_15000_keygen kr hkr_len).1 iks.1 iks.2 (by rw [hr1, hiks])
              obtain ⟨x, hy9⟩ := mem_gsupp_wireEval_bind_sample hy8
              rw [eq_of_mem_gsupp_wireEval_ret hy9]
              exact ⟨⟨List.length_take_le _ _, hMirBnd.2.1, hMirBnd.2.2.1, hMirBnd.2.2.2⟩,
                ⟨fun e he => by dsimp only [Expr.eval, Expr.v0, Expr.v1] at he
                                rcases List.mem_cons.1 (List.mem_of_mem_take
                                  he) with rfl | h0 <;> [exact hik_le; exact hDrvBytes.1 e h0],
                  hDrvBytes.2.1, hDrvBytes.2.2.1, hDrvBytes.2.2.2⟩, hInstBytes, hOrigBytes⟩
            · ru hy8, hUnch
        · dsimp only [Expr.eval, Expr.v0] at hkq_inr
          simp only [Env.get] at hkq_inr
          obtain ⟨kr, hkr_e2e, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
          have hkr_len := hKiA _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr_e2e)
          rw [eq_of_mem_gsupp_wireEval_ret hy6]
          have hShiftBnd := translateKeyIndQDownExpr_preserves_sendBundles (K := 2 ^ (w - 20))
            (.inr .v1) (.cons kr (.cons kqRest (.cons kq (.cons kc (.cons s₀ (.cons qv .nil))))))
            (fun u i bnd h =>
              hkq1 u i bnd (hkq_eq.symm.trans (hkq_inr.trans (by simpa only [Expr.eval, Expr.v1, Env.get] using h))))
            (fun u i bnd h =>
              hkq2 u i bnd (hkq_eq.symm.trans (hkq_inr.trans (by simpa only [Expr.eval, Expr.v1, Env.get] using h))))
          refine ⟨stepBaseMirrorKeygenNonInitExpr_preserves_bounded b (.snd (.snd .v4)) (translateKeyIndQDownExpr
            (.inr .v1)) .v0 _ hMirBnd,
            stepBaseMirrorKeygenNonInitExpr_preserves_bytes S ℓ b w (.snd (.snd .v4))
              (translateKeyIndQDownExpr (.inr .v1)) .v0 _ hDrvBytes hShiftBnd.1 hShiftBnd.2 hkr_len,
            hInstBytes, ?_⟩
          change OrigInstTblBytesBounded w (ℓ := ℓ) ((stepBaseMirrorKeygenNonInitExpr S b (.snd (.snd .v4))
            (translateKeyIndQDownExpr (.inr .v1)) .v0).eval _).2.2.2.2
          rw [stepBaseMirrorKeygenNonInitExpr_preserves_origTbl]
          exact hOrigBytes
  · obtain ⟨rCtl, _, hy3⟩ := mem_gsupp_wireEval_bind_query hy2
    rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨idx, _, hy4⟩
    · ru hy4, hUnch
    · have hGuardHdr := (guardPromoteKeygenExpr_fits_and_hdr S ℓ b w hwWin hS (.snd (.snd .v4)) .v2
        (.cons idx (.cons rCtl (.cons sid (.cons kc (.cons s₀ (.cons qv .nil))))))
        trivial trivial (by simpa only [Expr.eval, Expr.v4, Env.get] using hDrvBytes) hbqFit).2
      rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨res, hgp, hy5⟩
      · ru hy5, hUnch
      · rw [eq_of_mem_gsupp_wireEval_ret hy5]
        obtain ⟨hmeta1Hdr, horigHdr⟩ := hGuardHdr res hgp
        refine ⟨hMirBnd, hDrvBytes, fun j hj inst0 hset => ?_, fun j hj orig0 hset => ?_⟩
        · dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hset
          simp only [Env.get] at hset
          by_cases hji : j = idx
          · simp only [hji, ↓reduceIte] at hset
            injection hset with hEq
            rw [← hEq]
            exact hmeta1Hdr
          · simp only [hji, ↓reduceIte] at hset
            exact hInstBytes j hj inst0 hset
        · dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hset
          simp only [Env.get] at hset
          by_cases hji : j = idx
          · simp only [hji, ↓reduceIte] at hset
            injection hset with hEq
            rw [← hEq]
            exact horigHdr
          · simp only [hji, ↓reduceIte] at hset
            exact hOrigBytes j hj orig0 hset

private theorem reach_inv_e2e_handleKeygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hKiA : ∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain)
    (hKiBnd : ∀ q_ki, gq = .inl (.inl q_ki) →
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki =
        .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd))
    (hqStartFit : Fits w qStart) (hbqFit : b.q_total + 1 < 2 ^ w)
    (hMirBnd : DrvKeygenMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2)
    (hDrvBytes : DrvKeygenBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : OrigInstTblBytesBounded w (ℓ := ℓ) s₀.2.2.2.2.2.2)
    {y : (Ty.prod (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).R
      (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)))) :
    ReachInv4 S ℓ b w y.2 := by
  have hUnch : ReachInv4 S ℓ b w s₀ := ⟨hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩
  generalize hqv_def : (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq) = qv at hy
  unfold cliAdapterHop1KeygenHandle at hy
  rcases mem_gsupp_wireEval_caseSum hy with ⟨kc, hqv, hy1⟩ | ⟨isq, _, hy1⟩
  · dsimp only [Expr.eval, Expr.v1] at hqv
    simp only [Env.get] at hqv
    exact reach_inv_kiCtl_kg hwWin hS hKiA s₀ gq qv kc hqv_def hqv hKiBnd hbqFit hUnch hy1
  · rcases mem_gsupp_wireEval_ite hy1 with ⟨hlt_b, hy2⟩ | ⟨_, hy2⟩
    · dsimp only [Expr.eval, Expr.v0] at hlt_b
      simp only [Env.get] at hlt_b
      have hisqFit : Fits w isq.1 := lt_trans (of_decide_eq_true hlt_b) hqStartFit
      unfold cliAdapterSmDispatchKeygen at hy2
      rcases mem_gsupp_wireEval_caseSum hy2 with ⟨_, _, hy3⟩ | ⟨_, _, hy3⟩
      · unfold cliAdapterTrArmKeygen at hy3
        send_arm_unch hy3, hUnch
      · rcases mem_gsupp_wireEval_caseSum hy3 with ⟨_, _, hy4⟩ | ⟨_, _, hy4⟩
        · unfold cliAdapterChArmKeygen at hy4
          send_arm_unch hy4, hUnch
        · rcases mem_gsupp_wireEval_caseSum hy4 with ⟨_, _, hy5⟩ | ⟨_, _, hy5⟩
          · exact reach_inv_dl_kg (hwWin := hwWin) hisqFit hUnch hy5
          · rcases mem_gsupp_wireEval_caseSum hy5 with ⟨ijP, _, hy6⟩ | ⟨_, _, hy6⟩
            · cases hb : ijP.1
              · exact reach_inv_ij_alice_kg (hwWin := hwWin) hb hUnch hy6
              · exact reach_inv_ij_bob_kg (hwWin := hwWin) hb hUnch hy6
            · unfold adapterCrArm at hy6
              send_arm_unch hy6, hUnch
    · ru hy2, hUnch

private theorem hop1KeygenReach_step_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {hdlC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hHdl : hdlC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s, m < b.q_total + qStart + qDR → Hop1KeygenReachState S ℓ b w (castDen hσ s) →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
            (wireEval hdlC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          Hop1KeygenReachState S ℓ b w (castDen hσ v.2) := by
  cases hσ
  rw [hHdl]
  let hw0 := hwPos hwWin
  obtain ⟨_, hnIOFit, hqTotFit, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have hbqFit : b.q_total + 1 < 2 ^ w := by omega
  have hqStartFit : Fits w qStart := by
    show qStart < 2 ^ w
    omega
  intro m s _ hReach gq hlen v hv
  obtain ⟨hsFitE2E, hMirBnd, hDrvBytes, hInstBytes, hOrigBytes⟩ := (hop1KeygenReachState_iff_e2e S ℓ b w s).1 hReach
  have hcf_e2e := compFitsW_e2e_handleKeygen S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA _ hMirBnd hDrvBytes
    hInstBytes hOrigBytes hlen
  obtain ⟨hqFitE2E, hKiBnd, _⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  rw [rho_handle_keygen_state_eq_mapEnv S ℓ w s gq] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w hw0 A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _ v).1 hv
  have hyFitE2E := compFitsW_gsupp_valFitsW_samp (w := w) (enc := e2eEnc ℓ) (A := e2eAnsPred S ℓ w hw0 A)
    _ (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
      (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))
    ⟨hsFitE2E, hqFitE2E, trivial⟩ hcf_e2e y hy
  have hv2 : ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) v.2 = y.2 :=
    (congrArg (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ)) (congrArg Prod.snd hv_eq)).trans
      (ofAtomicVal_toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) y.2)
  refine (hop1KeygenReachState_iff_e2e S ℓ b w v.2).2 ?_
  dsimp only
  rw [hv2]
  exact ⟨hyFitE2E.2, reach_inv_e2e_handleKeygen S ℓ b qStart w hwWin hS hA.1 _ gq hKiBnd
    hqStartFit hbqFit hMirBnd hDrvBytes hInstBytes hOrigBytes hy⟩

theorem hop1KeygenReach_step (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ m s, m < b.q_total + qStart + qDR →
      Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) (m + 1) s →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          Hop1KeygenReach S ℓ b qStart w (hwPos hwWin) m v.2 :=
  hop1KeygenReach_step_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

end WireEvalIrred

end ReachAndFits

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach
