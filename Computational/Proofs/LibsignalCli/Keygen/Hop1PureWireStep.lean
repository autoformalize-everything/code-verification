/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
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
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Wire Query-Domain, Response-Bits, Step-Budgets, & Query-Fit for `keygen` Hop-1

Untrusted, proofs only (`Computational/Proofs/`).

Mirrors `CliHop1PureBoundsWireQ` + `CliHop1PureBoundsStep` + `cliDslBA_hop1_allQueriesFit` /
`allBhKiQueriesFit_cliDslBA_hop1` for the Fix-A `keygen` Hop-1 adapter
`Hop1FixA.cliAdapterHop1KeygenProg` (`cliDslBA_hop1Keygen`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (HandshakeHdr KeyIndQuery KeyIndResponse PreKeyBundleInput QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState PublicKey)
open CryptoVerification.E2E (BHDRCtlQuery BinState Bytes CliGameAdversary bhCtlUnStart bhQueryKind
  cliGameAdversaryReassoc ofU8 toU8)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA cliGameAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG)
open CryptoVerification.E2E.Costed (E2EAdapterTag E2EPureOp boolToParty e2eAdapterCodec
  e2eAdapterIface e2eAdapterOps e2ePureOps e2eSig partyToBool)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicPureOps
  atomicSig binStIo bits e2eEncodeSessionRecord ghostStIo)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (castDen mapEnv mapTy pureOp_cost_eq pureOp_dom_eq
  toAtomicVal toDen ιPureOp ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  e2eBhAdapterCodec e2eBhAdapterIface initRegIdExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork exprWork_le_cost_on)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_mono)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX sitesOK_true)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireCoins wireEval)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries (AllQueriesP allQueriesP_bind
  allQueriesP_comp_bind allQueriesP_comp_bind_ret_eq allQueriesP_comp_caseOpt
  allQueriesP_comp_caseSum allQueriesP_comp_caseSum_inl allQueriesP_comp_caseSum_inr
  allQueriesP_comp_ite allQueriesP_comp_query allQueriesP_comp_ret allQueriesP_mono
  allQueriesP_pure allQueriesP_query_inl allQueriesP_simulateQ_stateT)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (mem_gsupp_bind_iff
  mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij (bhAdapterToQ)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1AnsPredSpec Hop1QueryXQSpec Hop1WidthCore InstTblBytesBounded cliNatTSS e2eOpWeight
  hop1ActiveAns_finite hop1DomPred hop1EMF_opTableOKSize hop1KindMatchDomPred ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR adapterSampCodeR
  adapterWireBijR e2eBhAdapterCodecSat hop1ActiveTag hop1EMF hop1KFuel1)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (AllKiQueriesFit AllSmIdxLt M_id_on
  M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (rrFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compXB_exactX_on
  exactX_le_dynX_size_on)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (bv256LowU32Expr byteAt32ToNatExpr
  clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic_eval_eq
  cliAdapterHop1KeygenHandle cliAdapterHop1KeygenProg cliAdapterIjArmKeygen cliAdapterKeygenStateTy
  cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen
  cliDslBA_hop1Keygen drvMirrorKeygenTy guardPromoteKeygenExpr isUninitGenOpkExpr natToByte1Expr
  shiftBundleDownExpr shiftBundleDownPure shiftBundleUpExpr shiftHdrDownExpr shiftHdrDownPure
  shiftHdrUpExpr shiftPu32DownExpr shiftPu32UpExpr sidInitPrinExpr stepBaseMirrorKeygenNonInitExpr
  translateKeyIndQDownExpr translateKeyIndQDownPure translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (
  binStIo_e2eEncodeSessionRecord_three_mul_le bits_lt_256_of_lt_two_pow_192 clampSatGq
  cliAdapterHop1KeygenPureSat cliAdapterHop1KeygenPureSat_costAtS_roQuery_le
  cliAdapterHop1KeygenPureSat_exact_metrics cliAdapterHop1KeygenPureSat_queriesIn_active
  compOps_cliAdapterHop1KeygenProg dynX_fullLiftC_samp_eq e2eAnsPred e2eAnsPred_ch_iff
  e2eAnsPred_cr_iff e2eAnsPred_ctl_iff e2eAnsPred_dl_iff e2eAnsPred_ij_iff e2eAnsPred_ki_iff
  e2eAnsPred_tr_iff e2eQDom e2eQDom_ch_iff e2eQDom_cr_iff e2eQDom_ctl_iff e2eQDom_dl_iff
  e2eQDom_ij_iff e2eQDom_ki_iff e2eQDom_tr_iff e2eSiteD e2eSiteD_ch_eq e2eSiteD_cr_eq
  e2eSiteD_ctl_eq e2eSiteD_dl_eq e2eSiteD_ij_eq e2eSiteD_ki_eq e2eSiteD_tr_eq encode_bytes_length
  encode_e2eEncodeSessionRecord_length_le encode_nat_len_formula fullLiftC ghostStIo_three_mul_le
  gsupp_fullLiftC_samp_iff hdr_io_le_of_bounded hop1KeygenKFuel0 hop1WidthCore_bounds
  pSatKeygen_finish_eq_fullLiftC pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC
  parsePreKeyWire_out_props partneredInnerBytes_length_le pureOp_ioW_eq qenc_clampSatGq_props
  qenc_sat_eq_toAtomicVal rdec_sat_toAtomicVal simpleCompWithSamp_cliAdapterHop1KeygenProg
  splitWhisperWire_length_le toAtomicVal_ofAtomicVal wireQDom_fullLiftC_samp_iff
  wrapPreKeyWire_length_le wrapWhisperWire_length_le)

section WireStepLocalHelpers

private theorem mem_gsupp_wireEval_ite {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.ite b c d) ρ)) :
    (b.eval ρ = true ∧ y ∈ gsupp I A (wireEval c ρ)) ∨
    (b.eval ρ = false ∧ y ∈ gsupp I A (wireEval d ρ)) := by
  dsimp only [wireEval] at hy
  cases h : b.eval ρ <;> simp [h] at hy <;> simp [hy]

private theorem mem_gsupp_wireEval_caseOpt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    {y : t.denote} (hy : y ∈ gsupp I A (wireEval (.caseOpt e n s) ρ)) :
    (e.eval ρ = none ∧ y ∈ gsupp I A (wireEval n ρ)) ∨
    ∃ x, e.eval ρ = some x ∧ y ∈ gsupp I A (wireEval s (.cons x ρ)) := by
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
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ} {y : t.denote} (hy : y ∈ gsupp I A (wireEval (.caseSum e l r) ρ)) :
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
    {e : Expr O Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.ret e) ρ)) : y = e.eval ρ :=
  (mem_gsupp_pure_iff _ _).1 hy

private theorem mem_gsupp_wireEval_bind_query {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {g : I.Tag} {e : Expr O Γ (I.dom g)} {k : Comp O I (I.cod g :: Γ) t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.query g e) k) ρ)) :
    ∃ r, A g (e.eval ρ) r ∧ y ∈ gsupp I A (wireEval k (.cons r ρ)) := by
  obtain ⟨r, hr, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  exact ⟨r, gsupp_query_inr_subset _ g (e.eval ρ) hr, hyk⟩

private theorem env_get_zero {S₀ : Sig} {τ : Ty S₀} {Γ : List (Ty S₀)} (x : τ.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get Var.zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {τ τ' : Ty S₀} {Γ : List (Ty S₀)}
    (x : τ.denote) (ρ : Env Γ) (v : Var Γ τ') :
    (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl

private theorem mem_gsupp_wireEval_bind_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.ret e) k) ρ)) :
    y ∈ gsupp I A (wireEval k (.cons (e.eval ρ) ρ)) := by
  obtain ⟨x, hx, hyk⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
  rwa [(mem_gsupp_pure_iff _ _).1 hx] at hyk

private theorem mem_gsupp_wireEval_bind_sample {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀} {s : I.smp.Samp}
    {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind (.sample s e) k) ρ)) :
    ∃ x, y ∈ gsupp I A (wireEval k (.cons x ρ)) :=
  let ⟨x, _, hk⟩ := mem_gsupp_bind hy
  ⟨x, hk⟩

private theorem natToBits_len_le_of_lt_pow_local :
    ∀ (k m : ℕ), m < 2 ^ k → (_root_.MainSecurity.natToBits m).length ≤ k
  | 0, m, hm => by
    have : m = 0 := (by omega)
    subst this
    simp [_root_.MainSecurity.natToBits]
  | _ + 1, 0, _ => by simp [_root_.MainSecurity.natToBits]
  | k + 1, n + 1, hm => by
      unfold _root_.MainSecurity.natToBits
      rw [List.length_cons, Nat.pow_succ] at *
      exact Nat.succ_le_succ (natToBits_len_le_of_lt_pow_local k ((n + 1) / 2) (by omega))

private theorem encode_nat_len_le_of_lt_190_local {i : ℕ} (hi : i < 2 ^ 190) :
    (BitCodec.encode i).length ≤ 382 := by
  have := natToBits_len_le_of_lt_pow_local 190 i hi
  have := encode_nat_len_formula i
  omega

private theorem encode_uint32_len (x : UInt32) : (BitCodec.encode x).length = 32 :=
  encode_bitVec_length x.toBitVec

private theorem encode_listUInt8_length (xs : List UInt8) :
    (BitCodec.encode xs).length = 9 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change (true :: (BitCodec.encode b.toBitVec ++ BitCodec.encode bs)).length = _
    simp only [List.length_cons, List.length_append, encode_bitVec_length, ih]
    omega

private theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by cases p <;> rfl

private theorem encode_opt_bv512_len_le_local (r : Option (BitVec 512)) :
    (BitCodec.encode r).length ≤ 513 := by
  cases r with
  | none => decide
  | some bv =>
    change (true :: BitCodec.encode bv).length ≤ 513
    rw [List.length_cons, encode_bitVec_length]

private theorem reductionDsl_keyIndQdec_eq_costed {S : Setup} {ℓ : ℕ}
    (x : (CryptoVerification.E2E.Costed.keyIndQT S (ℓ := ℓ)).denote) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt) x =
      CryptoVerification.E2E.Costed.keyIndQdec (ℓ := ℓ) x := by
  rcases x with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ |
    ⟨k, j, o, h⟩ | ⟨k, j, l, h⟩ | sid | s | ⟨⟩ | sid | sk | ⟨u, j⟩
  all_goals first | rfl | (rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl)

private theorem reductionDsl_keyIndQdec_costed_keyIndQenc {S : Setup} {ℓ : ℕ} (q : KeyIndQuery S) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt)
      (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q) = q := by
  rw [reductionDsl_keyIndQdec_eq_costed]
  exact Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc q

private theorem reductionDsl_sidOfV_costed_sidV_local {S : Setup} {ℓ : ℕ} (s : SignalPqxdh.SessionId S) :
    _root_.ReductionDsl.sidOfV (ℓ := ℓ) (Pt := X25519Pt) (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) s) = s := by
  cases s <;> rfl

private theorem encode_bh_ki_len_le {S : Setup} {ℓ : ℕ} (q_ki : KeyIndQuery S)
    {gq : (BhCliGA S ℓ).Domain} (hgq : gq = .inl (.inl q_ki)) {n : ℕ} (hlen : (BitCodec.encode gq).length ≤ n) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki))).length ≤
      n := by
  subst hgq
  dsimp only [bhAdapterToQ]
  rw [reductionDsl_keyIndQdec_costed_keyIndQenc]
  exact hlen

private theorem encode_bh_ctl_len_le {S : Setup} {ℓ : ℕ} (cq : BHDRCtlQuery S)
    {gq : (BhCliGA S ℓ).Domain} (hgq : gq = .inl (.inr cq)) {n : ℕ} (hlen : (BitCodec.encode gq).length ≤ n) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ctl (CryptoVerification.E2E.Costed.sidV (ℓ :=
      ℓ) (bhCtlUnStart cq)))).length ≤ n := by
  subst hgq
  cases cq with | startDR s =>
    dsimp only [bhCtlUnStart, bhAdapterToQ]
    rw [reductionDsl_sidOfV_costed_sidV_local]
    exact hlen

private theorem encode_bh_tr_len_le {S : Setup} {ℓ : ℕ}
    (x : ((adapterCompileIfaceR S ℓ 64 (by decide)).dom (.inl (.inr (.inr .tr)))).denote) (hi : x.1 < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .tr x)).length ≤ 8 * ℓ + 910 := by
  rcases x with ⟨i, p, m, r⟩
  dsimp only at hi
  have hiL := encode_nat_len_le_of_lt_190_local hi
  have hmL := encode_plain_length ℓ m
  have hrL := encode_opt_bv512_len_le_local r
  have hpL := encode_party_len (_root_.ReductionDsl.boolToParty p)
  change (true :: (BitCodec.encode i ++ (false :: false :: false :: false ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ (BitCodec.encode m ++ BitCodec.encode r))))).length ≤ _
  simp only [List.length_cons, List.length_append]
  omega

private theorem encode_bh_ch_len_le {S : Setup} {ℓ : ℕ}
    (x : ((adapterCompileIfaceR S ℓ 64 (by decide)).dom (.inl (.inr (.inr .ch)))).denote) (hi : x.1 < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ch x)).length ≤ 16 * ℓ + 910 := by
  rcases x with ⟨i, p, m0, m1, r⟩
  dsimp only at hi
  have hiL := encode_nat_len_le_of_lt_190_local hi
  have hm0L := encode_plain_length ℓ m0
  have hm1L := encode_plain_length ℓ m1
  have hrL := encode_opt_bv512_len_le_local r
  have hpL := encode_party_len (_root_.ReductionDsl.boolToParty p)
  change (true :: (BitCodec.encode i ++ (false :: false :: false :: true ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++
      BitCodec.encode r)))))).length ≤ _
  simp only [List.length_cons, List.length_append]
  omega

private theorem encode_bh_dl_len_le {S : Setup} {ℓ n : ℕ} (i : ℕ) (p : Bool) (c' : Bytes)
    (hi : i < 2 ^ 190) (hc' : 9 * c'.length ≤ n + 2) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .dl (i, (p, c')))).length ≤ n + 391 := by
  have hiL := encode_nat_len_le_of_lt_190_local hi
  have hpL := encode_party_len (_root_.ReductionDsl.boolToParty p)
  change (true :: (BitCodec.encode i ++ (false :: false :: true ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ BitCodec.encode c')))).length ≤ _
  simp only [List.length_cons, List.length_append, encode_bytes_length]
  omega

private theorem encode_bh_ij_len_le {S : Setup} {ℓ n : ℕ} (i : ℕ) (p : Bool) (c' : Bytes)
    (hi : i < 2 ^ 190) (hc' : 9 * c'.length ≤ n + 2) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ij (i, (p, c')))).length ≤ n + 391 := by
  have hiL := encode_nat_len_le_of_lt_190_local hi
  have hpL := encode_party_len (_root_.ReductionDsl.boolToParty p)
  change (true :: (BitCodec.encode i ++ (false :: true ::
    (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++ BitCodec.encode c')))).length ≤ _
  simp only [List.length_cons, List.length_append, encode_bytes_length]
  omega

private theorem encode_bh_cr_len_le {S : Setup} {ℓ : ℕ} (i : ℕ) (p : Bool) (hi : i < 2 ^ 190) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .cr (i, p))).length ≤ 386 := by
  have hiL := encode_nat_len_le_of_lt_190_local hi
  have hpL := encode_party_len (_root_.ReductionDsl.boolToParty p)
  change (true :: (BitCodec.encode i ++ (true :: BitCodec.encode (_root_.ReductionDsl.boolToParty p)))).length ≤ _
  simp only [List.length_cons, List.length_append]
  omega

private theorem encode_bh_dl_wrapPreKey_len_le {S : Setup} {ℓ : ℕ} (i : ℕ) (p : Bool) (c' : Bytes)
    (hi : i < 2 ^ 190) (hc' : c'.length ≤ 2 * ℓ + 2688) :
    (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .dl (i, (p, c')))).length ≤ 18 * ℓ + 24581 := by
  have := encode_bh_dl_len_le (S := S) (ℓ := ℓ) (n := 18 * ℓ + 24190) i p c' hi (by omega)
  omega

end WireStepLocalHelpers

/-! ## §1. Query-Fit & `.ki` Query-Fit on `cliDslBA_hop1Keygen` -/

section QueryFitKeygen

private theorem allQueriesP_comp_sample_e2e {S : Setup} {ℓ : ℕ} {P : (BhG S ℓ).Domain → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {s : (e2eBhAdapterIface S ℓ).smp.Samp}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ).smp.sDom s)}
    {ρ : Env Γ} :
    AllQueriesP (G := BhG S ℓ) P ((Comp.sample (I := e2eBhAdapterIface S ℓ) s e).eval ρ) := by
  dsimp only [Comp.eval]
  have hAux : ∀ {α : Type} (p : ProbComp α),
      AllQueriesP (G := BhG S ℓ) P (simulateQ (fun u => (e2eBhAdapterIface S ℓ).fwdU u) p) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind u _ ih =>
      rw [simulateQ_query_bind]
      exact fun r => ih r
  exact hAux _

private theorem encode_shiftBundleDownPure_len (b : PreKeyBundleInput) :
    (BitCodec.encode (shiftBundleDownPure b)).length = (BitCodec.encode b).length := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  have hOpk : (BitCodec.encode (opkB?.map fun (id, pk) => (id - 1, pk))).length = (BitCodec.encode opkB?).length := by
    cases opkB? with
    | none => rfl
    | some p =>
      change (true :: (BitCodec.encode (p.1 - 1) ++ BitCodec.encode p.2)).length =
        (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length
      simp only [List.length_cons, List.length_append, encode_uint32_len]
  change (BitCodec.encode ikB ++ BitCodec.encode (spkId - 1) ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
    BitCodec.encode (opkB?.map fun (id, pk) => (id - 1,
      pk)) ++ BitCodec.encode (pqspkId - 1) ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length =
    (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
    BitCodec.encode opkB? ++ BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length
  simp only [List.length_append, encode_uint32_len, hOpk]

private theorem encode_shiftHdrDownPure_len (h : HandshakeHdr) :
    (BitCodec.encode (shiftHdrDownPure h)).length = (BitCodec.encode h).length := by
  rcases h with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  have hOpk : (BitCodec.encode (opkId?.map (· - 1))).length = (BitCodec.encode opkId?).length := by
    cases opkId? with
    | none => rfl
    | some id =>
      change (true :: BitCodec.encode (id - 1)).length = (true :: BitCodec.encode id).length
      simp only [List.length_cons, encode_uint32_len]
  change (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode (spkId - 1) ++
    BitCodec.encode (opkId?.map (· - 1)) ++ BitCodec.encode (pqspkId - 1) ++ BitCodec.encode kemCt).length =
    (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
    BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt).length
  simp only [List.length_append, encode_uint32_len, hOpk]

private theorem encode_translateKeyIndQDownPure_len {S : Setup} (kq : KeyIndQuery S) :
    (BitCodec.encode (translateKeyIndQDownPure kq)).length = (BitCodec.encode kq).length := by
  cases kq with
  | initiateOPK u i b =>
    change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode (shiftBundleDownPure b)).length =
      (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode b).length
    simp only [List.length_append, encode_shiftBundleDownPure_len]
  | initiateNoOPK u i b =>
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode (shiftBundleDownPure b)).length =
      (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode b).length
    simp only [List.length_append, encode_shiftBundleDownPure_len]
  | acceptOPK k j o h =>
    change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++
      BitCodec.encode (shiftHdrDownPure h)).length =
      (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++
        BitCodec.encode h).length
    simp only [List.length_append, encode_shiftHdrDownPure_len]
  | acceptNoOPK k j l h =>
    change (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode l ++
      BitCodec.encode (shiftHdrDownPure h)).length =
      (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode l ++
        BitCodec.encode h).length
    simp only [List.length_append, encode_shiftHdrDownPure_len]
  | _ => rfl

private theorem eval_shiftBundleDownExpr_local {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ)
    (b : PreKeyBundleInput)
    (he : e.eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ := ℓ) b) :
    (shiftBundleDownExpr e).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ :=
        ℓ) (shiftBundleDownPure b) := by
  unfold shiftBundleDownExpr shiftBundleDownPure
  rcases b with ⟨_, _, _, _, opkB?, _, _, _⟩
  cases opkB? <;> (dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; rw [he]; rfl)

private theorem eval_shiftHdrDownExpr_local {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.hdrT) (ρ : Env Γ)
    (h : HandshakeHdr)
    (he : e.eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ) h) :
    (shiftHdrDownExpr e).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ) (shiftHdrDownPure h) := by
  unfold shiftHdrDownExpr shiftHdrDownPure
  rcases h with ⟨_, _, _, opkId?, _, _⟩
  cases opkId? <;> (dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; rw [he]; rfl)

private theorem eval_translateKeyIndQDownExpr_local {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) (ρ : Env Γ)
    (kq : KeyIndQuery S) (he : e.eval ρ = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) kq) :
    CryptoVerification.E2E.Costed.keyIndQdec (ℓ := ℓ) ((translateKeyIndQDownExpr e).eval ρ) =
      translateKeyIndQDownPure kq := by
  have hAux : ∀ (q : KeyIndQuery S), CryptoVerification.E2E.Costed.keyIndQdec (ℓ :=
    ℓ) (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q) = q :=
    Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc
  unfold translateKeyIndQDownExpr
  cases kq with
  | initiateOPK u i b =>
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, env_get_zero]
    rw [eval_shiftBundleDownExpr_local (b := b) _ _ rfl]
    exact hAux (.initiateOPK u i (shiftBundleDownPure b))
  | initiateNoOPK u i b =>
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, env_get_zero]
    rw [eval_shiftBundleDownExpr_local (b := b) _ _ rfl]
    exact hAux (.initiateNoOPK u i (shiftBundleDownPure b))
  | acceptOPK k j o h =>
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, env_get_zero]
    rw [eval_shiftHdrDownExpr_local (h := h) _ _ rfl]
    exact hAux (.acceptOPK k j o (shiftHdrDownPure h))
  | acceptNoOPK k j o h =>
    rw [Expr.eval, he]
    simp only [CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, env_get_zero]
    rw [eval_shiftHdrDownExpr_local (h := h) _ _ rfl]
    exact hAux (.acceptNoOPK k j o (shiftHdrDownPure h))
  | testSession sid =>
    have hval : (translateKeyIndQDownExpr e).eval ρ =
      CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) (.testSession sid) := by
      unfold translateKeyIndQDownExpr
      rw [Expr.eval, he]
      rfl
    exact (congrArg _ hval).trans (hAux (.testSession sid))
  | revealSessionKey sid =>
    have hval : (translateKeyIndQDownExpr e).eval ρ =
      CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) (.revealSessionKey sid) := by
      unfold translateKeyIndQDownExpr
      rw [Expr.eval, he]
      rfl
    exact (congrArg _ hval).trans (hAux (.revealSessionKey sid))
  | _ =>
    rw [Expr.eval, he]
    rfl

private theorem encode_sm_dl_len {S : Setup} {St : Type} {ℓ : ℕ} (idx : ℕ) (p : Party) (c : Bytes) :
    (BitCodec.encode (Sum.inr (idx, (Sum.inl (Sum.inl (Sum.inr (p, c))) :
        (CryptoGames.SM.spec St (Plain ℓ) (BitVec 512) Bytes).Domain)) :
        (SignalPqxdh.keyIndSpec S + CryptoVerification.E2E.Costed.e2eCtlSpec (BHDRCtlQuery S) +
          CryptoVerification.E2E.Costed.e2eDrSpec St ℓ).Domain)).length =
      1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_length c
  change (true :: (BitCodec.encode idx ++ (false :: false :: true :: (BitCodec.encode p ++
    BitCodec.encode c)))).length = _
  simp only [List.length_cons, List.length_append, hp, hc]
  omega

private theorem encode_sm_ij_len {S : Setup} {St : Type} {ℓ : ℕ} (idx : ℕ) (p : Party) (c : Bytes) :
    (BitCodec.encode (Sum.inr (idx, (Sum.inl (Sum.inr (p, c)) :
        (CryptoGames.SM.spec St (Plain ℓ) (BitVec 512) Bytes).Domain)) :
        (SignalPqxdh.keyIndSpec S + CryptoVerification.E2E.Costed.e2eCtlSpec (BHDRCtlQuery S) +
          CryptoVerification.E2E.Costed.e2eDrSpec St ℓ).Domain)).length =
      1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_length c
  change (true :: (BitCodec.encode idx ++ (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)))).length = _
  simp only [List.length_cons, List.length_append, hp, hc]
  omega

private def Hop1KeygenTgtOK (S : Setup) (ℓ n qStart : ℕ) (q : (BhG S ℓ).Domain) : Prop :=
  (BitCodec.encode q).length ≤ n + 18 * ℓ + 25000 ∧
  (match q with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n | _ => True) ∧
  (match q with | .inr ⟨i, _⟩ => i < qStart | _ => True)

private theorem allQueriesP_hop1Keygen_dl {S : Setup} {ℓ n qStart : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ).dom .dl))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes) (hIdx : (e.eval ρ).1 = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hc' : (e.eval ρ).2.2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart) ((cliQuery (S := S) (ℓ := ℓ) .dl e).eval ρ) :=
  allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2)))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    ⟨by rw [encode_sm_dl_len (S := S) (St := GhostState Bytes) (ℓ := ℓ)]; omega, trivial, hIdxLt⟩

private theorem allQueriesP_hop1Keygen_dl_wrapPreKey {S : Setup} {ℓ n qStart : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ).dom .dl))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (hIdx : (e.eval ρ).1 = idx)
    (hIdxLen : (BitCodec.encode idx).length ≤ n) (hc' : (e.eval ρ).2.2.length ≤ 2 * ℓ + 2688) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart) ((cliQuery (S := S) (ℓ := ℓ) .dl e).eval ρ) :=
  allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2)))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    ⟨by rw [encode_sm_dl_len (S := S) (St := GhostState Bytes) (ℓ := ℓ)]; omega, trivial, hIdxLt⟩

private theorem allQueriesP_hop1Keygen_ij {S : Setup} {ℓ n qStart : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ).dom .ij))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes) (hIdx : (e.eval ρ).1 = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n)
    (hc' : (e.eval ρ).2.2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart) ((cliQuery (S := S) (ℓ := ℓ) .ij e).eval ρ) :=
  allQueriesP_comp_query (q := .inr (idx, .inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    ⟨by rw [encode_sm_ij_len (S := S) (St := GhostState Bytes) (ℓ := ℓ)]; omega, trivial, hIdxLt⟩

private theorem splitWhisperWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32)}
    {ρ : Env Γ} {body : Bytes}
    (h : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .splitWhisperWire e).eval ρ = some body) :
    body.length ≤ (e.eval ρ).length := splitWhisperWire_length_le (e.eval ρ) body h

private theorem parsePreKeyWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32)}
    {ρ : Env Γ} {out : _}
    (h : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .parsePreKeyWire e).eval ρ = some out) :
    out.2.2.length ≤ (e.eval ρ).length := (parsePreKeyWire_out_props (e.eval ρ) out h).2

private theorem partneredInnerBytes_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes)}
    {ρ : Env Γ} {inner' : Bytes}
    (h : (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .partneredInnerBytes e).eval ρ = some inner') :
    inner'.length ≤ (e.eval ρ).2.2.2.length := partneredInnerBytes_length_le (e.eval ρ) inner' h

private theorem cliAdapterDlArmKeygen_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (p : Party)
    (c : Bytes) (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseDl : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT).eval
        (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c)) (.cons (.inr (.inl (partyToBool p, c)))
          (.cons (idx, .inr (.inr (.inl (partyToBool p, c)))) (.cons s (.cons qVal .nil))))))) := by
  have hIdxLen : (BitCodec.encode idx).length ≤ n := by omega
  unfold cliAdapterDlArmKeygen
  refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_)
  · e2e_allq_walk
    all_goals
      first
      | refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
          (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ])
            hBaseIj ?_)
          (fun _ => allQueriesP_comp_ret _ _)
      | (refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_dl_wrapPreKey _ _ idx hIdxLt
          (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]) hIdxLen ?_)
          (fun _ => allQueriesP_comp_ret _ _)
         dsimp only [Expr.eval, Expr.rename, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
           adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, env_get_zero, env_get_succ]
         exact wrapPreKeyWire_length_le (ℓ := ℓ) (_, (_, _)))
      | refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_dl _ _ idx hIdxLt c
          (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ])
            hBaseDl ?_)
          (fun _ => allQueriesP_comp_ret _ _)
    all_goals
      try (have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
           dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at hsw)
      try (have hpp := parsePreKeyWire_expr_len_le (by with_reducible assumption)
           dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hpp)
      dsimp only [Expr.eval, Expr.rename, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, env_get_zero, env_get_succ]
      first | omega | exact (wrapWhisperWire_length_le _).trans (by omega)
  · e2e_allq_walk
    all_goals
      refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_dl _ _ idx hIdxLt c
        (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ])
          hBaseDl ?_)
        (fun _ => allQueriesP_comp_ret _ _)
    all_goals
      try (have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
           dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ] at hsw)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
      omega

private theorem cliAdapterIjArmKeygen_hop1TgtOK_B {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart)
    (c : Bytes) (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).eval
        (.cons (partyToBool .B, c) (.cons (.inl (partyToBool .B, c)) (.cons (.inr (.inl (partyToBool .B, c)))
          (.cons (.inr (.inr (.inl (partyToBool .B, c)))) (.cons (idx, .inr (.inr (.inr (.inl (partyToBool .B, c)))))
            (.cons s (.cons qVal .nil)))))))) := by
  unfold cliAdapterIjArmKeygen
  refine allQueriesP_comp_ite (fun _ => ?_) (fun hF => by dsimp only [Expr.eval, Expr.v0, env_get_zero] at hF; cases hF)
  refine allQueriesP_comp_caseOpt ?_ (fun _ hSW => ?_)
  · e2e_allq_walk
    all_goals
      refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
        (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ]) hBaseIj ?_)
        (fun _ => allQueriesP_comp_ret _ _)
    all_goals
      try (have hpi := partneredInnerBytes_expr_len_le (by with_reducible assumption)
           dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ] at hpi)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, env_get_zero, env_get_succ]
      first | omega | exact (wrapWhisperWire_length_le _).trans (by omega)
  · have hsw := splitWhisperWire_expr_len_le hSW
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsw
    e2e_allq_walk
    all_goals
      refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
        (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ]) hBaseIj ?_)
        (fun _ => allQueriesP_comp_ret _ _)
    all_goals
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, env_get_zero, env_get_succ]
      first | omega | exact (wrapWhisperWire_length_le _).trans (by omega)

private theorem cliAdapterIjArmKeygen_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (p : Party)
    (c : Bytes) (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).eval
        (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c)) (.cons (.inr (.inl (partyToBool p, c)))
          (.cons (.inr (.inr (.inl (partyToBool p, c)))) (.cons (idx, .inr (.inr (.inr (.inl (partyToBool p, c)))))
            (.cons s (.cons qVal .nil)))))))) := by
  cases p
  · unfold cliAdapterIjArmKeygen
    refine allQueriesP_comp_ite (fun hT => by dsimp only [Expr.eval, Expr.v0, env_get_zero] at hT; cases hT) (fun _ =>
      ?_)
    e2e_allq_walk
    all_goals
      refine allQueriesP_comp_bind (allQueriesP_hop1Keygen_ij _ _ idx hIdxLt c
        (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ]) hBaseIj ?_)
        (fun _ => allQueriesP_comp_ret _ _)
    all_goals
      have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
      dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsw
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, env_get_zero, env_get_succ]
      first | omega | exact (wrapWhisperWire_length_le _).trans (by omega)
  · exact cliAdapterIjArmKeygen_hop1TgtOK_B s idx hIdxLt c qVal hBaseIj

set_option linter.unusedSimpArgs false in
private theorem cliAdapterHop1KeygenHandle_allQueriesP {S : Setup} {ℓ n : ℕ} (b : QueryBudget)
    (qStart : ℕ) (s : (cliAdapterKeygenStateTy S ℓ).denote) (t : (BhCliG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart)
      ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
        (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))) := by
  unfold cliAdapterHop1KeygenHandle
  rcases t with (kq | cq) | ⟨idx, (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
  · have hkq : (BitCodec.encode kq).length ≤ n := by
      change (false :: false :: BitCodec.encode kq).length ≤ n at ht
      simp only [List.length_cons] at ht
      omega
    refine allQueriesP_comp_caseSum_inl (x := .inl (CryptoVerification.E2E.Costed.keyIndQenc kq)) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
    refine allQueriesP_comp_caseSum_inl (x := CryptoVerification.E2E.Costed.keyIndQenc kq) rfl ?_
    refine allQueriesP_comp_ite
      (fun _ => allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inl kq))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Env.get,
              Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc])
        ⟨by omega, hkq, trivial⟩) (fun _ => allQueriesP_comp_ret _ _))
      (fun _ => allQueriesP_comp_ite (fun _ => allQueriesP_comp_ret _ _) fun _ =>
        allQueriesP_comp_caseSum (fun u hEqU => ?_) (fun rest hEqR => ?_))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqU
      refine allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inl kq))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, env_get_zero, env_get_succ]; rw [← hEqU]
            exact congrArg (fun x => Sum.inr (Sum.inl (Sum.inl x)))
              (Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc kq))
        ⟨by omega, hkq, trivial⟩) fun _ => allQueriesP_comp_caseSum (fun _ _ => allQueriesP_comp_ret _ _)
          (fun _ _ => allQueriesP_comp_caseSum
            (fun _ _ => allQueriesP_comp_bind allQueriesP_comp_sample_e2e (fun _ => allQueriesP_comp_ret _ _))
            (fun _ _ => allQueriesP_comp_ret _ _))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqR
      have hDownLen := encode_translateKeyIndQDownPure_len kq
      have hDownOutLen : (BitCodec.encode (Sum.inl (Sum.inl (translateKeyIndQDownPure kq)) : (BhG S ℓ).Domain)).length =
          (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhCliG S ℓ).Domain)).length := by
        change (false :: false :: BitCodec.encode (translateKeyIndQDownPure kq)).length =
          (false :: false :: BitCodec.encode kq).length
        simp only [List.length_cons, hDownLen]
      refine allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inl (translateKeyIndQDownPure kq)))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface]
            rw [eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
              (.inr .v0) _ kq (by simp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; exact hEqR.symm)])
        ⟨by omega, by omega, trivial⟩) (fun _ => allQueriesP_comp_ret _ _)
  · cases cq with | startDR sid =>
    refine allQueriesP_comp_caseSum_inl (x := .inr (CryptoVerification.E2E.Costed.sidV sid)) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
    refine allQueriesP_comp_caseSum_inr (y := CryptoVerification.E2E.Costed.sidV sid) rfl ?_
    refine allQueriesP_comp_bind (allQueriesP_comp_query (q := .inl (.inr (.startDR sid)))
      (by simp only [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
        Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart, Expr.eval, Expr.v0, Env.get,
        Computational.Proofs.E2E.Dsl.TablesHonest.sidOfV_sidV])
      ⟨by omega, trivial, trivial⟩) fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) (fun _ _ => allQueriesP_comp_ret _ _)
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inl (partyToBool p, m, r))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inl rfl ?_
    unfold cliAdapterTrArmKeygen cliQuery
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ =>
      allQueriesP_comp_bind (allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inl (.inl (p, m, r))))))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ]; cases p <;> rfl)
        ⟨by omega, trivial, hIdxLt⟩) fun _ =>
          allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) (fun _ _ => allQueriesP_comp_ret _ _)
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inl (partyToBool p, m0, m1, r)))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inl rfl ?_)
    unfold cliAdapterChArmKeygen cliQuery
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ =>
      allQueriesP_comp_bind (allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inl (.inr (p, m0, m1, r))))))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v3, env_get_zero, env_get_succ]; cases p <;> rfl)
        ⟨by omega, trivial, hIdxLt⟩) fun _ =>
          allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) (fun _ _ => allQueriesP_comp_ret _ _)
  · have hdl_in := encode_sm_dl_len (S := S) (St := BinState) (ℓ := ℓ) idx p c
    refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inl (partyToBool p, c))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inl rfl ?_))
    exact cliAdapterDlArmKeygen_hop1TgtOK s idx (of_decide_eq_true hLt) p c _ (by omega) (by omega)
  · have hij_in := encode_sm_ij_len (S := S) (St := BinState) (ℓ := ℓ) idx p c
    refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inr (.inl (partyToBool p, c)))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl
      (allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inl rfl ?_)))
    exact cliAdapterIjArmKeygen_hop1TgtOK s idx (of_decide_eq_true hLt) p c _ (by omega)
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inr (.inr (partyToBool p)))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatchKeygen
    refine allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl
      (allQueriesP_comp_caseSum_inr rfl (allQueriesP_comp_caseSum_inr rfl ?_)))
    unfold adapterCrArm
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ =>
      allQueriesP_comp_bind (allQueriesP_comp_query (q := .inr (idx, .inr p))
        (by simp only [e2eAdapterIface, Expr.eval, Expr.v1, Expr.v5, env_get_zero, env_get_succ]; cases p <;> rfl)
        ⟨by omega, trivial, hIdxLt⟩) fun _ =>
          allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) (fun _ _ => allQueriesP_comp_ret _ _)

private theorem cliDslBA_hop1Keygen_tgtOK (S : Setup) (ℓ n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hfit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesP (G := BhG S ℓ) (Hop1KeygenTgtOK S ℓ n qStart) (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  unfold cliDslBA_hop1Keygen
  rw [cliAdapterHop1KeygenAtomic_eval_eq]
  unfold CostedReduction.eval
  dsimp only [cliAdapterHop1KeygenProg, Comp.eval]
  rw [pure_bind]
  exact allQueriesP_bind (allQueriesP_simulateQ_stateT
    (fun u _ => allQueriesP_bind (allQueriesP_query_inl _ u) fun _ => allQueriesP_pure _ _)
    (fun t s ht => allQueriesP_bind (cliAdapterHop1KeygenHandle_allQueriesP b qStart s t ht) fun _ =>
      allQueriesP_pure _ _)
    hfit _) fun _ => allQueriesP_pure _ _

/-- Unconditional query-fit, `.ki` query-fit, and `AllSmIdxLt` for `cliDslBA_hop1Keygen`. -/
theorem cliDslBA_hop1Keygen_allQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hfit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1Keygen S ℓ b qStart A) ∧
      AllKiQueriesFit S (fun q => match q with | .inl (.inl kq) => some kq | _ => none) n
        (cliDslBA_hop1Keygen S ℓ b qStart A) ∧
      AllSmIdxLt S ℓ qStart (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  have hOK := cliDslBA_hop1Keygen_tgtOK S ℓ n b qStart A hfit
  have hIO : n + 18 * ℓ + 25000 ≤ sessionIOBound ℓ qep n := by
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    omega
  refine ⟨allQueriesP_mono (fun _ h => h.1.trans hIO) hOK,
    allQueriesP_mono (fun q h => by rcases q with (kq | _) | _ <;> [exact h.2.1; trivial; trivial]) hOK, ?_⟩
  suffices hSm : AllQueriesP (G := BhG S ℓ) (fun q => match q with | .inr ⟨i, _⟩ => i < qStart | _ => True)
      (cliDslBA_hop1Keygen S ℓ b qStart A) by
    generalize cliDslBA_hop1Keygen S ℓ b qStart A = oa at hSm
    induction oa using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind q _ ih =>
      rcases q with _ | (_ | ⟨i, sq⟩)
      · exact fun v => ih v (hSm v)
      · exact fun v => ih v (hSm.2 v)
      · exact ⟨hSm.1, fun v => ih v (hSm.2 v)⟩
  exact allQueriesP_mono (fun _ h => h.2.2) hOK

/-- `AllGameQueriesFit (sessionIOBound ℓ qep n)` for `cliDslBA_hop1Keygen`. -/
theorem cliDslBA_hop1Keygen_allGameQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllGameQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1Keygen S ℓ b qStart A) :=
  (cliDslBA_hop1Keygen_allQueriesFit S ℓ qep n b qStart A hFitA).1

/-- Bridge from `cliDslBA_hop1Keygen_allQueriesFit` to `Composition.AbstractBridge.AllBhKiQueriesFit`. -/
theorem allBhKiQueriesFit_cliDslBA_hop1Keygen (S : Setup) (ℓ n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllBhKiQueriesFit S ℓ n (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  have hKi := (cliDslBA_hop1Keygen_allQueriesFit S ℓ 0 n b qStart A hFitA).2.1
  generalize cliDslBA_hop1Keygen S ℓ b qStart A = oa at hKi ⊢
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t _ ih =>
    rcases t with _ | ((kq | _) | _)
    · exact fun v => ih v (hKi v)
    · exact ⟨hKi.1, fun v => ih v (hKi.2 v)⟩
    · exact ⟨trivial, fun v => ih v (hKi.2 v)⟩
    · exact ⟨trivial, fun v => ih v (hKi.2 v)⟩

end QueryFitKeygen

/-! ## §2. `e2e`-Level `WireQDom` & Response Bit-Length Bounds for `cliAdapterHop1KeygenProg` -/

section WireQDomAndRespBitsE2E

private theorem hop1KindMatchDomPred_of_bhAdapterToQ {S : Setup} {ℓ w nIO : ℕ} {hw0 : 0 < w}
    {k : Fin 2} (g₀ : _root_.ReductionDsl.E2EAdapterTag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom (.inl (.inr (.inr g₀)))).denote)
    (hk : bhQueryKind (bhAdapterToQ S ℓ X25519Pt g₀ x) = k)
    (hlen : (BitCodec.encode (bhAdapterToQ S ℓ X25519Pt g₀ x)).length ≤ nIO) :
    hop1KindMatchDomPred S ℓ w nIO hw0 k (.inl (.inr (.inr g₀))) x := by
  have heq : BitCodec.encode (⟨.inl (.inr (.inr g₀)), x⟩ :
      (Computational.Proofs.WordRAM.Compile.Interface.wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain) =
      true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt g₀ x) := rfl
  exact ⟨by rw [heq, List.length_cons]; omega, bhAdapterToQ S ℓ X25519Pt g₀ x, hk, heq⟩

private theorem wireQDom_ite_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : b.eval ρ = true → WireQDom I A Q (wireEval c ρ))
    (hd : b.eval ρ = false → WireQDom I A Q (wireEval d ρ)) :
    WireQDom I A Q (wireEval (.ite b c d) ρ) := by
  dsimp only [wireEval]
  cases h : b.eval ρ
  · exact hd h
  · exact hc h

private theorem wireQDom_caseOpt_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ (.opt u)}
    {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hn : e.eval ρ = none → WireQDom I A Q (wireEval n ρ))
    (hs : ∀ x, e.eval ρ = some x → WireQDom I A Q (wireEval s (.cons x ρ))) :
    WireQDom I A Q (wireEval (.caseOpt e n s) ρ) := by
  dsimp only [wireEval]
  cases h : e.eval ρ with | none => exact hn h | some x => exact hs x h

private theorem wireQDom_caseSum_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)}
    {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ}
    (hl : ∀ x, e.eval ρ = .inl x → WireQDom I A Q (wireEval l (.cons x ρ)))
    (hr : ∀ y, e.eval ρ = .inr y → WireQDom I A Q (wireEval r (.cons y ρ))) :
    WireQDom I A Q (wireEval (.caseSum e l r) ρ) := by
  dsimp only [wireEval]
  cases h : e.eval ρ with | inl x => exact hl x h | inr y => exact hr y h

private theorem wireQDom_bind_query_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ}
    (hq : Q g (e.eval ρ)) (hk : ∀ y, A g (e.eval ρ) y → WireQDom I A Q (wireEval k (.cons y ρ))) :
    WireQDom I A Q (wireEval (.bind (.query g e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.query g e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  exact ⟨⟨hq, fun _ _ => trivial⟩, fun y hy => hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy)⟩

private theorem wireQDom_bind_ret_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hk : WireQDom I A Q (wireEval k (.cons (e.eval ρ) ρ))) :
    WireQDom I A Q (wireEval (.bind (.ret e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.ret e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  exact ⟨trivial, fun x hx => by rwa [(mem_gsupp_pure_iff _ _).1 hx]⟩

private theorem wireQDom_bind_sample_of {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ}
    (hk : ∀ x, WireQDom I A Q (wireEval k (.cons x ρ))) :
    WireQDom I A Q (wireEval (.bind (.sample s e) k) ρ) := by
  change WireQDom I A Q ((wireEval (.sample s e) ρ) >>= fun x => wireEval k (.cons x ρ))
  rw [wireQDom_bind_iff]
  have hAux : ∀ {α : Type} (p : ProbComp α), WireQDom I A Q (simulateQ (wireCoins I) p) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind _ _ ih =>
      simp only [simulateQ_bind]
      exact fun r => ih r
  exact ⟨hAux _, fun x _ => hk x⟩

private theorem bhQueryKind_translateKeyIndQDownPure {S : Setup} {ℓ : ℕ} (kq : KeyIndQuery S) :
    bhQueryKind (Sum.inl (Sum.inl (translateKeyIndQDownPure kq)) : (BhGA S ℓ).Domain) =
      bhQueryKind (Sum.inl (Sum.inl kq) : (BhCliGA S ℓ).Domain) := by cases kq <;> rfl

private theorem wireQDom_ijWrap_of {S : Setup} {ℓ w n idxVal : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    {Q : ∀ g : (adapterCompileIfaceR S ℓ w (hwPos hwWin)).Tag,
      ((adapterCompileIfaceR S ℓ w (hwPos hwWin)).dom g).denote → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (idxE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (bVal : Bool)
    (cE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (k : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR)
      ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod .ij :: Γ) t)
    (ρ : Env Γ) (hIdxEq : idxE.eval ρ = idxVal) (hcLen : 9 * (cE.eval ρ).length + 7 ≤ n)
    (hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w (hwPos hwWin) Q .ij (idxVal, (p, c')))
    (hk : ∀ y, e2eAnsPred S ℓ w (hwPos hwWin) A .ij
      ((Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ) y →
      WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q) (wireEval k (.cons y ρ))) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q)
      (wireEval (.bind (.query E2EAdapterTag.ij (.pair idxE (.pair (.bool bVal)
        (adapterPureOp .wrapWhisperWire cE)))) k) ρ) := by
  refine wireQDom_bind_query_of ?_ hk
  have hev : (Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ =
      (idxVal, (bVal, (e2ePureOps ℓ).eval .wrapWhisperWire (cE.eval ρ))) := by
        rw [← hIdxEq]
        rfl
  rw [hev]
  have := wrapWhisperWire_length_le (ℓ := ℓ) (cE.eval ρ)
  exact hIjDom bVal _ (by linarith)

local macro "wq_ijW" hwWin:ident "," hIjDom:ident : tactic =>
  `(tactic| exact wireQDom_ijWrap_of $hwWin _ _ _ _ _ rfl
      (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, env_get_zero, env_get_succ]; linarith)
        $hIjDom (fun _ _ => trivial))

private theorem wireQDom_dlArmKeygen {S : Setup} {ℓ w n : ℕ} (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w (hwPos hwWin)).Tag,
      ((adapterCompileIfaceR S ℓ w (hwPos hwWin)).dom g).denote → Prop)
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (qv isq rest1 rest2 : _)
    (dlP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hc_n : 9 * dlP.2.length + 8 ≤ n)
    (hDlDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w (hwPos hwWin) Q .dl (isq.1, (p, c')))
    (hDlWrapDom : ∀ p c', c'.length ≤ 2 * ℓ + 2688 → e2eQDom S ℓ w (hwPos hwWin) Q .dl (isq.1, (p, c')))
    (hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w (hwPos hwWin) Q .ij (isq.1, (p, c'))) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q)
      (wireEval (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil))))))) := by
  unfold cliAdapterDlArmKeygen
  refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
  · refine wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => ?_
    refine wireQDom_caseOpt_of (fun _ => wireQDom_caseOpt_of (fun _ => ?_) (fun body hSW => ?_)) (fun out hPPK => ?_)
    · wq_ijW hwWin, hIjDom
    · have hb_le := splitWhisperWire_length_le dlP.2 body hSW
      refine wireQDom_caseOpt_of
        (fun _ => wireQDom_ite_of (fun _ => by wq_ijW hwWin, hIjDom)
          (fun _ => wireQDom_bind_query_of (hDlDom true _
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith)) (fun _ _ => trivial)))
        (fun _ _ => wireQDom_bind_query_of (hIjDom true _
          (by dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ]; linarith)) (fun _ _ => trivial))
    · have hin_le := (parsePreKeyWire_out_props dlP.2 out hPPK).2
      refine wireQDom_ite_of (fun _ => by wq_ijW hwWin, hIjDom)
        (fun _ => wireQDom_caseOpt_of (fun _ => by wq_ijW hwWin, hIjDom) fun _ _ =>
          wireQDom_bind_ret_of (wireQDom_bind_ret_of (wireQDom_bind_query_of
            (hDlWrapDom true _ (by
              dsimp only [Expr.eval, Expr.rename, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
                env_get_zero, env_get_succ]
              exact wrapPreKeyWire_length_le (ℓ := ℓ) (_, (_, _)))) (fun _ _ => trivial))))
  · refine wireQDom_caseOpt_of
      (fun _ => wireQDom_ite_of (fun _ => wireQDom_bind_query_of (hDlDom _ _ (by linarith)) (fun _ _ =>
        trivial)) (fun _ => trivial))
      fun body hSW => ?_
    have hb_le := splitWhisperWire_length_le dlP.2 body hSW
    exact wireQDom_ite_of (fun _ => trivial) fun _ =>
      wireQDom_bind_ret_of
        (wireQDom_bind_query_of (hDlDom false _
        (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith)) (fun _ _ => trivial))

private theorem wireQDom_ijArmKeygen {S : Setup} {ℓ w n : ℕ} (hwWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w (hwPos hwWin)).Tag,
      ((adapterCompileIfaceR S ℓ w (hwPos hwWin)).dom g).denote → Prop)
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (qv isq rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hc_n : 9 * ijP.2.length + 7 ≤ n)
    (hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w (hwPos hwWin) Q .ij (isq.1, (p, c'))) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eQDom S ℓ w (hwPos hwWin) Q)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))))) := by
  unfold cliAdapterIjArmKeygen
  refine wireQDom_ite_of (fun _ => ?_) (fun _ => ?_)
  · refine wireQDom_caseOpt_of (fun _ => wireQDom_caseOpt_of (fun _ => by wq_ijW hwWin, hIjDom) fun _ _ =>
      ?_) (fun body hSW => ?_)
    · refine wireQDom_ite_of (fun _ => wireQDom_caseOpt_of (fun _ => trivial) fun inst _ =>
        wireQDom_caseOpt_of (fun _ => trivial) fun _ _ =>
        wireQDom_ite_of (fun _ => by wq_ijW hwWin, hIjDom) fun _ =>
        wireQDom_caseOpt_of (fun _ => by wq_ijW hwWin, hIjDom) fun inner' hPib => ?_)
        (fun _ => by wq_ijW hwWin, hIjDom)
      have hInLe : inner'.length ≤ ijP.2.length :=
        partneredInnerBytes_length_le (ℓ := ℓ) (true, (inst.1.1, (inst.1.2.2.2, ijP.2))) inner' hPib
      exact wireQDom_ite_of (fun _ => by wq_ijW hwWin, hIjDom) fun _ =>
        wireQDom_caseOpt_of
          (fun _ => wireQDom_bind_query_of (hIjDom true _
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith)) (fun _ _ => trivial))
          (fun _ _ => by wq_ijW hwWin, hIjDom)
    · have hb_le := splitWhisperWire_length_le ijP.2 body hSW
      exact wireQDom_ite_of (fun _ => wireQDom_caseOpt_of
        (fun _ => wireQDom_ite_of (fun _ => by wq_ijW hwWin, hIjDom)
          (fun _ => wireQDom_bind_query_of (hIjDom true _
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith)) (fun _ _ => trivial)))
        (fun _ _ => by wq_ijW hwWin, hIjDom)) (fun _ => by wq_ijW hwWin, hIjDom)
  · refine wireQDom_caseOpt_of (fun _ => trivial) fun body hSW => ?_
    have hb_le := splitWhisperWire_length_le ijP.2 body hSW
    exact wireQDom_ite_of (fun _ => wireQDom_caseOpt_of
      (fun _ => wireQDom_ite_of (fun _ => by wq_ijW hwWin, hIjDom)
        (fun _ => wireQDom_bind_ret_of (wireQDom_bind_query_of (hIjDom false _
          (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; linarith)) (fun _ _ => trivial))))
      (fun _ _ => wireQDom_bind_ret_of (by wq_ijW hwWin, hIjDom))) (fun _ => trivial)

private theorem wireQDom_e2e_handle_kindMatch_keygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) {gq : (BhCliGA S ℓ).Domain}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eQDom S ℓ w (hwPos hwWin) (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq)))
      (wireEval (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))) := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  let Q := hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq)
  obtain ⟨hqSub2, hnIOFit, _, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  have h190 : 2 ^ (w - 2) ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) (by have := hwWin.2; omega)
  have h16_nIO : 16 * ℓ + 910 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    linarith
  have h18_nIO : 18 * ℓ + 24581 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    linarith
  have hn391_nIO : n + 391 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    linarith
  generalize hqv_def : (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq) = qv
  change WireQDom _ (e2eAnsPred S ℓ w hw0 A) (e2eQDom S ℓ w hw0 Q)
    (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) (.cons s₀ (.cons qv .nil)))
  unfold cliAdapterHop1KeygenHandle
  refine wireQDom_caseSum_of (fun kc hqv => ?_) (fun isq hisq => ?_)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine wireQDom_caseSum_of (fun kq hkc => ?_) (fun sid hkc => ?_)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkc
      obtain ⟨q_ki, hgq_eq,
        rfl⟩ : ∃ q_ki, gq = .inl (.inl q_ki) ∧ kq = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki := by
        rw [← hqv_def, hkc] at hqv
        rcases gq with (q_ki | _) | _ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hqv
        · exact ⟨q_ki, rfl, Sum.inl.inj (Sum.inl.inj hqv.symm)⟩
        · cases hqv
        · cases hqv
      have hqDom : e2eQDom S ℓ w hw0 Q .ki (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki) :=
        (e2eQDom_ki_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .ki _
          (by rw [hgq_eq]; dsimp only [bhAdapterToQ]; rw [reductionDsl_keyIndQdec_costed_keyIndQenc])
          ((encode_bh_ki_len_le q_ki hgq_eq hlen).trans hn_le_nIO))
      refine wireQDom_ite_of (fun _ => wireQDom_bind_query_of hqDom (fun _ _ => trivial))
        (fun _ => wireQDom_ite_of (fun _ => trivial) fun _ => wireQDom_caseSum_of (fun u hEqU =>
          ?_) (fun rest hEqR => ?_))
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqU
        refine wireQDom_bind_query_of
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; rw [← hEqU]; exact hqDom)
          fun _ _ => wireQDom_caseSum_of (fun _ _ => trivial) fun _ _ =>
            wireQDom_caseSum_of (fun _ _ => wireQDom_bind_sample_of (fun _ => trivial)) (fun _ _ => trivial)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqR
        refine wireQDom_bind_query_of ?_ (fun _ _ => trivial)
        apply (e2eQDom_ki_iff S ℓ w hw0 Q _).2
        have hEv := eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
          (.inr .v0)
            (.cons rest (.cons (CryptoVerification.E2E.Costed.keyIndQenc q_ki) (.cons kc (.cons s₀ (.cons qv .nil)))))
          q_ki (by simp only [Expr.eval, Expr.v0, env_get_zero]; exact hEqR.symm)
        have hBhEq : bhAdapterToQ S ℓ X25519Pt .ki ((translateKeyIndQDownExpr (decT := x25519DecT) (encT :=
          x25519EncT) (.inr .v0)).eval
            (.cons rest (.cons (CryptoVerification.E2E.Costed.keyIndQenc q_ki) (.cons kc (.cons s₀
              (.cons qv .nil)))))) =
            .inl (.inl (translateKeyIndQDownPure q_ki)) := by
          dsimp only [bhAdapterToQ]
          rw [reductionDsl_keyIndQdec_eq_costed, hEv]
        refine hop1KindMatchDomPred_of_bhAdapterToQ .ki _
          (by rw [hBhEq, hgq_eq]; exact bhQueryKind_translateKeyIndQDownPure q_ki) ?_
        rw [hBhEq]
        have hLenDown :
          (BitCodec.encode (Sum.inl (Sum.inl (translateKeyIndQDownPure q_ki)) : (BhGA S ℓ).Domain)).length =
            (BitCodec.encode gq).length := by
          rw [hgq_eq]
          change (false :: false :: BitCodec.encode (translateKeyIndQDownPure q_ki)).length =
            (false :: false :: BitCodec.encode q_ki).length
          simp only [List.length_cons, encode_translateKeyIndQDownPure_len]
        rw [hLenDown]
        exact hlen.trans hn_le_nIO
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkc
      obtain ⟨cq, hgq_eq,
        rfl⟩ : ∃ cq, gq = .inl (.inr cq) ∧ sid = CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq) := by
        rw [← hqv_def, hkc] at hqv
        rcases gq with (_ | cq) | _ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hqv
        · cases hqv
        · exact ⟨cq, rfl, Sum.inr.inj (Sum.inl.inj hqv.symm)⟩
        · cases hqv
      exact wireQDom_bind_query_of ((e2eQDom_ctl_iff S ℓ w hw0 Q _).2
        (hop1KindMatchDomPred_of_bhAdapterToQ .ctl _ (by rw [hgq_eq]; rfl)
          ((encode_bh_ctl_len_le cq hgq_eq hlen).trans hn_le_nIO)))
        fun _ _ => wireQDom_caseOpt_of (fun _ => trivial) fun _ _ =>
          wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hisq
    refine wireQDom_ite_of (fun hlt_b => ?_) (fun _ => trivial)
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hlt_b
    have hi190 : isq.1 < 2 ^ 190 := lt_of_lt_of_le (of_decide_eq_true hlt_b) (hqSub2.trans h190)
    obtain ⟨idx, sq, hgq_eq, hisq_eq⟩ : ∃ idx sq, gq = .inr ⟨idx, sq⟩ ∧
        isq = (min idx (2 ^ (w - 2)), CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq) := by
      rw [← hqv_def] at hisq
      rcases gq with (_ | _) | ⟨idx, sq⟩ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hisq
      · cases hisq
      · cases hisq
      · exact ⟨idx, sq, rfl, Sum.inr.inj hisq.symm⟩
    obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq hgq_eq
    have hDlDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w hw0 Q .dl (isq.1, (p, c')) := fun p c' hc' =>
      (e2eQDom_dl_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .dl _ (by rw [hgq_eq]; rfl)
        ((encode_bh_dl_len_le isq.1 p c' hi190 hc').trans hn391_nIO))
    have hDlWrapDom : ∀ p c', c'.length ≤ 2 * ℓ + 2688 → e2eQDom S ℓ w hw0 Q .dl (isq.1, (p, c')) := fun p c' hc' =>
      (e2eQDom_dl_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .dl _ (by rw [hgq_eq]; rfl)
        ((encode_bh_dl_wrapPreKey_len_le isq.1 p c' hi190 hc').trans h18_nIO))
    have hIjDom : ∀ p c', 9 * c'.length ≤ n + 2 → e2eQDom S ℓ w hw0 Q .ij (isq.1, (p, c')) := fun p c' hc' =>
      (e2eQDom_ij_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .ij _ (by rw [hgq_eq]; rfl)
        ((encode_bh_ij_len_le isq.1 p c' hi190 hc').trans hn391_nIO))
    unfold cliAdapterSmDispatchKeygen
    refine wireQDom_caseSum_of (fun trP _ => ?_) (fun rest1 hsq1 => ?_)
    · unfold cliAdapterTrArmKeygen
      exact wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => wireQDom_bind_query_of
        ((e2eQDom_tr_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .tr _ (by rw [hgq_eq]; rfl)
          ((encode_bh_tr_len_le (S := S) (ℓ := ℓ) (isq.1, trP) hi190).trans (by linarith))))
        fun _ _ => wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq1
      refine wireQDom_caseSum_of (fun chP _ => ?_) (fun rest2 hsq2 => ?_)
      · unfold cliAdapterChArmKeygen
        exact wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => wireQDom_bind_query_of
          ((e2eQDom_ch_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .ch _ (by rw [hgq_eq]; rfl)
            ((encode_bh_ch_len_le (S := S) (ℓ := ℓ) (isq.1, chP) hi190).trans h16_nIO)))
          fun _ _ => wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq2
        refine wireQDom_caseSum_of (fun dlP hsq3 => ?_) (fun rest3 hsq3 => ?_)
        · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq3
          exact wireQDom_dlArmKeygen hwWin A Q s₀ qv isq rest1 rest2 dlP
            (hdl_c dlP.1 dlP.2
              (by rw [show CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = isq.2 from (congrArg Prod.snd hisq_eq).symm, hsq1, hsq2, hsq3])) hDlDom hDlWrapDom hIjDom
        · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq3
          refine wireQDom_caseSum_of (fun ijP hsq4 => ?_) (fun crP _ => ?_)
          · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq4
            exact wireQDom_ijArmKeygen hwWin A Q s₀ qv isq rest1 rest2 rest3 ijP
              (hij_c ijP.1 ijP.2
                (by rw [show CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = isq.2 from (congrArg Prod.snd hisq_eq).symm, hsq1, hsq2, hsq3, hsq4])) hIjDom
          · unfold adapterCrArm
            exact wireQDom_caseOpt_of (fun _ => trivial) fun _ _ => wireQDom_bind_query_of
              ((e2eQDom_cr_iff S ℓ w hw0 Q _).2 (hop1KindMatchDomPred_of_bhAdapterToQ .cr _ (by rw [hgq_eq]; rfl)
                ((encode_bh_cr_len_le (S := S) (ℓ := ℓ) isq.1 crP hi190).trans (by linarith))))
              fun _ _ => wireQDom_caseOpt_of (fun _ => trivial) (fun _ _ => trivial)

private theorem wireQDom_e2e_handle_keygen (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) {gq : (BhCliGA S ℓ).Domain}
    (hlen : (BitCodec.encode gq).length ≤ n) :
    WireQDom _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (e2eQDom S ℓ w (hwPos hwWin) (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin)))
      (wireEval (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil))) :=
  wireQDom_mono _ (fun g x h => by
      dsimp only [e2eQDom, hop1KindMatchDomPred, hop1DomPred] at h ⊢
      rcases h with ⟨hLen, bq, _, hEnc⟩; exact ⟨hLen, bq, hEnc⟩)
    (wireQDom_e2e_handle_kindMatch_keygen S ℓ qep b qStart qDR w n hwWin hℓ hWC A s₀ hlen)

private theorem clampScalar25519Expr_length_le {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)) (ρ : Env Γ) :
    ((clampScalar25519Expr e).eval ρ).length ≤ (e.eval ρ).length := by
  let sk : List UInt8 := e.eval ρ
  let bs : Bytes := ofU8 sk
  let ρ₂ := Env.cons (t := CryptoVerification.E2E.Costed.B 32) bs (Env.cons (t :=
    CryptoVerification.E2E.Costed.PB 32) sk ρ)
  unfold clampScalar25519Expr
  change (if decide (bs.length = 32) = true then
    toU8 ((natToByte1Expr _).eval ρ₂ ++ ((bs.drop 1).take 30) ++ (natToByte1Expr _).eval ρ₂) else sk).length ≤ sk.length
  by_cases h : bs.length = 32
  · have h32 : sk.length = 32 := by simpa [bs, ofU8] using h
    simp only [h, decide_true, ↓reduceIte, toU8, List.length_map]
    rw [List.length_append, List.length_append]
    have h2 := List.length_take_le 30 (bs.drop 1)
    have h3 : ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr (decT := decT) (encT :=
      encT) .v0 0)))).eval ρ₂).length ≤ 1 := List.length_take_le _ _
    have h4 : ((natToByte1Expr (Expr.add (.modK 64 (byteAt32ToNatExpr (decT := decT) (encT :=
      encT) .v0 31)) (.nat 64))).eval ρ₂).length ≤ 1 := List.length_take_le _ _
    omega
  · simp [h]

private theorem encode_shiftBundleUpExpr_len {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ) :
    (BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ := ℓ) ((shiftBundleUpExpr e).eval ρ))).length =
    (BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ := ℓ) (e.eval ρ))).length := by
  unfold shiftBundleUpExpr
  rcases h : e.eval ρ with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]
  rw [h]
  cases opkB? with
  | none =>
    change (BitCodec.encode ikB ++ BitCodec.encode _ ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
      BitCodec.encode (none : Option (UInt32 × SignalPqxdh.Bytes)) ++ BitCodec.encode _ ++ BitCodec.encode pqspkB ++
        BitCodec.encode pqspkSig).length =
      (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
      BitCodec.encode (none : Option (UInt32 × SignalPqxdh.Bytes)) ++ BitCodec.encode pqspkId ++
        BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length
    simp only [List.length_append, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len pqspkId]
  | some p =>
    change (BitCodec.encode ikB ++ BitCodec.encode _ ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
      (true :: (BitCodec.encode _ ++ BitCodec.encode p.2)) ++ BitCodec.encode _ ++ BitCodec.encode pqspkB ++
        BitCodec.encode pqspkSig).length =
      (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
      (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)) ++ BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++
        BitCodec.encode pqspkSig).length
    simp only [List.length_append, List.length_cons, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len p.1, encode_uint32_len pqspkId]

private theorem encode_shiftHdrUpExpr_len {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.hdrT) (ρ : Env Γ) :
    (BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) ((shiftHdrUpExpr e).eval ρ))).length =
    (BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) (e.eval ρ))).length := by
  unfold shiftHdrUpExpr
  rcases h : e.eval ρ with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]
  rw [h]
  cases opkId? with
  | none =>
    change (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode _ ++
      BitCodec.encode (none : Option UInt32) ++ BitCodec.encode _ ++ BitCodec.encode kemCt).length =
      (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
      BitCodec.encode (none : Option UInt32) ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt).length
    simp only [List.length_append, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len pqspkId]
  | some id =>
    change (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode _ ++
      (true :: BitCodec.encode _) ++ BitCodec.encode _ ++ BitCodec.encode kemCt).length =
      (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
      (true :: BitCodec.encode id) ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt).length
    simp only [List.length_append, List.length_cons, encode_uint32_len]
    rw [encode_uint32_len spkId, encode_uint32_len id, encode_uint32_len pqspkId]

private theorem encode_translateKeyIndRUpExpr_len_le {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT) (ρ : Env Γ) :
    (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) ((translateKeyIndRUpExpr e).eval ρ))).length ≤
    (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ))).length := by
  unfold translateKeyIndRUpExpr
  dsimp only [Expr.eval]
  rcases h : e.eval ρ with ⟨⟩ | ⟨_, _⟩ | _ | ⟨a, b⟩ | bnd | hdr | ⟨k, hdr⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | sk
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
      _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode ((clampScalar25519Expr (.fst .v0)).eval (.cons (a, b) _)) ++
      BitCodec.encode ((clampScalar25519Expr (.snd .v0)).eval (.cons (a, b) _))).length ≤
      (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      encode_listUInt8_length, encode_listUInt8_length, encode_listUInt8_length a, encode_listUInt8_length b]
    exact Nat.add_le_add
      (Nat.add_le_add le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (clampScalar25519Expr_length_le
      (.fst .v0) _)) 1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (clampScalar25519Expr_length_le (.snd .v0) _)) 1)
  · dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
      _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ :=
      ℓ) ((shiftBundleUpExpr .v0).eval (.cons bnd _)))).length ≤
      (BitCodec.encode (4 : ℕ) ++ BitCodec.encode (CryptoVerification.E2E.Costed.bundleOfV (ℓ := ℓ) bnd)).length
    rw [List.length_append, List.length_append, encode_shiftBundleUpExpr_len]
    exact le_rfl
  · dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
      _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ :=
      ℓ) ((shiftHdrUpExpr .v0).eval (.cons hdr _)))).length ≤
      (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) hdr)).length
    rw [List.length_append, List.length_append, encode_shiftHdrUpExpr_len]
    exact le_rfl
  · dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
      _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode (CryptoVerification.E2E.Costed.drKeyOfV k) ++
      BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) ((shiftHdrUpExpr (.snd .v0)).eval (.cons (k,
        hdr) _)))).length ≤
      (BitCodec.encode (6 : ℕ) ++ BitCodec.encode (CryptoVerification.E2E.Costed.drKeyOfV k) ++
      BitCodec.encode (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) hdr)).length
    rw [List.length_append, List.length_append, List.length_append, List.length_append, encode_shiftHdrUpExpr_len]
    exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · dsimp only [Expr.eval, Expr.v0, env_get_zero, CryptoVerification.E2E.Costed.keyIndRdec,
      _root_.ReductionDsl.keyIndRdec]
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode ((clampScalar25519Expr .v0).eval (.cons sk _))).length ≤
      (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length
    rw [List.length_append, List.length_append, encode_listUInt8_length, encode_listUInt8_length sk]
    exact Nat.add_le_add le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (clampScalar25519Expr_length_le .v0 _)) 1)

private def cliHop1KeygenTightRespBound (S : Setup) (ℓ : ℕ) : (BhCliGA S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 512
  | .inr ⟨_, .inl (.inl (.inl _))⟩ => 18 * ℓ + 2 ^ 15
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ => 8 * ℓ + 1024
  | .inr ⟨_, .inr _⟩ => 18 * ℓ + 2 ^ 26 + 2 ^ 23

private theorem cliHop1KeygenTightRespBound_le_uniform (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    cliHop1KeygenTightRespBound S ℓ gq ≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23 := by
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> dsimp only [cliHop1KeygenTightRespBound] <;> omega

private theorem cliHop1KeygenTightRespBound_le_cliGameAnsBudget (S : Setup) (ℓ qep : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    cliHop1KeygenTightRespBound S ℓ gq ≤ cliGameAnsBudget S ℓ qep gq := by
  rcases gq with (_ |
    _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> dsimp only [cliHop1KeygenTightRespBound, cliGameAnsBudget] <;> omega

private theorem wrapWhisperWire_length_le_tight {ℓ : ℕ} (ct : Bytes) :
    ((e2ePureOps ℓ).eval .wrapWhisperWire ct).length ≤ 2 * ℓ + 832 := by
  dsimp only [e2ePureOps, E2EPureOp.eval]
  split_ifs
  · simp
  · exact (List.length_take_le _ _).trans (by omega)

private theorem smRdec_none_bits_le {S : Setup} {ℓ : ℕ} (idx : ℕ)
    (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq (.inr (none, (none, none))))).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  rcases sq with (((_ | _) | _) | _) | _ <;>
    (change ([false] : List Bool).length ≤ cliHop1KeygenTightRespBound S ℓ _;
     dsimp only [cliHop1KeygenTightRespBound]; rw [List.length_singleton]; omega)

private theorem wire_some_bits_le {S : Setup} {ℓ : ℕ} (idx : ℕ)
    (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : (∃ x, sq = .inl (.inl (.inl (.inl x)))) ∨ (∃ x, sq = .inl (.inl (.inl (.inr x)))))
    (b1 b2 : Bool) (ct : Bytes) (regA : CryptoVerification.E2E.Costed.U32.denote)
    (hdr : (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ)).denote) :
    let wire := if b1 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else if b2 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else (e2ePureOps ℓ).eval .wrapPreKeyWire (regA, (hdr, ct))
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq (.inr (some wire, (none, none))))).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  have hw_bits : ∀ w : Bytes, w.length ≤ 2 * ℓ + 2688 → (BitCodec.encode (some w)).length ≤ 18 * ℓ + 2 ^ 15 :=
    fun w hw => by
    change (true :: BitCodec.encode w).length ≤ _
    rw [List.length_cons, encode_bytes_length]
    omega
  have hL : (if b1 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else if b2 = true then (e2ePureOps ℓ).eval .wrapWhisperWire ct
      else (e2ePureOps ℓ).eval .wrapPreKeyWire (regA, (hdr, ct))).length ≤ 2 * ℓ + 2688 := by
    cases b1 <;> cases b2
    · exact wrapPreKeyWire_length_le (ℓ := ℓ) (regA, (hdr, ct))
    all_goals exact (wrapWhisperWire_length_le_tight (ℓ := ℓ) ct).trans (by omega)
  rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hw_bits _ hL

private theorem rr_bits_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w) (idx : ℕ)
    (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : (∃ x, sq = .inl (.inl (.inr x))) ∨ (∃ x, sq = .inl (.inr x)))
    (rr : Option (CryptoVerification.E2E.Costed.recvResultT (ℓ := ℓ)).denote)
    (hrr : rrFitsW w (rr.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) :
    let gq : (BhCliGA S ℓ).Domain := Sum.inr ⟨idx, sq⟩
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq (.inr (none, (rr, none))))).length ≤
      cliHop1KeygenTightRespBound S ℓ gq := by
  have hNat386 : ∀ {k : ℕ}, Fits w k → (BitCodec.encode k).length ≤ 386 := fun {k} hk => by
    have := natToBits_len_le_of_lt_pow_local 192 k (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.2))
    have := encode_nat_len_formula k
    omega
  have hle : (BitCodec.encode (rr.map (CryptoVerification.E2E.Costed.recvResultDec (ℓ := ℓ)))).length ≤ 8 * ℓ +
    1024 := by
    cases rr with
    | none =>
      change ([false] : List Bool).length ≤ _
      rw [List.length_singleton]
      omega
    | some r =>
      rcases r with ⟨⟩ | ⟨t, i, m?⟩
      · change (true :: [false]).length ≤ _
        simp only [List.length_cons, List.length_nil]
        omega
      · dsimp only [rrFitsW, Option.map, _root_.ReductionDsl.recvResultDec] at hrr
        have htL := hNat386 hrr.1
        have hiL := hNat386 hrr.2
        have hmL : (BitCodec.encode m?).length ≤ 8 * ℓ + 1 := by
          cases m? with
          | none =>
            change ([false] : List Bool).length ≤ _
            rw [List.length_singleton]
            omega
          | some m =>
            change (true :: BitCodec.encode m).length ≤ _
            rw [List.length_cons, encode_plain_length ℓ m]
        change (true :: true :: (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?))).length ≤ _
        simp only [List.length_cons, List.length_append]
        omega
  rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hle

section WireEvalIrred
attribute [local irreducible] wireEval gsupp

local macro "rb_none" hy:ident "," hNone:ident : tactic =>
  `(tactic| (rw [eq_of_mem_gsupp_wireEval_ret $hy]; exact $hNone))
local macro "rb_qnone" hy:ident "," hNone:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _h⟩ := mem_gsupp_wireEval_bind_query $hy; rw [eq_of_mem_gsupp_wireEval_ret _h]; exact $hNone))

private theorem resp_bits_dlArmKeygen {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hDl : ∀ x y, A (.inl (.inr (.inr .dl))) x y → rrFitsW w (y.map (_root_.ReductionDsl.recvResultDec (ℓ :=
      ℓ) (Pt := X25519Pt))))
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (qv isq rest1 rest2 dlP : _)
    (idx : ℕ) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : ∃ x, sq = .inl (.inl (.inr x)))
    {y : (Ty.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))))) :
    (@BitCodec.encode ((BhCliGA S ℓ).Range (Sum.inr ⟨idx, sq⟩))
      (_root_.MainSecurity.OracleRangeCodec.codec (Sum.inr ⟨idx, sq⟩ : (BhCliGA S ℓ).Domain))
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec (Sum.inr ⟨idx, sq⟩) y.1)).length ≤
      cliHop1KeygenTightRespBound S ℓ (Sum.inr ⟨idx, sq⟩) := by
  let hw0 := hwPos hwWin
  have hNone := smRdec_none_bits_le (S := S) (ℓ := ℓ) idx sq
  have hRR : ∀ x rr, e2eAnsPred S ℓ w hw0 A .dl x rr →
      (@BitCodec.encode ((BhCliGA S ℓ).Range (Sum.inr ⟨idx, sq⟩)) (_root_.MainSecurity.OracleRangeCodec.codec _)
        ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec _ (.inr (none, (rr,
          none))))).length ≤ cliHop1KeygenTightRespBound S ℓ _ :=
    fun x rr hrr => rr_bits_le hwWin idx sq (Or.inl hsq) rr (hDl _ rr ((e2eAnsPred_dl_iff S ℓ w hw0 A x rr).1 hrr))
  unfold cliAdapterDlArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy1⟩ | ⟨_, hy1⟩
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rb_none hy2, hNone
    · rcases mem_gsupp_wireEval_caseOpt hy2 with ⟨_, hy3⟩ | ⟨_, _, hy3⟩
      · rb_none hy3, hNone
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩
          · rb_qnone hy5, hNone
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · rcases mem_gsupp_wireEval_ite hy6 with ⟨_, hy7⟩ | ⟨_, hy7⟩
              · rb_qnone hy7, hNone
              · obtain ⟨rr, hrr, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rw [eq_of_mem_gsupp_wireEval_ret hy8]
                exact hRR _ rr hrr
            · rb_qnone hy6, hNone
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩
          · rb_qnone hy5, hNone
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · rb_qnone hy6, hNone
            · obtain ⟨rr, hrr,
                hy8⟩ := mem_gsupp_wireEval_bind_query (mem_gsupp_wireEval_bind_ret (mem_gsupp_wireEval_bind_ret hy6))
              rw [eq_of_mem_gsupp_wireEval_ret hy8]
              exact hRR _ rr hrr
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · obtain ⟨rr, hrr, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]
        exact hRR _ rr hrr
      · rb_none hy3, hNone
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rb_none hy3, hNone
      · obtain ⟨rr, hrr, hy5⟩ := mem_gsupp_wireEval_bind_query (mem_gsupp_wireEval_bind_ret hy3)
        rw [eq_of_mem_gsupp_wireEval_ret hy5]
        exact hRR _ rr hrr

private theorem resp_bits_ijArmKeygen {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hIj : ∀ x y, A (.inl (.inr (.inr .ij))) x y → rrFitsW w (y.map (_root_.ReductionDsl.recvResultDec (ℓ :=
      ℓ) (Pt := X25519Pt))))
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (qv isq rest1 rest2 rest3 ijP : _)
    (idx : ℕ) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hsq : ∃ x, sq = .inl (.inr x))
    {y : (Ty.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
        (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil))))))))) :
    (@BitCodec.encode ((BhCliGA S ℓ).Range (Sum.inr ⟨idx, sq⟩))
      (_root_.MainSecurity.OracleRangeCodec.codec (Sum.inr ⟨idx, sq⟩ : (BhCliGA S ℓ).Domain))
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec (Sum.inr ⟨idx, sq⟩) y.1)).length ≤
      cliHop1KeygenTightRespBound S ℓ (Sum.inr ⟨idx, sq⟩) := by
  let hw0 := hwPos hwWin
  have hNone := smRdec_none_bits_le (S := S) (ℓ := ℓ) idx sq
  have hRR : ∀ x rr, e2eAnsPred S ℓ w hw0 A .ij x rr →
      (@BitCodec.encode ((BhCliGA S ℓ).Range (Sum.inr ⟨idx, sq⟩)) (_root_.MainSecurity.OracleRangeCodec.codec _)
        ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec _ (.inr (none, (rr,
          none))))).length ≤ cliHop1KeygenTightRespBound S ℓ _ :=
    fun x rr hrr => rr_bits_le hwWin idx sq (Or.inr hsq) rr (hIj _ rr ((e2eAnsPred_ij_iff S ℓ w hw0 A x rr).1 hrr))
  unfold cliAdapterIjArmKeygen at hy
  rcases mem_gsupp_wireEval_ite hy with ⟨_, hy1⟩ | ⟨_, hy1⟩
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rcases mem_gsupp_wireEval_caseOpt hy2 with ⟨_, hy3⟩ | ⟨_, _, hy3⟩
      · rb_qnone hy3, hNone
      · rcases mem_gsupp_wireEval_ite hy3 with ⟨_, hy4⟩ | ⟨_, hy4⟩
        · rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩
          · rb_none hy5, hNone
          · rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨_, _, hy6⟩
            · rb_none hy6, hNone
            · rcases mem_gsupp_wireEval_ite hy6 with ⟨_, hy7⟩ | ⟨_, hy7⟩
              · rb_qnone hy7, hNone
              · rcases mem_gsupp_wireEval_caseOpt hy7 with ⟨_, hy8⟩ | ⟨_, _, hy8⟩
                · rb_qnone hy8, hNone
                · rcases mem_gsupp_wireEval_ite hy8 with ⟨_, hy9⟩ | ⟨_, hy9⟩
                  · obtain ⟨rr, hrr, hy10⟩ := mem_gsupp_wireEval_bind_query hy9
                    rw [eq_of_mem_gsupp_wireEval_ret hy10]
                    exact hRR _ rr hrr
                  · rcases mem_gsupp_wireEval_caseOpt hy9 with ⟨_, hy10⟩ | ⟨_, _, hy10⟩ <;>
                      (obtain ⟨rr, hrr, hy11⟩ := mem_gsupp_wireEval_bind_query hy10; rw [eq_of_mem_gsupp_wireEval_ret hy11]; exact hRR _ rr hrr)
        · rb_qnone hy4, hNone
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩ <;>
            (obtain ⟨rr, hrr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5; rw [eq_of_mem_gsupp_wireEval_ret hy6]; exact hRR _ rr hrr)
        · obtain ⟨rr, hrr, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rw [eq_of_mem_gsupp_wireEval_ret hy5]
          exact hRR _ rr hrr
      · rb_qnone hy3, hNone
  · rcases mem_gsupp_wireEval_caseOpt hy1 with ⟨_, hy2⟩ | ⟨_, _, hy2⟩
    · rb_none hy2, hNone
    · rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨_, _, hy4⟩
        · rcases mem_gsupp_wireEval_ite hy4 with ⟨_, hy5⟩ | ⟨_, hy5⟩
          · obtain ⟨rr, hrr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]
            exact hRR _ rr hrr
          · obtain ⟨rr, hrr, hy7⟩ := mem_gsupp_wireEval_bind_query (mem_gsupp_wireEval_bind_ret hy5)
            rw [eq_of_mem_gsupp_wireEval_ret hy7]
            exact hRR _ rr hrr
        · obtain ⟨rr, hrr, hy6⟩ := mem_gsupp_wireEval_bind_query (mem_gsupp_wireEval_bind_ret hy4)
          rw [eq_of_mem_gsupp_wireEval_ret hy6]
          exact hRR _ rr hrr
      · rb_none hy3, hNone

private theorem resp_bits_e2e_handle_keygen (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain)
    {y : (Ty.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)).denote}
    (hy : y ∈ gsupp _ (e2eAnsPred S ℓ w (hwPos hwWin) A)
      (wireEval (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
        (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)))) :
    (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq y.1)).length ≤ cliHop1KeygenTightRespBound S ℓ gq := by
  let hw0 := hwPos hwWin
  obtain ⟨hKi, hCtl, _, _, hDl, hIj, hCr⟩ := hA
  generalize hqv_def : (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq) = qv at hy
  unfold cliAdapterHop1KeygenHandle at hy
  rcases mem_gsupp_wireEval_caseSum hy with ⟨kc, hqv, hy1⟩ | ⟨isq, hisq, hy1⟩
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
    unfold cliAdapterKiOrCtlArmHop1Keygen at hy1
    rcases mem_gsupp_wireEval_caseSum hy1 with ⟨kq, hkc, hy2⟩ | ⟨sid, hkc, hy2⟩
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkc
      obtain ⟨q_ki, rfl⟩ : ∃ q_ki, gq = .inl (.inl q_ki) := by
        rw [← hqv_def, hkc] at hqv
        rcases gq with (q_ki | _) | _ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hqv
        · exact ⟨q_ki, rfl⟩
        · cases hqv
        · cases hqv
      have hNoneKi : (BitCodec.encode (KeyIndResponse.noneResp)).length ≤ 2 ^ 17 := by
        have : (BitCodec.encode (0 : ℕ)).length = 2 := by
          rw [encode_nat_len_formula 0]
          simp [_root_.MainSecurity.natToBits]
        change (BitCodec.encode (0 : ℕ)).length ≤ _
        omega
      have hKeyIndRdecEq : ∀ kr : CryptoVerification.E2E.Costed.keyIndRT.denote,
          CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr =
            _root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr := fun kr => by
        rcases kr with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;> rfl
      rcases mem_gsupp_wireEval_ite hy2 with ⟨_, hy3⟩ | ⟨_, hy3⟩
      · obtain ⟨kr, hkr, hy4⟩ := mem_gsupp_wireEval_bind_query hy3
        rw [eq_of_mem_gsupp_wireEval_ret hy4]
        have := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)
        change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr)).length ≤ _
        rwa [hKeyIndRdecEq]
      · rcases mem_gsupp_wireEval_ite hy3 with ⟨_, hy4⟩ | ⟨_, hy4⟩
        · rb_none hy4, hNoneKi
        · rcases mem_gsupp_wireEval_caseSum hy4 with ⟨u, _, hy5⟩ | ⟨rest, _, hy5⟩
          · obtain ⟨kr, hkr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            have hklen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr)
            rcases mem_gsupp_wireEval_caseSum hy6 with ⟨_, _, hy7⟩ | ⟨r1, hkr1, hy7⟩
            · rb_none hy7, hNoneKi
            · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkr1
              rcases mem_gsupp_wireEval_caseSum hy7 with ⟨p, hr1p, hy8⟩ | ⟨r2, _, hy8⟩
              · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hr1p
                obtain ⟨_, hy9⟩ := mem_gsupp_wireEval_bind_sample hy8
                rw [eq_of_mem_gsupp_wireEval_ret hy9]
                change (BitCodec.encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) (.inr (.inl p)))).length ≤ _
                rw [show (Sum.inr (Sum.inl p) : CryptoVerification.E2E.Costed.keyIndRT.denote) =
                  kr by rw [hkr1, hr1p], hKeyIndRdecEq]
                exact hklen
              · rw [eq_of_mem_gsupp_wireEval_ret hy8]
                exact (encode_translateKeyIndRUpExpr_len_le (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT) .v2
                  (.cons r2 (.cons r1 (.cons kr (.cons u (.cons kq (.cons kc (.cons s₀
                    (.cons qv .nil))))))))).trans hklen
          · obtain ⟨kr, hkr, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rw [eq_of_mem_gsupp_wireEval_ret hy6]
            exact (encode_translateKeyIndRUpExpr_len_le (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT) .v0
              (.cons kr (.cons rest (.cons kq (.cons kc (.cons s₀ (.cons qv .nil))))))).trans
              (hKi _ kr ((e2eAnsPred_ki_iff S ℓ w hw0 A _ kr).1 hkr))
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkc
      obtain ⟨cq, rfl⟩ : ∃ cq, gq = .inl (.inr cq) := by
        rw [← hqv_def, hkc] at hqv
        rcases gq with (_ | cq) | _ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hqv
        · cases hqv
        · exact ⟨cq, rfl⟩
        · cases hqv
      obtain ⟨rCtl, hrCtl, hy3⟩ := mem_gsupp_wireEval_bind_query hy2
      have hclen := hCtl sid rCtl ((e2eAnsPred_ctl_iff S ℓ w hw0 A sid rCtl).1 hrCtl)
      rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨idx0, hrSome, hy4⟩
      · rw [eq_of_mem_gsupp_wireEval_ret hy4]
        change ([false] : List Bool).length ≤ 512
        rw [List.length_singleton]
        decide
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hrSome
        subst hrSome
        rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨_, _, hy5⟩ <;>
          (rw [eq_of_mem_gsupp_wireEval_ret hy5]; have := hwWin.2; change (BitCodec.encode (some idx0)).length ≤ 512; omega)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hisq
    obtain ⟨idx, sq, rfl, hisq_eq⟩ : ∃ idx sq, gq = .inr ⟨idx, sq⟩ ∧
        isq = (min idx (2 ^ (w - 2)), CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq) := by
      rw [← hqv_def] at hisq
      rcases gq with (_ | _) | ⟨idx, sq⟩ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hisq
      · cases hisq
      · cases hisq
      · exact ⟨idx, sq, rfl, Sum.inr.inj hisq.symm⟩
    have hNone := smRdec_none_bits_le (S := S) (ℓ := ℓ) idx sq
    have hsq2 : isq.2 = CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq := congrArg Prod.snd hisq_eq
    rcases mem_gsupp_wireEval_ite hy1 with ⟨_, hy2⟩ | ⟨_, hy2⟩
    · unfold cliAdapterSmDispatchKeygen at hy2
      rcases mem_gsupp_wireEval_caseSum hy2 with ⟨trP, hsq1, hy3⟩ | ⟨rest1, hsq1, hy3⟩
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq1
        rw [hsq2] at hsq1
        have hsq_tr : ∃ x, sq = .inl (.inl (.inl (.inl x))) := by
          rcases sq with (((x | _) | _) |
            _) | _ <;> first | exact ⟨x, rfl⟩ | (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
        unfold cliAdapterTrArmKeygen at hy3
        rcases mem_gsupp_wireEval_caseOpt hy3 with ⟨_, hy4⟩ | ⟨inst, _, hy4⟩
        · rb_none hy4, hNone
        · obtain ⟨_, _, hy5⟩ := mem_gsupp_wireEval_bind_query hy4
          rcases mem_gsupp_wireEval_caseOpt hy5 with ⟨_, hy6⟩ | ⟨ct, _, hy6⟩
          · rb_none hy6, hNone
          · rw [congrArg Prod.fst (eq_of_mem_gsupp_wireEval_ret hy6)]
            exact wire_some_bits_le idx sq (Or.inl hsq_tr) _ _ ct _ _
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq1
        rcases mem_gsupp_wireEval_caseSum hy3 with ⟨chP, hsq2', hy4⟩ | ⟨rest2, hsq2', hy4⟩
        · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq2'
          rw [hsq2, hsq2'] at hsq1
          have hsq_ch : ∃ x, sq = .inl (.inl (.inl (.inr x))) := by
            rcases sq with (((_ | x) | _) |
              _) | _ <;> first | exact ⟨x, rfl⟩ | (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
          unfold cliAdapterChArmKeygen at hy4
          rcases mem_gsupp_wireEval_caseOpt hy4 with ⟨_, hy5⟩ | ⟨inst, _, hy5⟩
          · rb_none hy5, hNone
          · obtain ⟨_, _, hy6⟩ := mem_gsupp_wireEval_bind_query hy5
            rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨ct, _, hy7⟩
            · rb_none hy7, hNone
            · rw [congrArg Prod.fst (eq_of_mem_gsupp_wireEval_ret hy7)]
              exact wire_some_bits_le idx sq (Or.inr hsq_ch) _ _ ct _ _
        · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq2'
          rcases mem_gsupp_wireEval_caseSum hy4 with ⟨dlP, hsq3, hy5⟩ | ⟨rest3, hsq3, hy5⟩
          · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq3
            rw [hsq2, hsq2', hsq3] at hsq1
            have hsq_dl : ∃ x, sq = .inl (.inl (.inr x)) := by
              rcases sq with (((_ | _) | x) |
                _) | _ <;> first | exact ⟨x, rfl⟩ | (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
            exact resp_bits_dlArmKeygen hwWin (fun x y h => (hDl x y h).2) s₀ qv isq rest1 rest2 dlP idx sq hsq_dl hy5
          · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq3
            rcases mem_gsupp_wireEval_caseSum hy5 with ⟨ijP, hsq4, hy6⟩ | ⟨crP, hsq4, hy6⟩
            · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq4
              rw [hsq2, hsq2', hsq3, hsq4] at hsq1
              have hsq_ij : ∃ x, sq = .inl (.inr x) := by
                rcases sq with (((_ | _) | _) |
                  x) | _ <;> first | exact ⟨x, rfl⟩ | (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
              exact resp_bits_ijArmKeygen hwWin (fun x y h =>
                (hIj x y h).2) s₀ qv isq rest1 rest2 rest3 ijP idx sq hsq_ij hy6
            · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq4
              rw [hsq2, hsq2', hsq3, hsq4] at hsq1
              have hsq_cr : ∃ x, sq = .inr x := by
                rcases sq with (((_ | _) | _) |
                  _) | x <;> first | exact ⟨x, rfl⟩ | (dsimp only [CryptoVerification.E2E.Costed.smQenc] at hsq1; cases hsq1)
              obtain ⟨p_cr, rfl⟩ := hsq_cr
              unfold adapterCrArm at hy6
              rcases mem_gsupp_wireEval_caseOpt hy6 with ⟨_, hy7⟩ | ⟨inst, _, hy7⟩
              · rb_none hy7, hNone
              · obtain ⟨gOpt, hgOpt, hy8⟩ := mem_gsupp_wireEval_bind_query hy7
                rcases mem_gsupp_wireEval_caseOpt hy8 with ⟨_, hy9⟩ | ⟨gSt, hgEq, hy9⟩
                · rb_none hy9, hNone
                · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hgEq
                  subst hgEq
                  have hg_bits := hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w hw0 A _ (some gSt)).1 hgOpt)
                  have hs_g : (BitCodec.encode (some gSt)).length = (BitCodec.encode gSt).length + 1 := List.length_cons
                  rw [eq_of_mem_gsupp_wireEval_ret hy9]
                  have hbs := encode_e2eEncodeSessionRecord_length_le (ℓ := ℓ) (Pt := X25519Pt) (inst.1, gSt)
                  change (true :: BitCodec.encode (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) (inst.1,
                    gSt))).length ≤ _
                  rw [List.length_cons]
                  dsimp only [cliHop1KeygenTightRespBound] at hbs ⊢
                  linarith
    · rb_none hy2, hNone

end WireEvalIrred

end WireQDomAndRespBitsE2E

/-! ## §3. `e2e`-Level `exprWork` & `dynX` Step-Budget Bounds for `cliAdapterHop1KeygenProg` -/

section StepBudgetsE2E

private theorem exprCalls_true_local {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls (fun _ _ => True) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ a, ρ => ⟨exprCalls_true_local a ρ, trivial⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_true_local a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => ⟨exprCalls_true_local a ρ, exprCalls_true_local b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_true_local a ρ, exprCalls_true_local b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
    ⟨exprCalls_true_local c ρ, exprCalls_true_local a ρ, exprCalls_true_local b ρ⟩
  | _, _, .caseOpt e n s, ρ =>
    ⟨exprCalls_true_local e ρ, by cases e.eval ρ <;> [exact exprCalls_true_local n ρ; exact exprCalls_true_local s _]⟩
  | _, _, .caseSum e l r, ρ =>
    ⟨exprCalls_true_local e ρ, by cases e.eval ρ <;> [exact exprCalls_true_local l _; exact exprCalls_true_local r _]⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
    ⟨exprCalls_true_local l ρ, fun x _ => exprCalls_true_local q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ => ⟨exprCalls_true_local l ρ, exprCalls_true_local z ρ, by
      have hall : ∀ xs acc0, Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls (fun _ _ => True) f (.cons x (.cons acc ρ))) xs acc0 := by
        intro xs
        induction xs with
        | nil =>
          intro _
          trivial
        | cons x xs ih =>
          intro acc0
          exact ⟨exprCalls_true_local f _, ih _⟩
      exact hall _ _⟩

private theorem hop1Keygen_exactX_le_dynX {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) Γ t)
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm)
      (ρ : Env Γ) :
    exactX A (hop1EMF ℓ w) (concreteExtCodeC (O :=
      atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc) cm ρ ≤
      dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) (fun g x => qc.XQ g x + 6)) cm ρ :=
  exactX_le_dynX_size_on A (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) (hop1EMF_opTableOKSize ℓ w hwWin)
    (fun _ _ => 6) (fun g x => qc.XQ g x + 6) (fun _ _ => True) (fun e ρ' _ => exprCalls_true_local e ρ')
    (fun s' _ e ρ' _ => by
      change (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') + 6 ≤ 6
      rw [show (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') = 0 from by unfold adapterSampCodeR; exact unifSampCodeR_XS _ rfl s' (e.eval ρ')])
    (fun _ _ _ _ _ => le_rfl) cm hU ρ (sitesOK_true A cm ρ)

private def noOps {S₀ : Sig} {O : Ops S₀} : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => noOps a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => noOps a && noOps b
  | _, _, .ite c a b | _, _, .tset c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b =>
      noOps c && (noOps a && noOps b)

private theorem noOps_rename {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)}
    (f : ∀ {τ}, Var Γ₁ τ → Var Γ₂ τ) {t : Ty S₀} (e : Expr O Γ₁ t) (h : noOps e = true) :
    noOps (e.rename f) = true := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => cases h
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih => exact ih f h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    exact Bool.and_eq_true_iff.2 ⟨iha f ha, ihb _ hb⟩
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb
  | caseSum _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb =>
    obtain ⟨hc, hab⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hab
    exact Bool.and_eq_true_iff.2 ⟨ihc f hc, Bool.and_eq_true_iff.2 ⟨iha _ ha, ihb _ hb⟩⟩

private theorem exprOps_false_of_noOps {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      noOps e = true → Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => nomatch h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h
  | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      exprOps_false_of_noOps a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .tget a b, h
  | _, _, .letE a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h =>
      let ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      ⟨exprOps_false_of_noOps a ha, exprOps_false_of_noOps b hb⟩
  | _, _, .ite c a b, h | _, _, .tset c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h | _, _, .foldrB _ c a b, h =>
      let ⟨hc, hab⟩ := Bool.and_eq_true_iff.1 h
      let ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hab
      ⟨exprOps_false_of_noOps c hc, exprOps_false_of_noOps a ha, exprOps_false_of_noOps b hb⟩

private theorem exprWork_eq_zero_of_noOps {S₀ : Sig} {O : Ops S₀}
    (wF : ∀ p, (O.dom p).denote → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) (h : noOps e = true) : exprWork wF e ρ = 0 :=
  Nat.eq_zero_of_le_zero ((exprWork_le_cost_on (cOp := 0) (P := fun _ => False)
    (fun _ hf => False.elim hf) e (exprOps_false_of_noOps e h) ρ).trans_eq (Nat.zero_mul _))

private theorem ew0 {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) (h : noOps e = true) :
    exprWork wF e ρ ≤ 0 := le_of_eq (exprWork_eq_zero_of_noOps wF e ρ h)

private theorem csSup_image_le_of_forall {α : Type} {S₀ : Set α} (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ S₀, f x ≤ B) : sSup (f '' S₀) ≤ B := by
  by_cases hne : (f '' S₀).Nonempty
  · exact csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]
    exact Nat.zero_le B

private theorem dynX_ite_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {B₀ B : ℕ}
    (hb : exprWork W.f b ρ ≤ B₀) (hc : b.eval ρ = true → dynX A W c ρ ≤ B) (hd : b.eval ρ = false → dynX A W d ρ ≤ B) :
    dynX A W (.ite b c d) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add hb ?_
  cases h : b.eval ρ
  · exact hd h
  · exact hc h

private theorem dynX_caseOpt_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ}
    (he : exprWork W.f e ρ ≤ B₀) (hn : e.eval ρ = none → dynX A W n ρ ≤ B)
    (hs : ∀ x, e.eval ρ = some x → dynX A W s (.cons x ρ) ≤ B) :
    dynX A W (.caseOpt e n s) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add he ?_
  cases h : e.eval ρ with | none => exact hn h | some x => exact hs x h

private theorem dynX_caseSum_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t} {ρ : Env Γ} {B₀ B : ℕ}
    (he : exprWork W.f e ρ ≤ B₀) (hl : ∀ x, e.eval ρ = .inl x → dynX A W l (.cons x ρ) ≤ B)
    (hr : ∀ y, e.eval ρ = .inr y → dynX A W r (.cons y ρ) ≤ B) :
    dynX A W (.caseSum e l r) ρ ≤ B₀ + B := by
  dsimp only [dynX]
  refine Nat.add_le_add he ?_
  cases h : e.eval ρ with | inl x => exact hl x h | inr y => exact hr y h

private theorem dynX_bind_query_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {g : I.Tag} {e : Expr O Γ (I.dom g)} {k : Comp O I (I.cod g :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (heq : exprWork W.f e ρ + W.q g (e.eval ρ) ≤ B₁) (hk : ∀ y, A g (e.eval ρ) y → dynX A W k (.cons y ρ) ≤ B₂) :
    dynX A W (.bind (.query g e) k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add heq (csSup_image_le_of_forall _ B₂ fun y hy => hk y (gsupp_query_inr_subset _ g (e.eval ρ) hy))

private theorem dynX_bind_ret_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ u} {k : Comp O I (u :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (he : exprWork W.f e ρ ≤ B₁) (hk : dynX A W k (.cons (e.eval ρ) ρ) ≤ B₂) :
    dynX A W (.bind (.ret e) k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add he (csSup_image_le_of_forall _ B₂ fun x hx => by rwa [(mem_gsupp_pure_iff _ _).1 hx])

private theorem dynX_bind_sample_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (hes : exprWork W.f e ρ + W.s s (e.eval ρ) ≤ B₁) (hk : ∀ x, dynX A W k (.cons x ρ) ≤ B₂) :
    dynX A W (.bind (.sample s e) k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add hes (csSup_image_le_of_forall _ B₂ fun x _ => hk x)

private theorem bhQueryKind_eq_one_iff {S : Setup} {ℓ : ℕ} (gq : (BhCliGA S ℓ).Domain) :
    bhQueryKind gq = 1 → ∃ sec, gq = .inl (.inl (.roQuery sec)) := by
  rcases gq with (q_ki | _) | _ <;> intro h
  · cases q_ki <;> first | exact ⟨_, rfl⟩ | cases h
  · cases h
  · cases h

private theorem exprWork_isRoQueryExpr_zero {S : Setup} {ℓ w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) (he : noOps e = true) : exprWork (e2eOpWeight ℓ w) (isRoQueryExpr e) ρ = 0 :=
  exprWork_eq_zero_of_noOps _ _ _ (by unfold isRoQueryExpr; simp only [noOps, Expr.v0, Bool.and_true]; exact he)

private theorem kind1_budget_arith {w n ℓ qep cH xs k16 k200 : ℕ}
    (hw : w ≤ 192) (hcH : cH ≤ 200) (hxs : xs ≤ 97 * (n + 1) + 60000006)
    (hk16 : k16 = 16384) (hk200 : k200 = 200) :
    (bhQueryTD w n + 5) + (35 * cH + xs) + (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
      k16 * k200 + 380 * (sessionIOBound ℓ qep n + 1) := by
  subst hk16
  subst hk200
  unfold bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack
  linarith

private def isEqOp : E2EPureOp → Bool
  | .bytesEq _ _ | .pbytesEq _ _ => true
  | _ => false

private theorem e2eOpWeight_other_eq (ℓ w : ℕ) (p : E2EPureOp) (hp : isEqOp p = false)
    (x : ((e2ePureOps ℓ).dom p).denote) :
    e2eOpWeight ℓ w (.inl p) x = 1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p x := by
  dsimp only [e2eOpWeight]
  have hc := pureOp_cost_eq ℓ X25519Pt p
  dsimp only [Ops.cost, atomicPureOps, e2ePureOps] at hc
  have hsz : compSz ℓ X25519Pt w (ιPureOp p) (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) =
      (atomicPureOps ℓ X25519Pt).ioW (ιPureOp p)
        (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) := by
    cases p <;> first | rfl | cases hp
  have hio := pureOp_ioW_eq ℓ p x
  dsimp only [e2ePureOps] at hio ⊢
  rw [hc, hsz, hio]

private theorem exprWork_pureOp_eq (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))} (p : E2EPureOp) (hp : isEqOp p = false)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ =
      exprWork (e2eOpWeight ℓ w) e ρ + (1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ)) :=
  congrArg (exprWork (e2eOpWeight ℓ w) e ρ + ·) (e2eOpWeight_other_eq ℓ w p hp (e.eval ρ))

private theorem exprWork_pureOp_noOps_eq (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))} (p : E2EPureOp) (hp : isEqOp p = false)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ)
    (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ =
      1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ) := by
  rw [exprWork_pureOp_eq ℓ w p hp e ρ, exprWork_eq_zero_of_noOps _ e ρ he, Nat.zero_add]

private theorem exprWork_pureOp_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))} (p : E2EPureOp) (hp : isEqOp p = false)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom p)) (ρ : Env Γ) {B₁ B₂ : ℕ}
    (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B₁)
    (hop : 1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p (e.eval ρ) ≤ B₂) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) p e) ρ ≤ B₁ + B₂ := by
  rw [exprWork_pureOp_eq ℓ w p hp e ρ]
  exact Nat.add_le_add he hop

private theorem loopX_le_mul_on {α : Type} (K c : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ c) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K xs f ≤ K * c := by
  unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum := List.sum_le_sum hf
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

private theorem exprWork_letE_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {a : Expr O Γ u} {b : Expr O (u :: Γ) t} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (ha : exprWork wF a ρ ≤ B₁) (hb : exprWork wF b (.cons (a.eval ρ) ρ) ≤ B₂) :
    exprWork wF (.letE a b) ρ ≤ B₁ + B₂ := Nat.add_le_add ha hb

private theorem exprWork_pair_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₁} {b : Expr O Γ t₂} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (ha : exprWork wF a ρ ≤ B₁) (hb : exprWork wF b ρ ≤ B₂) :
    exprWork wF (.pair a b) ρ ≤ B₁ + B₂ := Nat.add_le_add ha hb

private theorem exprWork_some_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} {a : Expr O Γ t} {ρ : Env Γ} {B : ℕ}
    (ha : exprWork wF a ρ ≤ B) : exprWork wF (.some a) ρ ≤ B := ha

private theorem exprWork_inr_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₂} {ρ : Env Γ} {B : ℕ}
    (ha : exprWork wF a ρ ≤ B) : exprWork wF (.inr (t := t₁) a) ρ ≤ B := ha

private theorem exprWork_caseOpt_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u t : Ty S₀} {e : Expr O Γ (.opt u)} {n : Expr O Γ t} {s : Expr O (u :: Γ) t}
    {ρ : Env Γ} {B₀ B : ℕ} (he : exprWork wF e ρ ≤ B₀) (hn : exprWork wF n ρ ≤ B) (hs : ∀ v,
      exprWork wF s (.cons v ρ) ≤ B) :
    exprWork wF (.caseOpt e n s) ρ ≤ B₀ + B := by
  dsimp only [exprWork]
  exact Nat.add_le_add he (by cases e.eval ρ <;> [exact hn; exact hs _])

private theorem exprWork_caseSum_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀} {e : Expr O Γ (.sum u₁ u₂)} {l : Expr O (u₁ :: Γ) t} {r : Expr O (u₂ :: Γ) t}
    {ρ : Env Γ} {B₀ B : ℕ} (he : exprWork wF e ρ ≤ B₀) (hl : ∀ x, exprWork wF l (.cons x ρ) ≤ B) (hr : ∀ y,
      exprWork wF r (.cons y ρ) ≤ B) :
    exprWork wF (.caseSum e l r) ρ ≤ B₀ + B := by
  dsimp only [exprWork]
  exact Nat.add_le_add he (by cases e.eval ρ <;> [exact hl _; exact hr _])

private theorem exprWork_ite_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {B₀ B : ℕ}
    (hc : exprWork wF c ρ ≤ B₀) (ha : exprWork wF a ρ ≤ B) (hb : exprWork wF b ρ ≤ B) :
    exprWork wF (.ite c a b) ρ ≤ B₀ + B := Nat.add_le_add hc (Nat.max_le.2 ⟨ha, hb⟩)

private theorem exprWork_findB_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u : Ty S₀} {K : ℕ} {l : Expr O Γ (.list u)} {q : Expr O (u :: Γ) .bool}
    {ρ : Env Γ} {B₀ c : ℕ} (hl : exprWork wF l ρ ≤ B₀) (hq : ∀ x ∈ (l.eval ρ).take K, exprWork wF q (.cons x ρ) ≤ c) :
    exprWork wF (.findB K l q) ρ ≤ B₀ + K * c := Nat.add_le_add hl (loopX_le_mul_on K c (l.eval ρ) _ hq)

private theorem exprWork_anyB_le {S₀ : Sig} {O : Ops S₀} {wF : ∀ p, (O.dom p).denote → ℕ}
    {Γ : List (Ty S₀)} {u : Ty S₀} {K : ℕ} {l : Expr O Γ (.list u)} {q : Expr O (u :: Γ) .bool}
    {ρ : Env Γ} {B₀ c : ℕ} (hl : exprWork wF l ρ ≤ B₀) (hq : ∀ x ∈ (l.eval ρ).take K, exprWork wF q (.cons x ρ) ≤ c) :
    exprWork wF (.anyB K l q) ρ ≤ B₀ + K * c := Nat.add_le_add hl (loopX_le_mul_on K c (l.eval ρ) _ hq)

private theorem op_work_finEq (ℓ w : ℕ) {m : ℕ} (hm : m ≤ 2 ^ 32) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (CryptoVerification.E2E.Costed.FinT m)
      (CryptoVerification.E2E.Costed.FinT m)))
    (ρ : Env Γ) (ha : noOps a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.finEq m) a) ρ ≤ 10000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w (.finEq m) rfl a ρ ha]
  rcases a.eval ρ with ⟨x, y⟩
  have := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x.isLt (hm.trans (by norm_num)))
  have := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le y.isLt (hm.trans (by norm_num)))
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_finVal (ℓ w : ℕ) {m : ℕ} (hm : m ≤ 2 ^ 32) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.FinT m))
    (ρ : Env Γ) (ha : noOps a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.finVal m) a) ρ ≤ 10000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w (.finVal m) rfl a ρ ha]
  have := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le (a.eval ρ).isLt (hm.trans (by norm_num)))
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_pu32OfNat (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ) {B : ℕ}
    (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) (hv : a.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32OfNat a) ρ ≤ B + 10000 := by
  refine exprWork_pureOp_le ℓ w .pu32OfNat rfl a ρ ha ?_
  have := bits_lt_256_of_lt_two_pow_192 hv
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_u32OfNat (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ) {B : ℕ}
    (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) (hv : a.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .u32OfNat a) ρ ≤ B + 10000 := by
  refine exprWork_pureOp_le ℓ w .u32OfNat rfl a ρ ha ?_
  have := bits_lt_256_of_lt_two_pow_192 hv
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_pu32Eq (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      (.prod CryptoVerification.E2E.Costed.PU32 CryptoVerification.E2E.Costed.PU32))
    (ρ : Env Γ) {B : ℕ} (ha : exprWork (e2eOpWeight ℓ w) a ρ ≤ B) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32Eq a) ρ ≤ B + 10000 :=
  exprWork_pureOp_le ℓ w .pu32Eq rfl a ρ ha (by
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]; omega)

private theorem op_work_pu32ToNat (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.PU32) (ρ : Env Γ)
    (ha : noOps a = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .pu32ToNat a) ρ ≤ 60000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .pu32ToNat rfl a ρ ha]
  have : bits (UInt32.toNat (a.eval ρ)) / 256 = 0 :=
    bits_lt_256_of_lt_two_pow_192 (lt_trans (a.eval ρ).toBitVec.isLt (by norm_num))
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem op_work_pbytesEq (ℓ w : ℕ) (hw64 : 64 ≤ w) (m₁ m₂ : ℕ+) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (CryptoVerification.E2E.Costed.PB m₁)
      (CryptoVerification.E2E.Costed.PB m₂)))
    (ρ : Env Γ) (ha : noOps a = true) (hlen : (a.eval ρ).1.length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.pbytesEq m₁ m₂) a) ρ ≤ 1600 * (m₁ + m₂) + 376000 := by
  change exprWork (e2eOpWeight ℓ w) a ρ + e2eOpWeight ℓ w (.inl (.pbytesEq m₁ m₂)) (a.eval ρ) ≤ _
  rw [exprWork_eq_zero_of_noOps _ a ρ ha, Nat.zero_add]
  have h2 : min (a.eval ρ).1.length (a.eval ρ).2.length / w ≤ 15000 / 64 :=
    (Nat.div_le_div_right ((Nat.min_le_left _ _).trans hlen)).trans (Nat.div_le_div_left hw64 (by norm_num))
  change 1600 * (m₁ + m₂) + 1600 * (min (a.eval ρ).1.length (a.eval ρ).2.length / w + 1) ≤ _
  omega

private theorem op_work_bytesLen (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env Γ) (he : noOps e = true) (hfit : (e.eval ρ).length < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp (.bytesLen 32) e) ρ ≤ 50 * (e.eval ρ).length + 30000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w (.bytesLen 32) rfl e ρ he]
  have hB32 : bits (32 : ℕ+) = 6 := by decide
  have hb := bits_lt_256_of_lt_two_pow_192 hfit
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  rw [hB32, show ((32 : ℕ+) : ℕ) = 32 from rfl]
  omega

private theorem exprWork_shiftPu32UpExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.PU32) (ρ : Env Γ) (hx : noOps x =
      true) :
    exprWork (e2eOpWeight ℓ w) (shiftPu32UpExpr x) ρ ≤ 25000 := by
  unfold shiftPu32UpExpr
  rw [exprWork_pureOp_eq ℓ w .u32ToPu32 rfl, exprWork_pureOp_eq ℓ w .u32Add rfl]
  dsimp only [exprWork]
  rw [exprWork_pureOp_noOps_eq ℓ w .pu32ToU32 rfl _ _ hx, exprWork_pureOp_noOps_eq ℓ w (.u32Lit 1#32) rfl _ _ rfl]
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem exprWork_shiftPu32DownExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.PU32) (ρ : Env Γ) (hx : noOps x =
      true) :
    exprWork (e2eOpWeight ℓ w) (shiftPu32DownExpr x) ρ ≤ 25000 := by
  unfold shiftPu32DownExpr
  rw [exprWork_pureOp_eq ℓ w .u32ToPu32 rfl, exprWork_pureOp_eq ℓ w .u32Sub rfl]
  dsimp only [exprWork]
  rw [exprWork_pureOp_noOps_eq ℓ w .pu32ToU32 rfl _ _ hx, exprWork_pureOp_noOps_eq ℓ w (.u32Lit 1#32) rfl _ _ rfl]
  dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig,
    CryptoVerification.E2E.Costed.E2ESort.io]
  omega

private theorem exprWork_shiftBundleUpExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ)
      (hb : noOps b = true) :
    exprWork (e2eOpWeight ℓ w) (shiftBundleUpExpr b) ρ ≤ 80000 := by
  unfold shiftBundleUpExpr
  refine (exprWork_letE_le (ew0 b ρ hb) (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le
    (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl)
    (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le
      (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (ew0 _ _ rfl) (Nat.zero_le _)
        (fun _ => exprWork_some_le ((exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl) (ew0 _ _ rfl)).trans
          (by omega))))
      (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl) (ew0 _ _ rfl)))))))).trans (by omega)

private theorem exprWork_shiftBundleDownExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ)
      (hb : noOps b = true) :
    exprWork (e2eOpWeight ℓ w) (shiftBundleDownExpr b) ρ ≤ 80000 := by
  unfold shiftBundleDownExpr
  refine (exprWork_letE_le (ew0 b ρ hb) (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le
    (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl)
    (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le
      (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (ew0 _ _ rfl) (Nat.zero_le _)
        (fun _ => exprWork_some_le ((exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl)
          (ew0 _ _ rfl)).trans (by omega))))
      (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl) (ew0 _ _ rfl)))))))).trans (by omega)

private theorem exprWork_shiftHdrUpExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.hdrT) (ρ : Env Γ) (hh : noOps h =
      true) :
    exprWork (e2eOpWeight ℓ w) (shiftHdrUpExpr h) ρ ≤ 80000 := by
  unfold shiftHdrUpExpr
  refine (exprWork_letE_le (ew0 h ρ hh) (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le (ew0 _ _ rfl)
    (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl) (exprWork_pair_le
      (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (ew0 _ _ rfl) (Nat.zero_le _)
        (fun _ => exprWork_some_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl)))
      (exprWork_pair_le (exprWork_shiftPu32UpExpr_le ℓ w _ _ rfl) (ew0 _ _ rfl))))))).trans (by omega)

private theorem exprWork_shiftHdrDownExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (h : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.hdrT) (ρ : Env Γ) (hh : noOps h =
      true) :
    exprWork (e2eOpWeight ℓ w) (shiftHdrDownExpr h) ρ ≤ 80000 := by
  unfold shiftHdrDownExpr
  refine (exprWork_letE_le (ew0 h ρ hh) (exprWork_pair_le (ew0 _ _ rfl) (exprWork_pair_le (ew0 _ _ rfl)
    (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl) (exprWork_pair_le
      (exprWork_caseOpt_le (B₀ := 0) (B := 25000) (ew0 _ _ rfl) (Nat.zero_le _)
        (fun _ => exprWork_some_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl)))
      (exprWork_pair_le (exprWork_shiftPu32DownExpr_le ℓ w _ _ rfl) (ew0 _ _ rfl))))))).trans (by omega)

private theorem exprWork_translateKeyIndQDownExpr_le {S : Setup} (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) (hkq : noOps kq = true) :
    exprWork (e2eOpWeight ℓ w) (translateKeyIndQDownExpr kq) ρ ≤ 80000 := by
  have hcs : ∀ {Γ' : List (Ty (e2eSig ℓ))} {u₁ u₂ t : Ty (e2eSig ℓ)}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (.sum u₁ u₂)}
      {l : Expr _ (u₁ :: Γ') t} {r : Expr _ (u₂ :: Γ') t} {ρ' : Env Γ'},
      noOps e = true → (∀ x, exprWork (e2eOpWeight ℓ w) l (.cons x ρ') ≤ 80000) →
      (∀ y, exprWork (e2eOpWeight ℓ w) r (.cons y ρ') ≤ 80000) →
      exprWork (e2eOpWeight ℓ w) (.caseSum e l r) ρ' ≤ 80000 := fun {_ _ _ _ e _ _ ρ'} he hl hr =>
    (exprWork_caseSum_le (B₀ := 0) (B := 80000) (ew0 e ρ' he) hl hr).trans (by omega)
  unfold translateKeyIndQDownExpr
  refine hcs hkq (fun _ => (ew0 _ _ rfl).trans (Nat.zero_le _)) fun _ =>
    hcs rfl (fun _ => (ew0 _ _ rfl).trans (Nat.zero_le _)) fun _ =>
    hcs rfl (fun _ => (ew0 _ _ rfl).trans (Nat.zero_le _)) fun _ =>
    hcs rfl (fun _ => (ew0 _ _ rfl).trans (Nat.zero_le _)) fun _ =>
    hcs rfl (fun _ => (exprWork_pair_le (B₁ := 0) (B₂ := 80000) (ew0 _ _ rfl) ((exprWork_pair_le (B₁ := 0) (B₂ :=
      80000) (ew0 _ _ rfl) (exprWork_shiftBundleDownExpr_le ℓ w _ _ rfl)).trans (by omega))).trans (by omega)) fun _ =>
    hcs rfl (fun _ => (exprWork_pair_le (B₁ := 0) (B₂ := 80000) (ew0 _ _ rfl) ((exprWork_pair_le (B₁ := 0) (B₂ :=
      80000) (ew0 _ _ rfl) (exprWork_shiftBundleDownExpr_le ℓ w _ _ rfl)).trans (by omega))).trans (by omega)) fun _ =>
    hcs rfl (fun _ => (exprWork_pair_le (B₁ := 0) (B₂ := 80000) (ew0 _ _ rfl) ((exprWork_pair_le (B₁ := 0) (B₂ :=
      80000) (ew0 _ _ rfl) ((exprWork_pair_le (B₁ := 0) (B₂ :=
      80000) (ew0 _ _ rfl) (exprWork_shiftHdrDownExpr_le ℓ w _ _ rfl)).trans (by omega))).trans (by omega))).trans
      (by omega)) fun _ =>
    hcs rfl (fun _ => (exprWork_pair_le (B₁ := 0) (B₂ := 80000) (ew0 _ _ rfl) ((exprWork_pair_le (B₁ := 0) (B₂ :=
      80000) (ew0 _ _ rfl) ((exprWork_pair_le (B₁ := 0) (B₂ :=
      80000) (ew0 _ _ rfl) (exprWork_shiftHdrDownExpr_le ℓ w _ _ rfl)).trans (by omega))).trans (by omega))).trans
      (by omega))
      (fun _ => (ew0 _ _ rfl).trans (Nat.zero_le _))

private theorem eval_byte1ToNatE_lt_256 {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 1)) (ρ : Env Γ) :
    (byte1ToNatE e).eval ρ < 256 := by
  unfold byte1ToNatE
  dsimp only [Expr.eval, Expr.v0, env_get_zero, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, e2ePureOps,
    E2EPureOp.eval]
  split
  · exact Nat.zero_lt_succ 255
  · rename_i x hx
    split at hx
    · exact Option.some.inj hx ▸ ‹CryptoVerification.LibsignalSpqrV1.MsgPreamble›.version.isLt
    · cases hx

private theorem exprWork_byte1ToNatE_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 1))
    (ρ : Env Γ) {B : ℕ} (he : exprWork (e2eOpWeight ℓ w) e ρ ≤ B) (hlen : (e.eval ρ).length ≤ 1) :
    exprWork (e2eOpWeight ℓ w) (byte1ToNatE e) ρ ≤ B + 200000 := by
  have hCatLen : (e.eval ρ ++ [1#8, 0#8]).length ≤ 3 := by
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  unfold byte1ToNatE
  refine (exprWork_caseOpt_le (B₀ := B + 150000) (B := 25000) ?_ (by dsimp only [exprWork]; omega) fun v =>
    ?_).trans (by omega)
  · refine (exprWork_pureOp_le ℓ w .spqrParsePreamble rfl _ ρ (B₁ := B + 110000) (B₂ := 40000)
      ((exprWork_pureOp_le ℓ w (.bytesWiden 3 29) rfl _ ρ (B₁ := B + 40000) (B₂ := 70000)
        ((exprWork_pureOp_le ℓ w (.bytesCat 1 2) rfl _ ρ (B₁ := B + 15000) (B₂ := 25000)
          (Nat.add_le_add he (by rw [exprWork_pureOp_noOps_eq ℓ w (.bytesLit 2 [1#8, 0#8]) rfl .unit ρ rfl]
                                 dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
                                   E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
                                 simp only [PNat.val_ofNat, List.length_cons, List.length_nil]; omega))
          (by change 1600 * (e2ePureOps ℓ).cost (.bytesCat 1 2) + 1600 * (e2ePureOps ℓ).ioW (.bytesCat 1 2) (e.eval ρ, [1#8, 0#8]) ≤ _
              dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
                Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
              rw [List.length_append]; simp only [PNat.val_ofNat, List.length_cons, List.length_nil]; omega)).trans (by omega))
        (by change 1600 * (e2ePureOps ℓ).cost (.bytesWiden 3 29) + 1600 * (e2ePureOps ℓ).ioW (.bytesWiden 3 29) (e.eval ρ ++ [1#8, 0#8]) ≤ _
            dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
              Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
            simp only [PNat.val_ofNat]; omega)).trans (by omega)) ?_).trans (by omega)
    have hcod : ((e2ePureOps ℓ).cod .spqrParsePreamble).io ((e2ePureOps ℓ).eval .spqrParsePreamble (e.eval ρ ++ [1#8,
      0#8])) ≤ 12 := by
      dsimp only [e2ePureOps, E2EPureOp.eval]
      cases CryptoVerification.LibsignalSpqrV1.msgPreamble (e.eval ρ ++ [1#8, 0#8]) with
      | error _ =>
        change 1 ≤ 12
        omega
      | ok p =>
        change 1 + (1 + 1 + (1 + 1 + (1 + 1 + ((p.remaining.take (e.eval ρ ++ [1#8,
          0#8]).length).length + 31) / 32 + 1))) ≤ 12
        have := (List.length_take_le (e.eval ρ ++ [1#8, 0#8]).length p.remaining).trans hCatLen
        omega
    change 1600 * 4 + 1600 * ((((e.eval ρ ++ [1#8, 0#8]).length + 31) / 32 + 1) +
      ((e2ePureOps ℓ).cod .spqrParsePreamble).io ((e2ePureOps ℓ).eval .spqrParsePreamble (e.eval ρ ++ [1#8,
        0#8]))) ≤ _; omega
  · rw [exprWork_pureOp_noOps_eq ℓ w .u8ToNat rfl _ _ rfl]
    have := bits_lt_256_of_lt_two_pow_192 (lt_trans v.1.isLt (by norm_num))
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ, Ops.ioW, e2ePureOps, E2EPureOp.cost,
      E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    omega

private theorem exprWork_byteAt32ToNatExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (bs : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32))
    (k : ℕ) (ρ : Env Γ) (hbs : noOps bs = true) (hk : k < 2 ^ 192) (hlen : (bs.eval ρ).length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (byteAt32ToNatExpr bs k) ρ ≤ 2700000 := by
  unfold byteAt32ToNatExpr
  have hdLen : ((bs.eval ρ).drop k).length ≤ 15000 := List.length_drop.le.trans (by omega)
  have htLen : (((bs.eval ρ).drop k).take 1).length ≤ 1 := List.length_take_le _ _
  have hbk := bits_lt_256_of_lt_two_pow_192 hk
  have wDrop : exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT :=
    x25519EncT) (.bytesDrop 32) (.pair (.nat k) bs)) ρ ≤ 1600000 := by
    rw [exprWork_pureOp_noOps_eq ℓ w (.bytesDrop 32) rfl (.pair (.nat k) bs) ρ (Bool.and_eq_true_iff.2 ⟨rfl, hbs⟩)]
    dsimp only [Expr.eval, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval,
      Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl]
    omega
  have wTake : exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesTakeK 32 1)
      (adapterPureOp (.bytesDrop 32) (.pair (.nat k) bs))) ρ ≤ 2500000 := by
    refine (exprWork_pureOp_le ℓ w (.bytesTakeK 32 1) rfl _ ρ wDrop (B₂ := 900000) ?_).trans (by omega)
    change 1600 * (e2ePureOps ℓ).cost (.bytesTakeK 32 1) +
      1600 * (e2ePureOps ℓ).ioW (.bytesTakeK 32 1) ((bs.eval ρ).drop k) ≤ 900000
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io,
      e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    simp only [PNat.val_ofNat]
    omega
  exact (exprWork_byte1ToNatE_le ℓ w _ ρ wTake (List.length_take_le _ _)).trans (by omega)

private theorem exprWork_natToByte1Expr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (n : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (ρ : Env Γ) {B : ℕ}
    (hn : exprWork (e2eOpWeight ℓ w) n ρ ≤ B) (hv : n.eval ρ < 2 ^ 192) :
    exprWork (e2eOpWeight ℓ w) (natToByte1Expr n) ρ ≤ B + 60000 := by
  unfold natToByte1Expr
  have hBeLen : (_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).length = 4 := by
    simp [_root_.ByteSpecs.toBEBytes]
  have hdLen : ((_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).length ≤ 4 :=
    List.length_drop.le.trans (by omega)
  have htLen : (((_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3).take 1).length ≤ 1 :=
    List.length_take_le _ _
  have hb3 : bits 3 / 256 = 0 := by decide
  refine (exprWork_pureOp_le ℓ w (.bytesTakeK 4 1) rfl _ ρ (B₁ := B + 42000)
    ((exprWork_pureOp_le ℓ w (.bytesDrop 4) rfl _ ρ (B₁ := B + 22000) (B₂ := 20000)
      ((exprWork_pair_le (B₁ := 0) (B₂ := B + 22000) (ew0 (.nat 3) ρ rfl)
        ((exprWork_pureOp_le ℓ w .u32BeBytes rfl _ ρ (B₁ := B + 10000) (op_work_u32OfNat ℓ w n ρ hn hv) (B₂ :=
          12000) (by
          change 1600 * (e2ePureOps ℓ).cost .u32BeBytes + 1600 * (e2ePureOps ℓ).ioW .u32BeBytes (BitVec.ofNat 32 (n.eval ρ)) ≤ _
          dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
          rw [hBeLen]; omega)).trans (by omega))).trans (by omega))
      (by change 1600 * (e2ePureOps ℓ).cost (.bytesDrop 4) + 1600 * (e2ePureOps ℓ).ioW (.bytesDrop 4) (3, _root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))) ≤ _
          dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io,
            e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
          rw [show ((4 : ℕ+) : ℕ) = 4 from rfl, hBeLen, hb3]; omega)).trans (by omega))
    (B₂ := 18000) (by
      change 1600 * (e2ePureOps ℓ).cost (.bytesTakeK 4 1) + 1600 * (e2ePureOps ℓ).ioW (.bytesTakeK 4 1) ((_root_.ByteSpecs.toBEBytes 4 (BitVec.ofNat 32 (n.eval ρ))).drop 3) ≤ _
      dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
      simp only [PNat.val_ofNat]; omega)).trans (by omega)

private theorem exprWork_bv256LowU32Expr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.BV256) (ρ : Env Γ) (hr : noOps r =
      true) :
    exprWork (e2eOpWeight ℓ w) (bv256LowU32Expr r) ρ ≤ 11000000 := by
  unfold bv256LowU32Expr
  have hBsLen : (_root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)).length = 32 := by
    simp [_root_.CryptoGames.HMAC.keyToBytes32]
  have wToB : exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT := x25519EncT) .bv256ToBytes32 r) ρ ≤
    60000 := by
    rw [exprWork_pureOp_noOps_eq ℓ w .bv256ToBytes32 rfl r ρ hr]
    dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io,
      e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [hBsLen]
    omega
  refine (exprWork_letE_le wToB (B₂ := 10940000) ?_).trans (by omega)
  let ρ₁ := Env.cons (t := CryptoVerification.E2E.Costed.B 32) (_root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)) ρ
  have hL : ((Expr.v0 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT)
    (CryptoVerification.E2E.Costed.B 32 :: Γ) _).eval ρ₁).length ≤ 15000 := by
    change (_root_.CryptoGames.HMAC.keyToBytes32 (r.eval ρ)).length ≤ _
    rw [hBsLen]
    omega
  have w0 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 0 ρ₁ rfl (by norm_num) hL
  have w1 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 1 ρ₁ rfl (by norm_num) hL
  have w2 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 2 ρ₁ rfl (by norm_num) hL
  have w3 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 3 ρ₁ rfl (by norm_num) hL
  let n0 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ₁
  let n1 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 1).eval ρ₁
  let n2 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 2).eval ρ₁
  let n3 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 3).eval ρ₁
  have hn0 : n0 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  have hn1 : n1 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  have hn2 : n2 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  have hn3 : n3 < 256 := eval_byte1ToNatE_lt_256 _ ρ₁
  refine (op_work_u32OfNat ℓ w _ ρ₁ (B := 10800000) ?_ ?_).trans (by omega)
  · dsimp only [exprWork]
    omega
  · refine lt_of_lt_of_le (show n0 + 256 * (n1 + 256 * (n2 + 256 * n3)) < 4294967296 by omega) (by norm_num)

private theorem exprWork_clampScalar25519Expr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ) (hsk : noOps sk = true) (hlen : (sk.eval ρ).length ≤ 15000) :
    exprWork (e2eOpWeight ℓ w) (clampScalar25519Expr sk) ρ ≤ 11000000 := by
  unfold clampScalar25519Expr
  refine (exprWork_letE_le (ew0 sk ρ hsk) (B₂ := 11000000) ?_).trans (by omega)
  let ρ₁ := Env.cons (t := CryptoVerification.E2E.Costed.PB 32) (sk.eval ρ) ρ
  have wP2B : exprWork (e2eOpWeight ℓ w) (adapterPureOp (decT := x25519DecT) (encT :=
    x25519EncT) (.pbytesToBytes 32) .v0) ρ₁ ≤ 1600000 := by
    rw [exprWork_pureOp_noOps_eq ℓ w (.pbytesToBytes 32) rfl .v0 ρ₁ rfl]
    have hOf : (ofU8 (sk.eval ρ)).length = (sk.eval ρ).length := by simp [ofU8]
    dsimp only [ρ₁, Expr.eval, Expr.v0, env_get_zero, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom,
      E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, hOf]
    omega
  refine (exprWork_letE_le wP2B (B₂ := 9400000) ?_).trans (by omega)
  let bsV : Bytes := ofU8 (sk.eval ρ)
  let ρ₂ := Env.cons (t := CryptoVerification.E2E.Costed.B 32) bsV ρ₁
  have hBsLen : bsV.length ≤ 15000 := by
    simp [bsV, ofU8]
    exact hlen
  have hBs192 : bsV.length < 2 ^ 192 := lt_of_le_of_lt hBsLen (by norm_num)
  have wCond : exprWork (e2eOpWeight ℓ w) (.eqN (adapterPureOp (.bytesLen 32) .v0) (.nat 32)) ρ₂ ≤ 800000 := by
    have c1 := op_work_bytesLen ℓ w .v0 ρ₂ rfl hBs192
    refine (Nat.add_le_add c1 (ew0 (.nat 32) ρ₂ rfl)).trans ?_
    dsimp only [ρ₂, Expr.eval, Expr.v0, env_get_zero, env_get_succ] at c1 ⊢
    omega
  refine (exprWork_ite_le (B := 8600000) wCond ?_ (Nat.zero_le _)).trans (by omega)
  have wB0 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 0 ρ₂ rfl (by norm_num) hBsLen
  have wB31 := exprWork_byteAt32ToNatExpr_le ℓ w .v0 31 ρ₂ rfl (by norm_num) hBsLen
  let m0 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0).eval ρ₂
  let m31 : ℕ := (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 31).eval ρ₂
  have hm0 : m0 < 256 := eval_byte1ToNatE_lt_256 _ ρ₂
  have h1 : ((natToByte1Expr (Expr.mulK 8 (.divK 8 (byteAt32ToNatExpr (decT := x25519DecT) (encT :=
    x25519EncT) .v0 0)))).eval ρ₂).length ≤ 1 := List.length_take_le _ _
  have h2 : ((bsV.drop 1).take 30).length ≤ 30 := List.length_take_le _ _
  have h3 : ((natToByte1Expr (Expr.add (.modK 64 (byteAt32ToNatExpr (decT := x25519DecT) (encT :=
    x25519EncT) .v0 31)) (.nat 64))).eval ρ₂).length ≤ 1 := List.length_take_le _ _
  have hToU8Len : ∀ bs : Bytes, (toU8 bs).length = bs.length := fun bs => by simp [toU8]
  refine (exprWork_pureOp_le ℓ w (.bytesToPbytes 32) rfl _ ρ₂ (B₁ := 8160000) (B₂ := 440000) ?_ ?_).trans (by omega)
  · refine (exprWork_pureOp_le ℓ w (.bytesCat 31 1) rfl _ ρ₂ (B₁ := 8090000) (B₂ := 70000)
      (exprWork_pair_le (B₁ := 5330000) (B₂ := 2760000) ?_ ?_) ?_).trans (by omega)
    · refine (exprWork_pureOp_le ℓ w (.bytesCat 1 30) rfl _ ρ₂ (B₁ := 5260000) (B₂ := 70000)
        (exprWork_pair_le (B₁ := 2760000) (B₂ := 2500000) ?_ ?_) ?_).trans (by omega)
      · exact (exprWork_natToByte1Expr_le ℓ w _ ρ₂
          (by simpa only [exprWork] using wB0 :
            exprWork (e2eOpWeight ℓ w) (.mulK 8 (.divK 8
              (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 0))) ρ₂ ≤ 2700000)
          (by change 8 * (m0 / 8) < 2 ^ 192; exact lt_of_lt_of_le (show 8 * (m0 / 8) < 256 by omega) (by norm_num))).trans (by omega)
      · have hdLen : (bsV.drop 1).length ≤ 15000 := List.length_drop.le.trans (by omega)
        have hb1 : bits 1 / 256 = 0 := by decide
        refine (exprWork_pureOp_le ℓ w (.bytesTakeK 32 30) rfl _ ρ₂ (B₁ := 1600000) (B₂ :=
          900000) ?_ ?_).trans (by omega)
        · refine (exprWork_pureOp_le ℓ w (.bytesDrop 32) rfl _ ρ₂ (B₁ := 0) (B₂ :=
            1600000) (ew0 _ ρ₂ rfl) ?_).trans (by omega)
          dsimp only [Expr.eval, Expr.v0, env_get_zero, ρ₂, Ops.ioW, e2ePureOps, E2EPureOp.cost,
            E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
          rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, hb1]
          omega
        · dsimp only [Expr.eval, Expr.v0, env_get_zero, ρ₂, adapterPureOp, e2eAdapterOps, Ops.sum,
            Sum.elim, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
            E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
          rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((30 : ℕ+) : ℕ) = 30 from rfl]
          omega
      · dsimp only [Expr.eval, Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
          E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
        rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, show ((30 : ℕ+) : ℕ) = 30 from rfl, List.length_append]
        have hMidL : ((adapterPureOp (decT := x25519DecT) (encT := x25519EncT) (.bytesTakeK 32 30)
            (adapterPureOp (.bytesDrop 32) (.pair (.nat 1) .v0))).eval ρ₂).length ≤ 30 := List.length_take_le _ _
        omega
    · exact (exprWork_natToByte1Expr_le ℓ w _ ρ₂
        (by
          change exprWork (e2eOpWeight ℓ w)
            (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 31) ρ₂ + 0 ≤ 2700000
          omega :
          exprWork (e2eOpWeight ℓ w) (.add (.modK 64
            (byteAt32ToNatExpr (decT := x25519DecT) (encT := x25519EncT) .v0 31)) (.nat 64)) ρ₂ ≤ 2700000)
        (by change m31 % 64 + 64 < 2 ^ 192; exact lt_of_lt_of_le (show m31 % 64 + 64 < 128 by omega) (by norm_num))).trans (by omega)
    · have hCat31Io : ∀ x y : Bytes, x.length ≤ 31 → y.length ≤ 1 →
          1600 * (e2ePureOps ℓ).cost (.bytesCat 31 1) + 1600 * (e2ePureOps ℓ).ioW (.bytesCat 31 1) (x, y) ≤ 70000 := by
        intro x y hx hy
        dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
          E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
        rw [show ((31 : ℕ+) : ℕ) = 31 from rfl, show ((1 : ℕ+) : ℕ) = 1 from rfl, List.length_append]
        omega
      refine hCat31Io _ _ ?_ h3
      change ((natToByte1Expr _).eval ρ₂ ++ (bsV.drop 1).take 30).length ≤ 31
      rw [List.length_append]
      omega
  · have hB2pIo : ∀ z : Bytes, z.length ≤ 32 →
        1600 * (e2ePureOps ℓ).cost (.bytesToPbytes 32) + 1600 * (e2ePureOps ℓ).ioW (.bytesToPbytes 32) z ≤ 440000 := by
      intro z hz
      dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod,
        E2EPureOp.eval, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]
      rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, hToU8Len]
      omega
    refine hB2pIo _ ?_
    change (((natToByte1Expr _).eval ρ₂ ++ (bsV.drop 1).take 30) ++ (natToByte1Expr _).eval ρ₂).length ≤ 32
    rw [List.length_append, List.length_append]
    omega

private theorem exprWork_translateKeyIndRUpExpr_le (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ) (hkr : noOps kr = true)
    (hLen : (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) (kr.eval ρ))).length ≤ 2 ^ 17) :
    exprWork (e2eOpWeight ℓ w) (translateKeyIndRUpExpr kr) ρ ≤ 23000000 := by
  have h15k : 2 ^ 17 ≤ 9 * 15000 + 1 := by norm_num
  have hcs : ∀ {Γ' : List (Ty (e2eSig ℓ))} {u₁ u₂ t : Ty (e2eSig ℓ)}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (.sum u₁ u₂)}
      {l : Expr _ (u₁ :: Γ') t} {r : Expr _ (u₂ :: Γ') t} {ρ' : Env Γ'},
      exprWork (e2eOpWeight ℓ w) e ρ' ≤ 0 →
      (∀ x, e.eval ρ' = .inl x → exprWork (e2eOpWeight ℓ w) l (.cons x ρ') ≤ 23000000) →
      (∀ y, e.eval ρ' = .inr y → exprWork (e2eOpWeight ℓ w) r (.cons y ρ') ≤ 23000000) →
      exprWork (e2eOpWeight ℓ w) (.caseSum e l r) ρ' ≤ 23000000 := fun {_ _ _ _ e _ _ ρ'} he hl hr => by
    dsimp only [exprWork]
    cases h : e.eval ρ' with
    | inl x =>
      dsimp only [Sum.elim]
      have := hl x h
      omega
    | inr y =>
      dsimp only [Sum.elim]
      have := hr y h
      omega
  unfold translateKeyIndRUpExpr
  refine hcs (ew0 kr ρ hkr) (fun _ _ => (ew0 _ _ rfl).trans (by omega)) fun r1 h1 =>
    hcs (ew0 _ _ rfl) (fun _ _ => (ew0 _ _ rfl).trans (by omega)) fun r2 h2 =>
    hcs (ew0 _ _ rfl) (fun _ _ => (ew0 _ _ rfl).trans (by omega)) fun r3 h3 =>
    hcs (ew0 _ _ rfl) (fun p h4 => ?_) fun r4 h4 =>
    hcs (ew0 _ _ rfl) (fun _ _ => (exprWork_shiftBundleUpExpr_le ℓ w .v0 _ rfl).trans (by omega)) fun r5 h5 =>
    hcs (ew0 _ _ rfl) (fun _ _ => (exprWork_shiftHdrUpExpr_le ℓ w .v0 _ rfl).trans (by omega)) fun r6 h6 =>
    hcs (ew0 _ _ rfl) (fun _ _ =>
      (exprWork_pair_le (ew0 _ _ rfl) (exprWork_shiftHdrUpExpr_le ℓ w (.snd .v0) _ rfl)).trans (by omega)) fun r7 h7 =>
    hcs (ew0 _ _ rfl) (fun _ _ => (ew0 _ _ rfl).trans (by omega)) fun r8 h8 =>
    hcs (ew0 _ _ rfl) (fun _ _ => (ew0 _ _ rfl).trans (by omega)) fun r9 h9 =>
    hcs (ew0 _ _ rfl) (fun _ _ => (ew0 _ _ rfl).trans (by omega)) fun sk h10 => ?_
  · dsimp only [Expr.eval, Expr.v0, env_get_zero] at h2 h3 h4
    rcases p with ⟨a, b⟩
    rw [h1, h2, h3, h4] at hLen
    dsimp only [_root_.ReductionDsl.keyIndRdec] at hLen
    have henc : (BitCodec.encode (KeyIndResponse.corrResp a b)).length = (BitCodec.encode (3 : ℕ)).length +
      (9 * a.length + 1) + (9 * b.length + 1) := by
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length = _
      rw [List.length_append, List.length_append, encode_listUInt8_length a, encode_listUInt8_length b]
    refine (exprWork_pair_le (B₁ := 11000000) (B₂ := 11000000) ?_ ?_).trans (by omega)
    · exact exprWork_clampScalar25519Expr_le ℓ w
        (.fst .v0) _
        rfl (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; generalize (2 : ℕ) ^ 17 = P17 at h15k hLen; omega)
    · exact exprWork_clampScalar25519Expr_le ℓ w
        (.snd .v0) _
        rfl (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; generalize (2 : ℕ) ^ 17 = P17 at h15k hLen; omega)
  · dsimp only [Expr.eval, Expr.v0, env_get_zero] at h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hLen
    dsimp only [_root_.ReductionDsl.keyIndRdec] at hLen
    have henc : (BitCodec.encode (KeyIndResponse.spkSkResp sk)).length = (BitCodec.encode (10 : ℕ)).length +
      (9 * sk.length + 1) := by
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length = _
      rw [List.length_append, encode_listUInt8_length sk]
    exact (exprWork_clampScalar25519Expr_le ℓ w .v0 _
      rfl (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; generalize (2 : ℕ) ^ 17 = P17 at h15k hLen; omega)).trans
      (by omega)

private theorem exprWork_isUninitGenOpkExpr_le (S : Setup) (b : QueryBudget) (ℓ w : ℕ)
    (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) (hdrv : noOps drv = true) (hkq : noOps kq = true) :
    exprWork (e2eOpWeight ℓ w) (isUninitGenOpkExpr S b drv kq) ρ ≤ M_id_on S b * 10000 := by
  unfold isUninitGenOpkExpr
  refine (exprWork_letE_le (ew0 drv ρ hdrv) (B₂ := M_id_on S b * 10000) ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (ew0 _ _ (noOps_rename Var.succ kq hkq)) (fun _ =>
    Nat.zero_le _) fun _ => ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun _ =>
    ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun _ =>
    ?_).trans (by omega)
  refine (exprWork_caseSum_le (B₀ := 0) (B := M_id_on S b * 10000) (ew0 _ _ rfl) (fun _ => ?_) (fun _ =>
    Nat.zero_le _)).trans (by omega)
  exact (exprWork_anyB_le (B₀ := 0) (c := 10000) (ew0 _ _ rfl) fun _ _ =>
    op_work_finEq ℓ w hS.1 _ _ rfl).trans (by omega)

private theorem exprWork_stepBaseMirrorKeygenNonInitExpr_le (S : Setup) (b : QueryBudget) (ℓ w : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ) {B : ℕ} (hdrv : noOps drv = true) (hkq : exprWork (e2eOpWeight ℓ w) kq ρ ≤ B) (hkr : noOps kr = true) :
    exprWork (e2eOpWeight ℓ w) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ρ ≤ B := by
  unfold stepBaseMirrorKeygenNonInitExpr
  exact (exprWork_letE_le (exprWork_pair_le (ew0 drv ρ hdrv) (exprWork_pair_le hkq (ew0 kr ρ hkr))) (ew0 _ _ rfl)).trans
    (by omega)

private theorem exprWork_sidEqExpr_le {S : Setup} (ℓ w : ℕ) (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) (hs₁ : noOps s₁ = true) (hs₂ : noOps s₂ = true) :
    exprWork (e2eOpWeight ℓ w) (sidEqExpr s₁ s₂) ρ ≤ 30000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  have hcs : ∀ {Γ' : List (Ty (e2eSig ℓ))} {u₁ u₂ : Ty (e2eSig ℓ)}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' (.sum u₁ u₂)}
      {l : Expr _ (u₁ :: Γ') .bool} {r : Expr _ (u₂ :: Γ') .bool} {ρ' : Env Γ'},
      noOps e = true → (∀ x, exprWork (e2eOpWeight ℓ w) l (.cons x ρ') ≤ 30000) →
      (∀ y, exprWork (e2eOpWeight ℓ w) r (.cons y ρ') ≤ 30000) →
      exprWork (e2eOpWeight ℓ w) (.caseSum e l r) ρ' ≤ 30000 := fun {_ _ _ e _ _ ρ'} he hl hr =>
    (exprWork_caseSum_le (B₀ := 0) (B := 30000) (ew0 e ρ' he) hl hr).trans (by omega)
  unfold sidEqExpr
  refine (exprWork_letE_le (B₁ := 0) (B₂ :=
    30000) ((exprWork_pair_le (ew0 s₁ ρ hs₁) (ew0 s₂ ρ hs₂)).trans (by omega)) ?_).trans (by omega)
  refine hcs rfl (fun _ => hcs rfl (fun _ => ?_) (fun _ => Nat.zero_le _)) fun _ =>
    hcs rfl (fun _ => hcs rfl (fun _ => Nat.zero_le _) fun _ => hcs rfl (fun _ => ?_) (fun _ => Nat.zero_le _)) fun _ =>
    hcs rfl (fun _ => hcs rfl (fun _ => Nat.zero_le _) fun _ => hcs rfl (fun _ => Nat.zero_le _) fun _ =>
      hcs rfl (fun _ => ?_) (fun _ => Nat.zero_le _)) fun _ =>
    hcs rfl (fun _ => Nat.zero_le _) fun _ => hcs rfl (fun _ => Nat.zero_le _) fun _ =>
      hcs rfl (fun _ => Nat.zero_le _) fun _ => ?_
  · exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (op_work_finEq ℓ w hSOpk _ _ rfl)).trans (by omega)
  · exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (op_work_finEq ℓ w hSNo _ _ rfl)).trans (by omega)
  · exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (Nat.add_le_add (op_work_finEq ℓ w hRecv _ _ rfl)
      (op_work_finEq ℓ w hOpk _ _ rfl))).trans (by omega)
  · exact (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (Nat.add_le_add (op_work_finEq ℓ w hRecv _ _ rfl)
      (op_work_finEq ℓ w hNoOpk _ _ rfl))).trans (by omega)

private theorem exprWork_initRegIdExpr_le {S : Setup} (ℓ w : ℕ) (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) (hs : noOps s = true) :
    exprWork (e2eOpWeight ℓ w) (initRegIdExpr s) ρ ≤ 25000 := by
  have hId := hS.1
  unfold initRegIdExpr
  refine (exprWork_caseSum_le (B₀ := 0) (B := 25000) (ew0 s ρ hs)
    (fun x => (op_work_u32OfNat ℓ w _ (.cons x ρ) (op_work_finVal ℓ w hId (.fst .v0) (.cons x ρ) rfl)
      (lt_of_lt_of_le x.1.isLt (hId.trans (by norm_num)))).trans (by omega))
    (fun y => (exprWork_caseSum_le (B₀ := 0) (B := 25000) (ew0 _ _ rfl)
      (fun z => (op_work_u32OfNat ℓ w _ (.cons z (.cons y ρ)) (op_work_finVal ℓ w hId (.fst .v0) (.cons z
        (.cons y ρ)) rfl)
        (lt_of_lt_of_le z.1.isLt (hId.trans (by norm_num)))).trans (by omega))
      (fun _ => by
        rw [exprWork_pureOp_noOps_eq ℓ w (.u32Lit 0#32) rfl .unit _ rfl]
        dsimp only [Ops.ioW, e2ePureOps, E2EPureOp.cost, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io]; omega)).trans (by omega))).trans (by omega)

private theorem cliAdapterHop1KeygenHandle_cost_ge (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost := by
  have h1 : 10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤
      (guardPromoteKeygenExpr S b (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := [.nat, .opt .nat, CryptoVerification.E2E.Costed.sidT S,
          .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
          cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd .v4)) .v2).cost := by
    have hSend : 9 ≤ (sidEqExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := .prod (CryptoVerification.E2E.Costed.sidT S)
          (.prod CryptoVerification.E2E.Costed.bundleT CryptoVerification.E2E.Costed.hdrT) ::
          .prod (drvMirrorKeygenTy S ℓ) (CryptoVerification.E2E.Costed.sidT S) ::
          [.nat, .opt .nat, CryptoVerification.E2E.Costed.sidT S,
            .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
            cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.fst .v0) (.snd .v1)).cost := by
      dsimp [sidEqExpr, Expr.cost, Computational.Proofs.E2E.Dsl.TablesHonest.cost_adapterPureOp, E2EPureOp.cost]
      omega
    have hSendM := Nat.mul_le_mul_left (M_send_on S b) (Nat.add_le_add_right hSend 1)
    dsimp only [guardPromoteKeygenExpr, initRegIdExpr, sidInitPrinExpr, shiftHdrUpExpr, shiftPu32UpExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.cost,
      Computational.Proofs.E2E.Dsl.TablesHonest.cost_adapterPureOp, E2EPureOp.cost] at hSendM ⊢
    simp only [PNat.val_ofNat]
    omega
  dsimp only [Expr.v2, Expr.v4] at h1
  dsimp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle, cliAdapterKiOrCtlArmHop1Keygen, Comp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.cost]
  omega

private abbrev DrvKeygenBytesOK (S : Setup) (ℓ w : ℕ) (d : (drvMirrorKeygenTy S ℓ).denote) : Prop :=
  (∀ e ∈ d.1, e.2.1.length ≤ 15000) ∧
  (∀ e ∈ d.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.1, e.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.2.1, BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)

private theorem exprWork_guardPromoteKeygenExpr_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) (hdrv : noOps drv = true) (hsid : noOps sid = true) (hDrvBytes : DrvKeygenBytesOK S ℓ w (drv.eval ρ)) :
    exprWork (e2eOpWeight ℓ w) (guardPromoteKeygenExpr S b drv sid) ρ ≤
      16000 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost + 200000 := by
  have hw64 := hwWin.1
  have ⟨hId, hRecv, hOpk, _, _, _⟩ := hS
  have hCostGe := cliAdapterHop1KeygenHandle_cost_ge S ℓ b qStart
  let B4 := 30000 * M_send_on S b + 6000000 * M_spk_on S b + 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  let B3 := 6000000 * M_spk_on S b + 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  let B2 := 520000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  let B1 := 20000 * M_id_on S b + 650000 * M_opk_on S b + 200000
  suffices hRaw : exprWork (e2eOpWeight ℓ w) (guardPromoteKeygenExpr S b drv sid) ρ ≤
    B4 by dsimp only [B4] at hRaw; linarith
  unfold guardPromoteKeygenExpr
  refine (exprWork_letE_le (B₁ := 0) (B₂ :=
    B4) ((exprWork_pair_le (ew0 drv ρ hdrv) (ew0 sid ρ hsid)).trans (by omega)) ?_).trans (by dsimp only [B4]; linarith)
  refine (exprWork_caseOpt_le (B₀ := M_send_on S b * 30000) (B := B3)
    ((exprWork_findB_le (ew0 _ _ rfl) (c := 30000) fun _ _ =>
      exprWork_sidEqExpr_le ℓ w hS _ _ _ rfl rfl).trans (by omega))
    (Nat.zero_le _) fun sbh => ?_).trans (by dsimp only [B3, B4]; linarith)
  refine (exprWork_caseOpt_le (B₀ := M_spk_on S b * 6000000) (B := B2)
    ((exprWork_findB_le (ew0 _ _ rfl) (c := 6000000) fun be hbe => ?_).trans (by omega))
    (Nat.zero_le _) fun ujSpk => ?_).trans (by dsimp only [B2, B3]; linarith)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hbe
    obtain ⟨hbe1, hbe2⟩ := hDrvBytes.2.1 be (List.mem_of_mem_take hbe)
    let ρ_be := Env.cons be (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ))
    have j2 := op_work_pu32OfNat ℓ w _ ρ_be (op_work_finVal ℓ w hRecv (.snd (.fst .v0)) ρ_be rfl)
      (lt_of_lt_of_le be.1.2.isLt (hRecv.trans (by norm_num)))
    refine (Nat.add_le_add
      (op_work_pbytesEq ℓ w hw64 32 32 _ ρ_be
      rfl (by dsimp only [ρ_be, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]; exact hbe1))
      (Nat.add_le_add
        (op_work_pbytesEq ℓ w hw64 1568 1568 _ ρ_be
        rfl (by dsimp only [ρ_be, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]; exact hbe2))
        (Nat.add_le_add (op_work_pu32Eq ℓ w _ ρ_be (Nat.add_le_add (ew0 _ _ rfl) j2))
          (op_work_pu32Eq ℓ w _ ρ_be (Nat.add_le_add (ew0 _ _ rfl) j2))))).trans ?_
    simp only [PNat.val_ofNat]
    linarith
  · refine (exprWork_caseOpt_le (B₀ := M_id_on S b * 500000) (B := B1)
      ((exprWork_findB_le (ew0 _ _ rfl) (c := 500000) fun pe hpe => ?_).trans (by omega))
      (Nat.zero_le _) fun prinEntry => ?_).trans (by dsimp only [B1, B2]; linarith)
    · dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hpe
      have hpeB := hDrvBytes.1 pe (List.mem_of_mem_take hpe)
      refine (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl)
        (op_work_pbytesEq ℓ w hw64 32 32 _ _
          rfl (by dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hpeB))).trans ?_
      simp only [PNat.val_ofNat]
      linarith
    · refine (exprWork_ite_le (B₀ := 650000 * M_opk_on S b) (B := 20000 * M_id_on S b + 200000)
        ((exprWork_caseOpt_le (B₀ := 0) (B := M_opk_on S b * 650000) (ew0 _ _ rfl) (Nat.zero_le _) fun opkPair =>
          (exprWork_anyB_le (ew0 _ _ rfl) (c := 650000) fun oe hoe => ?_).trans (by omega)).trans (by linarith))
        ?_ (Nat.zero_le _)).trans (by dsimp only [B1]; linarith)
      · dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ] at hoe
        have hoeB := hDrvBytes.2.2.1 oe (List.mem_of_mem_take hoe)
        let ρ_oe := Env.cons oe
          (.cons opkPair (.cons prinEntry (.cons ujSpk (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ)))))
        have o1 := op_work_finVal ℓ w hOpk (.snd (.snd (.fst .v0))) ρ_oe rfl
        have o2 := op_work_pu32OfNat ℓ w _ ρ_oe o1 (lt_of_lt_of_le oe.1.2.2.isLt (hOpk.trans (by norm_num)))
        refine (Nat.add_le_add (op_work_finEq ℓ w hId _ _ rfl) (Nat.add_le_add (op_work_finEq ℓ w hRecv _ _ rfl)
          (Nat.add_le_add (op_work_pu32Eq ℓ w _ ρ_oe (Nat.add_le_add o2 (ew0 _ _ rfl)))
            (Nat.add_le_add (Nat.add_le_add o1 (op_work_pu32ToNat ℓ w _ ρ_oe rfl))
              (op_work_pbytesEq ℓ w hw64 32 32 _ ρ_oe
                rfl (by dsimp only [ρ_oe, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]; exact hoeB)))))).trans ?_
        simp only [PNat.val_ofNat]
        linarith
      · let ρ_p := Env.cons prinEntry (.cons ujSpk (.cons sbh (.cons ((Expr.pair drv sid).eval ρ) ρ)))
        have wOrig := exprWork_initRegIdExpr_le ℓ w hS (.snd .v3) ρ_p rfl
        have wRand : exprWork (e2eOpWeight ℓ w) (.caseOpt (sidInitPrinExpr (decT := x25519DecT) (encT :=
          x25519EncT) (.snd .v3))
            (initRegIdExpr (.snd .v3))
              (.caseOpt (.findB (M_id_on S b) (.fst (.fst .v4)) (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) .v1)))
              ((initRegIdExpr (.snd .v3)).rename Var.succ) (.snd (.snd .v0)))) ρ_p ≤ 10000 * M_id_on S b + 25000 :=
          (exprWork_caseOpt_le (B₀ := 0) (B := 10000 * M_id_on S b +
            25000) (ew0 _ _ (by unfold sidInitPrinExpr; rfl)) (wOrig.trans (by omega)) fun _ =>
            (exprWork_caseOpt_le (B₀ := M_id_on S b * 10000) (B := 25000)
              ((exprWork_findB_le (ew0 _ _ rfl) (c := 10000) fun _ _ => op_work_finEq ℓ w hId _ _ rfl).trans (by omega))
              (by rw [show (initRegIdExpr (decT := x25519DecT) (encT := x25519EncT) (.snd .v3)).rename Var.succ = initRegIdExpr ((Expr.snd .v3).rename Var.succ) by unfold initRegIdExpr; rfl]
                  exact exprWork_initRegIdExpr_le ℓ w hS _ _ rfl)
              (fun _ => Nat.zero_le _)).trans (by omega)).trans (by omega)
        have wHdr1 := exprWork_shiftHdrUpExpr_le ℓ w (.snd (.snd .v2)) ρ_p rfl
        exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add wRand (Nat.add_le_add (ew0 _ _ rfl)
          (Nat.add_le_add wRand wHdr1))) (ew0 _ _ rfl))
          (Nat.add_le_add wOrig (ew0 _ _ rfl))).trans (by linarith)

private theorem op_work_wrapWhisperWire (ℓ w : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32)) (ρ : Env Γ)
      (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapWhisperWire e) ρ ≤ 100 * (e.eval ρ).length + 101000000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .wrapWhisperWire rfl e ρ he]
  have := wrapWhisperWire_length_le (ℓ := ℓ) (e.eval ρ)
  change 1600 * (2 * (ℓ / 32) + 28) + 1600 * (((e.eval ρ).length + 31) / 32 + 1 +
    ((((e2ePureOps ℓ).eval .wrapWhisperWire (e.eval ρ)).length + 31) / 32 + 1)) ≤ _; omega

private theorem op_work_wrapPreKeyWire_gen (ℓ w L : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .wrapPreKeyWire)) (ρ : Env Γ)
      (he : noOps e = true)
    (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.1) (hct : (e.eval ρ).2.2.length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapPreKeyWire e) ρ ≤ 50 * L + 250000000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .wrapPreKeyWire rfl e ρ he]
  have hout := wrapPreKeyWire_length_le (ℓ := ℓ) (e.eval ρ)
  have hhio := hdr_io_le_of_bounded hhdr
  rcases hx : e.eval ρ with ⟨regIdA, hdr, inner⟩
  rw [hx] at hhio hct hout
  dsimp only at hhio hct
  change 1600 * (2 * (ℓ / 32) + 88) +
    1600 * ((1 + 1 + (1 + CryptoVerification.E2E.Costed.hdrT.io hdr + ((inner.length + 31) / 32 + 1))) +
    ((((e2ePureOps ℓ).eval .wrapPreKeyWire (regIdA, hdr, inner)).length + 31) / 32 + 1)) ≤ _; omega

private theorem op_work_splitWhisperWire (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32)) (ρ : Env Γ)
      (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .splitWhisperWire e) ρ ≤ 100 * (e.eval ρ).length + 20000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .splitWhisperWire rfl e ρ he]
  change 1600 * 2 + 1600 * ((((e.eval ρ).length + 31) / 32 + 1) +
    ((e2ePureOps ℓ).cod .splitWhisperWire).io ((e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ))) ≤ _
  cases hout : (e2ePureOps ℓ).eval .splitWhisperWire (e.eval ρ) with
  | none =>
    change _ + 1600 * (_ + 1) ≤ _
    omega
  | some body =>
    have := splitWhisperWire_length_le (e.eval ρ) body hout
    change _ + 1600 * (_ + (1 + ((body.length + 31) / 32 + 1))) ≤ _
    omega

private theorem op_work_parsePreKeyWire (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32)) (ρ : Env Γ)
      (he : noOps e = true) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .parsePreKeyWire e) ρ ≤ 100 * (e.eval ρ).length + 2700000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .parsePreKeyWire rfl e ρ he]
  change 1600 * 96 + 1600 * ((((e.eval ρ).length + 31) / 32 + 1) +
    ((e2ePureOps ℓ).cod .parsePreKeyWire).io ((e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ))) ≤ _
  cases hout : (e2ePureOps ℓ).eval .parsePreKeyWire (e.eval ρ) with
  | none =>
    change _ + 1600 * (_ + 1) ≤ _
    omega
  | some out =>
    obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props (e.eval ρ) out hout
    have := hdr_io_le_of_bounded hhdr
    change _ + 1600 * (_ + (1 + (1 + 1 + (1 + CryptoVerification.E2E.Costed.hdrT.io out.2.1 + ((out.2.2.length +
      31) / 32 + 1))))) ≤ _
    omega

private theorem op_work_checkShortCiphertext (ℓ w L : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.prod (CryptoVerification.E2E.Costed.B 32) (.opt
      (CryptoVerification.E2E.Costed.B 32))))
    (ρ : Env Γ) (he : noOps e = true) (hc : (e.eval ρ).1.length ≤ L) (hi : ∀ inner,
      (e.eval ρ).2 = some inner → inner.length ≤ L) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .checkShortCiphertext e) ρ ≤ 100 * L + 25000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .checkShortCiphertext rfl e ρ he]
  rcases hx : e.eval ρ with ⟨c, inner?⟩
  rw [hx] at hc hi
  dsimp only at hc hi
  cases inner? with
  | none =>
    change 1600 * 4 + 1600 * ((1 + ((c.length + 31) / 32 + 1) + 1) + 1) ≤ _
    omega
  | some inner =>
    have := hi inner rfl
    change 1600 * 4 + 1600 * ((1 + ((c.length + 31) / 32 + 1) + (1 + ((inner.length + 31) / 32 + 1))) + 1) ≤ _
    omega

private theorem op_work_partneredInnerBytes (ℓ w : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .partneredInnerBytes)) (ρ : Env Γ)
    (he : noOps e = true) (hhdr : HdrBytesBounded 15000 (e.eval ρ).2.2.1) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .partneredInnerBytes e) ρ ≤ 100 * (e.eval ρ).2.2.2.length + 2800000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .partneredInnerBytes rfl e ρ he]
  have hhio := hdr_io_le_of_bounded hhdr
  rcases hx : e.eval ρ with ⟨bobAcc, regIdA, hdr, c⟩
  rw [hx] at hhio
  dsimp only at hhio ⊢
  change 1600 * 128 +
    1600 * ((1 + 1 + (1 + 1 + (1 + CryptoVerification.E2E.Costed.hdrT.io hdr + ((c.length + 31) / 32 + 1)))) +
    ((e2ePureOps ℓ).cod .partneredInnerBytes).io ((e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA,
      hdr, c))) ≤ _
  cases hout : (e2ePureOps ℓ).eval .partneredInnerBytes (bobAcc, regIdA, hdr, c) with
  | none =>
    change _ + 1600 * (_ + 1) ≤ _
    omega
  | some out => have := partneredInnerBytes_length_le (bobAcc, regIdA, hdr, c) out hout; dsimp only at this
                change _ + 1600 * (_ + (1 + ((out.length + 31) / 32 + 1))) ≤ _
                omega

private theorem op_work_encodeSessionRecord (ℓ w : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2ePureOps ℓ).dom .encodeSessionRecord)) (ρ : Env Γ)
    (he : noOps e = true) (hhdr : HdrBytesBounded 15000 (e.eval ρ).1.2.2.2)
    (hg : (BitCodec.encode (e.eval ρ).2).length ≤ 18 * ℓ + 2 ^ 26) :
    exprWork (e2eOpWeight ℓ w) (adapterPureOp .encodeSessionRecord e) ρ ≤ 91000000000 := by
  rw [exprWork_pureOp_noOps_eq ℓ w .encodeSessionRecord rfl e ρ he]
  have hhio := hdr_io_le_of_bounded hhdr
  have hgio := ghostStIo_three_mul_le (e.eval ρ).2
  have hbio := binStIo_e2eEncodeSessionRecord_three_mul_le (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ)
  have hg_cap : (BitCodec.encode (e.eval ρ).2).length ≤ 85108864 := by linarith
  rcases hx : e.eval ρ with ⟨⟨regA, regB, bobR, hdr⟩, g⟩
  rw [hx] at hhio hg_cap hgio hbio
  dsimp only at hhio hg_cap hgio hbio
  change 1600 * 24576 +
    1600 * ((1 + (1 + 1 + (1 + 1 + (1 + 1 + CryptoVerification.E2E.Costed.hdrT.io hdr))) + ghostStIo g) +
    binStIo (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) ((regA, (regB, (bobR, hdr))), g))) ≤ _; linarith

private theorem ct_len_le_9500000 {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) {ct : Bytes}
    (hct_bits : (BitCodec.encode (some ct)).length ≤ 18 * ℓ + 2 ^ 26) : ct.length ≤ 9500000 := by
  have : (BitCodec.encode (some ct)).length = 9 * ct.length + 2 := by
    change (true :: BitCodec.encode ct).length = _
    rw [List.length_cons, encode_bytes_length]
  linarith

local macro "siteD_nonKi" S:ident "," ℓ:ident "," w:ident "," hwWin:ident "," hQ:ident "," tag:ident ","
  hEq:term "," x:term "," hlen:term : tactic =>
  `(tactic| (
    refine ($hEq _ _ _ _ _ _).trans_le ?_
    have _hxq := ($hQ).2 (.inl (.inr (.inr .$tag))) trivial $x
    have _hbij : (BitCodec.encode ((adapterWireBijR $S $ℓ $w (hwPos $hwWin)).toQ (.inl (.inr
      (.inr .$tag))) $x)).length =
        (BitCodec.encode (bhAdapterToQ $S $ℓ X25519Pt .$tag $x)).length + 1 := by
      change (true :: BitCodec.encode (bhAdapterToQ $S $ℓ X25519Pt .$tag $x)).length = _
      rw [List.length_cons]
    have _hlen : (BitCodec.encode (bhAdapterToQ $S $ℓ X25519Pt .$tag $x)).length ≤ _ := $hlen
    linarith))

private theorem dynX_ijWrap_query_le {S : Setup} (ℓ w n idxVal : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))} {Γ : List (Ty (e2eSig ℓ))}
    (idxE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .nat) (bVal : Bool)
    (cE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32)) (ρ : Env Γ)
    (hIdx : noOps idxE = true) (hcE : noOps cE = true) (hIdxEq : idxE.eval ρ = idxVal)
    (hcLen : 9 * (cE.eval ρ).length + 7 ≤ n)
    (hqIj : ∀ p c', 9 * c'.length ≤ n + 2 → (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (idxVal,
      (p, c')) ≤ 130 * n + 33400000000) :
    exprWork (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x +
      6)).f (.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))) ρ +
      (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x +
        6)).q .ij ((Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ) ≤
      142 * n + 33600000000 := by
  have hw1 := op_work_wrapWhisperWire ℓ w hℓ cE ρ hcE
  have hlenW := wrapWhisperWire_length_le (ℓ := ℓ) (cE.eval ρ)
  have hq1 := hqIj bVal ((e2ePureOps ℓ).eval .wrapWhisperWire (cE.eval ρ)) (by linarith)
  have hev : (Expr.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))).eval ρ =
      (idxVal, (bVal, (e2ePureOps ℓ).eval .wrapWhisperWire (cE.eval ρ))) := by
        rw [← hIdxEq]
        rfl
  rw [hev]
  have hex : exprWork (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).f
      (.pair idxE (.pair (.bool bVal) (adapterPureOp .wrapWhisperWire cE))) ρ ≤ 100 * (cE.eval ρ).length + 101000000 :=
    (Nat.add_le_add (ew0 idxE ρ hIdx) (Nat.add_le_add (ew0 _ _ rfl) hw1)).trans (by linarith)
  linarith

local macro "dx_ijW" ℓ:ident "," w:ident "," n:ident "," isq:ident "," hwWin:ident "," hℓ:ident "," hqIj:ident :
  tactic =>
  `(tactic| exact (dynX_bind_query_le (B₁ := 142 * $n + 33600000000) (B₂ := 0)
      (dynX_ijWrap_query_le $ℓ $w $n ($isq).1 $hwWin $hℓ _ _ _ _ rfl rfl rfl
        (by dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, env_get_zero, env_get_succ]; linarith)
          $hqIj)
      (fun _ _ => le_rfl)).trans (by linarith))

private theorem dynX_dlArmKeygen_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) (s : (cliAdapterKeygenStateTy S ℓ).denote) (qv isq rest1 rest2 : _)
    (dlP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1) (hi190 : isq.1 < 2 ^ 190)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hOrigBytes : ∀ i, Fits w i → ∀ om, s.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2)
    (hc_n : 9 * dlP.2.length + 8 ≤ n) (hc192 : dlP.2.length < 2 ^ 192) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons dlP (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))) ≤ 190 * n + 40000000000 := by
  have hqDl : ∀ p c', 9 * c'.length ≤ n + 2 → (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl (isq.1,
    (p, c')) ≤ 130 * n + 33400000000 := fun p c' hc' =>
    by siteD_nonKi S, ℓ, w, hwWin, hQ, dl, e2eSiteD_dl_eq, (isq.1, (p, c')), (encode_bh_dl_len_le isq.1 p c' hi190 hc')
  have hqDlWrap : ∀ p c', c'.length ≤ 2 * ℓ + 2688 →
    (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl (isq.1, (p, c')) ≤ 36000000000 := fun p c' hc' =>
    by siteD_nonKi S, ℓ, w, hwWin, hQ, dl, e2eSiteD_dl_eq, (isq.1, (p,
      c')), (encode_bh_dl_wrapPreKey_len_le isq.1 p c' hi190 hc')
  have hqIj : ∀ p c', 9 * c'.length ≤ n + 2 → (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (isq.1,
    (p, c')) ≤ 130 * n + 33400000000 := fun p c' hc' =>
    by siteD_nonKi S, ℓ, w, hwWin, hQ, ij, e2eSiteD_ij_eq, (isq.1, (p, c')), (encode_bh_ij_len_le isq.1 p c' hi190 hc')
  unfold cliAdapterDlArmKeygen
  refine (dynX_ite_le (B₀ := 0) (B := 190 * n + 40000000000) (ew0 _ _ rfl) (fun _ => ?_) (fun _ =>
    ?_)).trans (by linarith)
  · refine (dynX_caseOpt_le (B₀ := 0) (B := 190 * n + 40000000000) (ew0 _ _ rfl) (fun _ =>
      Nat.zero_le _) fun inst hInst => ?_).trans (by linarith)
    dsimp only [Expr.eval, Expr.v3, Expr.v4, env_get_zero, env_get_succ] at hInst
    have hhdr1 := hInstBytes isq.1 hisqFit inst hInst
    refine (dynX_caseOpt_le (B₀ := 0) (B := 190 * n + 40000000000) (ew0 _ _ rfl) (fun _ =>
      Nat.zero_le _) fun orig hOrig => ?_).trans (by linarith)
    dsimp only [Expr.eval, Expr.v4, Expr.v5, env_get_zero, env_get_succ] at hOrig
    have hhdr0 := hOrigBytes isq.1 hisqFit orig hOrig
    refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 178 * n + 39000000000)
      ((op_work_parsePreKeyWire ℓ w (.snd .v2) _ rfl).trans
        (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith))
      (fun _ => ?_) (fun out hPPK => ?_)).trans (by linarith)
    · refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 166 * n + 34800000000)
        ((op_work_splitWhisperWire ℓ w (.snd .v2) _ rfl).trans
          (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith))
        (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj) fun body hSW => ?_).trans (by linarith)
      have hb_le := splitWhisperWire_length_le dlP.2 body hSW
      refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 154 * n + 34700000000)
        ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
        (fun _ => (dynX_ite_le (B₀ := 6 * n + 30000) (B := 142 * n + 33600000000)
          ((op_work_bytesLen ℓ w .v0 _ rfl (lt_of_le_of_lt hb_le hc192)).trans
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
          (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj)
          (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0)
            (by have := hqDl true body (by linarith); dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v6, env_get_zero, env_get_succ]; linarith) (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith))
        (fun _ _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0)
          (by have := hqIj true dlP.2 (by linarith); dsimp only [exprWork, Expr.eval, Expr.v4, env_get_zero, env_get_succ]; linarith) (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith)
    · have hin_le := (parsePreKeyWire_out_props dlP.2 out hPPK).2
      refine (dynX_ite_le (B₀ := 6 * n + 30000) (B := 172 * n + 38000000000)
        ((op_work_bytesLen ℓ w (.snd (.snd .v0)) _ rfl (lt_of_le_of_lt hin_le hc192)).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
        (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj) fun _ => ?_).trans (by linarith)
      refine (dynX_caseOpt_le (B₀ := 12 * n + 2800000) (B := 142 * n + 37000000000) ?_
        (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj) fun inner' hPib => ?_).trans (by linarith)
      · exact (op_work_partneredInnerBytes ℓ w _ _
          rfl (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hhdr1)).trans
          (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith)
      have hInLe : inner'.length ≤ dlP.2.length := partneredInnerBytes_length_le (ℓ := ℓ) (inst.2, (inst.1.1,
        (inst.1.2.2.2, dlP.2))) inner' hPib
      refine (dynX_bind_ret_le (B₁ := 0) (B₂ := 142 * n + 37000000000) (ew0 _ _ rfl) ?_).trans (by linarith)
      refine (dynX_bind_ret_le (B₁ := 0) (B₂ := 142 * n + 37000000000) (ew0 _ _ rfl) ?_).trans (by linarith)
      refine (dynX_bind_query_le (B₁ := 142 * n + 37000000000) (B₂ :=
        0) ?_ (fun _ _ => by dsimp only [dynX]; exact ew0 _ _ rfl)).trans (by linarith)
      have hq1 := hqDlWrap true ((e2ePureOps ℓ).eval .wrapPreKeyWire (orig.1, (orig.2,
        inner'))) (wrapPreKeyWire_length_le _)
      refine (Nat.add_le_add (exprWork_pair_le (B₁ := 0) (B₂ := 50 * dlP.2.length +
        250000000) (ew0 _ _ rfl) ((exprWork_pair_le (B₁ := 0) (B₂ := 50 * dlP.2.length +
        250000000) (ew0 _ _ rfl) ?_).trans (by omega)))
        (show (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .dl _ ≤
          36000000000 from hq1)).trans (by linarith)
      exact op_work_wrapPreKeyWire_gen ℓ w dlP.2.length hℓ _ _ rfl
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact hhdr0)
        (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hInLe)
  · refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 148 * n + 33500000000)
      ((op_work_splitWhisperWire ℓ w (.snd .v0) _ rfl).trans
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
      (fun _ => (dynX_ite_le (B₀ := 6 * n + 30000) (B := 130 * n + 33400000000)
        ((op_work_bytesLen ℓ w (.snd .v0) _ rfl (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact hc192)).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
        (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0)
          (by have := hqDl dlP.1 dlP.2 (by linarith); dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v3, env_get_zero, env_get_succ]; linarith) (fun _ _ => le_rfl)).trans (by linarith))
        (fun _ => Nat.zero_le _)).trans (by linarith)) fun body hSW => ?_).trans (by linarith)
    have hb_le := splitWhisperWire_length_le dlP.2 body hSW
    refine (dynX_ite_le (B₀ := 6 * n + 30000) (B := 130 * n + 33400000000)
      ((op_work_bytesLen ℓ w .v0 _ rfl (lt_of_le_of_lt hb_le hc192)).trans
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
      (fun _ => Nat.zero_le _) fun _ => (dynX_bind_ret_le (B₁ := 0) (B₂ := 130 * n + 33400000000) (ew0 _ _ rfl)
        (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0)
          (by have := hqDl false body (by linarith); dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Expr.v4, env_get_zero, env_get_succ]; linarith)
          (fun _ _ => by dsimp only [dynX]; exact ew0 _ _ rfl))).trans (by linarith)).trans (by linarith)

private theorem dynX_ijArmKeygen_false_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (qv isq rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote) (hijF : ijP.1 = false)
    (hc_n : 9 * ijP.2.length + 7 ≤ n) (hc192 : ijP.2.length < 2 ^ 192)
    (hqIj : ∀ p c', 9 * c'.length ≤ n + 2 → (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (isq.1,
      (p, c')) ≤ 130 * n + 33400000000) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil))))))) ≤ 218 * n +
        35000000000 := by
  unfold cliAdapterIjArmKeygen
  refine (dynX_ite_le (B₀ := 0) (B := 218 * n + 35000000000) (ew0 _ _ rfl)
    (fun hT => by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hT; rw [hijF] at hT; cases hT) fun _ =>
      ?_).trans (by linarith)
  refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 178 * n + 34900000000)
    ((op_work_splitWhisperWire ℓ w (.snd .v0) _ rfl).trans
      (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
    (fun _ => Nat.zero_le _) fun body hSW => ?_).trans (by linarith)
  have hb_le := splitWhisperWire_length_le ijP.2 body hSW
  let ρ_b := Env.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))))
  have hChk : exprWork (e2eOpWeight ℓ w)
    (.and (capOkBytesExpr (.snd .v1)) (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none))) ρ_b ≤
    18 * n + 55000 := by
    have c1 := op_work_bytesLen ℓ w (.snd .v1) ρ_b rfl hc192
    have c2 := op_work_checkShortCiphertext ℓ w ijP.2.length
      (.pair (.snd .v1)
      .none) ρ_b rfl (by dsimp only [ρ_b, Expr.eval, Expr.v1, env_get_zero, env_get_succ]; exact le_rfl)
      (fun _ h => by dsimp only [ρ_b, Expr.eval] at h; cases h)
    dsimp only [ρ_b, capOkBytesExpr, exprWork, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at c1 c2 ⊢
    linarith
  refine (dynX_ite_le (B₀ := 18 * n + 55000) (B := 160 * n + 34700000000) hChk
    (fun _ => (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 148 * n + 34600000000)
      ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
      (fun _ => (dynX_ite_le (B₀ := 6 * n + 30000) (B := 142 * n + 33600000000)
        ((op_work_bytesLen ℓ w .v0 _ rfl (lt_of_le_of_lt hb_le hc192)).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
        (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj)
        (fun _ => (dynX_bind_ret_le (B₁ := 0) (B₂ := 130 * n + 33400000000) (ew0 _ _ rfl)
          (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0)
            (by have := hqIj false body (by linarith); dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Expr.v5, env_get_zero, env_get_succ]; linarith)
            (fun _ _ => by dsimp only [dynX]; exact ew0 _ _ rfl))).trans (by linarith))).trans (by linarith))
      (fun _ _ => (dynX_bind_ret_le (B₁ := 0) (B₂ := 142 * n + 33600000000) (ew0 _ _ rfl)
        (dynX_bind_query_le (B₁ := 142 * n + 33600000000) (B₂ := 0)
          (dynX_ijWrap_query_le ℓ w n isq.1 hwWin hℓ _ _ _ _
            rfl rfl rfl (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; linarith) hqIj)
          (fun _ _ => by dsimp only [dynX]; exact ew0 _ _ rfl))).trans (by linarith))).trans (by linarith))
    (fun _ => Nat.zero_le _)).trans (by linarith)

private theorem dynX_ijArmKeygen_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) (s : (cliAdapterKeygenStateTy S ℓ).denote)
      (qv isq rest1 rest2 rest3 : _)
    (ijP : (Ty.prod .bool (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote)
    (hisqFit : Fits w isq.1) (hi190 : isq.1 < 2 ^ 190) (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s.1)
    (hc_n : 9 * ijP.2.length + 7 ≤ n) (hc192 : ijP.2.length < 2 ^ 192) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT)
      (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil))))))) ≤ 218 * n +
        35000000000 := by
  have hqIj : ∀ p c', 9 * c'.length ≤ n + 2 → (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ij (isq.1,
    (p, c')) ≤ 130 * n + 33400000000 := fun p c' hc' =>
    by siteD_nonKi S, ℓ, w, hwWin, hQ, ij, e2eSiteD_ij_eq, (isq.1, (p, c')), (encode_bh_ij_len_le isq.1 p c' hi190 hc')
  by_cases hijF : ijP.1 = false
  · exact dynX_ijArmKeygen_false_le S ℓ w n hwWin hℓ s qv isq rest1 rest2 rest3 ijP hijF hc_n hc192 hqIj
  unfold cliAdapterIjArmKeygen
  refine (dynX_ite_le (B₀ := 0) (B := 218 * n + 35000000000) (ew0 _ _ rfl) (fun _ => ?_)
    (fun hF => by dsimp only [Expr.eval, Expr.v0, env_get_zero] at hF; exact False.elim (hijF hF))).trans (by linarith)
  refine (dynX_caseOpt_le (B₀ := 12 * n + 20000) (B := 206 * n + 34900000000)
    ((op_work_splitWhisperWire ℓ w (.snd .v0) _ rfl).trans
      (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
    (fun _ => ?_) (fun body hSW => ?_)).trans (by linarith)
  · refine (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 194 * n + 34800000000)
      ((op_work_parsePreKeyWire ℓ w (.snd .v0) _ rfl).trans
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
      (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj) fun out hPPK => ?_).trans (by linarith)
    have hin_le := (parsePreKeyWire_out_props ijP.2 out hPPK).2
    let ρ_o := Env.cons out (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))))
    have hChk : exprWork (e2eOpWeight ℓ w) (.and (capOkBytesExpr (.snd .v1))
        (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) (.some (.snd (.snd .v0)))))) ρ_o ≤ 18 * n + 55000 := by
      have c1 := op_work_bytesLen ℓ w (.snd .v1) ρ_o rfl hc192
      have c2 := op_work_checkShortCiphertext ℓ w ijP.2.length
        (.pair (.snd .v1) (.some (.snd
        (.snd .v0)))) ρ_o rfl (by dsimp only [ρ_o, Expr.eval, Expr.v1, env_get_zero, env_get_succ]; exact le_rfl)
        (fun _ h => by dsimp only [ρ_o, Expr.eval, Expr.v0, env_get_zero, env_get_succ] at h; rw [← Option.some.inj h]; exact hin_le)
      dsimp only [ρ_o, capOkBytesExpr, exprWork, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at c1 c2 ⊢
      linarith
    refine (dynX_ite_le (B₀ := 18 * n + 55000) (B := 176 * n + 34700000000) hChk
      (fun _ => (dynX_caseOpt_le (B₀ := 0) (B := 176 * n + 34700000000) (ew0 _ _ rfl) (fun _ =>
        Nat.zero_le _) fun inst hInst => ?_).trans (by linarith))
      (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj)).trans (by linarith)
    dsimp only [Expr.eval, Expr.v5, Expr.v6, env_get_zero, env_get_succ] at hInst
    have hhdrB := hInstBytes isq.1 hisqFit inst hInst
    refine (dynX_caseOpt_le (B₀ := 0) (B := 176 * n + 34700000000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun _ _ =>
      (dynX_ite_le (B₀ := 0) (B := 176 * n + 34700000000) (ew0 _ _ rfl)
        (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj) fun _ =>
        (dynX_caseOpt_le (B₀ := 12 * n + 2800000) (B := 160 * n + 34600000000)
          ((op_work_partneredInnerBytes ℓ w _ _
            rfl (by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ]; exact hhdrB)).trans
            (by dsimp only [Expr.eval, Expr.v3, env_get_zero, env_get_succ]; linarith))
          (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj) fun inner' hPib =>
            ?_).trans (by linarith)).trans (by linarith)).trans (by linarith)
    have hInLe : inner'.length ≤ ijP.2.length := partneredInnerBytes_length_le (ℓ := ℓ) (true, (inst.1.1,
      (inst.1.2.2.2, ijP.2))) inner' hPib
    exact (dynX_ite_le (B₀ := 6 * n + 30000) (B := 154 * n + 34500000000)
      ((op_work_bytesLen ℓ w .v0 _ rfl (lt_of_le_of_lt hInLe hc192)).trans
        (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
      (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj) fun _ =>
      (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 142 * n + 33600000000)
        ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
        (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0)
          (by have := hqIj true inner' (by linarith); dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) (fun _ _ => le_rfl)).trans (by linarith))
        (fun _ _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj)).trans (by linarith)).trans (by linarith)
  · have hb_le := splitWhisperWire_length_le ijP.2 body hSW
    let ρ_b := Env.cons body (.cons ijP (.cons rest3 (.cons rest2 (.cons rest1 (.cons isq (.cons s (.cons qv .nil)))))))
    have hChk : exprWork (e2eOpWeight ℓ w)
      (.and (capOkBytesExpr (.snd .v1)) (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none))) ρ_b ≤
      18 * n + 55000 := by
      have c1 := op_work_bytesLen ℓ w (.snd .v1) ρ_b rfl hc192
      have c2 := op_work_checkShortCiphertext ℓ w ijP.2.length
        (.pair (.snd .v1)
        .none) ρ_b rfl (by dsimp only [ρ_b, Expr.eval, Expr.v1, env_get_zero, env_get_succ]; exact le_rfl)
        (fun _ h => by dsimp only [ρ_b, Expr.eval] at h; cases h)
      dsimp only [ρ_b, capOkBytesExpr, exprWork, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at c1 c2 ⊢
      linarith
    exact (dynX_ite_le (B₀ := 18 * n + 55000) (B := 160 * n + 34700000000) hChk
      (fun _ => (dynX_caseOpt_le (B₀ := 12 * n + 2700000) (B := 148 * n + 34600000000)
        ((op_work_parsePreKeyWire ℓ w .v0 _ rfl).trans
          (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
        (fun _ => (dynX_ite_le (B₀ := 6 * n + 30000) (B := 142 * n + 33600000000)
          ((op_work_bytesLen ℓ w .v0 _ rfl (lt_of_le_of_lt hb_le hc192)).trans
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith))
          (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj)
          (fun _ => (dynX_bind_query_le (B₁ := 130 * n + 33400000000) (B₂ := 0)
            (by have := hqIj true body (by linarith); dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v5, env_get_zero, env_get_succ]; linarith) (fun _ _ => le_rfl)).trans (by linarith))).trans (by linarith))
        (fun _ _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj)).trans (by linarith))
      (fun _ => by dx_ijW ℓ, w, n, isq, hwWin, hℓ, hqIj)).trans (by linarith)

private theorem e2eSiteD_ki_translateDown_le (S : Setup) (ℓ w n : ℕ) (hwWin : RAMWordWindow w)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (gq : (BhCliGA S ℓ).Domain) {Γ : List (Ty (e2eSig ℓ))} (ρ : Env Γ)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (q_ki : KeyIndQuery S) (hgq_eq : gq = .inl (.inl q_ki)) (hlen : (BitCodec.encode gq).length ≤ n)
    (he : e.eval ρ = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki) :
    (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ki
      ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ) ≤ 97 * (n + 1) + 60000006 := by
  rw [e2eSiteD_ki_eq]
  have hEv := eval_translateKeyIndQDownExpr_local (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT :=
    x25519EncT) e ρ q_ki he
  have hxq := hQ.1 ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ)
  have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ki)))
      ((translateKeyIndQDownExpr (decT := x25519DecT) (encT := x25519EncT) e).eval ρ))).length ≤ n + 1 := by
    change (true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki _)).length ≤ n + 1
    rw [List.length_cons,
      show bhAdapterToQ S ℓ X25519Pt .ki ((translateKeyIndQDownExpr (decT := x25519DecT) (encT :=
      x25519EncT) e).eval ρ) =
      .inl (.inl (translateKeyIndQDownPure
        q_ki)) by dsimp only [bhAdapterToQ]; rw [reductionDsl_keyIndQdec_eq_costed, hEv]]
    have : (BitCodec.encode (Sum.inl (Sum.inl (translateKeyIndQDownPure q_ki)) : (BhGA S ℓ).Domain)).length =
      (BitCodec.encode gq).length := by
      rw [hgq_eq]
      change (false :: false :: BitCodec.encode (translateKeyIndQDownPure q_ki)).length =
        (false :: false :: BitCodec.encode q_ki).length
      simp only [List.length_cons, encode_translateKeyIndQDownPure_len]
    omega
  linarith

private theorem dynX_send_wrap_le {ℓ w : ℕ} (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))} {tL tR1 tR2 tσ : Ty (e2eSig ℓ)}
    {b1 b2 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .bool}
    {instE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (adapterInstMetaT (ℓ := ℓ))}
    {ctE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.B 32)}
    {sE : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ tσ} (ρ : Env Γ)
    (hb1 : noOps b1 = true) (hb2 : noOps b2 = true) (hi : noOps instE = true) (hc : noOps ctE =
      true) (hs : noOps sE = true)
    (hhdrB : HdrBytesBounded 15000 (instE.eval ρ).1.2.2.2) (hct95 : (ctE.eval ρ).length ≤ 9500000) :
    exprWork (e2eOpWeight ℓ w) (.pair (.inr (t := tL) (.pair (.some (.ite b1 (adapterPureOp .wrapWhisperWire ctE)
      (.ite b2 (adapterPureOp .wrapWhisperWire ctE)
        (adapterPureOp .wrapPreKeyWire (.pair (.fst (.fst instE)) (.pair (.snd (.snd (.snd (.fst instE)))) ctE))))))
      (.pair (.none (t := tR1)) (.none (t := tR2))))) sE) ρ ≤ 3000000000 := by
  have w1 : exprWork (e2eOpWeight ℓ w) (adapterPureOp .wrapWhisperWire ctE) ρ ≤ 2000000000 :=
    (op_work_wrapWhisperWire ℓ w hℓ ctE ρ hc).trans (by linarith)
  have w2 : exprWork (e2eOpWeight ℓ w)
    (adapterPureOp .wrapPreKeyWire (.pair (.fst (.fst instE)) (.pair (.snd (.snd (.snd (.fst instE)))) ctE))) ρ ≤
    2000000000 :=
    (op_work_wrapPreKeyWire_gen ℓ w 9500000 hℓ (.pair (.fst (.fst instE)) (.pair (.snd (.snd (.snd
      (.fst instE)))) ctE)) ρ
      (by simp only [noOps, hi, hc, Bool.and_self]) hhdrB hct95).trans (by linarith)
  exact (exprWork_pair_le (B₁ := 2000000000) (B₂ := 0) (exprWork_inr_le (exprWork_pair_le (B₁ := 2000000000) (B₂ := 0)
    (exprWork_some_le ((exprWork_ite_le (B₀ := 0) (B := 2000000000) (ew0 b1 ρ hb1) w1
      ((exprWork_ite_le (B₀ := 0) (B := 2000000000) (ew0 b2 ρ hb2) w1 w2).trans (by omega))).trans (by omega)))
    (ew0 _ _ rfl))) (ew0 sE ρ hs)).trans (by omega)

private theorem dynX_e2e_handle_keygen_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (s₀ : (cliAdapterKeygenStateTy S ℓ).denote) (hDrvBytes : DrvKeygenBytesOK S ℓ w s₀.2.2)
    (hInstBytes : InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hOrigBytes : ∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2)
    {gq : (BhCliGA S ℓ).Domain} (hlen : (BitCodec.encode gq).length ≤ n) :
    dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s₀ (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) ≤
      16000 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost + 220 * n + 125000000000 := by
  obtain ⟨hqSub2, hnIOFit, _, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have hn192 : n < 2 ^ 192 :=
    lt_of_lt_of_le (lt_of_le_of_lt hn_le_nIO hnIOFit) (Nat.pow_le_pow_right (by decide) hwWin.2)
  have h190 : 2 ^ (w - 2) ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) (by have := hwWin.2; omega)
  have hqStartFit : Fits w qStart :=
    lt_of_le_of_lt hqSub2 (Nat.pow_lt_pow_right (by decide) (by have := hwWin.1; omega))
  obtain ⟨_, _, hSmLen⟩ := qenc_clampSatGq_props hwWin hℓ (lt_of_le_of_lt hn_le_nIO hnIOFit)
    (le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)) gq hlen
  obtain ⟨hKi, _, hTr, hCh, _, _, hCr⟩ := hA
  have hCostGe := cliAdapterHop1KeygenHandle_cost_ge S ℓ b qStart
  let hc := (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
  let B_tot := 16000 * hc + 220 * n + 125000000000
  generalize hqv_def : (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq) = qv
  change dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) (.cons s₀ (.cons qv .nil)) ≤ B_tot
  unfold cliAdapterHop1KeygenHandle
  refine (dynX_caseSum_le (B₀ := 0) (B := B_tot) (ew0 _ _ rfl) (fun kc hqv => ?_) (fun isq hisq =>
    ?_)).trans (by linarith)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
    unfold cliAdapterKiOrCtlArmHop1Keygen
    refine (dynX_caseSum_le (B₀ := 0) (B := B_tot) (ew0 _ _ rfl) (fun kq hkc => ?_) (fun sid hkc =>
      ?_)).trans (by linarith)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkc
      obtain ⟨q_ki, hgq_eq,
        rfl⟩ : ∃ q_ki, gq = .inl (.inl q_ki) ∧ kq = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki := by
        rw [← hqv_def, hkc] at hqv
        rcases gq with (q_ki | _) | _ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hqv
        · exact ⟨q_ki, rfl, Sum.inl.inj (Sum.inl.inj hqv.symm)⟩
        · cases hqv
        · cases hqv
      have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ki
          (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki) ≤ 97 * (n + 1) + 60000006 := by
        rw [e2eSiteD_ki_eq]
        have hxq := hQ.1 (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki)
        have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ki)))
            (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki))).length ≤ n + 1 := by
          change (true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki _)).length ≤ n + 1
          rw [List.length_cons]
          have := encode_bh_ki_len_le q_ki hgq_eq hlen
          omega
        linarith
      refine (dynX_ite_le (B₀ := 0) (B := M_id_on S b * 10000 + 97 * (n + 1) +
        90000000) (le_of_eq (exprWork_isRoQueryExpr_zero .v0 _ rfl))
        (fun _ => (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60000006) (B₂ := 0)
          (by dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith) (fun _ _ =>
            le_rfl)).trans (by linarith))
        (fun _ => (dynX_ite_le (B₀ := M_id_on S b * 10000) (B := 97 * (n + 1) + 90000000)
          (exprWork_isUninitGenOpkExpr_le S b ℓ w hS (.snd (.snd .v2)) .v0 _ rfl rfl)
          (fun _ => Nat.zero_le _) fun _ => (dynX_caseSum_le (B₀ := 0) (B := 97 * (n + 1) + 90000000) (ew0 _ _ rfl)
            (fun u hEqU => ?_) (fun rest hEqR =>
              ?_)).trans (by linarith)).trans (by linarith))).trans (by dsimp only [B_tot, hc]; linarith)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqU
        refine (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60000006) (B₂ := 24000000)
          (by dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]; rw [← hEqU]; linarith)
            fun kr hkr => ?_).trans (by linarith)
        have hkrLen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w (hwPos hwWin) A _ kr).1 hkr)
        refine (dynX_caseSum_le (B₀ := 0) (B := 24000000) (ew0 _ _ rfl) (fun _ _ => Nat.zero_le _) fun _ _ =>
          (dynX_caseSum_le (B₀ := 0) (B := 24000000) (ew0 _ _ rfl)
            (fun _ _ => (dynX_bind_sample_le (B₁ := 6) (B₂ :=
              12000000) (by dsimp only [e2eSiteD, exprWork]; omega) fun _ => by
              dsimp only [dynX]
              exact (Nat.add_le_add (ew0 _ _ rfl) (Nat.add_le_add (ew0 _ _ rfl) (Nat.add_le_add (ew0 _ _ rfl)
                (Nat.add_le_add (Nat.add_le_add (ew0 _ _ rfl) (Nat.add_le_add (Nat.add_le_add (ew0 _ _ rfl)
                  (Nat.add_le_add (ew0 _ _ rfl) (exprWork_bv256LowU32Expr_le ℓ w .v0 _ rfl))) (ew0 _ _ rfl))) (ew0 _ _ rfl))))).trans (by linarith)).trans (by linarith))
            (fun _ _ => by
              dsimp only [dynX]
              exact (Nat.add_le_add (exprWork_translateKeyIndRUpExpr_le ℓ w .v2 _ rfl (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hkrLen)) (ew0 _ _ rfl)).trans (by linarith))).trans (by linarith)).trans (by linarith)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hEqR
        refine (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60100000) (B₂ := 24000000) ?_
          fun kr hkr => by
            have hkrLen := hKi _ kr ((e2eAnsPred_ki_iff S ℓ w (hwPos hwWin) A _ kr).1 hkr)
            dsimp only [dynX]
            exact (Nat.add_le_add (exprWork_translateKeyIndRUpExpr_le ℓ w .v0 _ rfl (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact hkrLen))
              (Nat.add_le_add (ew0 _ _ rfl) (Nat.add_le_add (ew0 _ _ rfl)
                (exprWork_stepBaseMirrorKeygenNonInitExpr_le S b ℓ w (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0 _
                  rfl (exprWork_translateKeyIndQDownExpr_le ℓ w (.inr .v1) _ rfl) rfl)))).trans (by linarith)).trans (by linarith)
        exact (Nat.add_le_add (exprWork_translateKeyIndQDownExpr_le ℓ w _ _ rfl)
          (e2eSiteD_ki_translateDown_le S ℓ w n hwWin qc hQ gq _ _ q_ki hgq_eq hlen
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact hEqR.symm))).trans (by clear * -; omega)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkc
      obtain ⟨cq, hgq_eq,
        rfl⟩ : ∃ cq, gq = .inl (.inr cq) ∧ sid = CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq) := by
        rw [← hqv_def, hkc] at hqv
        rcases gq with (_ | cq) | _ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hqv
        · cases hqv
        · exact ⟨cq, rfl, Sum.inr.inj (Sum.inl.inj hqv.symm)⟩
        · cases hqv
      have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x +
        6)).q .ctl (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) (bhCtlUnStart cq)) ≤ 130 * (n + 1) + 33300000000 := by
        siteD_nonKi S, ℓ, w, hwWin, hQ, ctl, e2eSiteD_ctl_eq, (CryptoVerification.E2E.Costed.sidV (ℓ :=
          ℓ) (bhCtlUnStart cq)), (encode_bh_ctl_len_le cq hgq_eq hlen)
      exact (dynX_bind_query_le (B₁ := 130 * (n + 1) + 33300000000) (B₂ := 16000 * hc + 200000)
        (by dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]; linarith)
        (fun _ _ => (dynX_caseOpt_le (B₀ := 0) (B := 16000 * hc + 200000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _)
          (fun _ _ => (dynX_caseOpt_le (B₀ := 16000 * hc + 200000) (B := 0)
            (exprWork_guardPromoteKeygenExpr_le S ℓ b qStart w hwWin hS (.snd
              (.snd .v4)) .v2 _
              rfl rfl (by dsimp only [Expr.eval, Expr.v4, env_get_zero, env_get_succ]; exact hDrvBytes))
            (fun _ => le_rfl) (fun _ _ =>
              le_rfl)).trans (by linarith))).trans (by linarith))).trans (by dsimp only [B_tot]; linarith)
  · dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hisq
    refine (dynX_ite_le (B₀ := 0) (B := B_tot) (ew0 _ _ rfl) (fun hlt_b => ?_) (fun _ =>
      Nat.zero_le _)).trans (by linarith)
    dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hlt_b
    have hlt := of_decide_eq_true hlt_b
    have hisqFit : Fits w isq.1 := lt_trans hlt hqStartFit
    have hi190 : isq.1 < 2 ^ 190 := lt_of_lt_of_le hlt (hqSub2.trans h190)
    obtain ⟨idx, sq, hgq_eq, hisq_eq⟩ : ∃ idx sq, gq = .inr ⟨idx, sq⟩ ∧
        isq = (min idx (2 ^ (w - 2)), CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq) := by
      rw [← hqv_def] at hisq
      rcases gq with (_ | _) | ⟨idx, sq⟩ <;> dsimp only [clampSatGq, e2eAdapterCodec] at hisq
      · cases hisq
      · cases hisq
      · exact ⟨idx, sq, rfl, Sum.inr.inj hisq.symm⟩
    obtain ⟨hdl_c, hij_c⟩ := hSmLen idx sq hgq_eq
    unfold cliAdapterSmDispatchKeygen
    refine (dynX_caseSum_le (B₀ := 0) (B := B_tot) (ew0 _ _ rfl) (fun trP _ => ?_) (fun rest1 hsq1 =>
      ?_)).trans (by linarith)
    · unfold cliAdapterTrArmKeygen
      refine (dynX_caseOpt_le (B₀ := 0) (B := 40000000000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun inst hInst =>
        ?_).trans (by dsimp only [B_tot]; linarith)
      dsimp only [Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hInst
      have hhdrB := hInstBytes isq.1 hisqFit inst hInst
      have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .tr (isq.1, trP) ≤ 36000000000 := by
        siteD_nonKi S, ℓ, w, hwWin, hQ, tr, e2eSiteD_tr_eq, (isq.1, trP), (encode_bh_tr_len_le (S := S) (ℓ := ℓ) (isq.1,
          trP) hi190)
      exact (dynX_bind_query_le (B₁ := 36000000000) (B₂ := 3000000000)
        (by dsimp only [exprWork, Expr.eval, Expr.v1, Expr.v2, env_get_zero, env_get_succ]; linarith)
        fun y hy => (dynX_caseOpt_le (B₀ := 0) (B := 3000000000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun ct hct => by
          dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hct
          rw [hct] at hy
          dsimp only [dynX]
          exact dynX_send_wrap_le hℓ _ rfl rfl rfl rfl rfl (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hhdrB)
            (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact ct_len_le_9500000 hℓ (hTr _ (some ct) ((e2eAnsPred_tr_iff S ℓ w (hwPos hwWin) A _ (some ct)).1 hy)))).trans (by linarith)).trans (by linarith)
    · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq1
      refine (dynX_caseSum_le (B₀ := 0) (B := B_tot) (ew0 _ _ rfl) (fun chP _ => ?_) (fun rest2 hsq2 =>
        ?_)).trans (by linarith)
      · unfold cliAdapterChArmKeygen
        refine (dynX_caseOpt_le (B₀ := 0) (B := 40000000000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun inst hInst =>
          ?_).trans (by dsimp only [B_tot]; linarith)
        dsimp only [Expr.eval, Expr.v2, Expr.v3, env_get_zero, env_get_succ] at hInst
        have hhdrB := hInstBytes isq.1 hisqFit inst hInst
        have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .ch (isq.1, chP) ≤ 36000000000 := by
          siteD_nonKi S, ℓ, w, hwWin, hQ, ch, e2eSiteD_ch_eq, (isq.1,
            chP), (encode_bh_ch_len_le (S := S) (ℓ := ℓ) (isq.1, chP) hi190)
        exact (dynX_bind_query_le (B₁ := 36000000000) (B₂ := 3000000000)
          (by dsimp only [exprWork, Expr.eval, Expr.v1, Expr.v3, env_get_zero, env_get_succ]; linarith)
          fun y hy =>
            (dynX_caseOpt_le (B₀ := 0) (B := 3000000000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun ct hct => by
            dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hct
            rw [hct] at hy
            dsimp only [dynX]
            exact dynX_send_wrap_le hℓ _ rfl rfl rfl rfl rfl (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hhdrB)
              (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; exact ct_len_le_9500000 hℓ (hCh _ (some ct) ((e2eAnsPred_ch_iff S ℓ w (hwPos hwWin) A _ (some ct)).1 hy)))).trans (by linarith)).trans (by linarith)
      · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq2
        refine (dynX_caseSum_le (B₀ := 0) (B := B_tot) (ew0 _ _ rfl) (fun dlP hsq3 => ?_) (fun rest3 hsq3 =>
          ?_)).trans (by linarith)
        · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq3
          have hc_n :=
            hdl_c dlP.1 dlP.2
            (by rw [show CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = isq.2 from (congrArg Prod.snd hisq_eq).symm, hsq1, hsq2, hsq3])
          exact (dynX_dlArmKeygen_le S ℓ w n hwWin hℓ hQ s₀ qv isq rest1 rest2 dlP hisqFit hi190 hInstBytes
            hOrigBytes hc_n (lt_of_le_of_lt (by omega) hn192)).trans (by dsimp only [B_tot]; linarith)
        · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq3
          refine (dynX_caseSum_le (B₀ := 0) (B := B_tot) (ew0 _ _ rfl) (fun ijP hsq4 => ?_) (fun crP _ =>
            ?_)).trans (by linarith)
          · dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hsq4
            have hc_n :=
              hij_c ijP.1 ijP.2
              (by rw [show CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = isq.2 from (congrArg Prod.snd hisq_eq).symm, hsq1, hsq2, hsq3, hsq4])
            exact (dynX_ijArmKeygen_le S ℓ w n hwWin hℓ hQ s₀ qv isq rest1 rest2 rest3 ijP hisqFit hi190 hInstBytes hc_n
              (lt_of_le_of_lt (by omega) hn192)).trans (by dsimp only [B_tot]; linarith)
          · unfold adapterCrArm
            refine (dynX_caseOpt_le (B₀ := 0) (B := 125000000000) (ew0 _ _ rfl) (fun _ =>
              Nat.zero_le _) fun inst hInst => ?_).trans (by dsimp only [B_tot]; linarith)
            dsimp only [Expr.eval, Expr.v4, Expr.v5, env_get_zero, env_get_succ] at hInst
            have hhdrB := hInstBytes isq.1 hisqFit inst hInst
            have hqW : (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6)).q .cr (isq.1, crP) ≤ 33500000000 := by
              siteD_nonKi S, ℓ, w, hwWin, hQ, cr, e2eSiteD_cr_eq, (isq.1,
                crP), (encode_bh_cr_len_le (S := S) (ℓ := ℓ) isq.1 crP hi190)
            exact (dynX_bind_query_le (B₁ := 33500000000) (B₂ := 91000000000)
              (by dsimp only [exprWork, Expr.eval, Expr.v1, Expr.v5, env_get_zero, env_get_succ]; linarith)
              fun y hy =>
                (dynX_caseOpt_le (B₀ := 0) (B := 91000000000) (ew0 _ _ rfl) (fun _ => Nat.zero_le _) fun gSt hgSt => by
                dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hgSt
                rw [hgSt] at hy
                have hg_bits := hCr _ (some gSt) ((e2eAnsPred_cr_iff S ℓ w (hwPos hwWin) A _ (some gSt)).1 hy)
                have hs : (BitCodec.encode (some gSt)).length = (BitCodec.encode gSt).length + 1 := List.length_cons
                dsimp only [dynX]
                exact (Nat.add_le_add (Nat.add_le_add (ew0 _ _ rfl) (Nat.add_le_add (ew0 _ _ rfl)
                  (op_work_encodeSessionRecord ℓ w hℓ _ _ rfl (by dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]; exact hhdrB) (by dsimp only [Expr.eval, Expr.v0, env_get_zero]; linarith)))) (ew0 _ _ rfl)).trans (by linarith)).trans (by linarith)).trans (by linarith)

private theorem kind0_budget_arith_keygen {w n ℓ qep cA hc xs k16 : ℕ}
    (hw : w ≤ 192) (_hℓ : ℓ < 10 ^ 6) (hcA : cA ≤ hc)
    (hxs : xs ≤ 16000 * hc + 220 * n + 125000000000) (hk16 : k16 = 16384) :
    (bhQueryTD w n + 5) + (35 * cA + xs) + (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
      k16 * hc + 600 * (sessionIOBound ℓ qep n + 1) := by
  have : 35 * hc + 16000 * hc ≤ k16 * hc := by
    rw [hk16]
    omega
  unfold bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack
  linarith

end StepBudgetsE2E

/-! ## §4. Public `cliAdapterHop1KeygenPureSat` WireQDom, Response-Bits, `CompXB`, & Step-Budget Wrappers -/

section PureSatPublicWrappers

private abbrev satStateTyLocal (S : Setup) (ℓ : ℕ) : Ty (atomicSig ℓ X25519Pt) :=
  mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterKeygenStateTy S ℓ)

private theorem rho_finish_keygen_local (S : Setup) (ℓ : ℕ) (s : (satStateTyLocal S ℓ).denote) (bOut : Bool) :
    (Env.cons s (.cons bOut .nil) : Env [satStateTyLocal S ℓ, .bool]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) (.cons bOut .nil) : Env
        [cliAdapterKeygenStateTy S ℓ, .bool]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s).symm rfl

private theorem rho_handle_keygen_local (S : Setup) (ℓ w : ℕ) (s : (satStateTyLocal S ℓ).denote)
    (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) : Env [satStateTyLocal S ℓ,
      (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
        (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil) :
        Env [cliAdapterKeygenStateTy S ℓ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s).symm
    (congrArg₂ Env.cons (qenc_sat_eq_toAtomicVal S ℓ w gq) rfl)

private theorem hop1Keygen_wireQDom_init_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) {σ : Ty (atomicSig ℓ X25519Pt)}
    {initC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [.unit] (.prod .unit σ)}
    (hσ : σ = satStateTyLocal S ℓ)
    (hInit : initC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [.unit] (.prod .unit τ))
      (fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init) hσ.symm) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0) (wireEval initC (.cons () .nil)) := by
  cases hσ
  rw [hInit]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A (hop1DomPred S ℓ w nIO hw0)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1 (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1
      (.cons () .nil)).2 trivial

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.init`. -/
theorem hop1Keygen_wireQDom_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init (.cons () .nil)) :=
  hop1Keygen_wireQDom_init_of S ℓ b qStart w nIO hw0 A rfl (pSatKeygen_init_eq_fullLiftC S ℓ b qStart w hw0)

private theorem hop1Keygen_wireQDom_finish_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) {σ : Ty (atomicSig ℓ X25519Pt)}
    {finC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [σ, .bool] .bool}
    (hσ : σ = satStateTyLocal S ℓ)
    (hFin : finC = Eq.rec (motive := fun τ _ => Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [τ,
      .bool] .bool)
      (fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish) hσ.symm) :
    ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval finC (.cons s (.cons bOut .nil))) := by
  cases hσ
  rw [hFin]
  intro s bOut
  rw [rho_finish_keygen_local S ℓ s bOut]
  exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A (hop1DomPred S ℓ w nIO hw0)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
      (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).2 trivial

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.finish`. -/
theorem hop1Keygen_wireQDom_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish (.cons s (.cons bOut .nil))) :=
  hop1Keygen_wireQDom_finish_of S ℓ b qStart w nIO hw0 A rfl (pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w hw0)

private theorem hop1Keygen_wireQDom_handle_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))) {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop} (hσ : σ = satStateTyLocal S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (isKM : Bool) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), ReachP m s → (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (cond isKM (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
          (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin)))
        (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  cases hσ
  rw [hHandle]
  intro _ s gq _ hlen
  rw [rho_handle_keygen_local S ℓ w s gq]
  cases isKM <;> exact (wireQDom_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
      (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2
    (by first | exact wireQDom_e2e_handle_keygen S ℓ qep b qStart qDR w n hwWin hℓ hWC A _ hlen
              | exact wireQDom_e2e_handle_kindMatch_keygen S ℓ qep b qStart qDR w n hwWin hℓ hWC A _ hlen)

/-- `WireQDom` on `cliAdapterHop1KeygenPureSat.handle` (polymorphic in any `ReachP`). -/
theorem hop1Keygen_wireQDom_handle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) :=
  hop1Keygen_wireQDom_handle_of S ℓ qep b qStart qDR w n hwWin hℓ hWC A (ReachP := ReachP) rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin)) false

/-- Kind-matched `WireQDom` on `cliAdapterHop1KeygenPureSat.handle` (polymorphic in any `ReachP`). -/
theorem hop1Keygen_wireQDom_handle_kindMatch (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin)))
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) :=
  hop1Keygen_wireQDom_handle_of S ℓ qep b qStart qDR w n hwWin hℓ hWC A (ReachP := ReachP) rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin)) true

private theorem hop1Keygen_resp_bits_le_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop} (B : (BhCliGA S ℓ).Domain → ℕ)
    (hB : ∀ gq, cliHop1KeygenTightRespBound S ℓ gq ≤ B gq) (hσ : σ = satStateTyLocal S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), ReachP m s → (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤ B gq := by
  cases hσ
  rw [hHandle]
  intro _ s gq _ _ v hv
  rw [rho_handle_keygen_local S ℓ w s gq] at hv
  obtain ⟨y, hy, hv_eq⟩ := (gsupp_fullLiftC_samp_iff S ℓ w (hwPos hwWin) A _
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
      (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _ v).1 hv
  have hv1 : v.1 = toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).R y.1 := congrArg Prod.fst hv_eq
  rw [hv1, rdec_sat_toAtomicVal S ℓ w gq y.1]
  exact (resp_bits_e2e_handle_keygen S ℓ b qStart w hwWin hA _ gq hy).trans (hB gq)

/-- Response bit-length bound `≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23` on `cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_resp_bits_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          18 * ℓ + 2 ^ 26 + 2 ^ 23 :=
  hop1Keygen_resp_bits_le_of S ℓ b qStart w n hwWin hA (ReachP := ReachP)
    (fun _ => 18 * ℓ + 2 ^ 26 + 2 ^ 23) (cliHop1KeygenTightRespBound_le_uniform S ℓ) rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

/-- Per-query response bit-length bound `≤ cliGameAnsBudget S ℓ qep gq` on
`cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_resp_bits_le_ansBound (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) :
    ∀ m s (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliGameAnsBudget S ℓ qep gq :=
  hop1Keygen_resp_bits_le_of S ℓ b qStart w n hwWin hA (ReachP := ReachP)
    (cliGameAnsBudget S ℓ qep) (cliHop1KeygenTightRespBound_le_cliGameAnsBudget S ℓ qep) rfl
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

/-- `CompXB` for `cliAdapterHop1KeygenPureSat.init`. -/
theorem hop1Keygen_compXB_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    CompXB A E EC P_sat.init (exactX A E EC P_sat.init) :=
  compXB_exactX_on A (hop1EMF ℓ w) (concreteExtCodeC (O :=
    atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) _ (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init

/-- `CompXB` for `cliAdapterHop1KeygenPureSat.finish`. -/
theorem hop1Keygen_compXB_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    CompXB A E EC P_sat.finish (exactX A E EC P_sat.finish) :=
  compXB_exactX_on A (hop1EMF ℓ w) (concreteExtCodeC (O :=
    atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) _ (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).finish

/-- `CompXB` for `cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_compXB_handle (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    CompXB A E EC P_sat.handle (exactX A E EC P_sat.handle) :=
  compXB_exactX_on A (hop1EMF ℓ w) (concreteExtCodeC (O :=
    atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc)
    (hop1ActiveAns_finite hwWin hA) _ (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle

private theorem hop1Keygen_exactX_init_le_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) {σ : Ty (atomicSig ℓ X25519Pt)}
    {initC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [.unit] (.prod .unit σ)}
    (hσ : σ = satStateTyLocal S ℓ)
      (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) initC)
    (hInit : initC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [.unit] (.prod .unit τ))
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init) hσ.symm) :
    exactX A (hop1EMF ℓ w) (concreteExtCodeC (O :=
      atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc) initC (.cons () .nil) ≤ 50000 := by
  refine (hop1Keygen_exactX_le_dynX hwWin hA qc initC hU (.cons () .nil)).trans ?_
  cases hσ
  rw [hInit]
  let ρ0 : Env [Ty.unit (S := e2eSig ℓ)] := Env.cons (t := .unit) () .nil
  rw [show (.cons () .nil : Env [Ty.unit (S := atomicSig ℓ X25519Pt)]) = mapEnv ιSort (toDen ℓ X25519Pt) ρ0 from rfl]
  exact (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
      (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 ρ0).trans_le
    (by dsimp only [cliAdapterHop1KeygenProg, dynX]; rw [exprWork_eq_zero_of_noOps _ _ _ rfl]; exact Nat.zero_le _)

/-- `exactX ≤ 50000` on `cliAdapterHop1KeygenPureSat.init`. -/
theorem hop1Keygen_exactX_init_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    exactX A E EC P_sat.init (.cons () .nil) ≤ 50000 :=
  hop1Keygen_exactX_init_le_of S ℓ b qStart w hwWin hA qc rfl
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init
    (pSatKeygen_init_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem hop1Keygen_exactX_finish_le_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) {σ : Ty (atomicSig ℓ X25519Pt)}
    {finC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [σ, .bool] .bool}
    (hσ : σ = satStateTyLocal S ℓ)
      (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) finC)
    (hFin : finC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) [τ, .bool] .bool)
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish) hσ.symm) :
    ∀ s bOut, exactX A (hop1EMF ℓ w) (concreteExtCodeC (O :=
      atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc) finC (.cons s (.cons bOut .nil)) ≤ 5000 := by
  intro s bOut
  refine (hop1Keygen_exactX_le_dynX hwWin hA qc finC hU (.cons s (.cons bOut .nil))).trans ?_
  cases hσ
  rw [hFin, rho_finish_keygen_local S ℓ s bOut]
  exact (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
      (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).trans_le
    (by dsimp only [cliAdapterHop1KeygenProg, dynX]; rw [exprWork_eq_zero_of_noOps _ _ _ rfl]; exact Nat.zero_le _)

/-- `exactX ≤ 5000` on `cliAdapterHop1KeygenPureSat.finish`. -/
theorem hop1Keygen_exactX_finish_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    ∀ s bOut, exactX A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000 :=
  hop1Keygen_exactX_finish_le_of S ℓ b qStart w hwWin hA qc rfl
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).finish
    (pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))

private theorem hop1Keygen_step_budget_kind1_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    (hσ : σ = satStateTyLocal S ℓ)
      (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) handleC)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (hcRo : ∀ (s : σ.denote) (sec : SignalPqxdh.Bytes),
      costAtS handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        200) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let XS := exactX A E EC handleC
    ∀ (s : σ.denote) (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 → (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS handleC ρ + XS ρ) + (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KFuel1 (sessionIOBound ℓ qep n) := by
  dsimp only
  intro s gq hKind hlen
  obtain ⟨sec, rfl⟩ := bhQueryKind_eq_one_iff gq hKind
  refine kind1_budget_arith hwWin.2 (hcRo s sec) ?_ rfl rfl
  refine (hop1Keygen_exactX_le_dynX hwWin hA qc handleC hU _).trans ?_
  cases hσ
  rw [hHandle, rho_handle_keygen_local S ℓ w s (.inl (.inl (.roQuery sec)))]
  refine (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
      (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).trans_le ?_
  let kq := CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) (KeyIndQuery.roQuery (S := S) sec)
  change dynX (e2eAnsPred S ℓ w (hwPos hwWin) A) (e2eSiteD S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6))
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) (.cons _ (.cons (.inl (.inl kq)) .nil)) ≤ _
  unfold cliAdapterHop1KeygenHandle
  refine (dynX_caseSum_le (B₀ := 0) (B := 97 * (n + 1) + 60000006) (ew0 _ _ rfl)
    (fun kc hqv => ?_) (fun _ h => by dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at h; cases h)).trans
      (by linarith)
  dsimp only [Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hqv
  cases Sum.inl.inj hqv.symm
  unfold cliAdapterKiOrCtlArmHop1Keygen
  refine (dynX_caseSum_le (B₀ := 0) (B := 97 * (n + 1) + 60000006) (ew0 _ _ rfl)
    (fun kq' hkc => ?_) (fun _ h => by dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at h; cases h)).trans
      (by linarith)
  dsimp only [Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hkc
  cases Sum.inl.inj hkc.symm
  refine (dynX_ite_le (B₀ := 0) (B := 97 * (n + 1) + 60000006) (le_of_eq (exprWork_isRoQueryExpr_zero .v0 _ rfl))
    (fun _ => (dynX_bind_query_le (B₁ := 97 * (n + 1) + 60000006) (B₂ :=
      0) ?_ (fun _ _ => by dsimp only [dynX]; exact ew0 _ _ rfl)).trans (by linarith))
    (fun hfalse => by dsimp only [kq, isRoQueryExpr, CryptoVerification.E2E.Costed.keyIndQenc, Expr.eval, Expr.v0, env_get_zero, env_get_succ] at hfalse; cases hfalse)).trans (by linarith)
  dsimp only [exprWork, Expr.eval, Expr.v0, env_get_zero, env_get_succ]
  rw [Nat.zero_add, e2eSiteD_ki_eq S ℓ w (hwPos hwWin) (fun g x => qc.XQ g x + 6) kq]
  have hxq := hQ.1 kq
  have hbij : (BitCodec.encode ((adapterWireBijR S ℓ w (hwPos hwWin)).toQ (.inl (.inr (.inr .ki))) kq)).length ≤
    n + 1 := by
    change (true :: BitCodec.encode (bhAdapterToQ S ℓ X25519Pt .ki kq)).length ≤ n + 1
    rw [List.length_cons]
    dsimp only [kq]
    have := encode_bh_ki_len_le (KeyIndQuery.roQuery (S := S) sec) rfl hlen
    omega
  linarith

/-- Kind-1 (`roQuery`) per-step budget on `cliAdapterHop1KeygenPureSat.handle`. -/
theorem hop1Keygen_step_budget_kind1 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let XS := exactX A E EC P_sat.handle
    ∀ (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain),
      bhQueryKind gq = 1 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + XS ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KFuel1 (sessionIOBound ℓ qep n) :=
  hop1Keygen_step_budget_kind1_of S ℓ qep b qStart w n hwWin hA hQ rfl
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))
    (cliAdapterHop1KeygenPureSat_costAtS_roQuery_le S ℓ b qStart w (hwPos hwWin))

private theorem hop1Keygen_step_budget_kind0_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))} (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    {ReachP : ℕ → σ.denote → Prop} (hσ : σ = satStateTyLocal S ℓ)
    (hR : ∀ m s, ReachP m s →
      let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) (castDen hσ s)
      DrvKeygenBytesOK S ℓ w s₀.2.2 ∧ InstTblBytesBounded w s₀.1 ∧
      (∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2))
    (hU : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) handleC)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w (hwPos hwWin) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (hcEq : handleC.cost = (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let XS := exactX A E EC handleC
    ∀ (m : ℕ) (s : σ.denote) (gq : (BhCliGA S ℓ).Domain),
      ReachP m s → bhQueryKind gq = 0 → (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS handleC ρ + XS ρ) + (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) := by
  dsimp only
  intro m s gq hReach _ hlen
  refine kind0_budget_arith_keygen hwWin.2 hℓ ((costAtS_le_cost _ _).trans_eq hcEq) ?_ rfl
  refine (hop1Keygen_exactX_le_dynX hwWin hA qc handleC hU _).trans ?_
  cases hσ
  obtain ⟨hDrvBytes, hInstBytes, hOrigBytes⟩ := hR m s hReach
  rw [hHandle, rho_handle_keygen_local S ℓ w s gq]
  exact (dynX_fullLiftC_samp_eq S ℓ w (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
      (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).trans_le
    (dynX_e2e_handle_keygen_le S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ _ hDrvBytes hInstBytes hOrigBytes hlen)

/-- Kind-0 per-step budget on `cliAdapterHop1KeygenPureSat.handle` for any reachable state predicate
implying the driver/instance/orig-header byte bounds. -/
theorem hop1Keygen_step_budget_kind0 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    (ReachP : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop)
    (hR : ∀ m s, ReachP m s →
      let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
      ((∀ e ∈ s₀.2.2.1, e.2.1.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.1, e.2.length ≤ 15000) ∧
       (∀ e ∈ s₀.2.2.2.2.2.1,
         BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)) ∧
      InstTblBytesBounded w s₀.1 ∧
      (∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2)) :
    let hw0 := hwPos hwWin
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let XS := exactX A E EC P_sat.handle
    ∀ (m : ℕ) (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain),
      ReachP m s →
      bhQueryKind gq = 0 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + XS ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
        hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) :=
  hop1Keygen_step_budget_kind0_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ
    (ReachP := ReachP) rfl hR
    (cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle
    (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w (hwPos hwWin))
    (cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w (hwPos hwWin)).2.1

end PureSatPublicWrappers

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep
