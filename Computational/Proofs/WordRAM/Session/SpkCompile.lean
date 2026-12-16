/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementComposed  -- proof-setup: allow-public-import SpkCostedReds/SessionCostedReductions/spkCostedBounds appear in public compile signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt  -- proof-setup: allow-public-import LiftCompileSessPt types and WireBij instances appear in public compile hole structures
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Lift-and-compile assembly for Session SPK reductions and outer coin distinguishers (SC4)

**Not trusted.** Compiles the four signed-pre-key reductions (`SpkCostedReds` → `SpkRAMReds`:
`spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`, `hop2PrfRedK`) and the two outer `rootKdfAsPrg` coin
distinguishers (`epoch0Red`, `uniformStartRed`) onto the trusted Session word-RAM wires
(`HeadlineRAM.lean`) at `RAMMacros.none`, using `LiftCompileSessPt` and `Fig8LiftCostsClamped` —
with **zero** remaining `hcost` or `hqOut` holes across all 6 reductions:

* **§1 `pureToSessOps` query preservation & `extractPtPrfBaseWireBij`**: proves that `pureToSessOps`
  preserves `totalQueries` identically (`pureToSessOps_totalQueries`) and constructs the concrete
  bijection `extractPtPrfBaseWireBij : WireBij (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)`.
* **§2 Target-wire codec laws** (`ptPrf_primAdd_*`, `coin_prim_*`) from `LawfulBitCodec Pt`.
* **§3 Single-reduction macro-free unlifted-cost compile wrappers** (`compileSessBaseAdv`,
  `compilePureRestAdv`, `compileSessCoinBase`) over narrowed `atomicBaseSamplers` interfaces:
  * `AdvRedOK` / `CoinRedOK` use `20 * R.totalCost qF ≤ 20 * c` (`35 * 20 = 700 ≤ 65536` against
    `ramTime c qF n = 65536 * c + …`), eliminating lifted `hcost` from `SessBaseAdvBoundHoles` and
    `SessCoinBaseBoundHoles`.
  * `runAdv` / `runCoin` bound primitive-oracle calls (`advCls … 1` / `coinCls … 0`) `1×` by
    `R.totalCost qF ≤ c` via `Fig8LiftCostsClamped.liftRed_totalQueries_wOpSamp_le_totalCost`,
    eliminating lifted `hcost` from `SessBaseAdvSimHoles` and `SessCoinBaseSimHoles`.
* **§4 `SpkRAMReds` bundle assembly** (`compileSpkReds`, `spkRAMRedsOK_compile`, `SpkCompileAgree`,
  `spkCompileAgree_of_holes`): discharges **all 4** `hcost` bounds and **all 4** `hqOut` bounds
  unconditionally from `spkCostedBounds q qep R`.
* **§5 Outer coin-distinguisher bundle assembly** (`OuterCoinCompiled`, `compileOuterCoin`,
  `outerCoin_coinRedOK_compile`, `OuterCoinCompileAgree`, `outerCoinCompileAgree_of_holes`):
  discharges **both** `hcost` bounds for `epoch0Red` and `uniformStartRed` unconditionally from
  `sessionCostedReductionsBounded`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes PtPrfAdv SessAdv SessionCostedReductions SpkCostedReds
  evalSpkLeakRed evalSpkLeakRedU evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid ratchetCostBudgetN
  sessionCostedReductionsBounded spkCostedBounds spkHopBudgetN spkLeakRedUBudgetN
  spkSwapHybridCount)
open CryptoVerification.E2E.RAM (AdvRedOK CoinRedOK PtPrfG SessG SessPrimArgs SpkRAMReds
  SpkRAMRedsOK advCls advWire coinCls coinWire gameOf lawful_ptPrfG_domain lawful_ptPrfG_sigma
  runAdv runCoin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec CanonBitCodec GameWireCodec LawfulBitCodec OracleRAMTransducer
  RAMHandleChainHaltsWithin RAMMacros RAMSnapshot ramLiftCoins)
open MainSecurity.RAMBound (adviceBudget ramBudget ramQueryIOK ramTime ramTime0 ramTimeK unifBridge)
open ReductionDsl (AtomicUnifBase BV256 Comp CostedReduction GameCodec Iface Ops Sig Ty
  atomicPureOps atomicSessionOps atomicSig coinOnlyIface extractPtPrfBaseIface isGameQuery)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (PostLe TEmbed WireBij inlRed_totalQueries liftRed
  liftRed_totalCost_le liftRed_totalQueries_le_totalCost postC_get simulateQ_liftRed_eval)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl sampRest sessIface sessPrimBij sessTblL
  sessWireBij)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ RedHolesRB
  compQFit compileRedB compileRedB_eval_eqR_stateful_q compileRedB_time_phase_le
  dsl_phase_cost_le_totalCost phaseOverhead)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim run_simulateQ_cntSim_query_bind
  simBound_of_isQueryBoundP simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (canon_primAdd_sigma
  canon_sessPrimSigma lawful_primAdd_domain lawful_sessPrimDomain)
open Computational.Proofs.WordRAM.Session.Fig8Compile (atomicSessionOps_tabled_cost_pos)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftRed_sessTblL_totalCost_le20 liftRed_totalQueries_wOpSamp_le_totalCost wOpSamp)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ compileJ_eval_wire
  liftRestRed liftRestRed_eval)

open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (ansOK_sessBase_simAdv
 ansOK_sessCoinPt_simCoin ansOK_sessPt_simAdv coinEmb compileRedB_reSampR inlOpsC inlOpsRed
 liftRed_pureToSessOps_totalCost_le liftRed_totalQueries_wBaseQ_eq liftSessBaseRed
 liftSessBaseRed_eval liftSessBaseRed_totalCost liftSessBaseRed_totalQueries liftSessCoinBaseRed
 liftSessCoinBaseRed_eval liftSessCoinBaseRed_totalQueries primEmbR
 ptStbl ptStblC pureToSessOps pureToSessOps_eval reSampEC
 sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface
 sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinBaseWireBij sessRestReSampFn
 sessRestReSampWireBij sessTblC wBaseQ withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq advCoin)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij ofBij_bridge)
open Computational.Proofs.WordRAM.Session.WireTransport (ramTransducerBounded_transport)

namespace Computational.Proofs.WordRAM.Session.SpkCompile

/-! ## 1. `pureToSessOps` query preservation and `extractPtPrfBaseWireBij` -/

theorem inlOpsC_queries {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    (inlOpsC (O₂ := O₂) c).queries w ws = c.queries w ws := by
  induction c <;> simp_all [inlOpsC, Comp.queries]

theorem inlOpsRed_totalQueries {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O₁ I G Cd rIn aIn aOut out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (inlOpsRed (O₂ := O₂) R).totalQueries w ws q = R.totalQueries w ws q := by
  simp only [CostedReduction.totalQueries, inlOpsRed, inlOpsC_queries]

theorem pureToSessOps_totalQueries {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (pureToSessOps C K Dh encPt encT decT lam R).totalQueries w ws q = R.totalQueries w ws q :=
  (inlOpsRed_totalQueries _ w ws q).trans ((inlOpsRed_totalQueries _ w ws q).trans
    ((inlOpsRed_totalQueries _ w ws q).trans (inlOpsRed_totalQueries R w ws q)))

/-- Two-sided `WireBij` between `PtPrfG Pt` (`MACScheme.prfSpec Pt (BitVec 256)`) and
`extractPtPrfBaseIface ℓ Pt`. -/
@[expose] def extractPtPrfBaseWireBij (ℓ : ℕ) (Pt : Type) :
    WireBij (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt) where
  toQ _ x := x
  enc_eq _ _ := rfl
  ofQ x := ⟨(), x⟩
  ofQ_toQ _ _ := rfl
  toQ_ofQ _ := rfl
  ansBack _ _ a := a
  dec_heq _ _ := HEq.rfl
  ansFwd _ _ a := a
  back_fwd _ _ _ := rfl
  fwd_back _ _ _ := rfl

theorem extractPtPrfBase_fwdU (ℓ : ℕ) (Pt : Type) (u : ℕ) :
    (extractPtPrfBaseIface ℓ Pt).fwdU u =
      (liftM ((unifSpec + PtPrfG Pt).query (.inl u)) :
        OracleComp (unifSpec + PtPrfG Pt) (unifSpec.Range u)) :=
  rfl

/-! ## 2. Target-wire codec laws and `sessTblC` `20×` cost helpers -/

section CodecLaws

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

theorem ptPrf_primAdd_domain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain :=
  lawful_primAdd_domain ℓ Pt (PtPrfG Pt) hPt (lawful_ptPrfG_domain Pt hPt)

theorem coin_prim_domain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt).Domain :=
  lawful_sessPrimDomain ℓ Pt hPt

end CodecLaws

section UnliftHelpers

private theorem fst_run_simulateQ_cntSim {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec')) {α : Type}
    (Y : OracleComp spec α) (s : ℕ) :
    Prod.fst <$> (simulateQ (cntSim ps sim) Y).run s = simulateQ sim Y := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t k ih =>
    rw [run_simulateQ_cntSim_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u _

private theorem comp_queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

private theorem totalQueries_zero {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (qF : ℕ) :
    R.totalQueries (fun _ => 0) (fun _ => 0) qF ≤ 0 := by
  simp [CostedReduction.totalQueries, comp_queries_zero]

private theorem answersInSInvQ_cntSim {S : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} {J : Iface S T} (ps : ι → Bool)
    (impl : QueryImpl T (OracleComp spec'))
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop) (A : AnsPred J)
    (himpl : ∀ g x, Q g x → ∀ u ∈ support (impl (J.enc g x)), A g x (J.dec g x u)) :
    AnswersInSInvQ (cntSim ps impl ∘ₛ wireBridge J) Q (fun _ => 0) A (fun _ _ => True) := by
  refine ⟨fun _ _ _ _ _ _ => trivial, fun _ g x s _ hqx _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (cntSim ps impl)
    (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) at hp
  have hp1 : p.1 ∈ support (Prod.fst <$> (simulateQ (cntSim ps impl)
      (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) := by
    rw [support_map]
    exact ⟨p, hp, rfl⟩
  rw [fst_run_simulateQ_cntSim, simulateQ_map, simulateQ_spec_query, support_map] at hp1
  obtain ⟨u, hu, hup⟩ := hp1
  exact hup ▸ himpl g x hqx u hu

private theorem deqS_simAdv_of_fwdU {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (P : SessPrimArgs ℓ Pt)
    {coin : QueryImpl unifSpec (OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)))}
    (hcoin : ∀ n, coin n = ramLiftCoins (sessPrimSpec ℓ Pt + W) n)
    {α : Type} {U V : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α}
    (hUV : DEqS coin U V) :
    AdvEq (simulateQ (P.simAdv W) U) (simulateQ (P.simAdv W) V) := by
  intro σ impl hc s
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine hUV σ (impl ∘ₛ P.simAdv W) (fun n s' => ?_) s
  rw [hcoin n, QueryImpl.simulateQ_compose]
  simpa [SessPrimArgs.simAdv, ramLiftCoins, advCoin] using hc n s'

theorem postLe_sessTblC (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    PostLe (sessTblC ℓ Pt C K Dh encPt encT decT lam) := by
  intro o h
  have hp : (((sessTblC ℓ Pt C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
    rw [← postC_get h]
    exact postC_sessTbl_le_one ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C K Dh encPt encT decT lam o
  have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) o
  omega

end UnliftHelpers

/-! ## 3. Single-reduction macro-free unlifted-cost compile wrappers -/

section SingleRed

/-! ### 3.1 `sessBaseIface` (`spkLeakRed` and `hop2PrfRedK`) -/

/-- Compiler code parameters for a 1-stage `withAtomicSmp I` reduction compiled via
`liftSessBaseRed` (`sessBaseIface`, `atomicBaseSamplers`). -/
structure SessBaseRedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  B : ℕ
  E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
  EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  rc : RedCode

/-- Compile a `withAtomicSmp I` reduction via `liftSessBaseRed`. -/
@[expose] def compileSessBaseAdv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (w : ℕ) (p : SessBaseRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) : OracleRAMTransducer :=
  letI := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec
  letI := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec
  compileRedB p.B w p.E p.EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) p.rc

/-- Resource-bound compiler holes for `compileSessBaseAdv` at `(w, n, qF, c)` (**no `hcost` hole**:
`20 * R.totalCost qF ≤ 20 * c` fits inside `65536 * c` of `ramTime c qF n` whenever
`700 + cX ≤ 65536`). -/
structure SessBaseAdvBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (g : GameWireCodec G) (dIn : rIn.denote) (dA : aIn.denote) (w n qF c : ℕ)
    (p : SessBaseRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) : Prop where
  hB35 : p.B ≤ 35
  hDesc : (compileSessBaseAdv hI w p R).descBits < 2 ^ 64
  hover : ∃ cX cW c0 : ℕ, 700 + cX ≤ 65536 ∧ cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead p.rc.init + qF * phaseOverhead p.rc.step + phaseOverhead p.rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0
  htStep : (compileSessBaseAdv hI w p R).tStep ≤ ramTime c qF n
  hHalts : @RAMHandleChainHaltsWithin _ _ _ _ _ _ _ _ _ _
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec
    ((advWire ℓ Pt W g dIn dA).withBridge
      (wireBridgeT (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)))
    (compileSessBaseAdv hI w p R) w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space

/-- Macro-free `reSampR` simulation holes for `compileSessBaseAdv` (`0 < w`, arbitrary `rIn`,
**no `hcost` or `hqOut` holes**), relativized to reachable interface queries `Q` along `Reach` via
`compileRedB_eval_eqR_stateful_q`.

### Satisfiability at word size `w = 64` (`RAMWordWindow w`, `RAMMacros.none`)
* Multi-word `128`/`256`/`512`-bit coin draws are re-sampled word-by-word via `sessBaseReSampFn`
  (`atomicSampCodeR_ok35'`), yielding `AdvEq` (`DEqS`) rather than syntactic equality.
* Target challenger `PtPrfG Pt` returns fixed 256-bit answers (`BitVec 256`), so plain `AdvEq`
  (`WFit = fun _ _ => True`) is satisfiable with no challenger-answer restriction.
* Restricting `himpl` to `Q` (`compQFit A Q` along `Reach`) bounds `SpqrChainV` list lengths on
  reachable ratchet states (`< 2 ^ 32 < 2 ^ 64`) and drops unqueried `SessOp` tags. -/
structure SessBaseAdvSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (g : GameWireCodec G) (dIn : rIn.denote) {w : ℕ} (hw0 : 0 < w) (qF : ℕ)
    (AdvClass : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessBaseRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool) : Prop where
  hB : 28 ≤ p.B
  hw : 23 * w + 30 ≤ 128 * p.B
  holes :
    letI := (sessBaseReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
    letI := (sessBaseReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessBaseReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (reSampI J f))
      (Q_in : G.Domain → Prop)
      (Q : ∀ g' : (reSampI J f).Tag, ((reSampI J f).dom g').denote → Prop),
      (∀ x : rIn.denote,
        ∃ (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : ℕ → R.σ.denote → Prop),
          RedHolesRB p.B w RAMMacros.none enc A Q_in
            p.E (reSampEC f p.EC) R_rs p.rc
            ((advWire ℓ Pt W g dIn ()).withBridge (wireBridgeT (reSampI J f)))
            InvN Reach x qF ∧
          compQFit (I := reSampI J f) A Q R_rs.init (.cons x .nil) ∧
          (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
            compQFit (I := reSampI J f) A Q R_rs.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
          (∀ n s b, n ≤ qF → Reach n s →
            compQFit (I := reSampI J f) A Q R_rs.finish (.cons s (.cons b .nil)))) ∧
      (∀ X, AdvClass X → IsQueryBoundP X (fun q => q.isRight = true) qF) ∧
      (∀ X, AdvClass X → AllGameQueries Q_in X) ∧
      (∀ g' x', Q g' x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
            (J.enc g' x')),
          A g' x' (J.dec g' x' u))

/-- Compiler code parameters for a 1-stage `withBaseSmp I` reduction compiled via `liftRestRed`. -/
structure SessRestRedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  B : ℕ
  E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
  EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
  rc : RedCode

/-- Compile an `atomicPureOps` reduction over `withBaseSmp I` via `pureToSessOps` + `liftRestRed`. -/
@[expose] def compilePureRestAdv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W (withBaseSmp I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (w : ℕ) (p : SessRestRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicPureOps ℓ Pt) (withBaseSmp I) G Cd rIn aIn .bool .bool) :
    OracleRAMTransducer :=
  letI := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).domCodec
  letI := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).pairCodec
  compileRedB p.B w p.E p.EC
    (liftRestRed (withBaseSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl (withBaseSmp I)) (sampRest ℓ Pt W)
      (pureToSessOps C K Dh encPt encT decT lam R₀)) p.rc

/-- Resource-bound compiler holes for `compilePureRestAdv` — `hcost` is **absent** because
`liftRed_pureToSessOps_totalCost_le` discharges it unconditionally from `R₀.totalCost qF ≤ c`! -/
structure PureRestAdvBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W (withBaseSmp I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (g : GameWireCodec G) (dIn : rIn.denote) (dA : aIn.denote) (w n qF c : ℕ)
    (p : SessRestRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicPureOps ℓ Pt) (withBaseSmp I) G Cd rIn aIn .bool .bool) : Prop where
  hB35 : p.B ≤ 35
  hDesc : (compilePureRestAdv hI w p R₀).descBits < 2 ^ 64
  hover : ∃ cX cW c0 : ℕ, 35 + cX ≤ 1024 ∧ cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead p.rc.init + qF * phaseOverhead p.rc.step + phaseOverhead p.rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0
  htStep : (compilePureRestAdv hI w p R₀).tStep ≤ ramTime c qF n
  hHalts : @RAMHandleChainHaltsWithin _ _ _ _ _ _ _ _ _ _
    (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).domCodec
    (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).pairCodec
    ((advWire ℓ Pt W g dIn dA).withBridge
      (wireBridgeT (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))))
    (compilePureRestAdv hI w p R₀) w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space

/-- Macro-free `reSampR` simulation holes for `compilePureRestAdv` (`0 < w`, family adversary `F`),
relativized to reachable interface queries `Q` along `Reach` via `compileRedB_eval_eqR_stateful_q`.
Neither `hcost` nor `hqOut` appears here because both are discharged unconditionally from
`GRedBounded`.

### Satisfiability at word size `w = 64` (`RAMWordWindow w`, `RAMMacros.none`)
On `spkLeakRedU` (`atomicPureOps` over `extractPtPrfBaseIface ℓ Pt`), no `SessOp` tag is ever
queried (`Q` is `False` on all primitive/rest tags and `True` only on the `.pt` -> `BitVec 256`
challenger tag), avoiding unqueried variable-length `SpqrChainV` tags at `w = 64`. -/
structure PureRestAdvSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W (withBaseSmp I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn : Ty (atomicSig ℓ Pt)} [BitCodec aIn.denote]
    (g : GameWireCodec G) (dA : aIn.denote) {w : ℕ} (hw0 : 0 < w) (qF : ℕ)
    (AdvFam : (aIn.denote → OracleComp (unifSpec + G) Bool) → Prop)
    (p : SessRestRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicPureOps ℓ Pt) (withBaseSmp I) G Cd .unit aIn .bool .bool) :
    Prop where
  hB : 28 ≤ p.B
  hw : 23 * w + 30 ≤ 128 * p.B
  holes :
    letI := (sessRestReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
    letI := (sessRestReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
    let J := sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I)
    let f := sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_rs := reSampR f
      (liftRestRed (withBaseSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl (withBaseSmp I)) (sampRest ℓ Pt W)
        (pureToSessOps C K Dh encPt encT decT lam R₀))
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (reSampI J f))
      (Q_in : G.Domain → Prop)
      (Q : ∀ g' : (reSampI J f).Tag, ((reSampI J f).dom g').denote → Prop)
      (InvN : ℕ → RAMSnapshot numRegs → R₀.σ.denote → Prop)
      (Reach : ℕ → R₀.σ.denote → Prop),
      RedHolesRB p.B w RAMMacros.none enc A Q_in
        p.E (reSampEC f p.EC) R_rs p.rc
        ((advWire ℓ Pt W g () dA).withBridge (wireBridgeT (reSampI J f)))
        InvN Reach () qF ∧
      compQFit (I := reSampI J f) A Q R_rs.init (.cons () .nil) ∧
      (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
        compQFit (I := reSampI J f) A Q R_rs.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ n s b, n ≤ qF → Reach n s →
        compQFit (I := reSampI J f) A Q R_rs.finish (.cons s (.cons b .nil))) ∧
      (∀ F, AdvFam F → ∀ a, IsQueryBoundP (F a) (fun q => q.isRight = true) qF) ∧
      (∀ F, AdvFam F → ∀ a, AllGameQueries Q_in (F a)) ∧
      (∀ g' x', Q g' x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
            (J.enc g' x')),
          A g' x' (J.dec g' x' u))

private theorem simBound_of_cnt_eq_isQueryBoundP {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {α : Type} {X Y : OracleComp spec α} {ps : ι → Bool}
    (sim : QueryImpl spec (OracleComp spec')) {k : ℕ}
    (hcnt : (simulateQ (cntSim ps sim) X).run 0 = (simulateQ (cntSim ps sim) Y).run 0)
    (hqb : Y.IsQueryBoundP (fun i => ps i = true) k) :
    SimBound X sim ps k := fun z hz =>
  simBound_of_isQueryBoundP sim hqb z (hcnt ▸ hz)

theorem compilePureRestAdv_runAdv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W (withBaseSmp I))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn : Ty (atomicSig ℓ Pt)} [BitCodec aIn.denote]
    (g : GameWireCodec G) (dA : aIn.denote) {w : ℕ} (hw0 : 0 < w) (qF qOut c : ℕ)
    (AdvFam : (aIn.denote → OracleComp (unifSpec + G) Bool) → Prop)
    (p : SessRestRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicPureOps ℓ Pt) (withBaseSmp I) G Cd .unit aIn .bool .bool)
    (hRcost : R₀.totalCost qF ≤ c)
    (hRqOut : R₀.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hs : PureRestAdvSimHoles hI g dA hw0 qF AdvFam p R₀)
    (F : aIn.denote → OracleComp (unifSpec + G) Bool) (hF : AdvFam F) :
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () dA w qF qOut c
        (compilePureRestAdv hI w p R₀) F ())
      (R₀.eval F ()) := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let R := pureToSessOps C K Dh encPt encT decT lam R₀
  let f := sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J := sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I)
  let J_rs := reSampI J f
  let bij_rs := sessRestReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ : BitCodec (Σ g : J_rs.Tag, (J_rs.dom g).denote) := bij_rs.domCodec
  let _ : BitCodec (Σ q : (Σ g : J_rs.Tag, (J_rs.dom g).denote), (wireSpec J_rs).Range q) :=
    bij_rs.pairCodec
  obtain ⟨enc, A, Q_in, Q, InvN, Reach, hR, hQi, hQs, hQf, hQ, hG, himpl⟩ := hs.holes
  have hQA := hQ F hF
  have hGA := hG F hF
  have hcost : (liftRed (withBaseSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl (withBaseSmp I)) R).totalCost qF ≤ c :=
    (liftRed_pureToSessOps_totalCost_le R₀ qF).trans hRcost
  have hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut :=
    (pureToSessOps_totalQueries C K Dh encPt encT decT lam R₀ _ _ qF).trans_le hRqOut
  let R_rest := liftRestRed (withBaseSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl (withBaseSmp I)) (sampRest ℓ Pt W) R
  let R_rs := reSampR f R_rest
  let wt := advWire ℓ Pt W g () dA
  let T_ram := compileRedB p.B w p.E (reSampEC f p.EC) R_rs p.rc
  have hT_eq : compilePureRestAdv hI w p R₀ = T_ram :=
    (compileRedB_reSampR f p.B w p.E p.EC R_rest p.rc).symm
  have hcompat : BridgeCompatJ (ofBij bij_rs) wt.bridge :=
    ofBij_bridge bij_rs (unifBridge (sessPrimSpec ℓ Pt + W))
      (fun u => by
        show _ = simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)
        rw [hIU u]
        simp [unifBridge, TEmbed.impl, TEmbed.mid])
      (fun _ => rfl)
  have hXwire : T_ram.eval w RAMMacros.none wt F () qF =
      T_ram.eval w RAMMacros.none (wt.withBridge (wireBridgeT J_rs)) F () qF :=
    compileJ_eval_wire R_rs p.rc (ofBij bij_rs) wt hcompat F () qF
  have hcnt : (simulateQ (cntSim (advCls ℓ Pt ιW 1) (P.simAdv W))
        (T_ram.eval w RAMMacros.none wt F () qF)).run 0 =
      (simulateQ (cntSim (advCls ℓ Pt ιW 1) (P.simAdv W)) (R_rs.eval F ())).run 0 := by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_rs p.rc _ InvN Reach () qF 0 Q (fun _ => 0)
      (fun _ => 0) hR hs.hB hs.hw (wireBridgeT_toQueryImpl J_rs) hQi hQs hQf
      (totalQueries_zero R_rs qF) F hQA hGA (cntSim (advCls ℓ Pt ιW 1) (P.simAdv W))
      (fun _ _ => True) (answersInSInvQ_cntSim (J := J_rs) _ (P.simAdv W) Q A himpl) 0 trivial]
  have hsim : simulateQ (P.simAdv W) (T_ram.eval w RAMMacros.none wt F () qF) =
      simulateQ (P.simAdv W) (R_rs.eval F ()) := by
    have hfst := congrArg (Prod.fst <$> ·) hcnt
    rw [fst_run_simulateQ_cntSim, fst_run_simulateQ_cntSim] at hfst
    exact hfst
  have hA_game : ∀ a, (F a).IsQueryBoundP (isGameQuery (G := G)) qF := fun a =>
    (hQA a).of_imp fun q hq => by rcases q with _ | _ <;> simp [isGameQuery] at hq ⊢
  have hqb0 : IsQueryBoundP (R_rs.eval F ()) (fun i => advCls ℓ Pt ιW 0 i = true) qOut := by
    let wTag0 : J_rs.Tag → ℕ :=
      Sum.elim
        (wBaseQ (withBaseSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl (withBaseSmp I)) (fun _ => 1))
        (fun _ => 0)
    have hw0_pred : ∀ g' x', advCls ℓ Pt ιW 0 (J_rs.enc g' x') = true → 1 ≤ wTag0 g' := by
      rintro ((g₀ | (s₀ | g₀)) | r₀) x' hcls
      · have henc : J_rs.enc (.inl (.inl g₀)) x' = .inr (.inl _) :=
          (sessPrimBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I)).enc_eq (.inl g₀) x'
        rw [henc] at hcls
        simp [advCls] at hcls
      · exact nomatch s₀.2
      · exact le_rfl
      · have henc : J_rs.enc (.inr r₀) x' = .inr (.inl _) :=
          (sessPrimBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I)).enc_eq
            (.inr (.inr r₀)) x'
        rw [henc] at hcls
        simp [advCls] at hcls
    have hU0 : ∀ u, (J_rs.fwdU u).IsQueryBoundP (fun i => advCls ℓ Pt ιW 0 i = true) 0 := by
      intro u
      change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)).IsQueryBoundP _ 0
      rw [hIU u]
      simp [TEmbed.impl, TEmbed.mid, advCls]
    have hqb := CostedReduction.queryBound_eval R_rs (fun i => advCls ℓ Pt ιW 0 i = true)
      wTag0 (fun _ => 0) hw0_pred hU0 F qF hA_game ()
    refine hqb.mono ?_
    refine (totalQueries_reSampR f R_rest wTag0 (fun _ => 0) qF).trans_le ?_
    refine (inlRed_totalQueries _ wTag0 (fun _ => 0) qF).trans_le ?_
    exact (liftRed_totalQueries_wBaseQ_eq _ _ _ _ (fun _ => 1) R qF).trans_le hqOut
  have hqb1 : IsQueryBoundP (R_rs.eval F ()) (fun i => advCls ℓ Pt ιW 1 i = true) c := by
    let wTag1 : J_rs.Tag → ℕ :=
      Sum.elim
        (fun g₀ => match g₀ with
          | Sum.inl _ => 1
          | Sum.inr (Sum.inl s₀) => nomatch s₀.2
          | Sum.inr (Sum.inr _) => 0)
        (fun _ => 1)
    have hw1_pred : ∀ g' x', advCls ℓ Pt ιW 1 (J_rs.enc g' x') = true → 1 ≤ wTag1 g' := by
      rintro ((g₀ | (s₀ | g₀)) | r₀) x' hcls
      · exact le_rfl
      · exact nomatch s₀.2
      · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x')) = true at hcls
        cases henc : I.enc g₀ x' with
        | inl _ => simp [TEmbed.mid, henc, advCls] at hcls
        | inr _ => simp [TEmbed.mid, henc, advCls] at hcls
      · exact le_rfl
    have hU1 : ∀ u, (J_rs.fwdU u).IsQueryBoundP (fun i => advCls ℓ Pt ιW 1 i = true) 0 := by
      intro u
      change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)).IsQueryBoundP _ 0
      rw [hIU u]
      simp [TEmbed.impl, TEmbed.mid, advCls]
    have hqb := CostedReduction.queryBound_eval R_rs (fun i => advCls ℓ Pt ιW 1 i = true)
      wTag1 (fun _ => 0) hw1_pred hU1 F qF hA_game ()
    refine hqb.mono ?_
    refine (totalQueries_reSampR f R_rest wTag1 (fun _ => 0) qF).trans_le ?_
    refine (inlRed_totalQueries _ wTag1 (fun _ => 0) qF).trans_le ?_
    refine (liftRed_totalQueries_le_totalCost R _ (fun _ => 0) ?_ (fun _ => Nat.zero_le _)
      qF).trans hcost
    rintro (⟨o, ho⟩ | (⟨_, hs₀⟩ | _))
    · exact atomicSessionOps_tabled_cost_pos o ho
    · exact nomatch hs₀
    · exact Nat.zero_le _
  have hcnt0 : (simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W))
        (T_ram.eval w RAMMacros.none wt F () qF)).run 0 =
      (simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W)) (R_rs.eval F ())).run 0 := by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_rs p.rc _ InvN Reach () qF 0 Q (fun _ => 0)
      (fun _ => 0) hR hs.hB hs.hw (wireBridgeT_toQueryImpl J_rs) hQi hQs hQf
      (totalQueries_zero R_rs qF) F hQA hGA (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W))
      (fun _ _ => True) (answersInSInvQ_cntSim (J := J_rs) _ (P.simAdv W) Q A himpl) 0 trivial]
  have hSim0 : SimBound (T_ram.eval w RAMMacros.none wt F () qF) (P.simAdv W)
      (advCls ℓ Pt ιW 0) qOut :=
    simBound_of_cnt_eq_isQueryBoundP (P.simAdv W) hcnt0 hqb0
  have hSim1 : SimBound (T_ram.eval w RAMMacros.none wt F () qF) (P.simAdv W)
      (advCls ℓ Pt ιW 1) c :=
    simBound_of_cnt_eq_isQueryBoundP (P.simAdv W) hcnt hqb1
  have : ∀ t, Nonempty ((unifSpec + W).Range t) := by
    rintro (n | t)
    · exact ⟨⟨0, Nat.succ_pos n⟩⟩
    · exact ⟨default⟩
  have hrun : runAdv P W g () dA w qF qOut c (compilePureRestAdv hI w p R₀) F () =
      simulateQ (P.simAdv W) (R_rs.eval F ()) := by
    rw [hT_eq]
    unfold runAdv
    rw [simulateQ_capQ_eq_of_simBound (advCls ℓ Pt ιW) _ (P.simAdv W) _ ![qOut, c]
      (Fin.forall_fin_two.2 ⟨hSim0, hSim1⟩), hsim]
  rw [hrun]
  have hdeq : AdvEq (simulateQ (P.simAdv W) (R_rs.eval F ()))
      (simulateQ (P.simAdv W) (R_rest.eval F ())) :=
    deqS_simAdv_of_fwdU P
      (fun n => by
        change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU n) = _
        rw [hIU n]
        simp [TEmbed.impl, TEmbed.mid, ramLiftCoins])
      (eval_reSampR f (atomicSampR_deq w hw0) R_rest F ())
  refine hdeq.trans (AdvEq.of_eq ?_)
  rw [liftRestRed_eval, simulateQ_liftRed_eval (ansOK_sessBase_simAdv P W (withBaseSmp I)),
    pureToSessOps_eval]

/-! ### 3.3 `sessCoinBaseIface` (`hop2PrgRedK`, `epoch0Red`, `uniformStartRed`) -/

/-- Compiler code parameters for a 1-stage `coinOnlyIface ℓ Pt` reduction compiled via
`liftSessCoinBaseRed` (`sessCoinBaseIface`, `atomicBaseSamplers`). -/
structure SessCoinBaseRedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  B : ℕ
  E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
  EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
  rc : RedCode

/-- Compile a `coinOnlyIface ℓ Pt` reduction via `liftSessCoinBaseRed`. -/
@[expose] def compileSessCoinBase {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (w : ℕ) (p : SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn .bool .bool) : OracleRAMTransducer :=
  letI := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).domCodec
  letI := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).pairCodec
  compileRedB p.B w p.E p.EC (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R) p.rc

/-- Resource-bound compiler holes for `compileSessCoinBase` across a family of default inputs
`dIn : ι → rIn.denote` (**no `hcost` hole**: `20 * R.totalCost qF ≤ 20 * c` fits inside `65536 * c`
of `ramTime c qF n` whenever `700 + cX ≤ 65536`). -/
structure SessCoinBaseBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    {ι : Type} (g : GameWireCodec G) (dIn : ι → rIn.denote) (dA : aIn.denote) (w n qF c : ℕ)
    (p : SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn .bool .bool) : Prop where
  hB35 : p.B ≤ 35
  hDesc : (compileSessCoinBase w p R).descBits < 2 ^ 64
  hover : ∃ cX cW c0 : ℕ, 700 + cX ≤ 65536 ∧ cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead p.rc.init + qF * phaseOverhead p.rc.step + phaseOverhead p.rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0
  htStep : (compileSessCoinBase w p R).tStep ≤ ramTime c qF n
  hHalts : ∀ i : ι, @RAMHandleChainHaltsWithin _ _ _ _ _ _ _ _ _ _
    (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).domCodec
    (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).pairCodec
    ((coinWire ℓ Pt g (dIn i) dA).withBridge
      (wireBridgeT (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)))
    (compileSessCoinBase w p R) w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space

/-- Macro-free `reSampR` simulation holes for `compileSessCoinBase` (`0 < w`, **no `hcost` hole**),
relativized to reachable interface queries `Q` along `Reach` via `compileRedB_eval_eqR_stateful_q`.

### Satisfiability at word size `w = 64` (`RAMWordWindow w`, `RAMMacros.none`)
* Multi-word `128`/`256`/`512`-bit coin draws are re-sampled word-by-word via `sessCoinBaseReSampFn`
  (`atomicSampCodeR_ok35'`), yielding `PrgEq` (`=ᵈ`) under `P.simCoin`.
* Restricting `himpl` to `Q` (`compQFit A Q` along `Reach`) drops unreachable `.spqr` tags on
  `hop2PrgRedK` and bounds `SpqrChainV` list lengths (`< 2 ^ 32 < 2 ^ 64`) along reachable states of
  `epoch0Red` and `uniformStartRed`. -/
structure SessCoinBaseSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (g : GameWireCodec G) (dInOf : rIn.denote → rIn.denote) {w : ℕ} (hw0 : 0 < w) (qF : ℕ)
    (AdvClass : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn .unit .bool .bool) : Prop where
  hB : 28 ≤ p.B
  hw : 23 * w + 30 ≤ 128 * p.B
  holes :
    letI := (sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0).domCodec
    letI := (sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0).pairCodec
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (reSampI J f))
      (Q_in : G.Domain → Prop)
      (Q : ∀ g' : (reSampI J f).Tag, ((reSampI J f).dom g').denote → Prop),
      (∀ x : rIn.denote,
        ∃ (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : ℕ → R.σ.denote → Prop),
          RedHolesRB p.B w RAMMacros.none enc A Q_in
            p.E (reSampEC f p.EC) R_rs p.rc
            ((coinWire ℓ Pt g (dInOf x) ()).withBridge (wireBridgeT (reSampI J f)))
            InvN Reach x qF ∧
          compQFit (I := reSampI J f) A Q R_rs.init (.cons x .nil) ∧
          (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
            compQFit (I := reSampI J f) A Q R_rs.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
          (∀ n s b, n ≤ qF → Reach n s →
            compQFit (I := reSampI J f) A Q R_rs.finish (.cons s (.cons b .nil)))) ∧
      (∀ X, AdvClass X → IsQueryBoundP X (fun q => q.isRight = true) qF) ∧
      (∀ X, AdvClass X → AllGameQueries Q_in X) ∧
      (∀ g' x', Q g' x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin
            (J.enc g' x')),
          A g' x' (J.dec g' x' u))

theorem compileSessCoinBase_runCoin {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (g : GameWireCodec G) (dInOf : rIn.denote → rIn.denote) {w : ℕ} (hw0 : 0 < w) (qF c : ℕ)
    (AdvClass : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn .unit .bool .bool)
    (hRcost : R.totalCost qF ≤ c)
    (hs : SessCoinBaseSimHoles g dInOf hw0 qF AdvClass p R)
    (x : rIn.denote) (X : OracleComp (unifSpec + G) Bool) (hX : AdvClass X) :
    runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) g (dInOf x) () w qF c
        (compileSessCoinBase w p R) (fun _ => X) x =ᵈ
      R.eval (fun _ => X) x := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
  let J_rs := reSampI J f
  let bij_rs := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
  let _ : BitCodec (Σ g : J_rs.Tag, (J_rs.dom g).denote) := bij_rs.domCodec
  let _ : BitCodec (Σ q : (Σ g : J_rs.Tag, (J_rs.dom g).denote), (wireSpec J_rs).Range q) :=
    bij_rs.pairCodec
  obtain ⟨enc, A, Q_in, Q, hRed, hQ, hG, himpl⟩ := hs.holes
  obtain ⟨InvN, Reach, hR, hQi, hQs, hQf⟩ := hRed x
  let Adv : Unit → OracleComp (unifSpec + G) Bool := fun _ => X
  have hQA : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF := fun _ => hQ X hX
  have hGA : ∀ a, AllGameQueries Q_in (Adv a) := fun _ => hG X hX
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let R_rs := reSampR f R_base
  let wt := coinWire ℓ Pt g (dInOf x) ()
  let T_ram := compileRedB p.B w p.E (reSampEC f p.EC) R_rs p.rc
  have hT_eq : compileSessCoinBase w p R = T_ram :=
    (compileRedB_reSampR f p.B w p.E p.EC R_base p.rc).symm
  have hcompat : BridgeCompatJ (ofBij bij_rs) wt.bridge :=
    ofBij_bridge bij_rs (unifBridge (sessPrimSpec ℓ Pt))
      (fun u => by
        show _ = simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU u)
        simp [unifBridge, TEmbed.impl, coinEmb])
      (fun _ => rfl)
  have hXwire : T_ram.eval w RAMMacros.none wt Adv x qF =
      T_ram.eval w RAMMacros.none (wt.withBridge (wireBridgeT J_rs)) Adv x qF :=
    compileJ_eval_wire R_rs p.rc (ofBij bij_rs) wt hcompat Adv x qF
  have hcnt : (simulateQ (cntSim (coinCls ℓ Pt 0) P.simCoin)
        (T_ram.eval w RAMMacros.none wt Adv x qF)).run 0 =
      (simulateQ (cntSim (coinCls ℓ Pt 0) P.simCoin) (R_rs.eval Adv x)).run 0 := by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_rs p.rc _ InvN Reach x qF 0 Q (fun _ => 0)
      (fun _ => 0) hR hs.hB hs.hw (wireBridgeT_toQueryImpl J_rs) hQi hQs hQf
      (totalQueries_zero R_rs qF) Adv hQA hGA (cntSim (coinCls ℓ Pt 0) P.simCoin)
      (fun _ _ => True) (answersInSInvQ_cntSim (J := J_rs) _ P.simCoin Q A himpl) 0 trivial]
  have hsim : simulateQ P.simCoin (T_ram.eval w RAMMacros.none wt Adv x qF) =
      simulateQ P.simCoin (R_rs.eval Adv x) := by
    have hfst := congrArg (Prod.fst <$> ·) hcnt
    rw [fst_run_simulateQ_cntSim, fst_run_simulateQ_cntSim] at hfst
    exact hfst
  have hqb0 : IsQueryBoundP (R_rs.eval Adv x) (fun i => coinCls ℓ Pt 0 i = true) c := by
    let wTag := wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)
    have hw_pred : ∀ g' x', coinCls ℓ Pt 0 (J_rs.enc g' x') = true → 1 ≤ wTag g' := by
      rintro (g₀ | (s₀ | g₀)) _ _
      · exact le_rfl
      · exact le_rfl
      · exact nomatch g₀
    have hU : ∀ u, (J_rs.fwdU u).IsQueryBoundP (fun i => coinCls ℓ Pt 0 i = true) 0 := by
      intro u
      change (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl
        ((coinOnlyIface ℓ Pt).fwdU u)).IsQueryBoundP _ 0
      simp [TEmbed.impl, coinEmb, coinCls]
    have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := G)) qF := fun a =>
      (hQA a).of_imp fun q hq => by rcases q with _ | _ <;> simp [isGameQuery] at hq ⊢
    have hqb := CostedReduction.queryBound_eval R_rs (fun i => coinCls ℓ Pt 0 i = true)
      wTag (fun _ => 0) hw_pred hU Adv qF hA_game x
    refine hqb.mono ?_
    refine (totalQueries_reSampR f R_base wTag (fun _ => 0) qF).trans_le ?_
    refine (liftSessCoinBaseRed_totalQueries wTag R qF).trans_le ?_
    refine (liftRed_totalQueries_wOpSamp_le_totalCost
      (fun o _ => atomicSessionOps_cost_pos o) ?_ R qF).trans hRcost
    rintro (_ | _ | (_ | _ | _ | _)) hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · simp [AtomicUnifBase.cost]
  have hSim0 : SimBound (T_ram.eval w RAMMacros.none wt Adv x qF) P.simCoin
      (coinCls ℓ Pt 0) c := by
    intro z hz
    rw [hcnt] at hz
    exact simBound_of_isQueryBoundP P.simCoin hqb0 z hz
  have : ∀ t, Nonempty (unifSpec.Range t) := fun n => ⟨⟨0, Nat.succ_pos n⟩⟩
  have hrun : runCoin P g (dInOf x) () w qF c (compileSessCoinBase w p R) Adv x =
      simulateQ P.simCoin (R_rs.eval Adv x) := by
    rw [hT_eq]
    unfold runCoin
    rw [simulateQ_capQ_eq_of_simBound (coinCls ℓ Pt) _ P.simCoin _ ![c]
      (Fin.forall_fin_one.2 hSim0), hsim]
  rw [hrun]
  have hdeq : simulateQ P.simCoin (R_rs.eval Adv x) =ᵈ simulateQ P.simCoin (R_base.eval Adv x) :=
    (eval_reSampR f (atomicSampR_deq w hw0) R_base Adv x).probComp P.simCoin fun n => by
      change simulateQ P.simCoin
        (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU n)) =ᵈ $[0..n]
      simp [TEmbed.impl, coinEmb, SessPrimArgs.simCoin, ProbComp.uniformFin_def]
  refine hdeq.trans ?_
  rw [liftSessCoinBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessCoinPt_simCoin P)]

end SingleRed

/-! ## 4. `SpkRAMReds` bundle assembly (`spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`, `hop2PrfRedK`) -/

section SpkBundle

/-- Compiler code parameters for the four reductions of `SpkCostedReds`. -/
structure SpkRedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  spkLeakRed : SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt)
  spkLeakRedU : SessRestRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt)
  hop2PrgRedK : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam
  hop2PrfRedK : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt)

/-- Compile a `SpkCostedReds` bundle into `SpkRAMReds`. -/
@[expose] def compileSpkReds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (R : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam)
    (P : SpkRedParams ℓ Pt C K Dh encPt encT decT lam) : SpkRAMReds where
  spkLeakRed := compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w P.spkLeakRed R.spkLeakRed
  spkLeakRedU := compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w P.spkLeakRedU R.spkLeakRedU
  hop2PrgRedK k := compileSessCoinBase w (P.hop2PrgRedK k) (R.hop2PrgRedK k)
  hop2PrfRedK k :=
    compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w (P.hop2PrfRedK k) (R.hop2PrfRedK k)

/-- Resource-bound compiler holes for `compileSpkReds` (**zero `hcost` holes** across all 4 SPK
reductions — all discharged unconditionally from `spkCostedBounds q qep R`). -/
structure SpkBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w n q qep : ℕ) (R : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam)
    (P : SpkRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  spkLeakRed :
    SessBaseAdvBoundHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ))
      (0 : BitVec 256) () w n q (spkHopBudgetN q qep ℓ) P.spkLeakRed R.spkLeakRed
  spkLeakRedU :
    PureRestAdvBoundHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (PtPrfG Pt))
      () (0 : BitVec 256) w n (q + 1) (spkLeakRedUBudgetN q) P.spkLeakRedU R.spkLeakRedU
  hop2PrgRedK : ∀ k < spkSwapHybridCount,
    SessCoinBaseBoundHoles (gameOf (SessG ℓ))
      (fun rc : BitVec 256 × BitVec 256 => ((0 : BitVec 256), rc)) () w n q
      (spkHopBudgetN q qep ℓ) (P.hop2PrgRedK k) (R.hop2PrgRedK k)
  hop2PrfRedK : ∀ k < spkSwapHybridCount,
    SessBaseAdvBoundHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ))
      (0 : BitVec 256) () w n q (spkHopBudgetN q qep ℓ) (P.hop2PrfRedK k) (R.hop2PrfRedK k)

/-- Macro-free `reSampR` simulation holes for `compileSpkReds` (`0 < w`, **zero `hcost` or `hqOut`
holes**). -/
structure SpkSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w : ℕ} (hw0 : 0 < w) (q : ℕ)
    (AdvSess : SessAdv ℓ → Prop) (AdvPrfFam : (BitVec 256 → PtPrfAdv Pt) → Prop)
    (R : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam)
    (P : SpkRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  spkLeakRed :
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ))
      (0 : BitVec 256) hw0 q AdvSess P.spkLeakRed R.spkLeakRed
  spkLeakRedU :
    PureRestAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (PtPrfG Pt))
      (0 : BitVec 256) hw0 (q + 1) AdvPrfFam P.spkLeakRedU R.spkLeakRedU
  hop2PrgRedK : ∀ j < spkSwapHybridCount,
    SessCoinBaseSimHoles (gameOf (SessG ℓ))
      (fun src : BitVec 256 × (BitVec 256 × BitVec 256) => ((0 : BitVec 256), src.2))
      hw0 q AdvSess (P.hop2PrgRedK j) (R.hop2PrgRedK j)
  hop2PrfRedK : ∀ j < spkSwapHybridCount,
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ))
      (0 : BitVec 256) hw0 q AdvSess (P.hop2PrfRedK j) (R.hop2PrfRedK j)

/-- Field-by-field `AdvEq`/`PrgEq` agreement for `SpkRAMReds.toMaps` matching `MapsCongr.SessAgree`. -/
structure SpkCompileAgree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w q qep : ℕ) (AdvSess : SessAdv ℓ → Prop) (AdvPrfFam : (BitVec 256 → PtPrfAdv Pt) → Prop)
    (D : SpkRAMReds) (R : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam) : Prop where
  spkLeakRed : ∀ s X, AdvSess X →
    AdvEq
      ((D.toMaps (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) w q qep).spkLeakRed s X)
      (evalSpkLeakRed R.spkLeakRed s X)
  spkLeakRedU : ∀ F, AdvPrfFam F →
    AdvEq
      ((D.toMaps (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) w q qep).spkLeakRedU F)
      (evalSpkLeakRedU R.spkLeakRedU F)
  hop2PrgRedK : ∀ j < spkSwapHybridCount, ∀ s X, AdvSess X →
    PrgEq
      ((D.toMaps (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) w q qep).hop2PrgRedK j s X)
      (evalSpkSwapPrgHybrid (R.hop2PrgRedK j) s X)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, ∀ s X, AdvSess X →
    AdvEq
      ((D.toMaps (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) w q qep).hop2PrfRedK j s X)
      (evalSpkSwapPrfHybrid (R.hop2PrfRedK j) s X)

end SpkBundle

/-! ## 5. Outer coin distinguishers (`epoch0Red`, `uniformStartRed`) -/

section OuterCoin

/-- Compiled `OracleRAMTransducer` pair for `epoch0Red` and `uniformStartRed`. -/
structure OuterCoinCompiled where
  epoch0Red : OracleRAMTransducer
  uniformStartRed : OracleRAMTransducer

/-- Compiler code parameters for `epoch0Red` and `uniformStartRed`. -/
structure OuterCoinRedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  epoch0Red : SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam
  uniformStartRed : SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam

/-- Compile `epoch0Red` and `uniformStartRed` of a `SessionCostedReductions` bundle. -/
@[expose] def compileOuterCoin {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam) : OuterCoinCompiled where
  epoch0Red := compileSessCoinBase w P.epoch0Red R.epoch0Red
  uniformStartRed := compileSessCoinBase w P.uniformStartRed R.uniformStartRed

/-- Resource-bound compiler holes for `compileOuterCoin` (**zero `hcost` holes**). -/
structure OuterCoinBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w n qep q : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  epoch0Red :
    SessCoinBaseBoundHoles (gameOf (SessG ℓ)) (id : BitVec 256 × BitVec 256 → _) ()
      w n q (ratchetCostBudgetN q (qep + 1)) P.epoch0Red R.epoch0Red
  uniformStartRed :
    SessCoinBaseBoundHoles (gameOf (SessG ℓ)) (id : BitVec 256 × BitVec 256 → _) ()
      w n q (ratchetCostBudgetN q (qep + 1)) P.uniformStartRed R.uniformStartRed

/-- Macro-free `reSampR` simulation holes for `compileOuterCoin` (`0 < w`, **zero `hcost` holes**). -/
structure OuterCoinSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w : ℕ} (hw0 : 0 < w) (q : ℕ) (AdvSess : SessAdv ℓ → Prop)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  epoch0Red :
    SessCoinBaseSimHoles (gameOf (SessG ℓ)) id hw0 q AdvSess P.epoch0Red R.epoch0Red
  uniformStartRed :
    SessCoinBaseSimHoles (gameOf (SessG ℓ)) id hw0 q AdvSess P.uniformStartRed R.uniformStartRed

/-- `PrgEq` (`=ᵈ`) agreement for `epoch0Red` and `uniformStartRed` matching `MapsCongr.SessAgree`. -/
structure OuterCoinCompileAgree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w qep q : ℕ) (AdvSess : SessAdv ℓ → Prop) (D : OuterCoinCompiled)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam) : Prop where
  epoch0Red : ∀ X, AdvSess X →
    PrgEq
      (fun rc => runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
        (gameOf (SessG ℓ)) rc () w q (ratchetCostBudgetN q (qep + 1)) D.epoch0Red (fun _ => X) rc)
      (fun rc => R.epoch0Red.eval (fun _ => X) rc)
  uniformStartRed : ∀ X, AdvSess X →
    PrgEq
      (fun rc => runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
        (gameOf (SessG ℓ)) rc () w q (ratchetCostBudgetN q (qep + 1)) D.uniformStartRed
        (fun _ => X) rc)
      (fun rc => R.uniformStartRed.eval (fun _ => X) rc)

end OuterCoin

end Computational.Proofs.WordRAM.Session.SpkCompile
