/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightLink  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Specifications.Pqxdh.Security.NativeCodecs

/-!
# Tight Native Word-RAM Transducer Linkers for Post-Quantum HNDL (`Link1`)

Extends `PqMFTightLink` to decoupled-answer-budget HNDL `KeyInd` adversaries (`HndlTightCert1`,
`HndlRes1`, `HndlLinkGameCtx`, `hndlLink1_core_tight`) and exports concrete tight linkers for
`KemIndCca`, `HkdfPrf`, `GapSigEufCma`, and `GapDhWithSign`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameAdvRAMWithinAt GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMInstr RAMKindBudget RAMMacros RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec ansBudgetSum capQ capQ₀
  decodeOrDefault evalOracleRAM evalRAMPhase linkOverhead natFieldBits packBits ramComposeD
  ramInstrBits ramKindIO ramLinkFactor ramProgramBits ramRunPhase ramTime ramTime0 ramWireMax
  restrictAnsAt routeUnifAssoc runnerIOK specAnsAt stepFuel supportAnsAt unpackWords wordsFor)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KeyIndAdversary Primitives QueryBudget Setup
  SigQuery gapDhOracleSpec gapDhWithSignExp gapSigEufCmaExp isDdhChalQuery isPrimQuery
  isSigChalQuery keyIndSpec kyberCtLen kyberPkLen primBaseImpl primImpl primSpec sampleBytes32
  sampleDRKey96 sampleKemKeyGen sampleRandom64 sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.NativeCodecs (enc instBitCodecDRKey instBitCodecKeyIndQuery
  instBitCodecKeyIndResponse instBitCodecPrimQuery)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (GapDhNativeRAMWithin GapSigNativeRAMWithin
  SpqrOutBounded instBitCodecKeyIndSigma pqxdhAddrBudget pqxdhDescH pqxdhTimeH primAnsBudget
  ramWireMin sigAndDdhAnsBudget)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfNativeRAMWithin HkdfPrfQuery
  KemIndCca KemIndCcaAdv KemIndCcaNativeRAMWithin hkdfPrfAnsBudget hkdfPrfExp hkdfPrfSpec
  hndlKeyIndAnsBound hndlKeyIndAnsBudget hndlKeyIndIOBound instBitCodecHkdfPrfQuery
  instBitCodecHkdfPrfSigma instBitCodecKemCcaQuery instBitCodecKemCcaSigma kemCcaAnsBudget
  kemCcaSpec kemIndCcaExp)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (answersFitAt_sum encode_bool_len
  encode_bytes_len encode_drKey_len_of_32 encode_option_none_len encode_option_some_len
  encode_prod_len hkdfDerive96_byte_lens primImpl_shortAnsAt shortAnsAt_sigmaCodec_iff
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff sigAndDdh_stateless_shortAnsAt sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 countMacro
  link1_ramProgramBits_le_tight)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (pqxdhRAMTimeMin_le_addrBudget
  pqxdhTimeH_le_addrBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvOK RAMHandleChainHaltsByKind RAMHandleLoopHaltsByKind SigDdhAnsHonest SigInHonest
  UnitInHonest gdhChalPreds isGameKind isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded
  liftChalPred pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt clsPredThreeRightSum clsPredTwoSum linkRegs modeCapTotal modeNumClasses
  modeSpec_threeRightSum modeSpec_twoSum packBits_mem_lt ramInstrBits_ge_six wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  isQueryBoundP_routeUnifAssoc pqChalAnsBudget_eq_sigAndDdh primBaseImpl_liftTarget_inl_run
  primBaseImpl_liftTarget_inr_mem sampleBytes32_len shortAnsNonemptyAt_primSpec
  shortAnsNonemptyAt_sigAndDdh shortAnsNonemptyAt_sum sigPkGen_honest_and_fit
  simulateQ_routeUnifAssoc_split simulateQ_stateful_capQ_eq_of_restrictAnsAt
  simulateQ_stateful_eq_of_honest unifAssocBridge_toQueryImpl x25519Base_pair_honest_and_fit)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params
  ramRunHaltsAt_weaken_memOK restrictHonest simulateQ_eq_of_honest supportHonest)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At (FallbackSpecAt
  hndlAnsCapFallbackCode hndlAnsCapFallback_spec perQueryLinkStepsAt prog_halts_at
  prog_obs_honest_at)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest
  KemCcaInHonest hkdfPrfChalPreds hndlHkdfPrfWire hndlKemCcaWire kemCcaChalPreds
  pqChalAnsBudget_eq_hkdfPrf pqChalAnsBudget_eq_kemCca shortAnsNonemptyAt_hkdfPrfSpec
  shortAnsNonemptyAt_kemCcaSpec)

/-! ## §1. Decoupled-`nAns` Honest-Response Certificates, Resource Bundles, & Game Context -/

/-- Bundled tight 1-stage `RawStats1` + relocation/size budget certificate at `D_tight`
(mirrors `PqMFTightLink.TightCert1`, with `+ 221` slack for `fallbackLen ≤ 21`). -/
@[expose] def HndlTightCert1 (D_tight : ℕ) (R : OracleRAMTransducer) : Prop :=
  ∃ N₀ nfbN₀ K_pc L1 L2 L3 W_sum Q_cnt H_cnt,
    RawStats1 N₀ L1 L2 L3 W_sum Q_cnt H_cnt 0 R ∧
    15 ≤ N₀ ∧ natFieldBits N₀ ≤ nfbN₀ ∧ K_pc ≤ 47 ∧
    2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 221 < 2 ^ K_pc ∧
    max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc + 2)) * (L1 + L2 + L3) + W_sum +
      (1500 + 2 * 192 + 15 * (2 * K_pc + 2)) * Q_cnt +
      (140 + 2 * (2 * K_pc + 2)) * H_cnt ≤ D_tight

theorem HndlTightCert1.of_raw {D_tight N₀ nfbN₀ K_pc L1 L2 L3 W_sum Q_cnt H_cnt : ℕ}
    {R : OracleRAMTransducer} (hRaw : RawStats1 N₀ L1 L2 L3 W_sum Q_cnt H_cnt 0 R)
    (hnfb : natFieldBits N₀ ≤ nfbN₀) (hN₀ : 15 ≤ N₀ := by decide) (hK : K_pc ≤ 47 := by decide)
    (hReloc : 2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 221 < 2 ^ K_pc := by decide)
    (hDTight : max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc + 2)) * (L1 + L2 + L3) + W_sum +
      (1500 + 2 * 192 + 15 * (2 * K_pc + 2)) * Q_cnt +
      (140 + 2 * (2 * K_pc + 2)) * H_cnt ≤ D_tight := by decide) :
    HndlTightCert1 D_tight R :=
  ⟨N₀, nfbN₀, K_pc, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, hN₀, hnfb, hK, hReloc, hDTight⟩

/-- Honest-challenger 1-stage game-response canonicality & per-query `≤ ansA t` fit along
`supportHonest honestW` for queries of length `≤ n`. -/
@[expose] def HndlRAMHandleLoopHonestResp {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ) (ansA : G.Domain → ℕ)
    (honestW : (q : W_chal.Domain) → W_chal.Range q → Prop) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, _ => True
  | fuel + 1, rem, snap =>
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW
            (evalRAMPhase (spec := W_chal) wd M R.handleP
              (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          p.1.length ≤ ansA t ∧
          HndlRAMHandleLoopHonestResp w R wd M K n ansA honestW fuel
            (Function.update rem k (rem k - 1)) p.2

/-- End-to-end honest-challenger 1-stage game-response canonicality & per-query `≤ ansA t` fit. -/
@[expose] def HndlRAMHandleChainHonestResp {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel : ℕ) (counts : Fin K → ℕ)
    (n : ℕ) (ansA : G.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W_chal.Domain) → W_chal.Range q → Prop) : Prop :=
  ∀ x : In, honestIn x →
    ∀ p₀ ∈ supportHonest honestW
        (evalRAMPhase (spec := W_chal) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
          (w.cIn.encode x)),
      HndlRAMHandleLoopHonestResp w R wd M K n ansA honestW qFuel counts p₀.2

/-- Named 1-stage transducer obligations for per-query `ansA` HNDL linking (`HndlRes1`). -/
structure HndlRes1 {ι ιW ιT In Out : Type}
    {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n : ℕ) (ansA : G.Domain → ℕ) (nIO q_off : ℕ)
    (counts : Fin 2 → ℕ) (ansW : W.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    {numClasses : ℕ} (ps : Fin numClasses → W.Domain → Bool)
    (caps : Fin numClasses → ℕ) (wire : TransducerWireSpec G W T In Unit Bool Out)
    (R : OracleRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  budgetAndChain :
    ∃ (T_unif T_split qInit qFin : ℕ) (qKind : Fin 2 → ℕ),
      2 * T_unif + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤
        pqxdhRAMTime S b nIO ∧
      2 * T_split + 16 * (qInit + counts 0 * qKind 0 + counts 1 * qKind 1 + qFin) + 64 ≤
        pqxdhRAMTimeSplit S b q_off nIO ∧
      R.tStep ≤ T_unif ∧
      R.tInit + b.q_total * R.tStep + R.tFin ≤ T_unif ∧
      RAMKindBudget R w n 2 counts T_split ∧
      RAMHandleChainHaltsByKind wire R w RAMMacros.none 2 b.q_total counts
        qInit qKind qFin n nIO (min T_unif T_split + nIO + 2) ansW
  honestResp :
    HndlRAMHandleChainHonestResp wire R w RAMMacros.none 2 b.q_total counts n ansA honestIn honestW
  queryCaps :
    ∀ (x : In), honestIn x → (wire.cIn.encode x).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      ∀ j : Fin numClasses,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W) ansW)
            (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt W ansW) (ps j) q = true)
          (caps j)

/-- Shared game, wire, and resource context for per-query `ansA` HNDL tight linkers. -/
structure HndlLinkGameCtx {ιG : Type} (G : OracleSpec ιG) [BitCodec G.Domain]
    [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    (S : Setup) (P : Primitives) (b : QueryBudget) (addrBound w n maxAns : ℕ)
    (ansA : G.Domain → ℕ) (nIO q_off T_A D_A : ℕ)
    (counts : Fin 2 → ℕ) (g_game : GameWireCodec G)
    (oa : OracleComp (unifSpec + G) Bool) (advOK : OracleComp (unifSpec + G) Bool → Prop) : Prop where
  hP : CryptoWellFormedPrimitivesδ P
  hSpqr : SpqrOutBounded P
  hLawG : LawfulBitCodec G.Domain
  hEncPos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length
  hSigG : ∀ (gq : G.Domain) (a : G.Range gq),
    BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ BitCodec.encode a
  hGameEnc : g_game.encQ = BitCodec.encode
  hGameKindLt : ∀ t : G.Domain, g_game.kind t < 2
  hw : RAMWordWindow w
  hAddrLo : 2 ^ 60 ≤ addrBound
  hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4)
  hnMin : ramWireMin ≤ n
  hnMax : n ≤ ramWireMax
  hnLeAns : n ≤ maxAns
  hnAnsIO : maxAns + 2 ^ 18 ≤ nIO
  hqOff : q_off ≤ b.q_ro + b.q_roRoot
  hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO
  hDA : Fits w D_A
  hCountsLe : counts 0 ≤ b.q_total ∧ counts 1 ≤ b.q_total
  hAdv : GameAdvRAMWithinAt G addrBound w n ansA T_A b.q_total D_A oa
  hAdvBnd : AdvGameBounded g_game b.q_total counts n oa
  hAdvOK : advOK oa

/-- Generic `HndlLinkGameCtx` constructor for `keyIndSpec S` at arbitrary `maxAns`, `ansA`, `nIO`. -/
theorem mkKeyIndLinkCtxAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {addrBound w n maxAns nIO T_A D_A : ℕ}
    {ansA : (keyIndSpec S).Domain → ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnLeAns : n ≤ maxAns) (hnAnsIO : maxAns + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n ansA T_A b.q_total D_A A.1.run) :
    HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n maxAns ansA nIO b.q_ro T_A D_A
      (keyIndKindCounts b) (keyIndGame S) A.1.run (KeyIndAdvOK S b) :=
  { hP, hSpqr, hLawG := lawful_keyIndQuery S,
    hEncPos := fun t => by
      cases t <;>
        (simp only [BitCodec.encode, enc, List.length_append, List.length_cons, List.length_nil]
         omega),
    hSigG := fun _ _ => rfl, hGameEnc := rfl, hGameKindLt := fun t => (keyIndQueryKind t).isLt,
    hw, hAddrLo, hAddrHi, hnMin := hn, hnMax, hnLeAns, hnAnsIO,
    hqOff := Nat.le_add_right b.q_ro b.q_roRoot, hOK, hDA,
    hCountsLe := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩,
    hAdv := hA, hAdvBnd := keyIndBoundedAdv_advGameBounded A hA.2, hAdvOK := A.2 }

theorem mkHndlKeyIndCtxAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n))
      (hndlKeyIndIOBound S b n))
    (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hndlKeyIndAnsBudget S b n)
      T_A b.q_total D_A A.1.run) :
    HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n (hndlKeyIndAnsBound S b n)
      (hndlKeyIndAnsBudget S b n) (hndlKeyIndIOBound S b n) b.q_ro T_A D_A (keyIndKindCounts b)
      (keyIndGame S) A.1.run (KeyIndAdvOK S b) :=
  mkKeyIndLinkCtxAt hP hSpqr hw hAddrLo hAddrHi hn hnMax
    (by unfold hndlKeyIndAnsBound; omega) le_rfl hOK hDA A hA

/-! ## §2. Local Arithmetic & Tight Single-Stage Core (`hndlLink1_core_tight`) -/

private theorem p_length_lt_pow_of_bits_local {r_A w D_A : ℕ} (p_A : RAMProgram r_A)
    (hDA : Fits w D_A) (hBits : ramProgramBits p_A ≤ D_A) : p_A.length < 2 ^ w := by
  have hSum : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := fun xs => by
    induction xs with
    | nil => simp
    | cons hd _ ih =>
        have := ramInstrBits_ge_six hd
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := hSum p_A; unfold Fits at hDA; unfold ramProgramBits at hBits; omega

private theorem ramWidthOK_mul_lt {w A nIO : ℕ} (hOK : RAMWidthOK w A nIO) :
    (A + nIO + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hOK
  by_cases h0 : (A + nIO + 1) * (w + 1) = 0
  · have := Nat.two_pow_pos w; omega
  · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)

private theorem hndlLink1_time_le_local
    {qTot n nAns nIO w wordsIn T_A T_unif T_split qInit qFin qk0 qk1 c0 c1 tInit tStep tFin sk0 sk1
      rtU rtS : ℕ}
    (hw192 : w ≤ 192) (hWordsIn : wordsIn ≤ n) (hnLeAns : n ≤ nAns) (hnAnsIO : nAns + 2 ^ 18 ≤ nIO)
    (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot) (_hrtU_ge : 1024 ≤ rtU) (hrtS_ge : 1024 ≤ rtS)
    (hTu : 2 * T_unif + 16 * (qInit + qTot * max qk0 qk1 + qFin) + 64 ≤ rtU)
    (hTs : 2 * T_split + 16 * (qInit + c0 * qk0 + c1 * qk1 + qFin) + 64 ≤ rtS)
    (hTimeUnif : tInit + qTot * tStep + tFin ≤ T_unif)
    (hKindSum : tInit + (c0 * sk0 + c1 * sk1) + tFin ≤ T_split)
    (P_cmp : Prop) [Decidable P_cmp] :
    (10 * (1 + wordsIn) + 22) + (2 * tInit + 16 * qInit + 3) + 1 + T_A +
      qTot * (63 * n + 21 * nAns + 2 * w + 91) +
      2 * (if P_cmp then c0 * tStep + c1 * tStep else c0 * sk0 + c1 * sk1) +
      16 * (c0 * qk0 + c1 * qk1) +
      9 + (2 * tFin + 16 * qFin + 3) + (18 + (min T_unif T_split + nIO + 2)) ≤
      T_A + 4 * (if P_cmp then rtU else rtS) + 1024 * ((qTot + 1) * (nIO + 1)) := by
  have hPerQ : qTot * (63 * n + 21 * nAns + 2 * w + 91) ≤ 85 * ((qTot + 1) * (nIO + 1)) :=
    (Nat.mul_le_mul_left qTot (show 63 * n + 21 * nAns + 2 * w + 91 ≤ 85 * (nIO + 1) by omega)).trans <| by
      rw [show qTot * (85 * (nIO + 1)) = 85 * (qTot * (nIO + 1)) by ring]
      exact Nat.mul_le_mul_left 85 (Nat.mul_le_mul_right (nIO + 1) (Nat.le_succ qTot))
  have h1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  split_ifs with hCmp
  · have := Nat.min_le_left T_unif T_split
    have := Nat.mul_le_mul_right tStep hc0; have := Nat.mul_le_mul_right tStep hc1
    have := Nat.mul_le_mul hc0 (Nat.le_max_left qk0 qk1); have := Nat.mul_le_mul hc1 (Nat.le_max_right qk0 qk1); omega
  · have := Nat.min_le_right T_unif T_split; omega

private def mkLink1Params {Out : Type} [BitCodec Out] {r_A : ℕ}
    (R : OracleRAMTransducer) (dOut : Out) (w n_in n nAnsMin addrBound bankSz : ℕ)
    (mode : CapMode) (linkCaps : Fin 4 → ℕ) (p_A : RAMProgram r_A)
    (fallbackLen fallbackSteps : ℕ)
    (fallbackCode : ℕ → RAMProgram (linkRegs R.r (r_A + 1))) : Link1Params R.r r_A :=
  let stageB := addrBound + bankSz
  let dfltB := stageB + max 1 (wordsFor w n)
  { w, n_in, n, nAns_A := nAnsMin, n_q := 2 ^ w - 1, mode, caps := linkCaps,
    addrBound, bankBase := addrBound, bankSize := bankSz, stageBase := stageB,
    dfltBase := dfltB, dfltWords := 1, abortOutBase := dfltB + 1,
    abortOutLen := (BitCodec.encode dOut).length,
    abortWordVal := (packBits w (BitCodec.encode dOut)).headD 0,
    p_init := R.initP, p_handle := R.handleP, p_fin := R.finishP, p_A,
    fallbackLen, fallbackSteps, fallbackCode }

private theorem link1_desc_le_tight_R {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] {Out : Type} [BitCodec Out] {r_A : ℕ}
    (R : OracleRAMTransducer) (P_lk : Link1Params R.r r_A) (dOut : Out)
    (hPI : P_lk.p_init = R.initP) (hPH : P_lk.p_handle = R.handleP) (hPF : P_lk.p_fin = R.finishP)
    {D_tight D_A : ℕ} (hCert : HndlTightCert1 D_tight R)
    (hFbSpec : FallbackSpec G P_lk.w P_lk.nAns_A P_lk.stageBase P_lk.dfltBase P_lk.dfltWords
      P_lk.fallbackLen P_lk.fallbackSteps P_lk.fallbackCode)
    (hw192 : P_lk.w ≤ 192) (hFbLen : P_lk.fallbackLen ≤ 21)
    (hDA : Fits P_lk.w D_A) (hBitsA : ramProgramBits P_lk.p_A ≤ D_A)
    (hdOutLen : (BitCodec.encode dOut).length ≤ 8)
    (hConsts : P_lk.bankBase < 2 ^ 192 ∧ P_lk.bankSize < 2 ^ 192 ∧ P_lk.stageBase < 2 ^ 192 ∧
      P_lk.dfltBase < 2 ^ 192 ∧ P_lk.abortOutBase < 2 ^ 192 ∧ P_lk.abortOutLen < 2 ^ 192 ∧
      P_lk.abortWordVal < 2 ^ 192 ∧ P_lk.initWords < 2 ^ 192) :
    ramProgramBits P_lk.prog + (BitCodec.encode dOut).length ≤ pqxdhDescH D_tight D_A := by
  obtain ⟨N₀, nfbN₀, K_pc, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, hN₀, hnfb, hK, hReloc, hDTight⟩ := hCert
  have hRr : R.r = numRegs := hRaw.r_eq
  cases R with
  | mk r_R initP handleP finishP tInit tStep tStepK tFin =>
    dsimp only at hRr hPI hPH hPF hRaw; subst hRr; rw [← hPI, ← hPH, ← hPF] at hRaw
    have hABits192 : ramProgramBits P_lk.p_A < 2 ^ 192 :=
      lt_of_le_of_lt hBitsA (lt_of_lt_of_le hDA (Nat.pow_le_pow_right (by decide) hw192))
    obtain ⟨_, hL1, hL2, hL3, hW, hQ, hH, hM⟩ := hRaw; dsimp only at hL1 hL2 hL3 hW hQ hH hM
    have hProgBits := link1_ramProgramBits_le_tight P_lk (G := G) hFbSpec N₀ K_pc hN₀ hK hw192
      (by omega) hABits192 hConsts (by omega)
    have hM1 := Nat.mul_le_mul (show max (max 76 (18 + natFieldBits N₀)) (33 + (2 * K_pc + 2)) ≤
        max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc + 2)) by omega)
      (show P_lk.p_init.length + P_lk.p_handle.length + P_lk.p_fin.length ≤ L1 + L2 + L3 by omega)
    have hM2 := Nat.mul_le_mul
      (show 1500 + 2 * P_lk.w + 15 * (2 * K_pc + 2) ≤ 1500 + 2 * 192 + 15 * (2 * K_pc + 2) by omega) hQ
    have hM3 := Nat.mul_le_mul_left (140 + 2 * (2 * K_pc + 2)) hH
    have hM4 : (60 + natFieldBits N₀) *
        (countMacro P_lk.p_init + countMacro P_lk.p_handle + countMacro P_lk.p_fin) = 0 := by
      rw [Nat.eq_zero_of_le_zero hM, Nat.mul_zero]
    have hBA : 516 * ramProgramBits P_lk.p_A ≤ ramLinkFactor * D_A := by
      unfold ramLinkFactor; exact Nat.mul_le_mul (by decide) hBitsA
    have hCst : 70000 + (BitCodec.encode dOut).length ≤ ramComposeD := by unfold ramComposeD; omega
    unfold pqxdhDescH; clear hABits192 hConsts hReloc hDA hFbSpec hFbLen hN₀ hnfb hK hw192; omega

/-- **Tight linear unified 1-stage per-query `ansA` HNDL native linker (`hndlLink1_core_tight`).** -/
theorem hndlLink1_core_tight {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {T : OracleSpec ιT} {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_tight : ℕ} {S : Setup} {P : Primitives} {b : QueryBudget}
    {addrBound w n maxAns n_in nIO q_off T_A D_A Q_L : ℕ} {ansA : G.Domain → ℕ}
    {counts : Fin 2 → ℕ} {g_game : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    {ansW_raw ansW_halt : W.Domain → ℕ}
    {honestIn : In → Prop} {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {chalPreds : Fin numClasses → W.Domain → Bool} {chalCaps : Fin numClasses → ℕ}
    {mode : CapMode} {clsPred : Fin 4 → W.Domain → Bool} {linkCaps : Fin 4 → ℕ}
    (ctx : HndlLinkGameCtx G S P b addrBound w n maxAns ansA nIO q_off T_A D_A counts g_game oa advOK)
    (dOut : Out) (ws : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer)
    (hCert : HndlTightCert1 D_tight R) (hnIn : n_in ≤ ramWireMin)
    (hdOutLen : (BitCodec.encode dOut).length ≤ 8) (hLawOut : LawfulBitCodec Out)
    (hWireIn : ws.cIn.encode = BitCodec.encode) (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut) (hWireOutDec : ws.cOut.decode = BitCodec.decode)
    (hGameEq : ws.game = g_game)
    (hAnsEq : ansW_raw = ansW_halt) (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hNotU : mode ≠ .uncapped) (hMode : ModeSpec mode W w clsPred)
    (hCapMap : ∀ j : Fin 4, j.val < modeNumClasses mode →
      ∃ i : Fin numClasses, (∀ q, clsPred j q = chalPreds i q) ∧ linkCaps j = chalCaps i)
    (hQL : modeCapTotal mode linkCaps ≤ Q_L)
    (nAnsMin fallbackLen fallbackSteps : ℕ)
    (fallbackCode : ∀ {r_A : ℕ}, ℕ → ℕ → RAMProgram (linkRegs R.r (r_A + 1)))
    (hMinLe : nAnsMin ≤ maxAns) (hFbLen : fallbackLen ≤ 21)
    (hFbSpec : ∀ {r_A : ℕ} (stageB dfltB : ℕ), maxAns < 2 ^ w →
      FallbackSpecAt (r_R := R.r) (r_A := r_A) G w nAnsMin maxAns stageB dfltB 1
        fallbackLen fallbackSteps ansA (fallbackCode dfltB))
    (hRes : HndlRes1 S b w n ansA nIO q_off counts ansW_raw honestIn honestW
      chalPreds chalCaps ws R advOK) :
    ∃ g : In → OracleComp (unifSpec + W) Out,
      TargetRAMWithin W w n_in ansW_halt (pqxdhTimeH S b q_off T_A nIO) Q_L
        (pqxdhDescH D_tight D_A) g ∧
      (∀ (x : In) (j : Fin 4), j.val < modeNumClasses mode →
        IsQueryBoundP (g x) (fun t => liftPred (clsPred j) t = true) (linkCaps j)) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ n_in → honestIn x →
        simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_halt q a)) (g x) =
          simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_halt q a))
            (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) ∧
      (∀ (x : In) (impl : QueryImpl W ProbComp),
        (BitCodec.encode x).length ≤ n_in → honestIn x →
        (∀ q a, a ∈ support (impl q) → honestW q a ∧ ShortAnsAt W ansW_halt q a) →
        simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (g x) =
          simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
            (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) := by
  subst hAnsEq
  have hGameEnc : ws.game.encQ = BitCodec.encode := hGameEq ▸ ctx.hGameEnc
  have hGameKindLt : ∀ t : G.Domain, ws.game.kind t < 2 := hGameEq ▸ ctx.hGameKindLt
  have hAdvBnd : AdvGameBounded ws.game b.q_total counts n oa := hGameEq ▸ ctx.hAdvBnd
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hBitsA, hRunA0⟩, hFitA⟩ := ctx.hAdv
  obtain ⟨hRunA_H, hRunA_C, hRunA_Eq⟩ := hRunA0 () (by decide)
  obtain ⟨T_unif, T_split, qInit, qFin, qKind,
    hTu, hTs, _, hTimeUnif, ⟨htStepKLen, hKindSum⟩, hChainH⟩ := hRes.budgetAndChain
  let bankSz := min T_unif T_split + nIO + 2
  let dfltB := addrBound + bankSz + max 1 (wordsFor w n)
  let P_lk := mkLink1Params R dOut w n_in n nAnsMin addrBound bankSz mode linkCaps p_A
    fallbackLen fallbackSteps (fallbackCode dfltB)
  let T_H := pqxdhTimeH S b q_off T_A nIO
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw.1
  have hPowW192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) ctx.hw.2
  have hPowSplit : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hEq : w = (w - 4) + 4 := by have := ctx.hw.1; omega
    conv_rhs => rw [hEq, Nat.pow_add]
    ring
  have hPow60 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by have := ctx.hw.1; omega)
  have hW_lt := ramWidthOK_mul_lt ctx.hOK
  have hAddrLtBank : pqxdhAddrBudget S b T_A nIO < 2 ^ (w - 4) := by
    have : 16 * pqxdhAddrBudget S b T_A nIO < 2 ^ w := by have := ctx.hw.1; nlinarith only [hW_lt, this]
    omega
  have hnIOLt : 65 * nIO < 2 ^ w := by have := ctx.hw.1; nlinarith only [hW_lt, this]
  have hMaxAnsLt : maxAns < 2 ^ w := by have := ctx.hnAnsIO; omega
  have hFbAt : FallbackSpecAt G P_lk.w P_lk.nAns_A maxAns P_lk.stageBase P_lk.dfltBase P_lk.dfltWords
      P_lk.fallbackLen P_lk.fallbackSteps ansA P_lk.fallbackCode := hFbSpec (addrBound + bankSz) dfltB hMaxAnsLt
  have hFbEmpty := hFbAt.toEmptyFallbackSpec.{0}
  have hnMinVal : ramWireMin = 2 ^ 16 := rfl; have hnMaxVal : ramWireMax = 2 ^ 20 := rfl
  have hBankLt : P_lk.bankSize < 2 ^ (w - 4) := lt_of_le_of_lt (by
    have hMin := pqxdhRAMTimeMin_le_addrBudget S b ctx.hqOff T_A nIO
    have hIO_le_addr : 1024 * (nIO + 1) ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      have : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      clear * - this; omega
    have hT1 : min T_unif T_split * 2 ≤ min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) := by omega
    unfold Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.pqxdhRAMTimeMin at hMin
    dsimp only [P_lk, mkLink1Params, bankSz]; clear * - hMin hIO_le_addr hT1; omega) hAddrLtBank
  have hTH_fit : T_H ≤ 2 ^ w :=
    le_of_lt <| lt_of_le_of_lt (pqxdhTimeH_le_addrBudget S b ctx.hqOff T_A nIO) (lt_of_lt_of_le hAddrLtBank (by omega))
  have hMaxAnsFit : n + maxAns < 2 ^ w := by have := ctx.hnLeAns; have := ctx.hnAnsIO; omega
  have hWF_nin := wordsFor_le_self w n_in; have hWF_n := wordsFor_le_self w n
  have hBitsA_le : ramProgramBits p_A ≤ D_A := le_trans (Nat.le_add_right _ _) hBitsA
  have hLay : P_lk.LayoutOK dOut :=
    { w_ge := Nat.le_trans (by decide) ctx.hw.1
      n_in_fit := lt_of_le_of_lt hnIn (lt_of_lt_of_le (by rw [hnMinVal]; decide) hPow64)
      n_fit := lt_of_le_of_lt ctx.hnMax (lt_of_lt_of_le (by rw [hnMaxVal]; decide) hPow64)
      nAns_fit := by dsimp [P_lk, mkLink1Params]; omega
      n_q_fit := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
      p_A_fit := p_length_lt_pow_of_bits_local p_A ctx.hDA hBitsA_le
      bank_ge_two := by dsimp [P_lk, mkLink1Params, bankSz]; omega
      initWords_le_addr := by
        dsimp [P_lk, mkLink1Params, Link1Params.initWords]
        exact le_trans (show 1 + wordsFor w n_in ≤ 1 + 2 ^ 16 by rw [hnMinVal] at hnIn; omega)
          (le_trans (by decide) ctx.hAddrLo)
      initWords_le_bank := by
        dsimp [P_lk, mkLink1Params, Link1Params.initWords, bankSz]
        have := ctx.hnMin; have := ctx.hnLeAns; have := ctx.hnAnsIO; unfold ramWireMin at *; omega
      qWords_le_bank := by dsimp [P_lk, mkLink1Params, bankSz]; have := ctx.hnLeAns; have := ctx.hnAnsIO; omega
      addr_le_bank := le_rfl, bank_le_stage := le_rfl
      stage_le_dflt := by dsimp [P_lk, mkLink1Params]; omega, dflt_le_abort := le_rfl
      total_lt_pow := by
        dsimp [P_lk, mkLink1Params, Link1Params.totalAddrBound, bankSz]
        have hBk : min T_unif T_split + nIO + 2 < 2 ^ (w - 4) := hBankLt
        have hM : max 1 (wordsFor w n) ≤ n + 1 := Nat.max_le.2 ⟨by omega, by omega⟩
        have hA := ctx.hAddrHi; have hN : n ≤ 2 ^ 20 := ctx.hnMax
        clear * - hBk hM hA hN hPow60 hPowSplit; omega
      dOut_len_le_w := le_trans hdOutLen (le_trans (by decide) ctx.hw.1)
      abortOutLen_eq := rfl, abortWordVal_eq := rfl }
  have hDL : ramProgramBits P_lk.prog + (BitCodec.encode dOut).length ≤ pqxdhDescH D_tight D_A := by
    have hTot192 : P_lk.totalAddrBound < 2 ^ 192 := lt_of_lt_of_le hLay.total_lt_pow hPowW192
    have hAbWordLt : P_lk.abortWordVal < 2 ^ 192 := by
      dsimp [P_lk, mkLink1Params]; rcases hpk : packBits w (BitCodec.encode dOut) with _ | ⟨v, tl⟩
      · simp
      · exact lt_of_lt_of_le (packBits_mem_lt (BitCodec.encode dOut) (by rw [hpk]; simp)) hPowW192
    have hT : P_lk.bankBase ≤ P_lk.totalAddrBound ∧ P_lk.bankSize ≤ P_lk.totalAddrBound ∧
        P_lk.stageBase ≤ P_lk.totalAddrBound ∧ P_lk.dfltBase ≤ P_lk.totalAddrBound ∧
        P_lk.abortOutBase ≤ P_lk.totalAddrBound := by
      dsimp only [P_lk, mkLink1Params, Link1Params.totalAddrBound]; omega
    exact link1_desc_le_tight_R R P_lk dOut rfl rfl rfl hCert hFbEmpty ctx.hw.2 hFbLen ctx.hDA hBitsA_le hdOutLen
      ⟨lt_of_le_of_lt hT.1 hTot192, lt_of_le_of_lt hT.2.1 hTot192, lt_of_le_of_lt hT.2.2.1 hTot192,
       lt_of_le_of_lt hT.2.2.2.1 hTot192, lt_of_le_of_lt hT.2.2.2.2 hTot192,
       lt_of_le_of_lt hdOutLen (by decide), hAbWordLt, by
         dsimp only [P_lk, mkLink1Params, Link1Params.initWords]
         exact lt_of_le_of_lt (Nat.add_le_add_left (le_trans hWF_nin hnIn) 1) (by rw [hnMinVal]; decide)⟩
  clear hCert hPow64 hPowW192 hPowSplit hPow60 hW_lt hAddrLtBank hnIOLt hBankLt hWF_n
  let kindOf : G.Domain → Fin 2 := fun gq => ⟨ws.game.kind gq, hGameKindLt gq⟩
  let stepMax : Fin 2 → ℕ :=
    if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then fun _ => R.tStep
    else fun k => R.tStepK.getD k.val 0 + ramKindIO w n
  have hKindBnd : ∀ k : Fin 2,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k) :=
    fun k => isQueryBoundP_mono_pred oa (fun q hq => by
      rcases q with _ | t
      · simp [liftPred] at hq
      · simp only [liftPred, decide_eq_true_eq, Fin.ext_iff, kindOf] at hq; simp [isGameKind, hq])
      (hAdvBnd.2.1 k)
  have hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P_lk.n →
      stepFuel P_lk.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq) := by
    intro gq hLen; dsimp only [P_lk, mkLink1Params, stepMax]; unfold stepFuel
    split_ifs
    · rcases R.tStepK with _ | ⟨_, _⟩ <;> [exact le_rfl; exact Nat.min_le_left _ _]
    · rcases hKeq : R.tStepK with _ | ⟨hd, tl⟩
      · rw [hKeq] at htStepKLen; simp at htStepKLen
      · refine le_trans (Nat.min_le_right _ _) ?_
        have hLtLen : ws.game.kind gq < (hd :: tl).length := by rw [← hKeq, htStepKLen]; exact hGameKindLt gq
        have hGetD : (hd :: tl).getD (ws.game.kind gq) R.tStep = (hd :: tl).getD (kindOf gq).val 0 := by
          dsimp only [kindOf]; simp [List.getD, List.getElem?_eq_getElem hLtLen]
        have hMulLe : runnerIOK * ((ws.game.encQ gq).length / w + 1) ≤ ramKindIO w n := by
          unfold ramKindIO; rw [hGameEnc]
          exact Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hLen) 1)
        dsimp only; rw [hGetD]; exact Nat.add_le_add_left hMulLe _
  have hTL : (10 * P_lk.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      b.q_total * perQueryLinkStepsAt P_lk maxAns + 2 * (∑ k : Fin 2, counts k * stepMax k) +
      16 * (∑ k : Fin 2, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P_lk.bankSize) ≤ T_H := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; rw [Fin.sum_univ_two] at hKindSum
    have hStepSumEq : counts 0 * stepMax 0 + counts 1 * stepMax 1 =
        if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then
          counts 0 * R.tStep + counts 1 * R.tStep
        else counts 0 * (R.tStepK.getD 0 0 + ramKindIO w n) +
          counts 1 * (R.tStepK.getD 1 0 + ramKindIO w n) := by dsimp only [stepMax]; split_ifs <;> rfl
    have hTH_ge : T_A + 4 * (if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then
        pqxdhRAMTime S b nIO else pqxdhRAMTimeSplit S b q_off nIO) +
        1024 * ((b.q_total + 1) * (nIO + 1)) ≤ T_H := by
      dsimp only [T_H]; unfold pqxdhTimeH pqxdhRAMTime pqxdhRAMTimeSplit linkOverhead; dsimp only
      split_ifs with hC
      · rw [Nat.min_eq_left hC]; exact Nat.le_add_right _ _
      · rw [Nat.min_eq_right (Nat.le_of_not_le hC)]; exact Nat.le_add_right _ _
    have hRTU_ge : 1024 ≤ pqxdhRAMTime S b nIO := by clear * -; unfold pqxdhRAMTime ramTime ramTime0; omega
    have hRTS_ge : 1024 ≤ pqxdhRAMTimeSplit S b q_off nIO := by
      clear * -; unfold pqxdhRAMTimeSplit ramTime ramTime0; omega
    have hWF_nin := wordsFor_le_self w n_in
    dsimp only [P_lk, mkLink1Params, perQueryLinkStepsAt, Link1Params.initWords, bankSz]; rw [hStepSumEq]
    exact le_trans (hndlLink1_time_le_local ctx.hw.2 (by have := ctx.hnMin; omega) ctx.hnLeAns ctx.hnAnsIO
      ctx.hCountsLe.1 ctx.hCountsLe.2 hRTU_ge hRTS_ge hTu hTs hTimeUnif hKindSum
      (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off)) hTH_ge
  let Inv_loop := RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n bankSz ansW_raw
  let Inv_honest := HndlRAMHandleLoopHonestResp ws R w RAMMacros.none 2 n ansA honestW
  have hInIO : ∀ x : In, (BitCodec.encode x).length ≤ P_lk.n_in → (ws.cIn.encode x).length ≤ nIO := by
    intro x hx; rw [hWireIn]; dsimp [P_lk, mkLink1Params] at hx
    have := ctx.hnMin; have := ctx.hnLeAns; have := ctx.hnAnsIO; omega
  have hInitH : ∀ x, (BitCodec.encode x).length ≤ P_lk.n_in →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (ramRunPhase (spec := W) P_lk.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
          (∀ a ∈ c.touched, a < P_lk.bankSize) ∧ Inv_loop b.q_total counts ⟨c.data, c.touched⟩ := fun x hx o ho =>
    let ⟨out, c, hEq, ht, hq, _, hTouch, _, hLoop⟩ := hChainH x (hInIO x hx) o ho
    ⟨out, c, hEq, ht, hq, hTouch, hLoop⟩
  have hStepH : ∀ qRem' rem snap gq,
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P_lk.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (ramRunPhase (spec := W) P_lk.w RAMMacros.none R.handleP
            (stepFuel P_lk.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P_lk.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P_lk.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩ := by
    intro qRem' rem snap gq hInv hRem hLen o ho
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, hCanon, hLoop'⟩ :=
      hInv.2 gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) o ho
    exact ⟨out, c, rfl, ht, hq, hTouch, by rw [ctx.hSigG]; exact congrArg _ hCanon, hLoop'⟩
  have hFinH : ∀ qRem rem snap (bOut : Bool), Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (ramRunPhase (spec := W) P_lk.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P_lk.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) := by
    intro qRem rem snap bOut hInv o ho
    have hbLen : (ws.cAOut.encode bOut).length ≤ n := by
      rw [hWireAOut, encode_bool_len]; have := ctx.hnMin; unfold ramWireMin at this; omega
    have hFinPhase := match qRem, hInv with | 0, h => h bOut hbLen | _ + 1, h => h.1 bOut hbLen
    rw [hWireAOut] at hFinPhase
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, y, tail, hDec⟩ := hFinPhase o ho
    rw [hWireOutDec] at hDec; exact ⟨out, c, rfl, ht, hq, hTouch, y, tail, hDec⟩
  have hHalts := prog_halts_at R P_lk ws oa T_A b.q_total Sp_A T_H Q_L kindOf counts
    stepMax qInit qKind qFin Inv_loop ⟨rfl, rfl, rfl⟩ hLay hMaxAnsFit hLawOut ctx.hLawG hNE_W hNotU
    hMode hFbAt hWireIn hGameEnc hRunA_H hRunA_C hRunA_Eq hKindBnd hStepFuel hInitH hStepH hFinH
    (Or.inl hQL) hTL
  have hObs := fun x hx hHx =>
    prog_obs_honest_at R P_lk ws oa T_A b.q_total Sp_A T_H kindOf counts stepMax
      qInit qKind qFin Inv_loop Inv_honest ⟨rfl, rfl, rfl⟩ hLay hMaxAnsFit ctx.hLawG hNE_W hMode
      hTH_fit hFbAt hWireIn hWireAOut hWireOut hGameEnc
      (fun _ _ _ len _ _ _ hFits _ _ _ => by
        have := hFits.1 len; dsimp [P_lk, mkLink1Params] at this ⊢; omega)
      hRunA_H hRunA_C hRunA_Eq hFitA hKindBnd hStepFuel x hx (hInitH x hx) hStepH hFinH
      (hRes.honestResp x hHx)
      (fun _ _ _ gq hInv hRem hLen p hp =>
        let ⟨hCanon, hLenLe, hNext⟩ := hInv gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) p hp
        ⟨by rw [ctx.hSigG]; exact congrArg _ hCanon, hLenLe, hNext⟩)
      (fun j hj => by
        obtain ⟨i, hPredEq, hCapEq⟩ := hCapMap j hj
        dsimp only [P_lk, mkLink1Params]; rw [hCapEq]
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
          (hRes.queryCaps x hHx (hInIO x hx) oa hAdvBnd ctx.hAdvOK i)
        rcases t with _ | q; · simp [liftPred] at ht
        · simp [liftPred, liftChalPred, ← hPredEq q] at ht ⊢; exact ht)
      hTL
  refine ⟨fun x => evalOracleRAM (spec := W) w RAMMacros.none P_lk.prog dOut T_H x,
    ⟨P_lk.totalAddrBound, linkRegs R.r (r_A + 1), P_lk.prog, dOut, hDL, fun x hx => ?_⟩,
    fun x j hj => P_lk.isQueryBoundP_evalOracleRAM T_H hFbEmpty hMode hj dOut x,
    hObs, fun x impl hx hHx hImpl => simulateQ_eq_of_honest impl hImpl (hObs x hx hHx)⟩
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hHalts x hx
  exact ⟨⟨c₀, hLoad₀, ramRunHaltsAt_weaken_memOK (fun _ _ => trivial) hRun₀⟩, rfl⟩

/-! ## §3. Concrete HNDL Primitive Linkers (`kemCca`, `hkdfPrf`, `sig`, `gdh`) -/

/-- Transducer-evaluated `KemIndCcaAdv` wrapper (matching `gdhAdvOf` / `mkAdvOf`). -/
@[expose] def kemCcaAdvOf {ι : Type} {G : OracleSpec ι} (w : ℕ) (R : OracleRAMTransducer)
    (g : GameWireCodec G) (oa : OracleComp (unifSpec + G) Bool)
    (qTot q_dec q_prim : ℕ) : KemIndCcaAdv where
  run := fun pk ct ss =>
    capQ₀ ![fun q => q.isRight, isPrimQuery] ![q_dec, q_prim]
      (R.eval w RAMMacros.none (hndlKemCcaWire g) (fun _ => oa) (pk, ct, ss) qTot)
  q_dec := q_dec
  q_prim := q_prim

/-- Transducer-evaluated `HkdfPrfAdv` wrapper (matching `mkAdvOf` / `intAdvOf`). -/
@[expose] def hkdfPrfAdvOf {ι : Type} {G : OracleSpec ι} (w : ℕ) (R : OracleRAMTransducer)
    (g : GameWireCodec G) (oa : OracleComp (unifSpec + G) Bool)
    (qTot q_prf q_prim : ℕ) : HkdfPrfAdv where
  run :=
    capQ₀ ![fun q => q.isRight, isPrimQuery] ![q_prf, q_prim]
      (R.eval w RAMMacros.none (hndlHkdfPrfWire g) (fun _ => oa) () qTot)
  q_prf := q_prf
  q_prim := q_prim

private theorem qb_route {ιW : Type} {W : OracleSpec ιW} {Out : Type}
    {c : OracleComp (unifSpec + (primSpec + W)) Out} {p : (primSpec + W).Domain → Bool} {k : ℕ}
    {p' : ((unifSpec + primSpec) + W).Domain → Bool}
    (hQB : IsQueryBoundP c (fun t => liftPred p t = true) k)
    (hImp : ∀ t : (unifSpec + (primSpec + W)).Domain, p' (assocDom t) = true → liftPred p t = true) :
    IsQueryBoundP (simulateQ (routeUnifAssoc primSpec W) c) (fun q => p' q = true) k := by
  rw [isQueryBoundP_routeUnifAssoc]; exact isQueryBoundP_mono_pred _ hImp hQB

private theorem capQ_stateless_eq {ιW₂ : Type} {W₂ : OracleSpec ιW₂} {Out : Type}
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)] [∀ i, Inhabited (W₂.Range i)]
    {numClasses : ℕ} {ansW : (primSpec + W₂).Domain → ℕ}
    {honestW : (q : (primSpec + W₂).Domain) → (primSpec + W₂).Range q → Prop}
    {preds : Fin numClasses → ((unifSpec + primSpec) + W₂).Domain → Bool}
    {caps : Fin numClasses → ℕ}
    {oa₁ oa₂ : OracleComp (unifSpec + (primSpec + W₂)) Out}
    (P : Primitives) (impl₂ : QueryImpl W₂ ProbComp)
    (hHon : ∀ q a, a ∈ support ((primImpl P + impl₂) q) → honestW q a ∧ ShortAnsAt (primSpec + W₂) ansW q a)
    (hCaps : ∀ j : Fin numClasses, IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + W₂) ansW) oa₁)
      (fun t => preds j (assocDom t) = true) (caps j))
    (hObs : simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + impl₂)) oa₂ =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + impl₂)) oa₁) :
    simulateQ (primBaseImpl P + impl₂) (capQ₀ preds caps (simulateQ (routeUnifAssoc primSpec W₂) oa₁)) =
      simulateQ (primBaseImpl P + impl₂) (simulateQ (routeUnifAssoc primSpec W₂) oa₂) := by
  unfold capQ₀
  rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  change simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + impl₂)) _ = _
  rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (fun q a ha => (hHon q a ha).2) _ hCaps]
  exact hObs.symm

private def primStateImpl (P : Primitives) (σ : Type) : QueryImpl primSpec (StateT σ ProbComp) :=
  fun q₁ => ((primBaseImpl P).liftTarget (StateT σ ProbComp)) (.inr q₁)

private theorem capQ_stateful_eq {ιW₂ : Type} {W₂ : OracleSpec ιW₂} {Out σ : Type}
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [BitCodec (Σ q : (primSpec + W₂).Domain, (primSpec + W₂).Range q)]
    [∀ i, Inhabited (W₂.Range i)]
    {numClasses : ℕ} {ansW : (primSpec + W₂).Domain → ℕ}
    {honestW : (q : (primSpec + W₂).Domain) → (primSpec + W₂).Range q → Prop}
    {Inv : σ → Prop} {preds : Fin numClasses → ((unifSpec + primSpec) + W₂).Domain → Bool}
    {caps : Fin numClasses → ℕ}
    {oa₁ oa₂ : OracleComp (unifSpec + (primSpec + W₂)) Out}
    (P : Primitives) (impl₂ : QueryImpl W₂ (StateT σ ProbComp)) (s₀ : σ) (hs₀ : Inv s₀)
    (hHon : ∀ s, Inv s → ∀ (q : (primSpec + W₂).Domain) out,
      out ∈ support (((primStateImpl P σ + impl₂) q).run s) →
      (honestW q out.1 ∧ ShortAnsAt (primSpec + W₂) ansW q out.1) ∧ Inv out.2)
    (hCaps : ∀ j : Fin numClasses, IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + W₂) ansW) oa₁)
      (fun t => preds j (assocDom t) = true) (caps j))
    (hObs : simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt (primSpec + W₂) ansW q a)) oa₂ =
      simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt (primSpec + W₂) ansW q a)) oa₁) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT σ ProbComp) + impl₂)
        (capQ₀ preds caps (simulateQ (routeUnifAssoc primSpec W₂) oa₁))).run s₀ =
      (simulateQ ((primBaseImpl P).liftTarget (StateT σ ProbComp) + impl₂)
        (simulateQ (routeUnifAssoc primSpec W₂) oa₂)).run s₀ := by
  unfold capQ₀
  rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  change (simulateQ ((fun u => ((primBaseImpl P).liftTarget _) (.inl u)) + (primStateImpl P σ + impl₂))
    (capQ (fun j t => preds j (assocDom t)) caps _ oa₁)).run s₀ = _
  rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt (W := primSpec + W₂) _ _ _ (primBaseImpl_liftTarget_inl_run P)
    (fun s hs q out hout => ⟨(hHon s hs q out hout).1.2, (hHon s hs q out hout).2⟩) _ hCaps s₀ hs₀]
  exact simulateQ_stateful_eq_of_honest (W := primSpec + W₂) (primBaseImpl_liftTarget_inl_run P) hHon hObs.symm s₀ hs₀

section Linkers

variable {D_tight : ℕ} {S : Setup} {P : Primitives} {b : QueryBudget}
  {addrBound w n maxAns nIO q_off T_A D_A : ℕ} {ansA : (keyIndSpec S).Domain → ℕ}
  {counts : Fin 2 → ℕ} {g_game : GameWireCodec (keyIndSpec S)}
  {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
  {advOK : OracleComp (unifSpec + keyIndSpec S) Bool → Prop}

private theorem twoSum_capMap {ιW₂ : Type} {W₂ : OracleSpec ιW₂} {q_c q_p : ℕ}
    {chalPreds : Fin 2 → (primSpec + W₂).Domain → Bool}
    (hP0 : ∀ q : (primSpec + W₂).Domain, clsPredTwoSum ⟨0, by decide⟩ q = chalPreds 1 q)
    (hP1 : ∀ q : (primSpec + W₂).Domain, clsPredTwoSum ⟨1, by decide⟩ q = chalPreds 0 q) :
    ∀ j : Fin 4, j.val < modeNumClasses .twoSum →
      ∃ i : Fin 2, (∀ q : (primSpec + W₂).Domain, clsPredTwoSum j q = chalPreds i q) ∧
        (![q_p, q_c, 0, 0] : Fin 4 → ℕ) j = (![q_c, q_p] : Fin 2 → ℕ) i := by
  rintro ⟨_ | _ | _, _⟩ hj
  · exact ⟨1, hP0, rfl⟩
  · exact ⟨0, hP1, rfl⟩
  · simp [modeNumClasses] at hj

/-- **Tight native Word-RAM `KemIndCca` linker (`hndl_kemCca_link_tight`).** -/
theorem hndl_kemCca_link_tight {q_dec q_prim : ℕ}
    (ctx : HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n (hndlKeyIndAnsBound S b n)
      (hndlKeyIndAnsBudget S b n) nIO q_off T_A D_A counts g_game oa advOK)
    {R_cca : OracleRAMTransducer} (hCert : HndlTightCert1 D_tight R_cca)
    (hRes : HndlRes1 S b w n (hndlKeyIndAnsBudget S b n) nIO q_off counts pqChalAnsBudget
      KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds ![q_dec, q_prim] (hndlKemCcaWire g_game)
      R_cca advOK) :
    ∃ ccaNat : KemIndCcaAdv,
      (ccaNat.Bounded ∧ ccaNat.q_dec ≤ q_dec ∧ ccaNat.q_prim ≤ q_prim) ∧
      KemIndCcaNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_tight D_A) ccaNat ∧
      KemIndCca P (kemCcaAdvOf w R_cca g_game oa b.q_total q_dec q_prim) =
        KemIndCca P ccaNat := by
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    hndlLink1_core_tight (Q_L := q_dec + q_prim) (n_in := ramWireMin)
      (linkCaps := ![q_prim, q_dec, 0, 0]) ctx false (hndlKemCcaWire g_game) R_cca hCert le_rfl
      (by decide) lawfulBitCodec_bool rfl rfl rfl rfl rfl pqChalAnsBudget_eq_kemCca
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_kemCcaSpec) (by decide)
      (modeSpec_twoSum primSpec kemCcaSpec (by have := ctx.hw.1; omega))
      (twoSum_capMap (fun q => by rcases q with _ | _ <;> rfl) (fun q => by rcases q with _ | _ <;> rfl))
      (by simp [modeCapTotal]; omega) (2 ^ 10) 21 19
      (fun {r_A} dfltB basePC =>
        hndlAnsCapFallbackCode (r_R := R_cca.r) (r_A := r_A) w dfltB (hndlKeyIndAnsBound S b n) basePC)
      (by unfold hndlKeyIndAnsBound; omega) le_rfl
      (fun stageB dfltB hMaxFit => hndlAnsCapFallback_spec S b w n stageB dfltB ctx.hw.1 hMaxFit) hRes
  let ccaNat : KemIndCcaAdv :=
    { run := fun pk ct ss => simulateQ (routeUnifAssoc primSpec kemCcaSpec) (g (pk, ct, ss))
      q_dec := q_dec, q_prim := q_prim }
  refine ⟨ccaNat, ⟨⟨
    fun pk ct ss => qb_route (hQB (pk, ct, ss) ⟨1, by decide⟩ (by simp [modeNumClasses]))
      (fun t ht => by rcases t with _ | (_ | _) <;> exact ht),
    fun pk ct ss => qb_route (hQB (pk, ct, ss) ⟨0, by decide⟩ (by simp [modeNumClasses]))
      (fun t ht => by rcases t with _ | (_ | _) <;> exact ht)⟩, le_rfl, le_rfl⟩,
    ⟨g, hTarget, fun _ _ _ _ => rfl⟩, ?_⟩
  suffices hExp : kemIndCcaExp P (kemCcaAdvOf w R_cca g_game oa b.q_total q_dec q_prim) =
      kemIndCcaExp P ccaNat by unfold KemIndCca; rw [hExp]
  unfold kemIndCcaExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun kp hkp =>
    OracleComp.bind_congr_of_forall_mem_support _ fun r _ => ?_
  rcases hEnc : P.kemEncaps kp.1 r with _ | ⟨ss0, ctStar⟩
  · rfl
  · dsimp only
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ss1 hss1 => ?_
    have hEncLen := ctx.hP.kemEncaps_len kp.1 r ss0 ctStar hEnc
    let ssStar := if bBit then ss0 else ss1
    have hSsLen : ssStar.length = 32 := by dsimp [ssStar]; cases bBit <;> [exact sampleBytes32_len hss1; exact hEncLen.1]
    have hPkLen : kp.1.length = kyberPkLen := by
      simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hkp
      obtain ⟨seed, -, rfl⟩ := hkp; exact (ctx.hP.kemKeyGen_valid seed).1
    have hHonIn : KemCcaInHonest (kp.1, ctStar, ssStar) := ⟨hPkLen, hEncLen.2, hSsLen⟩
    have hFitIn : (BitCodec.encode (kp.1, ctStar, ssStar)).length ≤ ramWireMin := by
      rw [encode_prod_len, encode_prod_len]; dsimp only
      rw [encode_bytes_len, encode_bytes_len, encode_bytes_len, hPkLen, hEncLen.2, hSsLen]
      unfold kyberPkLen ramWireMin; decide
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps kp.2 ct)
    have hHonImpl : ∀ q a, a ∈ support ((primImpl P + decImpl) q) →
        KemCcaAnsHonest q a ∧ ShortAnsAt (primSpec + kemCcaSpec) (ansBudgetSum primAnsBudget kemCcaAnsBudget) q a := by
      intro q a ha; rcases q with q₁ | q₂
      · simp only [QueryImpl.add_apply_inl] at ha
        exact ⟨⟨P, ctx.hP, ctx.hSpqr, ha⟩, (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt ctx.hP ctx.hSpqr q₁ a ha)⟩
      · cases q₂ with | decaps ct =>
        simp only [QueryImpl.add_apply_inr, decImpl] at ha
        have hNone : ShortAnsAt (primSpec + kemCcaSpec) (ansBudgetSum primAnsBudget kemCcaAnsBudget)
            (.inr (.decaps ct)) none := (shortAnsAt_sum_inr_iff ..).2 <| by
          rw [shortAnsAt_sigmaCodec_iff]; change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
          rw [encode_option_none_len]; decide
        split_ifs at ha <;> (simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha)
        · exact ⟨trivial, hNone⟩
        · rcases hDec : P.kemDecaps kp.2 ct with _ | ss
          · exact ⟨by simp [KemCcaAnsHonest], hNone⟩
          · have hLenSs := ctx.hP.kemDecaps_len kp.2 ct ss hDec
            refine ⟨by simp [KemCcaAnsHonest, hLenSs], (shortAnsAt_sum_inr_iff ..).2 ?_⟩
            rw [shortAnsAt_sigmaCodec_iff]; change (BitCodec.encode (some ss)).length ≤ 2 ^ 17
            rw [encode_option_some_len, encode_bytes_len, hLenSs]; decide
    refine congrArg (· >>= _) ?_
    dsimp only [kemCcaAdvOf, ccaNat, hndlKemCcaWire, OracleRAMTransducer.eval]
    rw [unifAssocBridge_toQueryImpl primSpec kemCcaSpec]
    exact capQ_stateless_eq P decImpl hHonImpl (fun j => by
      have hQ0 := hRes.queryCaps (kp.1, ctStar, ssStar) hHonIn
        (le_trans hFitIn (by have := ctx.hnMin; have := ctx.hnLeAns; have := ctx.hnAnsIO; omega))
        oa ctx.hAdvBnd ctx.hAdvOK j
      rw [pqChalAnsBudget_eq_kemCca] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;> (rcases t with _ | (_ | _) <;> simp [assocDom, isPrimQuery, liftChalPred, kemCcaChalPreds] at ht ⊢))
      (hObsP (kp.1, ctStar, ssStar) (primImpl P + decImpl) hFitIn hHonIn hHonImpl)

/-- **Tight native Word-RAM `HkdfPrf` linker (`hndl_hkdfPrf_link_tight`).** -/
theorem hndl_hkdfPrf_link_tight {q_prf q_prim : ℕ}
    (ctx : HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n (hndlKeyIndAnsBound S b n)
      (hndlKeyIndAnsBudget S b n) nIO q_off T_A D_A counts g_game oa advOK)
    {R_prf : OracleRAMTransducer} (hCert : HndlTightCert1 D_tight R_prf)
    (hRes : HndlRes1 S b w n (hndlKeyIndAnsBudget S b n) nIO q_off counts pqChalAnsBudget
      UnitInHonest HkdfPrfAnsHonest hkdfPrfChalPreds ![q_prf, q_prim] (hndlHkdfPrfWire g_game)
      R_prf advOK) :
    ∃ prfNat : HkdfPrfAdv,
      (prfNat.Bounded ∧ prfNat.q_prf ≤ q_prf ∧ prfNat.q_prim ≤ q_prim) ∧
      HkdfPrfNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_tight D_A) prfNat ∧
      HkdfPrf P (hkdfPrfAdvOf w R_prf g_game oa b.q_total q_prf q_prim) =
        HkdfPrf P prfNat := by
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    hndlLink1_core_tight (Q_L := q_prf + q_prim) (n_in := 0) (linkCaps := ![q_prim, q_prf, 0, 0])
      ctx false (hndlHkdfPrfWire g_game) R_prf hCert (Nat.zero_le _) (by decide) lawfulBitCodec_bool
      rfl rfl rfl rfl rfl pqChalAnsBudget_eq_hkdfPrf
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_hkdfPrfSpec) (by decide)
      (modeSpec_twoSum primSpec hkdfPrfSpec (by have := ctx.hw.1; omega))
      (twoSum_capMap (fun q => by rcases q with _ | _ <;> rfl) (fun q => by rcases q with _ | _ <;> rfl))
      (by simp [modeCapTotal]; omega) (2 ^ 10) 21 19
      (fun {r_A} dfltB basePC =>
        hndlAnsCapFallbackCode (r_R := R_prf.r) (r_A := r_A) w dfltB (hndlKeyIndAnsBound S b n) basePC)
      (by unfold hndlKeyIndAnsBound; omega) le_rfl
      (fun stageB dfltB hMaxFit => hndlAnsCapFallback_spec S b w n stageB dfltB ctx.hw.1 hMaxFit) hRes
  let prfNat : HkdfPrfAdv :=
    { run := simulateQ (routeUnifAssoc primSpec hkdfPrfSpec) (g ())
      q_prf := q_prf, q_prim := q_prim }
  refine ⟨prfNat, ⟨⟨
    qb_route (hQB () ⟨1, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | _) <;> exact ht),
    qb_route (hQB () ⟨0, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | _) <;> exact ht)⟩,
    le_rfl, le_rfl⟩, ⟨g, hTarget, rfl⟩, ?_⟩
  suffices hExp : hkdfPrfExp P (hkdfPrfAdvOf w R_prf g_game oa b.q_total q_prf q_prim) =
      hkdfPrfExp P prfNat by unfold HkdfPrf; rw [hExp]
  unfold hkdfPrfExp
  let P_dk : DRKey → Prop := fun dk => dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32
  refine OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun ss _ => ?_
  let implPrf : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) := fun q => do
    if bBit then return P.hkdfDerive96 (q.buildIkm ss)
    else
      let cache ← get
      match cache.find? (fun (q', _) => q' == q) with
      | some (_, dk) => return dk
      | none => let dk ← liftM sampleDRKey96; set ((q, dk) :: cache); return dk
  have hHonChal : ∀ (s : List (HkdfPrfQuery × DRKey)), (∀ e ∈ s, P_dk e.2) →
      ∀ (q : (primSpec + hkdfPrfSpec).Domain) out,
        out ∈ support (((primStateImpl P (List (HkdfPrfQuery × DRKey)) + implPrf) q).run s) →
        (HkdfPrfAnsHonest q out.1 ∧ ShortAnsAt (primSpec + hkdfPrfSpec) (ansBudgetSum primAnsBudget hkdfPrfAnsBudget) q out.1) ∧
        (∀ e ∈ out.2, P_dk e.2) := by
    intro s hs q out hout; rcases q with q₁ | q₂
    · obtain ⟨ha, hsEq⟩ := primBaseImpl_liftTarget_inr_mem hout; rw [hsEq]
      exact ⟨⟨⟨P, ctx.hP, ctx.hSpqr, ha⟩, (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt ctx.hP ctx.hSpqr q₁ out.1 ha)⟩, hs⟩
    · change out ∈ support ((implPrf q₂).run s) at hout; dsimp only [implPrf] at hout
      have hStep : P_dk out.1 ∧ ∀ e ∈ out.2, P_dk e.2 := by
        cases bBit
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
          rcases hf : s.find? (fun x => x.1 == q₂) with _ | ⟨k', v⟩
          · rw [hf] at hout
            simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion,
              support_pure, Set.mem_singleton_iff] at hout
            obtain ⟨⟨v, s'⟩, hv, _, rfl, rfl⟩ := hout
            change (v, s') ∈ support (sampleDRKey96 >>= fun a => pure (a, s)) at hv
            simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv
            obtain ⟨_, hv', rfl, -⟩ := hv
            have hDk : P_dk v := by
              simp only [sampleDRKey96, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hv'
              obtain ⟨_, hrk, _, hck, _, hpq, rfl⟩ := hv'
              exact ⟨sampleBytes32_len hrk, sampleBytes32_len hck, sampleBytes32_len hpq⟩
            exact ⟨hDk, fun e he => by rcases List.mem_cons.mp he with rfl | hr; exact hDk; exact hs e hr⟩
          · rw [hf] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
            exact ⟨hs (k', v) (List.mem_of_find?_eq_some hf), hs⟩
        · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
          exact ⟨hkdfDerive96_byte_lens ctx.hP (q₂.buildIkm ss), hs⟩
      refine ⟨⟨hStep.1, (shortAnsAt_sum_inr_iff ..).2 ?_⟩, hStep.2⟩
      unfold ShortAnsAt; let dk : DRKey := out.1
      change (BitCodec.encode q₂ ++ BitCodec.encode dk).length ≤ (BitCodec.encode q₂).length + 2 ^ 17
      rw [List.length_append, encode_drKey_len_of_32 hStep.1]; exact Nat.add_le_add_left (by decide) _
  refine congrArg (· >>= _) ?_
  dsimp only [hkdfPrfAdvOf, prfNat, hndlHkdfPrfWire, OracleRAMTransducer.eval]
  rw [unifAssocBridge_toQueryImpl primSpec hkdfPrfSpec]
  exact capQ_stateful_eq P implPrf [] (fun _ h => by simp at h) hHonChal (fun j => by
    have hQ0 := hRes.queryCaps () trivial (Nat.zero_le _) oa ctx.hAdvBnd ctx.hAdvOK j
    rw [pqChalAnsBudget_eq_hkdfPrf] at hQ0
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
    fin_cases j <;> (rcases t with _ | (_ | _) <;> simp [assocDom, isPrimQuery, liftChalPred, hkdfPrfChalPreds] at ht ⊢))
    (hObsH () (by rfl) trivial)

/-- Parameterized tight native Word-RAM `GapSigEufCma` linker for any per-query budget `ansA` and
fallback dispatcher `fallbackCode` (instantiated by `hybrid_sig_link_tight`). -/
theorem hndl_sig_link_tight_gen {q_sig q_ddh q_prim : ℕ}
    (ctx : HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n maxAns ansA nIO q_off T_A D_A
      counts g_game oa advOK)
    {R_sig : OracleRAMTransducer} (hCert : HndlTightCert1 D_tight R_sig)
    (nAnsMin fallbackLen fallbackSteps : ℕ)
    (fallbackCode : ∀ {r_A : ℕ}, ℕ → ℕ → RAMProgram (linkRegs R_sig.r (r_A + 1)))
    (hMinLe : nAnsMin ≤ maxAns) (hFbLen : fallbackLen ≤ 21)
    (hFbSpec : ∀ {r_A : ℕ} (stageB dfltB : ℕ), maxAns < 2 ^ w →
      FallbackSpecAt (r_R := R_sig.r) (r_A := r_A) (keyIndSpec S) w nAnsMin maxAns stageB dfltB 1
        fallbackLen fallbackSteps ansA (fallbackCode dfltB))
    (hRes : HndlRes1 S b w n ansA nIO q_off counts pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim] (sigWire g_game)
      R_sig advOK) :
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧ sigNat.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_tight D_A) sigNat ∧
      GapSigEufCma P P.isValidDhTriple (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma P P.isValidDhTriple sigNat := by
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    hndlLink1_core_tight (Q_L := q_sig + q_ddh + q_prim) (n_in := ramWireMin)
      (linkCaps := ![q_prim, q_sig, q_ddh, 0]) ctx (([] : Bytes), ([] : Bytes)) (sigWire g_game)
      R_sig hCert le_rfl (by decide) (lawfulBitCodec_prod lawful_bytes lawful_bytes)
      rfl rfl rfl rfl rfl pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := ctx.hw.1; omega))
      (by rintro ⟨_ | _ | _ | _, _⟩ hj
          · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
          · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
          · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
          · simp [modeNumClasses] at hj; omega)
      (by simp [modeCapTotal]; omega) nAnsMin fallbackLen fallbackSteps fallbackCode hMinLe hFbLen hFbSpec hRes
  let sigNat : GapSigEufCmaAdv :=
    { run := fun pk => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g pk)
      q_sig := q_sig, q_ddh := q_ddh, q_prim := q_prim }
  refine ⟨sigNat, ⟨⟨
    fun pk => qb_route (hQB pk ⟨1, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht),
    fun pk => qb_route (hQB pk ⟨2, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht),
    fun pk => qb_route (hQB pk ⟨0, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht)⟩,
    le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ => rfl⟩, ?_⟩
  suffices hExp : gapSigEufCmaExp P P.isValidDhTriple (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) =
      gapSigEufCmaExp P P.isValidDhTriple sigNat by unfold GapSigEufCma; rw [hExp]
  unfold gapSigEufCmaExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun sk _ => ?_
  set pk := P.sigPkGen sk; obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit ctx.hP sk
  set sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := fun (.sign m) => do
    let r ← liftM sampleRandom64; let sig := P.sigSign sk m r; modify (m :: ·); return sig
  set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  have hBSig : sigAndDdhAnsBudget =
      ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec) (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by
    funext x; rcases x with _ | _ <;> rfl
  have hHonChal : ∀ s : List Bytes, True → ∀ (q : (primSpec + sigAndDdhSpec).Domain) out,
      out ∈ support (((primStateImpl P (List Bytes) + (sigImpl + ddhImpl)) q).run s) →
      (SigDdhAnsHonest q out.1 ∧ ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q out.1) ∧ True := by
    intro s _ q out hout; refine ⟨?_, trivial⟩; rcases q with q₁ | (⟨⟨m⟩⟩ | ⟨X, Y, Z⟩)
    · obtain ⟨ha, -⟩ := primBaseImpl_liftTarget_inr_mem hout
      exact ⟨⟨P, ctx.hP, ctx.hSpqr, ha⟩, (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt ctx.hP ctx.hSpqr q₁ out.1 ha)⟩
    · change out ∈ support ((sigImpl (.sign m)).run s) at hout
      simp only [sigImpl, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨r, _⟩, -, rfl, -⟩ := hout; have hSL := sigSign_byte_len ctx.hP sk m r
      refine ⟨hSL, ?_⟩; rw [shortAnsAt_sum_inr_iff, hBSig, shortAnsAt_sum_inl_iff]; unfold ShortAnsAt
      change (BitCodec.encode (SigQuery.sign m) ++ BitCodec.encode (P.sigSign sk m r)).length ≤ _
      rw [List.length_append, encode_bytes_len, hSL]; exact Nat.add_le_add_left (by dsimp; decide) _
    · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout
      simp only [ddhImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
      refine ⟨trivial, ?_⟩; rw [shortAnsAt_sum_inr_iff, hBSig, shortAnsAt_sum_inr_iff]; unfold ShortAnsAt
      change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (P.isValidDhTriple X Y Z)).length ≤ _
      rw [List.length_append, encode_bool_len]; exact Nat.add_le_add_left (by dsimp; decide) _
  refine congrArg (· >>= _) ?_
  dsimp only [sigAdvOf, sigNat, sigWire, OracleRAMTransducer.eval]
  rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]
  exact capQ_stateful_eq P (sigImpl + ddhImpl) [] trivial hHonChal (fun j => by
    have hQ0 := hRes.queryCaps pk hHonPk
      (by dsimp [sigWire]; exact le_trans hFitPk (by have := ctx.hnMin; have := ctx.hnLeAns; have := ctx.hnAnsIO; omega))
      oa ctx.hAdvBnd ctx.hAdvOK j
    rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
    fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
      simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, sigChalPreds] at ht ⊢))
    (hObsH pk hFitPk hHonPk)

/-- Parameterized tight native Word-RAM `GapDhWithSign` linker for any per-query budget `ansA` and
fallback dispatcher `fallbackCode` (instantiated by `hybrid_gdh_link_tight`). -/
theorem hndl_gdh_link_tight_gen {q_ddh q_sig q_prim : ℕ}
    (ctx : HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n maxAns ansA nIO q_off T_A D_A
      counts g_game oa advOK)
    {R_gdh : OracleRAMTransducer} (hCert : HndlTightCert1 D_tight R_gdh)
    (nAnsMin fallbackLen fallbackSteps : ℕ)
    (fallbackCode : ∀ {r_A : ℕ}, ℕ → ℕ → RAMProgram (linkRegs R_gdh.r (r_A + 1)))
    (hMinLe : nAnsMin ≤ maxAns) (hFbLen : fallbackLen ≤ 21)
    (hFbSpec : ∀ {r_A : ℕ} (stageB dfltB : ℕ), maxAns < 2 ^ w →
      FallbackSpecAt (r_R := R_gdh.r) (r_A := r_A) (keyIndSpec S) w nAnsMin maxAns stageB dfltB 1
        fallbackLen fallbackSteps ansA (fallbackCode dfltB))
    (hRes : HndlRes1 S b w n ansA nIO q_off counts pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim] (gdhWire g_game)
      R_gdh advOK) :
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧ gdhNat.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_tight D_A) gdhNat ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    hndlLink1_core_tight (Q_L := q_ddh + q_sig + q_prim) (n_in := ramWireMin)
      (linkCaps := ![q_prim, q_sig, q_ddh, 0]) ctx ([] : Bytes) (gdhWire g_game) R_gdh hCert
      le_rfl (by decide) lawful_bytes rfl rfl rfl rfl rfl pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := ctx.hw.1; omega))
      (by rintro ⟨_ | _ | _ | _, _⟩ hj
          · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
          · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
          · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
          · simp [modeNumClasses] at hj; omega)
      (by simp [modeCapTotal]; omega) nAnsMin fallbackLen fallbackSteps fallbackCode hMinLe hFbLen hFbSpec hRes
  let gdhNat : GapDhWithSignAdv :=
    { run := fun U V => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g (U, V))
      q_ddh := q_ddh, q_sig := q_sig, q_prim := q_prim }
  refine ⟨gdhNat, ⟨⟨
    fun U V => qb_route (hQB (U, V) ⟨2, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht),
    fun U V => qb_route (hQB (U, V) ⟨1, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht),
    fun U V => qb_route (hQB (U, V) ⟨0, by decide⟩ (by simp [modeNumClasses])) (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht)⟩,
    le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ _ => rfl⟩, ?_⟩
  suffices hExp : gapDhWithSignExp P P.isValidDhTriple P.pow8
      (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) =
      gapDhWithSignExp P P.isValidDhTriple P.pow8 gdhNat by unfold GapDhWithSign; rw [hExp]
  unfold gapDhWithSignExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun u _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  set U := P.x25519Base u; set V := P.x25519Base v
  obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit ctx.hP u v
  set sigImpl : QueryImpl sigOracleSpec ProbComp := fun (.sign m) => do let r ← sampleRandom64; return P.sigSign u m r
  set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  have hHonImpl : ∀ q a, a ∈ support ((primImpl P + (sigImpl + ddhImpl)) q) →
      SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a :=
    fun q a ha =>
    ⟨by rcases q with q₁ | (⟨⟨m⟩⟩ | _)
        · simp only [QueryImpl.add_apply_inl] at ha; exact ⟨P, ctx.hP, ctx.hSpqr, ha⟩
        · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigImpl, support_bind,
            Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at ha
          obtain ⟨r, -, rfl⟩ := ha; exact sigSign_byte_len ctx.hP u m r
        · trivial,
     answersFitAt_sum (primImpl_shortAnsAt ctx.hP ctx.hSpqr)
       (sigAndDdh_stateless_shortAnsAt ctx.hP u P.isValidDhTriple) q a ha⟩
  refine congrArg (· >>= _) ?_
  dsimp only [gdhAdvOf, gdhNat, gdhWire, OracleRAMTransducer.eval]
  rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]
  exact capQ_stateless_eq P (sigImpl + ddhImpl) hHonImpl (fun j => by
    have hQ0 := hRes.queryCaps (U, V) hHonUV
      (by dsimp [gdhWire]; exact le_trans hFitUV (by have := ctx.hnMin; have := ctx.hnLeAns; have := ctx.hnAnsIO; omega))
      oa ctx.hAdvBnd ctx.hAdvOK j
    rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
    fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
      simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, gdhChalPreds] at ht ⊢))
    (hObsP (U, V) _ hFitUV hHonUV hHonImpl)

end Linkers

end Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1
