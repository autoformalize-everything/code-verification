/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness  -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge

/-!
# Tight Linear Native Transducer Linkers for Standalone PQXDH Lemma 1 (`PqMFTightLink`)

Untrusted, proofs only. Drives `link1_ramProgramBits_le_tight` and
`linkProg12_ramProgramBits_le_tight` with `TightCert1` / `TightCert2` certificates for all
`KeyInd` (`2 ^ 27`) and `Auth` (`2 ^ 30`) arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightLink

open OracleComp OracleSpec
open Abstract.ShortAnsWitness (answersFitAt_sum chainKdf_byte_lens encode_bool_len
  encode_bytes_len encode_msgKeys_len_le primImpl_shortAnsAt shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff sigAndDdh_stateless_shortAnsAt sigSign_byte_len)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_prod)
open Form1.NativeCodecsLawful (lawful_authQuery lawful_bytes lawful_keyIndQuery)
open Form1.Pqxdh.AbstractBridge (ExtGameAdvRAM pqxdhRAMTimeMin_le_addrBudget
  pqxdhTimeH_le_addrBudget twoStageTimeH)
open Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK CkInHonest CpaIn₂Honest GdhInHonest
  IntAnsHonest KeyIndAdvOK MkAnsHonest PrimAnsHonest RAMHandleLoopHaltsByKind
  RAMHandleLoopHonestResp RAMRed2ForAbstract RAMRedForAbstract ShcrIn₁Honest ShcrIn₂Honest
  SigDdhAnsHonest SigInHonest UnitInHonest authBoundedAdv_advGameBounded authNIO cpaChOK
  gdhChalPreds intChalPreds isGameKind isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded
  keyIndNIO liftChalPred mkChalPreds pqChalAnsBudget pqPrimAnsBudget pqxdhRAMTimeMin primChalPreds
  sigChalPreds)
open Interface (numRegs)
open Link.NativePhaseReloc (CapMode ModeSpec ShortAnsNonemptyAt clsPredThreeRightSum clsPredTwoSum
  linkRegs modeCapTotal modeNumClasses modeSpec_one modeSpec_threeRightSum modeSpec_twoSum
  packBits_mem_lt wordsFor_le_self)
open Link.NativeRelocCap (liftPred)
open Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc ckPair_honest_and_fit
  deriveMsgKeys_exact_lens isQueryBoundP_routeUnifAssoc pqChalAnsBudget_eq_prfHmac
  pqChalAnsBudget_eq_prfMsgKeys pqChalAnsBudget_eq_sigAndDdh primBaseImpl_liftTarget_inl_run
  primBaseImpl_liftTarget_inr_mem sampleBytes32_len shortAnsNonemptyAt_prfHmac
  shortAnsNonemptyAt_prfMsgKeys shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh
  shortAnsNonemptyAt_sum sigPkGen_honest_and_fit simulateQ_routeUnifAssoc_split
  simulateQ_stateful_capQ_eq_of_restrictAnsAt simulateQ_stateful_eq_of_honest
  simulateQ_unifBridge_toQueryImpl unifAssocBridge_toQueryImpl x25519Base_pair_honest_and_fit)
open Link.PqxdhLink2Witness (Link2ExecSound clampCpa_eq_self evalRAMPhase_supportAnsAt_of_halts
  linkChooseW linkChooseWCpa linkFindW mkCpaNat mkCpaNat_bounded mkCpaNat_support_choose
  mkPrimLink2Params mkShcrNat mkShcrNat_bounded p_length_lt_pow_of_bits
  pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)
open Link.TransducerLink1 (FallbackSpec Link1Params constWordFallbackCode constWordFallback_spec
  ramRunHaltsAt_weaken_memOK restrictHonest simulateQ_eq_of_honest supportHonest)
open Link.TransducerLink2 (Link2Params linkProg1 linkProg2)
open PqMFTightReloc (RawStats1 RawStats2 link1_ramProgramBits_le_tight
  linkProg12_ramProgramBits_le_tight)
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMProgram RAMSnapshot ShortAnsAt TargetRAMWithin TransducerWireSpec
  TwoStageRAMTransducer ansBudgetSum capQ₀ decodeOrDefault eqOnAnsAt evalOracleRAM linkOverhead
  natFieldBits natToBits packBits ramComposeD ramLinkFactor ramProgramBits ramRunHaltsAt
  ramRunPhase routeUnifAssoc runnerIOK stepFuel supportAnsAt wordsFor)
open _root_.MainSecurity.RAMBound (RAMWidthOK RAMWordWindow ramKindIO ramTime ramTime0 ramWireMax
  unifBridge)
open _root_.MainSecurity.RAMStep (fault halt next)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthAdversary AuthResponse BoundedAdv Bytes
  CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr
  KemShCrAdv KeyIndAdversary KeyIndResponse MessageKeys PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv
  PrfMsgKeys PrfMsgKeysAdv Primitives QueryBudget Setup SigQuery authSpec fitBytesRef_length
  gapDhOracleSpec gapDhWithSignExp gapSigEufCmaExp hmacSha256Ref isDdhChalQuery isPrimQuery
  isPrimQuery₀ isSigChalQuery keyIndSpec prfCkExp prfHmacExp prfHmacSpec prfMsgKeysExp
  prfMsgKeysSpec primBaseImpl primImpl primSpec sampleBytes32 sampleMessageKeys80 sampleRandom64
  sha256Ref sigAndDdhSpec sigOracleSpec word128ToBytes word256ToBytes)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind keyIndKindCounts keyIndQueryKind
  primQueryBudget stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract (AeadCpaNativeRAMWithin GapDhNativeRAMWithin
  GapSigNativeRAMWithin KemShCrNativeRAMWithin PrfCkNativeRAMWithin PrfHmacNativeRAMWithin
  PrfMsgKeysNativeRAMWithin SpqrOutBounded pqxdhAddrBudget pqxdhDescH pqxdhTimeH prfHmacAnsBudget
  prfMsgKeysAnsBudget primAnsBudget sigAndDdhAnsBudget)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckAdvOf ckWire cpaAdvOf cpaWire
  gdhAdvOf gdhWire intAdvOf intWire keyIndGame mkAdvOf mkWire pqxdhRAMTime pqxdhRAMTimeSplit
  ramWireMin shcrAdvOf shcrWire sigAdvOf sigWire)

/-! ## §1. Bundled Tight Certificates & Shared Game Context -/

@[expose] def tightCert1Bound (nfbN₀ K L W Q H : ℕ) : ℕ :=
  max (max 76 (18 + nfbN₀)) (33 + (2 * K + 2)) * L + W +
    (1500 + 2 * 192 + 15 * (2 * K + 2)) * Q + (140 + 2 * (2 * K + 2)) * H

@[expose] def tightCert2Bound (nfbN₀ K1 K2 L1 L2 W Q1 Q2 H1 H2 : ℕ) : ℕ :=
  max (max 76 (18 + nfbN₀)) (33 + (2 * K1 + 2)) * L1 +
    max (max 76 (18 + nfbN₀)) (33 + (2 * K2 + 2)) * L2 + W +
    (1500 + 2 * 192 + 15 * (2 * K1 + 2)) * Q1 + (1500 + 2 * 192 + 15 * (2 * K2 + 2)) * Q2 +
    (140 + 2 * (2 * K1 + 2)) * H1 + (140 + 2 * (2 * K2 + 2)) * H2

def TightCert1 (D_tight : ℕ) (R : OracleRAMTransducer) : Prop :=
  ∃ N₀ nfbN₀ K_pc L1 L2 L3 W_sum Q_cnt H_cnt,
    RawStats1 N₀ L1 L2 L3 W_sum Q_cnt H_cnt 0 R ∧ 15 ≤ N₀ ∧ natFieldBits N₀ ≤ nfbN₀ ∧ K_pc ≤ 47 ∧
    2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 204 < 2 ^ K_pc ∧
    tightCert1Bound nfbN₀ K_pc (L1 + L2 + L3) W_sum Q_cnt H_cnt ≤ D_tight

theorem TightCert1.of_raw {D_tight N₀ nfbN₀ K_pc L1 L2 L3 W_sum Q_cnt H_cnt : ℕ}
    {R : OracleRAMTransducer} (hRaw : RawStats1 N₀ L1 L2 L3 W_sum Q_cnt H_cnt 0 R)
    (hnfb : natFieldBits N₀ ≤ nfbN₀) (hN₀ : 15 ≤ N₀ := by decide) (hK : K_pc ≤ 47 := by decide)
    (hReloc : 2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 204 < 2 ^ K_pc := by decide)
    (hDTight : tightCert1Bound nfbN₀ K_pc (L1 + L2 + L3) W_sum Q_cnt H_cnt ≤ D_tight := by decide) :
    TightCert1 D_tight R :=
  ⟨N₀, nfbN₀, K_pc, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, hN₀, hnfb, hK, hReloc, hDTight⟩

def TightCert2 (D_tight : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  ∃ N₀ nfbN₀ K_pc1 K_pc2 L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2,
    RawStats2 N₀ L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 0 R ∧
    15 ≤ N₀ ∧ natFieldBits N₀ ≤ nfbN₀ ∧ K_pc1 ≤ 47 ∧ K_pc2 ≤ 47 ∧
    2 * (L1 + L2 + L3) + 32 * Q1 + 3 * H1 + 400 < 2 ^ K_pc1 ∧
    2 * (L4 + L5 + L6) + 32 * Q2 + 3 * H2 + 400 < 2 ^ K_pc2 ∧
    tightCert2Bound nfbN₀ K_pc1 K_pc2 (L1 + L2 + L3) (L4 + L5 + L6) W_sum Q1 Q2 H1 H2 ≤ D_tight

theorem TightCert2.of_raw
    {D_tight N₀ nfbN₀ K_pc1 K_pc2 L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 : ℕ}
    {R : TwoStageRAMTransducer}
    (hRaw : RawStats2 N₀ L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 0 R)
    (hnfb : natFieldBits N₀ ≤ nfbN₀) (hN₀ : 15 ≤ N₀ := by decide)
    (hK1 : K_pc1 ≤ 47 := by decide) (hK2 : K_pc2 ≤ 47 := by decide)
    (hS1 : 2 * (L1 + L2 + L3) + 32 * Q1 + 3 * H1 + 400 < 2 ^ K_pc1 := by decide)
    (hS2 : 2 * (L4 + L5 + L6) + 32 * Q2 + 3 * H2 + 400 < 2 ^ K_pc2 := by decide)
    (hDTight : tightCert2Bound nfbN₀ K_pc1 K_pc2 (L1 + L2 + L3) (L4 + L5 + L6) W_sum Q1 Q2 H1 H2 ≤
      D_tight := by decide) : TightCert2 D_tight R :=
  ⟨N₀, nfbN₀, K_pc1, K_pc2, L1, L2, L3, L4, L5, L6, W_sum, Q1, Q2, H1, H2,
    hRaw, hN₀, hnfb, hK1, hK2, hS1, hS2, hDTight⟩

structure LinkGameCtx {ιG : Type} (G : OracleSpec ιG) [BitCodec G.Domain]
    [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    (S : Setup) (P : Primitives) (b : QueryBudget) (w n nIO q_off T_A D_A : ℕ)
    (counts : Fin 2 → ℕ) (g_game : GameWireCodec G)
    (oa : OracleComp (unifSpec + G) Bool) (advOK : OracleComp (unifSpec + G) Bool → Prop) : Prop where
  hP : CryptoWellFormedPrimitivesδ P
  hSpqr : SpqrOutBounded P
  hLawG : LawfulBitCodec G.Domain
  hEncPos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length
  hSigG : ∀ (gq : G.Domain) (a : G.Range gq),
    BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ BitCodec.encode a
  hDefaultG : ∃ dAnsBits : List Bool, dAnsBits.length ≤ 8 ∧
    ∃ ans₀ : (t : G.Domain) → G.Range t, ∀ t, dAnsBits = BitCodec.encode (ans₀ t)
  hGameEnc : g_game.encQ = BitCodec.encode
  hGameKindLt : ∀ t : G.Domain, g_game.kind t < 2
  hw : RAMWordWindow w
  hnMin : ramWireMin ≤ n
  hnMax : n ≤ ramWireMax
  hnIO_lo : n + 2 ^ 18 ≤ nIO
  hnIO_hi : nIO ≤ max (n + 2 ^ 18) (2 ^ 20)
  hqOff : q_off ≤ b.q_ro + b.q_roRoot
  hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO
  hDA : Fits w D_A
  hCountsLe : counts 0 ≤ b.q_total ∧ counts 1 ≤ b.q_total
  hAdv : ExtGameAdvRAM G w n T_A b.q_total D_A oa
  hAdvBnd : AdvGameBounded g_game b.q_total counts n oa
  hAdvOK : advOK oa
  hAdvMono : ∀ oa' : OracleComp (unifSpec + G) Bool,
    (∀ (p : (unifSpec + G).Domain → Prop) [DecidablePred p] (k : ℕ),
      oa.IsQueryBoundP p k → oa'.IsQueryBoundP p k) → advOK oa'

theorem mkKeyIndCtx {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n)) (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run) :
    LinkGameCtx (keyIndSpec S) S P b w n (keyIndNIO n) b.q_ro T_A D_A (keyIndKindCounts b)
      (keyIndGame S) A.1.run (KeyIndAdvOK S b) :=
  { hP, hSpqr, hLawG := lawful_keyIndQuery S,
    hEncPos := fun t => by cases t <;> simp [BitCodec.encode, enc] <;> omega,
    hSigG := fun _ _ => rfl,
    hDefaultG := ⟨BitCodec.encode KeyIndResponse.noneResp, by simp [BitCodec.encode, enc, natToBits],
      fun _ => .noneResp, fun _ => rfl⟩,
    hGameEnc := rfl, hGameKindLt := fun t => (keyIndQueryKind t).isLt, hw, hnMin := hn, hnMax,
    hnIO_lo := le_rfl, hnIO_hi := Nat.le_max_left _ _, hqOff := Nat.le_add_right b.q_ro b.q_roRoot,
    hOK, hDA, hCountsLe := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩,
    hAdv := hA, hAdvBnd := keyIndBoundedAdv_advGameBounded A hA.2, hAdvOK := A.2,
    hAdvMono := fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1,
      hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2⟩ }

theorem mkAuthCtx {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hn : authWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (authNIO n)) (authNIO n)) (hDA : Fits w D_A)
    (A : BoundedAdv (AuthAdversary S) b)
    (hA : ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run) :
    LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A (authKindCounts b)
      (authGame S) A.1.run (AuthAdvOK S b) :=
  { hP, hSpqr, hLawG := lawful_authQuery S,
    hEncPos := fun t => by cases t <;> simp [BitCodec.encode, enc] <;> omega,
    hSigG := fun _ _ => rfl,
    hDefaultG := ⟨BitCodec.encode AuthResponse.noneResp, by simp [BitCodec.encode, enc, natToBits],
      fun _ => .noneResp, fun _ => rfl⟩,
    hGameEnc := rfl, hGameKindLt := fun t => (authQueryKind t).isLt, hw,
    hnMin := by unfold ramWireMin; unfold authWireMin at hn; omega, hnMax,
    hnIO_lo := Nat.le_max_left _ _, hnIO_hi := le_rfl, hqOff := le_rfl, hOK, hDA,
    hCountsLe := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩,
    hAdv := hA, hAdvBnd := authBoundedAdv_advGameBounded A hA.2, hAdvOK := A.2,
    hAdvMono := fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1,
      hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2.1, hM _ _ A.2.2.2.2.2.2⟩ }

/-! ## §2. Local Arithmetic & Tight Single-Stage Core (`pqxdhLink1_core_tight`) -/

private theorem mul_eq_zero_of_le_zero {k m : ℕ} (h : m ≤ 0) : k * m = 0 := by
  rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero]

private theorem tightStage_term_le {nfb nfbB w K l L q Q h H : ℕ}
    (hn : nfb ≤ nfbB) (hw : w ≤ 192) (hl : l ≤ L) (hq : q ≤ Q) (hh : h ≤ H) :
    max (max 76 (18 + nfb)) (33 + (2 * K + 2)) * l +
      (1500 + 2 * w + 15 * (2 * K + 2)) * q + (140 + 2 * (2 * K + 2)) * h ≤
    max (max 76 (18 + nfbB)) (33 + (2 * K + 2)) * L +
      (1500 + 2 * 192 + 15 * (2 * K + 2)) * Q + (140 + 2 * (2 * K + 2)) * H := by
  have := Nat.mul_le_mul (show max (max 76 (18 + nfb)) (33 + (2 * K + 2)) ≤
    max (max 76 (18 + nfbB)) (33 + (2 * K + 2)) by omega) hl
  have := Nat.mul_le_mul (show 1500 + 2 * w + 15 * (2 * K + 2) ≤
    1500 + 2 * 192 + 15 * (2 * K + 2) by omega) hq
  have := Nat.mul_le_mul_left (140 + 2 * (2 * K + 2)) hh; omega

private theorem ramWidthOK_16_lt {w A nIO : ℕ} (hOK : RAMWidthOK w (16 * A) nIO) : 16 * A < 2 ^ w := by
  unfold RAMWidthOK at hOK
  have hlt : (16 * A + nIO + 1) * (w + 1) < 2 ^ w := by
    by_cases h0 : (16 * A + nIO + 1) * (w + 1) = 0
    · have := Nat.two_pow_pos w; omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)
  exact lt_of_le_of_lt (((Nat.le_add_right _ nIO).trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))) hlt

private theorem pqxdhLink1_time_le_local
    {qTot n nIO w wordsIn T_A T_unif T_split qInit qFin qk0 qk1 c0 c1 tInit tStep tFin sk0 sk1
      rtU rtS : ℕ} (hw192 : w ≤ 192) (hWordsIn : wordsIn ≤ n) (hnIO_lo : n + 2 ^ 18 ≤ nIO)
    (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot) (hrtU_ge : 1024 ≤ rtU) (hrtS_ge : 1024 ≤ rtS)
    (hTu : 2 * T_unif + 16 * (qInit + qTot * max qk0 qk1 + qFin) + 64 ≤ rtU)
    (hTs : 2 * T_split + 16 * (qInit + c0 * qk0 + c1 * qk1 + qFin) + 64 ≤ rtS)
    (hTimeUnif : tInit + qTot * tStep + tFin ≤ T_unif)
    (hKindSum : tInit + (c0 * sk0 + c1 * sk1) + tFin ≤ T_split)
    (P_cmp : Prop) [Decidable P_cmp] :
    (10 * (1 + wordsIn) + 22) + (2 * tInit + 16 * qInit + 3) + 1 + T_A +
      qTot * (63 * n + 21 * n + 2 * w + 91) +
      2 * (if P_cmp then c0 * tStep + c1 * tStep else c0 * sk0 + c1 * sk1) +
      16 * (c0 * qk0 + c1 * qk1) +
      9 + (2 * tFin + 16 * qFin + 3) + (18 + (min T_unif T_split + nIO + 2)) ≤
      T_A + 4 * (if P_cmp then rtU else rtS) + 1024 * ((qTot + 1) * (nIO + 1)) := by
  have hQ : qTot * (63 * n + 21 * n + 2 * w + 91) ≤ 85 * ((qTot + 1) * (nIO + 1)) :=
    (Nat.mul_le_mul_left qTot (show 63 * n + 21 * n + 2 * w + 91 ≤ 85 * (nIO + 1) by omega)).trans <| by
      rw [show qTot * (85 * (nIO + 1)) = 85 * (qTot * (nIO + 1)) by ring]
      exact Nat.mul_le_mul_left 85 (Nat.mul_le_mul_right (nIO + 1) (Nat.le_succ qTot))
  have hN : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  split_ifs
  · have := Nat.min_le_left T_unif T_split
    have := Nat.mul_le_mul_right tStep hc0; have := Nat.mul_le_mul_right tStep hc1
    have := Nat.mul_le_mul hc0 (Nat.le_max_left qk0 qk1)
    have := Nat.mul_le_mul hc1 (Nat.le_max_right qk0 qk1); omega
  · have := Nat.min_le_right T_unif T_split; omega

private theorem link1_desc_le_tight_R {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] {Out : Type} [BitCodec Out] {r_A : ℕ}
    (R : OracleRAMTransducer) (P_lk : Link1Params R.r r_A) (dOut : Out)
    (hPI : P_lk.p_init = R.initP) (hPH : P_lk.p_handle = R.handleP) (hPF : P_lk.p_fin = R.finishP)
    {D_tight D_A : ℕ} (hCert : TightCert1 D_tight R)
    (hFbSpec : FallbackSpec G P_lk.w P_lk.nAns_A P_lk.stageBase P_lk.dfltBase P_lk.dfltWords
      P_lk.fallbackLen P_lk.fallbackSteps P_lk.fallbackCode)
    (hw192 : P_lk.w ≤ 192) (hFbLen : P_lk.fallbackLen = 4)
    (hDA : Fits P_lk.w D_A) (hBitsA : ramProgramBits P_lk.p_A ≤ D_A)
    (hdOutLen : (BitCodec.encode dOut).length ≤ 8)
    (hConsts : P_lk.bankBase < 2 ^ 192 ∧ P_lk.bankSize < 2 ^ 192 ∧ P_lk.stageBase < 2 ^ 192 ∧
      P_lk.dfltBase < 2 ^ 192 ∧ P_lk.abortOutBase < 2 ^ 192 ∧ P_lk.abortOutLen < 2 ^ 192 ∧
      P_lk.abortWordVal < 2 ^ 192 ∧ P_lk.initWords < 2 ^ 192) :
    ramProgramBits P_lk.prog + (BitCodec.encode dOut).length ≤ pqxdhDescH D_tight D_A := by
  obtain ⟨N₀, nfbN₀, K_pc, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, hN₀, hnfb, hK, hReloc, hDTight⟩ := hCert
  have hRr : R.r = numRegs := hRaw.r_eq
  cases R with | mk _ _ _ _ _ _ _ _ =>
    dsimp only at hRr hPI hPH hPF hRaw; subst hRr; rw [← hPI, ← hPH, ← hPF] at hRaw
    obtain ⟨_, hL1, hL2, hL3, hW, hQ, hH, hM⟩ := hRaw; dsimp only at hL1 hL2 hL3 hW hQ hH hM
    have hCore := link1_ramProgramBits_le_tight P_lk (G := G) hFbSpec N₀ K_pc hN₀ hK hw192
      (by rw [hFbLen]; decide)
      (lt_of_le_of_lt hBitsA (lt_of_lt_of_le hDA (Nat.pow_le_pow_right (by decide) hw192)))
      hConsts (by rw [hFbLen]; omega)
    have := tightStage_term_le hnfb hw192 (K := K_pc)
      (show P_lk.p_init.length + P_lk.p_handle.length + P_lk.p_fin.length ≤ L1 + L2 + L3 by omega) hQ hH
    have := mul_eq_zero_of_le_zero (k := 60 + natFieldBits N₀) hM
    have : 516 * ramProgramBits P_lk.p_A ≤ ramLinkFactor * D_A := Nat.mul_le_mul (by decide) hBitsA
    have : 70000 + (BitCodec.encode dOut).length ≤ ramComposeD := by unfold ramComposeD; omega
    unfold pqxdhDescH; dsimp only [tightCert1Bound] at hDTight
    clear hConsts hReloc hDA hFbSpec hFbLen hN₀ hnfb hK hw192; omega

private def mkLink1Params {r_R r_A : ℕ} (w n_in n : ℕ) (mode : CapMode) (caps : Fin 4 → ℕ)
    (bankSz : ℕ) (dOutLen dOutWord : ℕ) (p_init p_handle p_fin : RAMProgram r_R)
    (p_A : RAMProgram r_A) (dAnsBits : List Bool) : Link1Params r_R r_A :=
  let stageB := 2 ^ (w - 4) + bankSz
  let dfltB := stageB + max 1 (wordsFor w n)
  { w, n_in, n, nAns_A := n, n_q := 2 ^ w - 1, mode, caps,
    addrBound := 2 ^ (w - 4), bankBase := 2 ^ (w - 4), bankSize := bankSz,
    stageBase := stageB, dfltBase := dfltB, dfltWords := 1, abortOutBase := dfltB + 1,
    abortOutLen := dOutLen, abortWordVal := dOutWord, p_init, p_handle, p_fin, p_A,
    fallbackLen := 4, fallbackSteps := 4, fallbackCode := constWordFallbackCode w dfltB dAnsBits }

private theorem link1_layout_and_desc {ιG : Type} {G : OracleSpec ιG}
    {Out : Type} [BitCodec Out] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {S : Setup} {b : QueryBudget} {w n n_in nIO q_off T_A D_A D_tight T_unif T_split r_A : ℕ}
    {mode : CapMode} {linkCaps : Fin 4 → ℕ}
    (R : OracleRAMTransducer) (p_A : RAMProgram r_A) (dOut : Out)
    (dAnsBits : List Bool) (hdAnsLen : dAnsBits.length ≤ 8)
    (hDefaultG : ∀ gq : G.Domain, ∃ dAns : G.Range gq,
      BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ dAnsBits)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnIn : n_in ≤ ramWireMin) (hnIO_lo : n + 2 ^ 18 ≤ nIO) (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hBitsA : ramProgramBits p_A ≤ D_A) (hdOutLen : (BitCodec.encode dOut).length ≤ 8)
    (hCert : TightCert1 D_tight R)
    (hMinT : 2 * min T_unif T_split + 64 ≤
      min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO)) :
    let P_lk := mkLink1Params w n_in n mode linkCaps (min T_unif T_split + nIO + 2)
      (BitCodec.encode dOut).length ((packBits w (BitCodec.encode dOut)).headD 0)
      R.initP R.handleP R.finishP p_A dAnsBits
    P_lk.LayoutOK dOut ∧
      FallbackSpec G P_lk.w P_lk.nAns_A P_lk.stageBase P_lk.dfltBase P_lk.dfltWords
        P_lk.fallbackLen P_lk.fallbackSteps P_lk.fallbackCode ∧
      ramProgramBits P_lk.prog + (BitCodec.encode dOut).length ≤ pqxdhDescH D_tight D_A ∧
      pqxdhTimeH S b q_off T_A nIO ≤ 2 ^ w := by
  intro P_lk; obtain ⟨hw64, hw192⟩ := hw
  let bankSz := min T_unif T_split + nIO + 2
  let stageB := 2 ^ (w - 4) + bankSz; let dfltB := stageB + max 1 (wordsFor w n)
  have hPowW192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hPowSplit : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hEq : w = (w - 4) + 4 := by clear * - hw64; omega
    conv_rhs => rw [hEq, Nat.pow_add]
    ring
  have h21LeP4 : 2 ^ 21 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by clear * - hw64; omega)
  have hAddrLtBank : pqxdhAddrBudget S b T_A nIO < 2 ^ (w - 4) := by
    have h16 := ramWidthOK_16_lt hOK
    generalize 2 ^ (w - 4) = p4 at hPowSplit ⊢
    clear * - h16 hPowSplit; omega
  have hBankLt : bankSz < 2 ^ (w - 4) := lt_of_le_of_lt (by
    have hRamMin := pqxdhRAMTimeMin_le_addrBudget S b hqOff T_A nIO
    unfold pqxdhRAMTimeMin at hRamMin
    have hIO : 1024 * (nIO + 1) ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      have hMul : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      clear * - hMul; omega
    dsimp only [bankSz]
    clear * - hMinT hRamMin hIO; omega) hAddrLtBank
  have hWF_nin := wordsFor_le_self w n_in; have hWF_n := wordsFor_le_self w n
  have hP4LtPow : 2 ^ (w - 4) < 2 ^ w := by
    generalize 2 ^ (w - 4) = p4 at h21LeP4 hPowSplit ⊢
    clear * - h21LeP4 hPowSplit; omega
  have hNinLeP4 : n_in + 1 ≤ 2 ^ (w - 4) := by
    have h1 : n_in ≤ 2 ^ 16 := hnIn
    have h2 : 2 ^ 16 + 1 ≤ 2 ^ 21 := by decide
    exact le_trans (Nat.add_le_add_right h1 1) (le_trans h2 h21LeP4)
  have hNLeP4 : n + 3 ≤ 2 ^ (w - 4) := by
    have h1 : n ≤ 2 ^ 20 := hnMax
    have h2 : 2 ^ 20 + 3 ≤ 2 ^ 21 := by decide
    exact le_trans (Nat.add_le_add_right h1 3) (le_trans h2 h21LeP4)
  have hNinLtW : n_in < 2 ^ w := lt_of_le_of_lt (Nat.le_trans (Nat.le_succ n_in) hNinLeP4) hP4LtPow
  have hNLtW : n < 2 ^ w := lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right n 3) hNLeP4) hP4LtPow
  have h2NLtW : n + n < 2 ^ w := by
    generalize 2 ^ (w - 4) = p4 at hNLeP4 hPowSplit; clear * - hNLeP4 hPowSplit; omega
  have hLay : P_lk.LayoutOK dOut :=
    { w_ge := Nat.le_trans (by decide) hw64
      n_in_fit := hNinLtW
      n_fit := hNLtW
      nAns_fit := h2NLtW
      n_q_fit := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
      p_A_fit := p_length_lt_pow_of_bits p_A hDA hBitsA
      bank_ge_two := Nat.le_add_left 2 _
      initWords_le_addr := by
        dsimp only [P_lk, mkLink1Params, Link1Params.initWords]
        exact le_trans (by clear * - hWF_nin; omega) hNinLeP4
      initWords_le_bank := by
        dsimp only [P_lk, mkLink1Params, Link1Params.initWords, bankSz]
        clear * - hWF_nin hnIn hnMin hnIO_lo; omega
      qWords_le_bank := by
        dsimp only [P_lk, mkLink1Params, bankSz]
        clear * - hWF_n hnIO_lo; omega
      addr_le_bank := le_rfl, bank_le_stage := le_rfl, stage_le_dflt := le_rfl, dflt_le_abort := le_rfl
      total_lt_pow := by
        dsimp only [P_lk, mkLink1Params, Link1Params.totalAddrBound]
        have hMx : max 1 (wordsFor w n) ≤ n + 1 := Nat.max_le.2 ⟨by omega, by clear * - hWF_n; omega⟩
        dsimp only [bankSz] at hBankLt
        generalize 2 ^ (w - 4) = p4 at hBankLt hNLeP4 hPowSplit ⊢
        clear * - hBankLt hMx hNLeP4 hPowSplit; omega
      dOut_len_le_w := by dsimp only [P_lk, mkLink1Params]; clear * - hdOutLen hw64; omega
      abortOutLen_eq := rfl, abortWordVal_eq := rfl }
  have hFbSpec := constWordFallback_spec (r_R := R.r) (r_A := r_A) G w n stageB dfltB dAnsBits
    (by clear * - hw64; omega) (by clear * - hdAnsLen hw64; omega)
    (by clear * - hdAnsLen hnMin; unfold ramWireMin at hnMin; omega) hDefaultG
  have hTot192 : P_lk.totalAddrBound < 2 ^ 192 := lt_of_lt_of_le hLay.total_lt_pow hPowW192
  have hAbWordLt : P_lk.abortWordVal < 2 ^ 192 := by
    dsimp only [P_lk, mkLink1Params]; rcases hpk : packBits w (BitCodec.encode dOut) with _ | ⟨v, tl⟩
    · simp
    · exact lt_of_lt_of_le (packBits_mem_lt (BitCodec.encode dOut) (by rw [hpk]; simp)) hPowW192
  have hS3 : stageB ≤ dfltB + 2 := (Nat.le_add_right stageB _).trans (Nat.le_add_right dfltB 2)
  have hOutLen192 : P_lk.abortOutLen < 2 ^ 192 :=
    lt_of_le_of_lt (le_trans hdOutLen (by clear * - hw64; omega : 8 ≤ w))
      (lt_of_lt_of_le (Nat.lt_two_pow_self) hPowW192)
  have hInitW192 : P_lk.initWords < 2 ^ 192 :=
    lt_of_le_of_lt hLay.initWords_le_addr (lt_of_lt_of_le hP4LtPow hPowW192)
  refine ⟨hLay, hFbSpec, link1_desc_le_tight_R R P_lk dOut rfl rfl rfl hCert (G := G) hFbSpec
    hw192 rfl hDA hBitsA hdOutLen
    ⟨lt_of_le_of_lt ((Nat.le_add_right _ _).trans hS3) hTot192,
     lt_of_le_of_lt ((Nat.le_add_left _ _).trans hS3) hTot192,
     lt_of_le_of_lt hS3 hTot192,
     lt_of_le_of_lt (Nat.le_add_right dfltB 2) hTot192,
     lt_of_le_of_lt (Nat.le_succ _) hTot192,
     hOutLen192, hAbWordLt, hInitW192⟩,
    le_of_lt (lt_of_le_of_lt (pqxdhTimeH_le_addrBudget S b hqOff T_A nIO)
      (lt_trans hAddrLtBank hP4LtPow))⟩

private theorem link1_stepFuel_le {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {S : Setup} {b : QueryBudget} {w n q_off : ℕ} (R : OracleRAMTransducer)
    (game : GameWireCodec G) (hGameEnc : game.encQ = BitCodec.encode)
    (hGameKindLt : ∀ t : G.Domain, game.kind t < 2) (htStepKLen : R.tStepK.length = 2)
    (gq : G.Domain) (hLen : (BitCodec.encode gq).length ≤ n) :
    stepFuel w R.tStep R.tStepK game gq ≤
      (if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then fun _ : Fin 2 => R.tStep
       else fun k : Fin 2 => R.tStepK.getD k.val 0 + ramKindIO w n)
      ⟨game.kind gq, hGameKindLt gq⟩ := by
  unfold stepFuel; split_ifs
  · rcases R.tStepK with _ | ⟨_, _⟩ <;> [exact le_rfl; exact Nat.min_le_left _ _]
  · rcases hKeq : R.tStepK with _ | ⟨hd, tl⟩
    · rw [hKeq] at htStepKLen; simp at htStepKLen
    · refine le_trans (Nat.min_le_right _ _) ?_
      have hLtLen : game.kind gq < (hd :: tl).length := by rw [← hKeq, htStepKLen]; exact hGameKindLt gq
      have hGetD : (hd :: tl).getD (game.kind gq) R.tStep = (hd :: tl).getD (game.kind gq) 0 := by
        simp [List.getD, List.getElem?_eq_getElem hLtLen]
      have hMulLe : runnerIOK * ((game.encQ gq).length / w + 1) ≤ ramKindIO w n := by
        unfold ramKindIO; rw [hGameEnc]
        exact Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hLen) 1)
      dsimp only; rw [hGetD]; exact Nat.add_le_add_left hMulLe _

private theorem mkPrimLink2Params_desc_le_tight
    {S : Setup} {D_tight D_A w n nIO T_A : ℕ} {b : QueryBudget} {r_A : ℕ} {p_A : RAMProgram r_A}
    {dAOut : Bool} {dAnsBits dChBits dOutBits : List Bool} {R : TwoStageRAMTransducer}
    (hCert : TightCert2 D_tight R) (hw : RAMWordWindow w) (hnMax : n ≤ ramWireMax)
    (hnIO : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dAOut).length ≤ D_A)
    (hDef : dChBits.length ≤ 64 ∧ dOutBits.length ≤ 64 ∧ dAnsBits.length ≤ 64) :
    let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b)
      dAOut dAnsBits dChBits dOutBits
    ramProgramBits (linkProg1 P_lk R p_A) + ramProgramBits (linkProg2 P_lk R p_A) +
      dChBits.length + dOutBits.length ≤ pqxdhDescH D_tight D_A := by
  intro P_lk
  obtain ⟨N₀, nfbN₀, K_pc1, K_pc2, L1, L2, L3, L4, L5, L6, W_sum, Q1, Q2, H1, H2,
    hRaw, hN₀, hnfb, hK1, hK2, hS1, hS2, hDTight⟩ := hCert
  obtain ⟨hw64, hw192⟩ := hw
  have hPowW : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hABits : ramProgramBits p_A < 2 ^ 192 :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hBitsA) (lt_of_lt_of_le hDA hPowW)
  have hQ_lt : b.q_total < 2 ^ 192 := by
    have hqA : b.q_total ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      have : b.q_total ≤ (b.q_total + 1) * (nIO + 1) :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos nIO))
      clear * - this; omega
    have h16 := ramWidthOK_16_lt hOK; exact lt_of_lt_of_le (by clear * - h16 hqA; omega) hPowW
  have hnIO32 : nIO ≤ 2 ^ 21 := by unfold ramWireMax at hnMax; clear * - hnIO hnMax; omega
  have hBS2 : 2 ≤ P_lk.bankSize := by
    dsimp [P_lk, mkPrimLink2Params]
    have : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hBankLt : 2 ^ (w - 4) ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  have hSaveLe : P_lk.saveWords ≤ nIO + 3 := by
    have := wordsFor_le_self w nIO; dsimp [P_lk, mkPrimLink2Params, Link2Params.saveWords]
    clear * - this; omega
  have hMem192 : P_lk.memTop < 2 ^ 192 := by
    dsimp [P_lk, mkPrimLink2Params, Link2Params.memTop, Link2Params.abortOutBase,
      Link2Params.saveBase, Link2Params.x2SaveBase, Link2Params.bSaveBase,
      Link2Params.qSaveBase, Link2Params.ioOutBase, Link2Params.bankBase] at hSaveLe ⊢
    clear * - hBankLt hnIO32 hSaveLe; omega
  obtain ⟨hRr, hL1, hL2, hL3, hL4, hL5, hL6, hW, hQ1, hQ2, hH1, hH2, hM⟩ := hRaw
  have hCore := linkProg12_ramProgramBits_le_tight P_lk R p_A N₀ K_pc1 K_pc2 hN₀ hK1 hK2
    hRr hw64 hw192 hBS2 hMem192 (lt_of_le_of_lt hnIO32 (by decide))
    (lt_of_le_of_lt (Nat.add_le_add_right (show n ≤ 2 ^ 20 from hnMax) 1) (by decide)) hQ_lt hQ_lt hDef hABits
    (by clear hDTight hPowW hMem192 hQ_lt hBankLt hABits; omega)
    (by clear hDTight hPowW hMem192 hQ_lt hBankLt hABits; omega)
  dsimp only [P_lk, mkPrimLink2Params] at hCore
  have := tightStage_term_le hnfb hw192 (K := K_pc1)
    (show R.initP.length + R.handlePreP.length + R.chDoneP.length ≤ L1 + L2 + L3 by omega) hQ1 hH1
  have := tightStage_term_le hnfb hw192 (K := K_pc2)
    (show R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ L4 + L5 + L6 by omega) hQ2 hH2
  have := mul_eq_zero_of_le_zero (k := 60 + natFieldBits N₀) hM
  have : 1024 * ramProgramBits p_A ≤ ramLinkFactor * D_A :=
    Nat.mul_le_mul_left 1024 (le_trans (Nat.le_add_right _ _) hBitsA)
  unfold pqxdhDescH ramComposeD; dsimp only [P_lk, mkPrimLink2Params, tightCert2Bound] at hDTight ⊢
  clear hPowW hQ_lt hBankLt hMem192 hABits hS1 hS2 hK1 hK2 hN₀ hnfb hBS2 hSaveLe hDef; omega

section GenericGameLinkers

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
  {D_red D_tight : ℕ} {S : Setup} {P : Primitives} {b : QueryBudget}
  {w n nIO q_off T_A D_A : ℕ} {counts : Fin 2 → ℕ}
  {g_game : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
  {advOK : OracleComp (unifSpec + G) Bool → Prop}

local notation "GameCtx" => LinkGameCtx G S P b w n nIO q_off T_A D_A counts g_game oa advOK
local notation "TH" => pqxdhTimeH S b q_off T_A nIO
local notation "DescH" => pqxdhDescH D_tight D_A
local notation "LRed1(" aw "," hi "," hw "," ps "," cp "," ws "," R ")" =>
  RAMRedForAbstract D_red S b w n nIO q_off counts aw hi hw ps cp ws R advOK

private theorem pqxdhLink1_core_tight {ιW ιT : Type} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {n_in Q_L : ℕ} {ansW_raw ansW_halt : W.Domain → ℕ}
    {honestIn : In → Prop} {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {chalPreds : Fin numClasses → W.Domain → Bool} {chalCaps : Fin numClasses → ℕ}
    {mode : CapMode} {clsPred : Fin 4 → W.Domain → Bool} {linkCaps : Fin 4 → ℕ}
    (ctx : GameCtx) (dOut : Out) (ws : TransducerWireSpec G W T In Unit Bool Out)
    (R : OracleRAMTransducer) (hCert : TightCert1 D_tight R) (hnIn : n_in ≤ ramWireMin)
    (hdOutLen : (BitCodec.encode dOut).length ≤ 8) (hLawOut : LawfulBitCodec Out)
    (hWireIn : ws.cIn.encode = BitCodec.encode) (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut) (hWireOutDec : ws.cOut.decode = BitCodec.decode)
    (hGameEq : ws.game = g_game) (hAnsEq : ansW_raw = ansW_halt) (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hNotU : mode ≠ .uncapped) (hMode : ModeSpec mode W w clsPred)
    (hCapMap : ∀ j : Fin 4, j.val < modeNumClasses mode →
      ∃ i : Fin numClasses, (∀ q, clsPred j q = chalPreds i q) ∧ linkCaps j = chalCaps i)
    (hQL : modeCapTotal mode linkCaps ≤ Q_L)
    (hRed : LRed1(ansW_raw, honestIn, honestW, chalPreds, chalCaps, ws, R)) :
    ∃ g : In → OracleComp (unifSpec + W) Out,
      TargetRAMWithin W w n_in ansW_halt TH Q_L DescH g ∧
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
  obtain ⟨dAnsBits, hdAnsLen, ans₀, hAns₀⟩ := ctx.hDefaultG
  have hGameEnc : ws.game.encQ = BitCodec.encode := hGameEq ▸ ctx.hGameEnc
  have hGameKindLt : ∀ t : G.Domain, ws.game.kind t < 2 := hGameEq ▸ ctx.hGameKindLt
  have hAdvBnd : AdvGameBounded ws.game b.q_total counts n oa := hGameEq ▸ ctx.hAdvBnd
  obtain ⟨⟨Sp_A, r_A, p_A, _, hBitsA, hRunA0⟩, hFitA⟩ := ctx.hAdv
  obtain ⟨hRunA_H, hRunA_C, hRunA_Eq⟩ := hRunA0 () (by decide)
  obtain ⟨T_unif, T_split, qInit, qFin, qKind,
    hTu, hTs, _, hTimeUnif, ⟨htStepKLen, hKindSum⟩, hChainH⟩ := hRed.res.budgetAndChain
  let bankSz := min T_unif T_split + nIO + 2
  let P_lk := mkLink1Params w n_in n mode linkCaps bankSz (BitCodec.encode dOut).length
    ((packBits w (BitCodec.encode dOut)).headD 0) R.initP R.handleP R.finishP p_A dAnsBits
  obtain ⟨hLay, hFbSpec, hDL, hTH_fit⟩ := link1_layout_and_desc (G := G) (S := S) (b := b)
    (T_unif := T_unif) (T_split := T_split) (mode := mode) (linkCaps := linkCaps)
    R p_A dOut dAnsBits hdAnsLen (fun gq => ⟨ans₀ gq, by rw [ctx.hSigG, hAns₀]⟩)
    ctx.hw ctx.hnMin ctx.hnMax hnIn ctx.hnIO_lo ctx.hqOff ctx.hOK ctx.hDA
    (le_trans (Nat.le_add_right _ _) hBitsA) hdOutLen hCert
    (by clear * - hTu hTs; have := Nat.min_le_left T_unif T_split; have := Nat.min_le_right T_unif T_split
        exact le_min (by omega) (by omega))
  let kindOf : G.Domain → Fin 2 := fun gq => ⟨ws.game.kind gq, hGameKindLt gq⟩
  let stepMax : Fin 2 → ℕ :=
    if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then fun _ => R.tStep
    else fun k => R.tStepK.getD k.val 0 + ramKindIO w n
  have hKindBnd : ∀ k : Fin 2,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k) :=
    fun k => isQueryBoundP_mono_pred oa (fun q hq => by
      rcases q with _ | t; · simp [liftPred] at hq
      · simp only [liftPred, decide_eq_true_eq, Fin.ext_iff, kindOf] at hq; simp [isGameKind, hq])
      (hAdvBnd.2.1 k)
  have hStepFuel := link1_stepFuel_le (S := S) (b := b) (w := w) (n := n) (q_off := q_off) R ws.game
    hGameEnc hGameKindLt htStepKLen
  have hTL : (10 * P_lk.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      b.q_total * P_lk.perQueryLinkSteps + 2 * (∑ k : Fin 2, counts k * stepMax k) +
      16 * (∑ k : Fin 2, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P_lk.bankSize) ≤ TH := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; rw [Fin.sum_univ_two] at hKindSum
    have hStepEq : counts 0 * stepMax 0 + counts 1 * stepMax 1 =
        if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then
          counts 0 * R.tStep + counts 1 * R.tStep
        else counts 0 * (R.tStepK.getD 0 0 + ramKindIO w n) +
          counts 1 * (R.tStepK.getD 1 0 + ramKindIO w n) := by dsimp only [stepMax]; split_ifs <;> rfl
    have hTH_ge : T_A + 4 * (if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then
        pqxdhRAMTime S b nIO else pqxdhRAMTimeSplit S b q_off nIO) +
        1024 * ((b.q_total + 1) * (nIO + 1)) ≤ TH := by
      unfold pqxdhTimeH pqxdhRAMTime pqxdhRAMTimeSplit linkOverhead; dsimp only
      split_ifs with hC
      · rw [Nat.min_eq_left hC]; exact Nat.le_add_right _ _
      · rw [Nat.min_eq_right (Nat.le_of_not_le hC)]; exact Nat.le_add_right _ _
    have hWfIn := wordsFor_le_self w n_in
    dsimp only [P_lk, mkLink1Params, Link1Params.perQueryLinkSteps, Link1Params.initWords, bankSz]; rw [hStepEq]
    exact le_trans (pqxdhLink1_time_le_local ctx.hw.2 (le_trans hWfIn (le_trans hnIn ctx.hnMin)) ctx.hnIO_lo
      ctx.hCountsLe.1 ctx.hCountsLe.2 (by clear * -; unfold pqxdhRAMTime ramTime ramTime0; omega)
      (by clear * -; unfold pqxdhRAMTimeSplit ramTime ramTime0; omega) hTu hTs hTimeUnif hKindSum
      (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off)) hTH_ge
  let Inv_loop := RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n bankSz ansW_raw
  let Inv_honest := RAMHandleLoopHonestResp ws R w RAMMacros.none 2 n honestW
  have hInLeIO : ∀ x : In, (BitCodec.encode x).length ≤ P_lk.n_in → (ws.cIn.encode x).length ≤ nIO :=
    fun x hx => by
      rw [hWireIn]; dsimp only [P_lk, mkLink1Params] at hx
      have h1 := ctx.hnMin; have h2 := ctx.hnIO_lo; clear * - hx hnIn h1 h2; omega
  have hInitH := fun x hx o ho =>
    let ⟨out, c, hEq, ht, hq, _, hTouch, _, hLoop⟩ := hChainH x (hInLeIO x hx) o ho
    Exists.intro out (Exists.intro c (And.intro hEq (And.intro ht (And.intro hq (And.intro hTouch hLoop)))))
  have hStepH := fun qRem' rem snap gq (hInv : Inv_loop (qRem' + 1) rem snap) hRem hLen o ho =>
    let ⟨out, c, hEq, ht, hq, _, hTouch, hCanon, hLoop'⟩ :=
      hInv.2 gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) o ho
    Exists.intro out (Exists.intro c (And.intro hEq (And.intro ht (And.intro hq (And.intro hTouch
      (And.intro (show BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') from
        by rw [ctx.hSigG]; exact congrArg _ hCanon) hLoop'))))))
  have hFinH : ∀ qRem rem snap (bOut : Bool), Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt ansW_raw (ramRunPhase w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < bankSz) ∧ ∃ (y : Out) (tail : List Bool), BitCodec.decode out = some (y, tail) := by
    intro qRem rem snap bOut hInv o ho
    have hbLen : (ws.cAOut.encode bOut).length ≤ n := by
      rw [hWireAOut, encode_bool_len]; have h1 := ctx.hnMin; clear * - h1; unfold ramWireMin at h1; omega
    have hFinPhase := match qRem, hInv with | 0, h => h bOut hbLen | _ + 1, h => h.1 bOut hbLen
    rw [hWireAOut] at hFinPhase
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, y, tail, hDec⟩ := hFinPhase o ho
    rw [hWireOutDec] at hDec; exact ⟨out, c, rfl, ht, hq, hTouch, y, tail, hDec⟩
  have hUnbSup : ∀ {α : Type} (oa' : OracleComp (unifSpec + W) α),
      Form1.Pqxdh.UnboundedAssembly.supportHonest honestW oa' = supportHonest honestW oa' := fun _ => by
    unfold Form1.Pqxdh.UnboundedAssembly.supportHonest supportHonest; congr 2
  have hStepHonest := fun qRem' rem snap gq (hInv : Inv_honest (qRem' + 1) rem snap) hRem hLen p hp =>
    let ⟨hCanon, hLenLe, hNext⟩ := hInv gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) p (hUnbSup _ ▸ hp)
    And.intro (show BitCodec.encode gq ++ p.1 = BitCodec.encode (⟨gq, ws.game.decR gq p.1⟩ : Σ q', G.Range q') from
      by rw [ctx.hSigG]; exact congrArg _ hCanon) (And.intro hLenLe hNext)
  have hHalts := Link1Params.prog_halts R P_lk ws oa T_A b.q_total Sp_A TH Q_L kindOf counts
    stepMax qInit qKind qFin Inv_loop ⟨rfl, rfl, rfl⟩ hLay hLawOut ctx.hLawG hNE_W hNotU hMode
    hFbSpec hWireIn hGameEnc hRunA_H hRunA_C hRunA_Eq hKindBnd hStepFuel hInitH hStepH hFinH
    (Or.inl hQL) hTL
  have hObs := fun x hx hHx =>
    Link1Params.prog_obs_honest R P_lk ws oa T_A b.q_total Sp_A TH kindOf counts stepMax
      qInit qKind qFin Inv_loop Inv_honest ⟨rfl, rfl, rfl⟩ hLay ctx.hLawG hNE_W hMode hTH_fit
      hFbSpec hWireIn hWireAOut hWireOut hGameEnc
      (fun _ _ _ len _ _ _ hFits _ _ _ =>
        le_min (Nat.le_sub_one_of_lt (hFits.1 len)) (Nat.le_sub_one_of_lt (hFits.1 len)))
      hRunA_H hRunA_C hRunA_Eq hFitA hKindBnd hStepFuel x hx (hInitH x hx) hStepH hFinH
      (fun p₀ hp₀ => hRed.res.honestResp x hHx p₀ (hUnbSup _ ▸ hp₀)) hStepHonest (fun j hj => by
        obtain ⟨i, hPredEq, hCapEq⟩ := hCapMap j hj; dsimp only [P_lk, mkLink1Params]; rw [hCapEq]
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
          (hRed.res.queryCaps x hHx (hInLeIO x hx) oa hAdvBnd ctx.hAdvOK i)
        rcases t with _ | q; · simp [liftPred] at ht
        · simp [liftPred, liftChalPred, ← hPredEq q] at ht ⊢; exact ht) hTL
  refine ⟨fun x => evalOracleRAM (spec := W) w RAMMacros.none P_lk.prog dOut TH x,
    ⟨P_lk.totalAddrBound, linkRegs R.r (r_A + 1), P_lk.prog, dOut, hDL, fun x hx =>
      let ⟨c₀, hLoad₀, hRun₀⟩ := hHalts x hx
      ⟨⟨c₀, hLoad₀, ramRunHaltsAt_weaken_memOK (fun _ _ => trivial) hRun₀⟩, rfl⟩⟩,
    fun x j hj => P_lk.isQueryBoundP_evalOracleRAM TH hFbSpec hMode hj dOut x,
    hObs, fun x impl hx hHx hImpl => simulateQ_eq_of_honest impl hImpl (hObs x hx hHx)⟩

/-! ## §3. Single-Stage Arm Linkers (`sig`, `gdh`) & Two-Stage `shcr` -/

private theorem sigDdh_link_setup {In Out : Type} [BitCodec In] [BitCodec Out]
    {q_sig q_ddh q_prim : ℕ} {honestIn : In → Prop}
    {chalPreds : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool} {chalCaps : Fin 3 → ℕ}
    (ctx : GameCtx) (dOut : Out) (hdOutLen : (BitCodec.encode dOut).length ≤ 8)
    (hLawOut : LawfulBitCodec Out)
    (ws : TransducerWireSpec G (primSpec + sigAndDdhSpec) (unifSpec + primSpec + sigAndDdhSpec)
      In Unit Bool Out)
    (hW : ws.cIn.encode = BitCodec.encode ∧ ws.cAOut.encode = BitCodec.encode ∧
      ws.cOut.decodeOut = decodeOrDefault dOut ∧ ws.cOut.decode = BitCodec.decode ∧ ws.game = g_game)
    (hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = chalPreds i q) ∧
        (![q_prim, q_sig, q_ddh, 0] : Fin 4 → ℕ) j = chalCaps i)
    {R : OracleRAMTransducer} (hCert : TightCert1 D_tight R)
    (hRed : LRed1(pqChalAnsBudget, honestIn, SigDdhAnsHonest, chalPreds, chalCaps, ws, R)) :
    let ansB := ansBudgetSum primAnsBudget sigAndDdhAnsBudget
    ∃ g : In → OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) Out,
      TargetRAMWithin (primSpec + sigAndDdhSpec) w ramWireMin ansB TH (q_sig + q_ddh + q_prim) DescH g ∧
      (∀ x, IsQueryBoundP (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g x)) (isSigChalQuery · = true) q_sig) ∧
      (∀ x, IsQueryBoundP (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g x)) (isDdhChalQuery · = true) q_ddh) ∧
      (∀ x, IsQueryBoundP (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g x)) (isPrimQuery · = true) q_prim) ∧
      (∀ x, (BitCodec.encode x).length ≤ ramWireMin → honestIn x →
        simulateQ (restrictHonest (fun q a => SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec) ansB q a)) (g x) =
        simulateQ (restrictHonest (fun q a => SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec) ansB q a))
          (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) ∧
      (∀ (x : In) (impl : QueryImpl (primSpec + sigAndDdhSpec) ProbComp),
        (BitCodec.encode x).length ≤ ramWireMin → honestIn x →
        (∀ q a, a ∈ support (impl q) → SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec) ansB q a) →
        simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (g x) =
          simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
            (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) := by
  obtain ⟨g, hTarget, hQB, hObsH, hObsP⟩ :=
    pqxdhLink1_core_tight (Q_L := q_sig + q_ddh + q_prim) (linkCaps := ![q_prim, q_sig, q_ddh, 0])
      ctx dOut ws R hCert le_rfl hdOutLen hLawOut hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2
      pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := ctx.hw.1; omega))
      hCapMap (by simp [modeCapTotal]; omega) hRed
  have mkQ : ∀ (j : Fin 4) (_ : j.val < modeNumClasses .threeRightSum)
      (p : (unifSpec + primSpec + sigAndDdhSpec).Domain → Bool) (cap : ℕ)
      (_ : (![q_prim, q_sig, q_ddh, 0] : Fin 4 → ℕ) j = cap),
      (∀ t, p (assocDom t) = true → liftPred (clsPredThreeRightSum j) t = true) →
      ∀ x, IsQueryBoundP (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g x)) (p · = true) cap :=
    fun j hj p cap hCap hp x => by
      rw [isQueryBoundP_routeUnifAssoc, ← hCap]; exact isQueryBoundP_mono_pred _ hp (hQB x j hj)
  exact ⟨g, hTarget,
    mkQ ⟨1, by decide⟩ (by simp [modeNumClasses]) isSigChalQuery q_sig rfl (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht),
    mkQ ⟨2, by decide⟩ (by simp [modeNumClasses]) isDdhChalQuery q_ddh rfl (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht),
    mkQ ⟨0, by decide⟩ (by simp [modeNumClasses]) isPrimQuery q_prim rfl (fun t ht => by rcases t with _ | (_ | (_ | _)) <;> exact ht),
    hObsH, hObsP⟩

private theorem sigDdh_capMap {q0 q1 q2 : ℕ} {i0 i1 i2 : Fin 3}
    {preds : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool} {caps : Fin 3 → ℕ}
    (h0 : ∀ q, clsPredThreeRightSum 0 q = preds i0 q) (hc0 : q0 = caps i0)
    (h1 : ∀ q, clsPredThreeRightSum 1 q = preds i1 q) (hc1 : q1 = caps i1)
    (h2 : ∀ q, clsPredThreeRightSum 2 q = preds i2 q) (hc2 : q2 = caps i2) :
    ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = preds i q) ∧ (![q0, q1, q2, 0] : Fin 4 → ℕ) j = caps i := by
  rintro ⟨_ | _ | _ | _, _⟩ hj
  · exact ⟨i0, h0, hc0⟩
  · exact ⟨i1, h1, hc1⟩
  · exact ⟨i2, h2, hc2⟩
  · simp [modeNumClasses] at hj; omega

private theorem fitIn_le_nIO (ctx : GameCtx) {len : ℕ} (h : len ≤ ramWireMin) : len ≤ nIO := by
  have := ctx.hnMin; have := ctx.hnIO_lo; dsimp [SignalPqxdh.Security.Abstract.ramWireMin, ramWireMin] at *; omega

theorem sig_link_tight {q_sig q_ddh q_prim : ℕ} (ctx : GameCtx)
    {R_sig : OracleRAMTransducer} (hCert : TightCert1 D_tight R_sig)
    (hRed : LRed1(pqChalAnsBudget, SigInHonest, SigDdhAnsHonest, sigChalPreds,
      ![q_sig, q_ddh, q_prim], sigWire g_game, R_sig)) :
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧ sigNat.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w TH DescH sigNat ∧
      GapSigEufCma P P.isValidDhTriple (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma P P.isValidDhTriple sigNat := by
  obtain ⟨g, hTarget, hQ1, hQ2, hQ3, hObsH, -⟩ :=
    sigDdh_link_setup (q_sig := q_sig) (q_ddh := q_ddh) (q_prim := q_prim) ctx (([] : Bytes), ([] : Bytes))
      (by decide) (lawfulBitCodec_prod lawful_bytes lawful_bytes) (sigWire g_game) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (sigDdh_capMap (i0 := 2) (i1 := 0) (i2 := 1)
        (fun q => by rcases q with _ | (_ | _) <;> rfl) rfl
        (fun q => by rcases q with _ | (_ | _) <;> rfl) rfl
        (fun q => by rcases q with _ | (_ | _) <;> rfl) rfl) hCert hRed
  let sigNat : GapSigEufCmaAdv := ⟨fun pk => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g pk), q_sig, q_ddh, q_prim⟩
  refine ⟨sigNat, ⟨⟨hQ1, hQ2, hQ3⟩, le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ => rfl⟩, ?_⟩
  suffices hExp : gapSigEufCmaExp P P.isValidDhTriple (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) =
      gapSigEufCmaExp P P.isValidDhTriple sigNat by unfold GapSigEufCma; rw [hExp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun sk _ => ?_
  set pk := P.sigPkGen sk; obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit ctx.hP sk
  set sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := fun (.sign m) => do
    let r ← liftM sampleRandom64; let sig := P.sigSign sk m r; modify (m :: ·); return sig
  set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  have hBSig : sigAndDdhAnsBudget = ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec)
      (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by funext x; rcases x with _ | _ <;> rfl
  have hHonChal : ∀ s : List Bytes, True → ∀ (q : (primSpec + sigAndDdhSpec).Domain) out,
      out ∈ support ((((fun q₁ => ((primBaseImpl P).liftTarget (StateT (List Bytes) ProbComp)) (.inr q₁)) + (sigImpl + ddhImpl)) q).run s) →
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
      rw [List.length_append, encode_bytes_len, hSL]; exact Nat.add_le_add_left (by dsimp; omega) _
    · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout
      simp only [ddhImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout; refine ⟨trivial, ?_⟩; rw [shortAnsAt_sum_inr_iff, hBSig, shortAnsAt_sum_inr_iff]; unfold ShortAnsAt
      change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (P.isValidDhTriple X Y Z)).length ≤ _
      rw [List.length_append, encode_bool_len]; exact Nat.add_le_add_left (by dsimp; omega) _
  refine congrArg (· >>= _) ?_
  dsimp only [sigAdvOf, sigNat, sigWire, OracleRAMTransducer.eval]
  rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]; unfold capQ₀
  rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
    (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, trivial⟩) _ (fun j => by
      have hQ0 := hRed.res.queryCaps pk hHonPk (fitIn_le_nIO ctx hFitPk) oa ctx.hAdvBnd ctx.hAdvOK j
      rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0; refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;> rcases t with _ | (_ | (_ | _)) <;>
        simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, sigChalPreds] at ht ⊢) [] trivial]
  exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run P) hHonChal (hObsH pk hFitPk hHonPk).symm [] trivial

theorem gdh_link_tight {q_ddh q_sig q_prim : ℕ} (ctx : GameCtx)
    {R_gdh : OracleRAMTransducer} (hCert : TightCert1 D_tight R_gdh)
    (hRed : LRed1(pqChalAnsBudget, GdhInHonest, SigDdhAnsHonest, gdhChalPreds,
      ![q_ddh, q_sig, q_prim], gdhWire g_game, R_gdh)) :
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧ gdhNat.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w TH DescH gdhNat ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  obtain ⟨g, hTarget, hQ1, hQ2, hQ3, -, hObsP⟩ :=
    sigDdh_link_setup (q_sig := q_sig) (q_ddh := q_ddh) (q_prim := q_prim) ctx ([] : Bytes)
      (by decide) lawful_bytes (gdhWire g_game) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (sigDdh_capMap (i0 := 2) (i1 := 1) (i2 := 0)
        (fun q => by rcases q with _ | (_ | _) <;> rfl) rfl
        (fun q => by rcases q with _ | (_ | _) <;> rfl) rfl
        (fun q => by rcases q with _ | (_ | _) <;> rfl) rfl) hCert hRed
  let gdhNat : GapDhWithSignAdv := ⟨fun U V => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g (U, V)), q_ddh, q_sig, q_prim⟩
  refine ⟨gdhNat, ⟨⟨fun U V => hQ2 (U, V), fun U V => hQ1 (U, V), fun U V => hQ3 (U, V)⟩, le_rfl, le_rfl, le_rfl⟩,
    ⟨g, Nat.add_comm q_sig q_ddh ▸ hTarget, fun _ _ _ => rfl⟩, ?_⟩
  suffices hExp : gapDhWithSignExp P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) =
      gapDhWithSignExp P P.isValidDhTriple P.pow8 gdhNat by unfold GapDhWithSign; rw [hExp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun u _ => OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  set U := P.x25519Base u; set V := P.x25519Base v; obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit ctx.hP u v
  set sigImpl : QueryImpl sigOracleSpec ProbComp := fun (.sign m) => do let r ← sampleRandom64; return P.sigSign u m r
  set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  have hHonImpl : ∀ q a, a ∈ support ((primImpl P + (sigImpl + ddhImpl)) q) →
      SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a := fun q a ha =>
    ⟨by rcases q with q₁ | (⟨⟨m⟩⟩ | _)
        · simp only [QueryImpl.add_apply_inl] at ha; exact ⟨P, ctx.hP, ctx.hSpqr, ha⟩
        · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigImpl, support_bind,
            Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at ha
          obtain ⟨r, -, rfl⟩ := ha; exact sigSign_byte_len ctx.hP u m r
        · trivial,
     answersFitAt_sum (primImpl_shortAnsAt ctx.hP ctx.hSpqr) (sigAndDdh_stateless_shortAnsAt ctx.hP u P.isValidDhTriple) q a ha⟩
  refine congrArg (· >>= _) ?_
  dsimp only [gdhAdvOf, gdhNat, gdhWire, OracleRAMTransducer.eval]
  rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]; unfold capQ₀
  rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  change simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + (sigImpl + ddhImpl))) _ = _
  rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (fun q a ha => (hHonImpl q a ha).2) _ fun j => by
    have hQ0 := hRed.res.queryCaps (U, V) hHonUV (fitIn_le_nIO ctx hFitUV) oa ctx.hAdvBnd ctx.hAdvOK j
    rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0; refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
    fin_cases j <;> rcases t with _ | (_ | (_ | _)) <;>
      simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, gdhChalPreds] at ht ⊢]
  exact (hObsP (U, V) _ hFitUV hHonUV hHonImpl).symm

theorem shcr_link_tight (hExec : Link2ExecSound S) (ctx : GameCtx)
    {R_shcr : TwoStageRAMTransducer} (hCert : TightCert2 D_tight R_shcr)
    (hOK_shcr : RAMRed2ForAbstract D_red S b w n nIO q_off counts ShcrIn₁Honest ShcrIn₂Honest
      (primQueryBudget S b) (shcrWire g_game) R_shcr (fun _ => True) advOK) :
    let shcr := shcrAdvOf w R_shcr g_game oa b.q_total (primQueryBudget S b)
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
      KemShCrNativeRAMWithin w (twoStageTimeH TH) DescH shcrNat ∧
      KemShCr P shcr ≤ KemShCr P shcrNat := by
  obtain ⟨dAnsBits, hdAns8, ans₀, hAns₀⟩ := ctx.hDefaultG
  obtain ⟨⟨Sp_A, r_A, p_A, dAOut, hBitsA, hRunA0⟩, _⟩ := ctx.hAdv
  have hRunA := hRunA0 () (by decide)
  let dCh : Bytes := []; let dOut : Bytes := []
  let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
    (BitCodec.encode dCh) (BitCodec.encode dOut)
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ :=
    hExec.shcr_exec ctx.hP ctx.hSpqr dAnsBits ctx.hLawG ctx.hEncPos ctx.hSigG ctx.hGameEnc
      ctx.hGameKindLt ⟨ans₀, hAns₀⟩ ctx.hw ctx.hnMin ctx.hnMax ctx.hnIO_lo ctx.hqOff ctx.hOK
      (p_length_lt_pow_of_bits p_A ctx.hDA (by omega)) hdAns8
      ⟨hRunA.1, hRunA.2.1, hRunA.2.2, ctx.hAdvBnd, ctx.hAdvOK, ctx.hAdvMono⟩ hOK_shcr
  refine ⟨mkShcrNat P_lk R_shcr p_A TH (primQueryBudget S b),
    ⟨mkShcrNat_bounded w n nIO b.q_total (primQueryBudget S b) (by have := ctx.hw.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R_shcr p_A TH, le_rfl⟩,
    ⟨linkChooseW P_lk R_shcr p_A dCh TH, linkFindW P_lk R_shcr p_A dOut TH,
      ⟨linkRegs R_shcr.r (r_A + 2), linkProg1 P_lk R_shcr p_A, linkProg2 P_lk R_shcr p_A,
       dCh, dOut, id, TH, TH, Sp, by unfold twoStageTimeH; omega,
       mkPrimLink2Params_desc_le_tight hCert ctx.hw ctx.hnMax ctx.hnIO_hi ctx.hOK ctx.hDA hBitsA
         ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩,
       fun x₁ hx₁ => ⟨hHalts x₁ hx₁, by
         unfold eqOnAnsAt; dsimp only [mkShcrNat, linkChooseW, P_lk, mkPrimLink2Params]
         rw [Functor.map_map]; rfl⟩,
       fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, hAdvLe⟩

end GenericGameLinkers

/-! ## §4. Auth-Only Arm Linkers (`ck`, `mk`, `int`, `cpa`) -/

section AuthLinkers

variable {S : Setup} {P : Primitives} {D_red D_tight : ℕ}
  {b : QueryBudget} {w n T_A D_A : ℕ} {A : BoundedAdv (AuthAdversary S) b}

local notation "AuthCtx" =>
  LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A
    (authKindCounts b) (authGame S) (AuthAdversary.run (Subtype.val A)) (AuthAdvOK S b)
local notation "AuthRed(" aw "," hi "," hw "," ps "," cp "," ws "," R ")" =>
  RAMRedForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
    aw hi hw ps cp ws R (AuthAdvOK S b)
local notation "AuthTH" => pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A (authNIO n)
local notation "DescH" => pqxdhDescH D_tight D_A

theorem auth_ck_link_tight (ctx : AuthCtx) {R_ck : OracleRAMTransducer}
    (hCert : TightCert1 D_tight R_ck)
    (hRed : AuthRed(pqPrimAnsBudget, CkInHonest, PrimAnsHonest, primChalPreds,
      ![primQueryBudget S b], ckWire (authGame S), R_ck)) :
    let ck := ckAdvOf w R_ck (authGame S) A.1.run b.q_total (primQueryBudget S b)
    ∃ ckNat : PrfCkAdv,
      (ckNat.Bounded ∧ ckNat.q_prim ≤ primQueryBudget S b) ∧
      PrfCkNativeRAMWithin w AuthTH DescH ckNat ∧ PrfChainKey P ck ≤ PrfChainKey P ckNat := by
  let q_prim := primQueryBudget S b
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    pqxdhLink1_core_tight (Q_L := q_prim) (linkCaps := ![q_prim, 0, 0, 0]) ctx false
      (ckWire (authGame S)) R_ck hCert le_rfl (by decide) lawfulBitCodec_bool rfl rfl rfl rfl rfl
      pqPrimAnsBudget_eq_primAnsBudget shortAnsNonemptyAt_primSpec (by decide)
      (modeSpec_one primSpec (by have := ctx.hw.1; omega))
      (by rintro ⟨_ | _, hj4⟩ hj; exact ⟨0, fun _ => rfl, rfl⟩; simp [modeNumClasses] at hj)
      (by simp [modeCapTotal]) hRed
  let ckNat : PrfCkAdv := ⟨fun mkSeed ck => g (mkSeed, ck), 1, q_prim⟩
  refine ⟨ckNat, ⟨fun mkSeed ck => by
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_)
        (hQB (mkSeed, ck) ⟨0, by decide⟩ (by simp [modeNumClasses]))
      cases q <;> exact hq, le_rfl⟩,
    ⟨g, hTarget, fun _ _ _ => rfl⟩, ?_⟩
  suffices hExp : prfCkExp P (ckAdvOf w R_ck (authGame S) A.1.run b.q_total q_prim) =
      prfCkExp P ckNat by unfold PrfChainKey; rw [hExp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun ckKey _ => ?_
  have hnIO_ge : ramWireMin ≤ authNIO n :=
    le_trans ctx.hnMin (le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
  have hPairEq : ∀ (mkSeed ckNext : Bytes), mkSeed.length = 32 → ckNext.length = 32 →
      simulateQ (primBaseImpl P)
        ((ckAdvOf w R_ck (authGame S) A.1.run b.q_total q_prim).dist mkSeed ckNext) =
        simulateQ (primBaseImpl P) (ckNat.dist mkSeed ckNext) := by
    intro mkSeed ckNext hM hC; obtain ⟨hHonIn, hFitIn⟩ := ckPair_honest_and_fit hM hC
    dsimp only [ckAdvOf, ckNat, OracleRAMTransducer.eval, primBaseImpl]
    have hBr : (ckWire (authGame S)).bridge = unifBridge primSpec := rfl
    rw [hBr, simulateQ_unifBridge_toQueryImpl]; unfold capQ₀
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt ctx.hP ctx.hSpqr) _ fun j => by
      fin_cases j
      have hQ0 := hRed.res.queryCaps (mkSeed, ckNext) hHonIn
        (by dsimp [ckWire, MainSecurity.nativeWire]; exact le_trans hFitIn hnIO_ge)
        A.1.run ctx.hAdvBnd ctx.hAdvOK 0
      rw [pqPrimAnsBudget_eq_primAnsBudget] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      cases t <;> simp [isPrimQuery₀, liftChalPred, primChalPreds] at ht ⊢]
    exact (hObsP (mkSeed, ckNext) (primImpl P) hFitIn hHonIn
      (fun q a ha => ⟨⟨P, ctx.hP, ctx.hSpqr, ha⟩, primImpl_shortAnsAt ctx.hP ctx.hSpqr q a ha⟩)).symm
  cases bBit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r1 hr1 =>
      OracleComp.bind_congr_of_forall_mem_support _ fun r2 hr2 => ?_
    simp only [pure_bind]; rw [hPairEq r1 r2 (sampleBytes32_len hr1) (sampleBytes32_len hr2)]
  · simp only [↓reduceIte, pure_bind]
    obtain ⟨hS32, hN32⟩ := chainKdf_byte_lens ctx.hP ckKey; rw [hPairEq _ _ hS32 hN32]

private theorem prf2_link_core_tight {ι₂ : Type} {W₂ : OracleSpec ι₂}
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [∀ t : W₂.Domain, Inhabited (W₂.Range t)]
    (ctx : AuthCtx) {ansW₂ : W₂.Domain → ℕ} (hAnsEq : pqChalAnsBudget = ansBudgetSum primAnsBudget ansW₂)
    (hNE₂ : ShortAnsNonemptyAt W₂ ansW₂)
    {honestW : (q : (primSpec + W₂).Domain) → (primSpec + W₂).Range q → Prop}
    {chalPreds : Fin 2 → (primSpec + W₂).Domain → Bool}
    (hPred0 : ∀ q, clsPredTwoSum ⟨0, by decide⟩ q = chalPreds 1 q)
    (hPred1 : ∀ q, clsPredTwoSum ⟨1, by decide⟩ q = chalPreds 0 q)
    (wire : TransducerWireSpec (authSpec S) (primSpec + W₂) (unifSpec + primSpec + W₂) Unit Unit Bool Bool)
    (hWireEq : wire.cIn.encode = BitCodec.encode ∧ wire.cAOut.encode = BitCodec.encode ∧
      wire.cOut.decodeOut = decodeOrDefault false ∧ wire.cOut.decode = BitCodec.decode ∧
      wire.game = authGame S ∧ wire.bridge.toQueryImpl = routeUnifAssoc primSpec W₂)
    {R : OracleRAMTransducer} (hCert : TightCert1 D_tight R)
    (hRed : AuthRed(pqChalAnsBudget, UnitInHonest, honestW, chalPreds,
      ![S.N_recv_tot + 1, primQueryBudget S b], wire, R)) :
    let q_prf := S.N_recv_tot + 1; let q_prim := primQueryBudget S b
    ∃ g : Unit → OracleComp (unifSpec + (primSpec + W₂)) Bool,
      TargetRAMWithin (primSpec + W₂) w 0 (ansBudgetSum primAnsBudget ansW₂) AuthTH (q_prf + q_prim) DescH g ∧
      IsQueryBoundP (simulateQ (routeUnifAssoc primSpec W₂) (g ())) (fun t => t.isRight = true) q_prf ∧
      IsQueryBoundP (simulateQ (routeUnifAssoc primSpec W₂) (g ())) (fun t => isPrimQuery t = true) q_prim ∧
      (∀ {St : Type} (s0 : St) (Inv : St → Prop), Inv s0 →
          ∀ (implPrf : QueryImpl W₂ (StateT St ProbComp)),
          (∀ s, Inv s → ∀ q out, out ∈ support ((implPrf q).run s) →
            honestW (.inr q) out.1 ∧ ShortAnsAt W₂ ansW₂ q out.1 ∧ Inv out.2) →
          (∀ (q₁ : primSpec.Domain) a, a ∈ support (primImpl P q₁) → honestW (.inl q₁) a) →
        (simulateQ (((primBaseImpl P).liftTarget (StateT St ProbComp)) + implPrf)
          (capQ₀ ![fun q => q.isRight, isPrimQuery] ![q_prf, q_prim]
            (R.eval w RAMMacros.none wire (fun _ => A.1.run) () b.q_total))).run s0 =
        (simulateQ (((primBaseImpl P).liftTarget (StateT St ProbComp)) + implPrf)
          (simulateQ (routeUnifAssoc primSpec W₂) (g ()))).run s0) := by
  intro q_prf q_prim
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    pqxdhLink1_core_tight (Q_L := q_prf + q_prim) (n_in := 0) (linkCaps := ![q_prim, q_prf, 0, 0])
      ctx false wire R hCert (Nat.zero_le _) (by decide) lawfulBitCodec_bool
      hWireEq.1 hWireEq.2.1 hWireEq.2.2.1 hWireEq.2.2.2.1 hWireEq.2.2.2.2.1
      hAnsEq (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec hNE₂) (by decide)
      (modeSpec_twoSum primSpec W₂ (by have := ctx.hw.1; omega))
      (by rintro ⟨_ | _ | _, hj4⟩ hj; exact ⟨1, hPred0, rfl⟩; exact ⟨0, hPred1, rfl⟩; simp [modeNumClasses] at hj)
      (by simp [modeCapTotal]; omega) hRed
  refine ⟨g, hTarget,
    by rw [isQueryBoundP_routeUnifAssoc]
       refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB () ⟨1, by decide⟩ (by simp [modeNumClasses]))
       rcases t with _ | (_ | _) <;> exact ht,
    by rw [isQueryBoundP_routeUnifAssoc]
       refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB () ⟨0, by decide⟩ (by simp [modeNumClasses]))
       rcases t with _ | (_ | _) <;> exact ht, ?_⟩
  intro St s0 Inv hNil implPrf hHonPrf hInPrim
  let chalImplS : QueryImpl (primSpec + W₂) (StateT St ProbComp) :=
    (fun q₁ => ((primBaseImpl P).liftTarget (StateT St ProbComp)) (.inr q₁)) + implPrf
  have hHonChal : ∀ s : St, Inv s →
      ∀ (q : (primSpec + W₂).Domain) out, out ∈ support ((chalImplS q).run s) →
        (honestW q out.1 ∧ ShortAnsAt (primSpec + W₂) (ansBudgetSum primAnsBudget ansW₂) q out.1) ∧
          Inv out.2 := by
    intro s hs q out hout; rcases q with q₁ | q₂
    · obtain ⟨ha, hsEq⟩ := primBaseImpl_liftTarget_inr_mem hout; rw [hsEq]
      exact ⟨⟨hInPrim q₁ out.1 ha,
        (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt ctx.hP ctx.hSpqr q₁ out.1 ha)⟩, hs⟩
    · obtain ⟨hE, hSh, hs'⟩ := hHonPrf s hs q₂ out hout
      exact ⟨⟨hE, (shortAnsAt_sum_inr_iff ..).2 hSh⟩, hs'⟩
  dsimp only [OracleRAMTransducer.eval]; rw [hWireEq.2.2.2.2.2]; unfold capQ₀
  rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
    (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, (hHonChal s hs q out hout).2⟩) _
    (fun j => by
      have hQ0 := hRed.res.queryCaps () trivial (by rw [hWireEq.1]; exact Nat.zero_le _) A.1.run
        (hWireEq.2.2.2.2.1 ▸ ctx.hAdvBnd) ctx.hAdvOK j
      rw [hAnsEq] at hQ0; refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;> rcases t with _ | (q₁ | q₂)
      · simp [assocDom] at ht
      · simp [assocDom] at ht
      · have h1 : chalPreds 0 (.inr q₂) = true := (hPred1 (.inr q₂)).symm
        change liftChalPred (chalPreds 0) (.inr (.inr q₂)) = true; simp [liftChalPred, h1]
      · simp [assocDom, isPrimQuery] at ht
      · have h0 : chalPreds 1 (.inl q₁) = true := (hPred0 (.inl q₁)).symm
        change liftChalPred (chalPreds 1) (.inr (.inl q₁)) = true; simp [liftChalPred, h0]
      · simp [assocDom, isPrimQuery] at ht) s0 hNil]
  exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run P) hHonChal
    (hObsH () (by rfl) trivial).symm s0 hNil

private theorem cached_prf_step {K V : Type} [BEq K] {P_v : V → Prop} (bBit : Bool) (key : K)
    (realV : V) (sampleV : ProbComp V) (s : List (K × V)) (hs : ∀ e ∈ s, P_v e.2)
    (hReal : P_v realV) (hSamp : ∀ v ∈ support sampleV, P_v v)
    {o1 : V} {o2 : List (K × V)}
    (hout : (o1, o2) ∈ support (((if bBit then pure realV else (do
      let tbl ← get
      match tbl.find? (fun x => x.1 == key) with
      | some (_, v) => pure v
      | none => let v ← liftM sampleV; set ((key, v) :: tbl); pure v) : StateT (List (K × V)) ProbComp V)).run s)) :
    P_v o1 ∧ ∀ e ∈ o2, P_v e.2 := by
  cases bBit
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
    rcases hfind : s.find? (fun x => x.1 == key) with _ | ⟨k₀, v⟩ <;> rw [hfind] at hout
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
      obtain ⟨⟨v, s'⟩, hv, _, hSet, h1, h2⟩ := hout
      change (v, s') ∈ support (sampleV >>= fun a => pure (a, s)) at hv
      simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv
      obtain ⟨v', hv', rfl, -⟩ := hv; rw [hSet] at h2; rw [h1, h2]
      exact ⟨hSamp v hv', fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hSamp v hv') (hs e)⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
      rw [hout.1, hout.2]; exact ⟨hs (k₀, v) (List.mem_of_find?_eq_some hfind), hs⟩
  · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
    rw [hout.1, hout.2]; exact ⟨hReal, hs⟩

private theorem shortAnsAt_of_encode_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {ansW : W.Domain → ℕ}
    {q : W.Domain} [BitCodec (W.Range q)] {a : W.Range q}
    (hCat : BitCodec.encode (⟨q, a⟩ : Σ q', W.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hLen : (BitCodec.encode a).length ≤ ansW q) : ShortAnsAt W ansW q a := by
  unfold ShortAnsAt; rw [hCat, List.length_append]; exact Nat.add_le_add_left hLen _

theorem auth_mk_link_tight (ctx : AuthCtx) {R_mk : OracleRAMTransducer}
    (hCert : TightCert1 D_tight R_mk)
    (hRed : AuthRed(pqChalAnsBudget, UnitInHonest, MkAnsHonest, mkChalPreds,
      ![S.N_recv_tot + 1, primQueryBudget S b], mkWire (authGame S), R_mk)) :
    let mk := mkAdvOf w R_mk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)
    ∃ mkNat : PrfMsgKeysAdv,
      (mkNat.Bounded ∧ mkNat.q_prf ≤ S.N_recv_tot + 1 ∧ mkNat.q_prim ≤ primQueryBudget S b) ∧
      PrfMsgKeysNativeRAMWithin w AuthTH DescH mkNat ∧ PrfMsgKeys P mk ≤ PrfMsgKeys P mkNat := by
  obtain ⟨g, hTarget, hQ1, hQ2, hSim⟩ :=
    prf2_link_core_tight ctx pqChalAnsBudget_eq_prfMsgKeys shortAnsNonemptyAt_prfMsgKeys
      (fun q => by rcases q with _ | _ <;> rfl) (fun q => by rcases q with _ | _ <;> rfl)
      (mkWire (authGame S)) ⟨rfl, rfl, rfl, rfl, rfl, unifAssocBridge_toQueryImpl primSpec prfMsgKeysSpec⟩ hCert hRed
  let mkNat : PrfMsgKeysAdv := ⟨simulateQ (routeUnifAssoc primSpec prfMsgKeysSpec) (g ()), S.N_recv_tot + 1, primQueryBudget S b⟩
  refine ⟨mkNat, ⟨⟨hQ1, hQ2⟩, le_rfl, le_rfl⟩, ⟨g, hTarget, rfl⟩, ?_⟩
  suffices hExp : prfMsgKeysExp P (mkAdvOf w R_mk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)) =
      prfMsgKeysExp P mkNat by unfold PrfMsgKeys; rw [hExp]
  have hSampMk : ∀ m ∈ support sampleMessageKeys80, m.cipherKey.length = 32 ∧ m.macKey.length = 32 ∧ m.iv.length = 16 := fun m hm => by
    simp only [sampleMessageKeys80, sampleBytes32, support_bind, Set.mem_iUnion, support_map,
      Set.mem_image, support_pure, Set.mem_singleton_iff] at hm
    obtain ⟨_, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, rfl⟩ := hm
    simp [word256ToBytes, word128ToBytes]
  unfold prfMsgKeysExp
  exact OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun mkSeed _ => congrArg (· >>= _) <|
      hSim [] (fun s => ∀ e ∈ s, e.2.cipherKey.length = 32 ∧ e.2.macKey.length = 32 ∧ e.2.iv.length = 16)
        (fun _ h => by simp at h) _
        (fun s hs ⟨sv⟩ ⟨o1, o2⟩ hout =>
          let h12 := cached_prf_step bBit sv (P.deriveMsgKeys mkSeed (some sv.toList)) sampleMessageKeys80 s hs
            (deriveMsgKeys_exact_lens ctx.hP mkSeed (some sv.toList)) hSampMk (o1 := o1) (o2 := o2) (by
              dsimp only at hout; cases bBit
              · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout ⊢
                rcases hf : List.find? (fun x => x.1 == sv) s with _ | ⟨_, _⟩ <;> rw [hf] at hout ⊢ <;> exact hout
              · exact hout)
          ⟨h12.1, shortAnsAt_of_encode_le rfl
            ((encode_msgKeys_len_le ⟨h12.1.1.le, h12.1.2.1.le, h12.1.2.2.le⟩).trans (by dsimp [prfMsgKeysAnsBudget]; decide)), h12.2⟩)
        (fun _ _ ha => ⟨P, ctx.hP, ctx.hSpqr, ha⟩)

theorem auth_int_link_tight (ctx : AuthCtx) {R_int : OracleRAMTransducer}
    (hCert : TightCert1 D_tight R_int)
    (hRed : AuthRed(pqChalAnsBudget, UnitInHonest, IntAnsHonest, intChalPreds,
      ![S.N_recv_tot + 1, primQueryBudget S b], intWire (authGame S), R_int)) :
    let int := intAdvOf w R_int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)
    ∃ hmNat : PrfHmacAdv,
      (hmNat.Bounded ∧ hmNat.q_prf ≤ S.N_recv_tot + 1 ∧ hmNat.q_prim ≤ primQueryBudget S b) ∧
      PrfHmacNativeRAMWithin w AuthTH DescH hmNat ∧ PrfHmac P int ≤ PrfHmac P hmNat := by
  obtain ⟨g, hTarget, hQ1, hQ2, hSim⟩ :=
    prf2_link_core_tight ctx pqChalAnsBudget_eq_prfHmac shortAnsNonemptyAt_prfHmac
      (fun q => by rcases q with _ | _ <;> rfl) (fun q => by rcases q with _ | _ <;> rfl)
      (intWire (authGame S)) ⟨rfl, rfl, rfl, rfl, rfl, unifAssocBridge_toQueryImpl primSpec prfHmacSpec⟩ hCert hRed
  let hmNat : PrfHmacAdv := ⟨simulateQ (routeUnifAssoc primSpec prfHmacSpec) (g ()), S.N_recv_tot + 1, primQueryBudget S b⟩
  refine ⟨hmNat, ⟨⟨hQ1, hQ2⟩, le_rfl, le_rfl⟩, ⟨g, hTarget, rfl⟩, ?_⟩
  suffices hExp : prfHmacExp P (intAdvOf w R_int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)) =
      prfHmacExp P hmNat by unfold PrfHmac; rw [hExp]
  unfold prfHmacExp
  exact OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun kKey _ => congrArg (· >>= _) <|
      hSim [] (fun s => ∀ e ∈ s, e.2.length = 32) (fun _ h => by simp at h) _
        (fun s hs ⟨msg⟩ ⟨o1, o2⟩ hout =>
          let h12 := cached_prf_step bBit msg (hmacSha256Ref P kKey msg) sampleBytes32 s hs
            (by simp [hmacSha256Ref, sha256Ref, fitBytesRef_length]) (fun _ ht => sampleBytes32_len ht)
            (o1 := o1) (o2 := o2) (by
              dsimp only at hout; cases bBit
              · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout ⊢
                rcases hf : List.find? (fun x => x.1 == msg) s with _ | ⟨_, _⟩ <;> rw [hf] at hout ⊢ <;> exact hout
              · exact hout)
          ⟨h12.1, shortAnsAt_of_encode_le rfl
            ((encode_bytes_len _).trans_le (by rw [h12.1]; dsimp [prfHmacAnsBudget]; decide)), h12.2⟩)
        (fun _ _ ha => ⟨P, ctx.hP, ctx.hSpqr, ha⟩)

private theorem ramRunHaltsAt_mono_post {r w T Q Sp : ℕ} {p : RAMProgram r}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop} (hImp : ∀ o s, post₁ o s → post₂ o s) :
    ∀ (fuel : ℕ) (cfg : RAMCfg r),
      ramRunHaltsAt primSpec w p T Q Sp primAnsBudget (fun _ => True) post₁ fuel cfg →
      ramRunHaltsAt primSpec w p T Q Sp primAnsBudget (fun _ => True) post₂ fuel cfg
  | 0, _, h => False.elim h
  | _ + 1, _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun st hst => by
        have hs := h.2.2.2.2.2 st hst
        cases st with
        | fault => exact hs
        | next c' => exact ramRunHaltsAt_mono_post hImp _ c' hs
        | halt _ _ => exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hImp _ _ hs.2.2.2.2⟩⟩

theorem auth_cpa_link_tight (hExec : Link2ExecSound S) (hn : authWireMin ≤ n) (ctx : AuthCtx)
    {R_cpa : TwoStageRAMTransducer} (hCert : TightCert2 D_tight R_cpa)
    (hOK_cpa : RAMRed2ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) R_cpa
      (cpaChOK n) (AuthAdvOK S b)) :
    let cpa := cpaAdvOf w R_cpa (authGame S) A.1.run b.q_total (primQueryBudget S b)
    ∃ cpaNat : AeadIndCpaAdv,
      (cpaNat.Bounded ∧ cpaNat.q_prim ≤ primQueryBudget S b) ∧
      AeadCpaNativeRAMWithin w n (twoStageTimeH AuthTH) DescH cpaNat ∧
      AeadIndCpa P cpa ≤ AeadIndCpa P cpaNat := by
  let nIO := authNIO n
  obtain ⟨⟨Sp_A, r_A, p_A, dAOut, hBitsA, hRunA0⟩, _⟩ := ctx.hAdv
  have hRunA := hRunA0 () (by decide); obtain ⟨dAnsBits, hdAns8, ans₀, hAns₀⟩ := ctx.hDefaultG
  let dCh : Bytes × Bytes × Bytes := ([], [], []); let dOut : Bool := false
  let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
    (BitCodec.encode dCh) (BitCodec.encode dOut)
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ := hExec.cpa_exec ctx.hP ctx.hSpqr dAnsBits ⟨ans₀, hAns₀⟩
    ctx.hw hn ctx.hnMax ctx.hOK (p_length_lt_pow_of_bits p_A ctx.hDA (by omega)) hdAns8
    ⟨hRunA.1, hRunA.2.1, hRunA.2.2, ctx.hAdvBnd, ctx.hAdvOK⟩ hOK_cpa
  refine ⟨mkCpaNat P_lk R_cpa p_A n AuthTH (primQueryBudget S b),
    ⟨mkCpaNat_bounded w n nIO b.q_total (primQueryBudget S b) (by have := ctx.hw.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R_cpa p_A AuthTH, le_rfl⟩,
    ⟨mkCpaNat_support_choose P_lk R_cpa p_A n AuthTH (primQueryBudget S b),
      linkChooseWCpa P_lk R_cpa p_A n AuthTH, linkFindW P_lk R_cpa p_A dOut AuthTH,
      ⟨linkRegs R_cpa.r (r_A + 2), linkProg1 P_lk R_cpa p_A, linkProg2 P_lk R_cpa p_A,
       dCh, dOut, id, AuthTH, AuthTH, Sp, by unfold twoStageTimeH; omega,
       mkPrimLink2Params_desc_le_tight hCert ctx.hw ctx.hnMax le_rfl ctx.hOK ctx.hDA hBitsA
         ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩, ?_, fun _ _ _ => rfl⟩,
      by dsimp only [mkCpaNat, linkChooseWCpa]; rw [Functor.map_map, Functor.map_map],
      fun _ _ _ => rfl⟩, hAdvLe⟩
  rintro ⟨⟩ hx₁; have hH0 := hHalts () hx₁
  refine ⟨let ⟨c₀, hLoad, hRun⟩ := hH0
    ⟨c₀, hLoad, ramRunHaltsAt_mono_post (fun _ _ hp => ⟨let ⟨c, rem, hD, _⟩ := hp.1; ⟨c, rem, hD⟩, hp.2⟩)
      AuthTH c₀ hRun⟩, ?_⟩
  have hSupp := evalRAMPhase_supportAnsAt_of_halts hH0
  unfold eqOnAnsAt; dsimp only [mkCpaNat, linkChooseWCpa, linkChooseW, P_lk, mkPrimLink2Params, dCh]
  rw [Functor.map_map, Functor.map_map, simulateQ_map, simulateQ_map, map_eq_bind_pure_comp,
    map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
  obtain ⟨⟨c, rem, hDec, hChOK⟩, _⟩ := hSupp o ho; dsimp only [Function.comp, id_eq]
  rw [show decodeOrDefault (([] : Bytes), ([] : Bytes), ([] : Bytes)) o.1 = c by simp [decodeOrDefault, hDec],
    clampCpa_eq_self hChOK]

end AuthLinkers

end Computational.Proofs.WordRAM.Compile.PqMFTightLink
