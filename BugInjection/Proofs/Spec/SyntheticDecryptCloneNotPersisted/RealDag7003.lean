/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.CryptoEval
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003Kyber
public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003Data
import BugInjection.Proofs.Spec.Common.RealDagTermKit
import DY.Bytes.Basic
import Symbolic.Proofs.Swarm.CREF.Sem
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Certified 187-Node Real-Primitive DAG and `RealSafeMemo` for `DecryptCloneNotPersisted` (`RealDag7003.lean`)

Provides the depth-8 concrete byte table `realBytesTree` (`0..186`) evaluated under real SHA-256,
RFC 7748 X25519, AES-256-CBC, and Kyber-1024 on `setup7003`, certifies `realDagAllNodesOk` and
`realDagPairwiseNoCollide` via `decide +kernel`, and establishes `RealTermAt`, `RealSafeMemo`,
`not_memoCollisionOn_of_realSafeMemo`, `mkRealCommonNodes`, `mkRealM1Nodes`, and `RealSafeMemo` on
`pqSecrets7003`, `stA0Pure`, `stA1Pure`, and `stB1Pure`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003

open scoped DY.Libsignal.Composed
export Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003Data
  (realDagDepth realDagSize realBytesTree realBytesOf
   x25519PubBytesFast7003 x25519DhBytesFast7003
   x25519PubBytesFast7003_eq x25519DhBytesFast7003_eq
   realDagOpBytesOk realDagNodeOk realCheckAllDagNodes
   realDagAllNodesOk realDagPairwiseNoCollide)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState serializedIk)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain trMsgKeys computeMac kdfCk createChain zeroSalt spqrA2B spqrB2A trHonestWireMsg)
open DY.Libsignal.Refinement (x25519PublicKeySymbol x25519AgreementSymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost GhostAndSemMatchSetup VisEntry
   setupRandomsAt setupPublic secretBytes storedStates storedSecrets
   plaintextTerms prefixTerms principalTerms MemoCollisionOn
   clamp ofByteArray litOf spqrKeyBytes trWireBytes randTerm
   node opaqueNode spqrKeyNode
   concretizeLit concretizeConcat concretizeTrWire concretizeKemPk
   concretizeKemEncap concretizeKemSS
   concretizeSpqrInit concretizeSpqrSendState concretizeSpqrSendMsg
   concretizeSpqrRecvState concretizeSpqrChainKey concretizeAll
   gamma' gamma assumedInjective leBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_literalToBytes gamma'_randTerm_zero gamma_randTerm_nz gamma_concat)
open Symbolic.BugInjection.Proofs.Common.RealDagTermKit
  (DagAt gamma'_litOf_eq gamma'_plaintext_eq dagAt_litOf dagAt_rand dagAt_concat
   dagAt_dhPk_real dagAt_dh_dhPk_real dagAt_kdf_real dagAt_trunc8 dagAt_symEncPt_real
   dagAt_trWire dagAt_kemEncap_interp dagAt_kemSS_interp memoP_randTerm_zero memoP_plaintext
   opaque_kemPk opaque_spqrInit memoP_spqrSendState memoP_spqrRecvState opaque_spqrSendMsg
   opaque_spqrChainKey memoP_lit_of memoP_concat_of memoP_mem_bool_of memoP_mem_slowNat_of
   memoP_mem_slowString_of memoP_mem_uint32_small_of memoP_recvTailTerm_0_1_of
   memoP_recvTailTerm_1_2_of memoP_concatPrefixes_strict_of memoP_serialize_local_pqxdh_of
   memoP_trState_of_anchor notAnyAi_of_noAiSuffix notAnyAi_of_noStrictAiSuffix
   not_memoCollisionOn_of_dag3Way_split)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tKdf tSym tTr8 tKemEnc tKemSS tSSendSt tSSendM tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_lit_pack_eq ai_concat_eq ai_trWire_pack_eq)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt encSig)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (setup7003 pt1M1Bytes pt1M2Bytes pt3M2Bytes coins1Bytes addr1Bytes
   pqrBytes salt1Bytes pqMsg1Bytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (SemPinned2)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Defs
  (DagOp trWireEvOf trWireShapeVar dagShape dagPairwiseOkExcept dagPairwiseOkExcept_eq_of_ai
   IsPt7003Bytes IsU32SmallBytes literalToBytes_eq_tLit)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data hiding
  dagDepth dagSize bytesOf
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (isAliceWire_tTrW_dhPk_rnd gClean7003 o1Pure stA0Pure key0Pure pqMsg1Pure
   stA1Pure encMsg1Pure encSig1Pure dhsBPure cB'Pure stB1Pure
   norm_dhPk_eq cB'Pure_chainKey_eq stB1Pure_rk_eq stB1Pure_cks_eq stB1Pure_sid_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (pqSecrets7003)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberLits
  (compKyber7003Pk compKyber7003Pk_length compKyber7003Sk
   compKyber7003E0 compKyber7003Ct0 compKyber7003Ct0_length
   compKyber7003Ss0 compKyber7003Ss0_length)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003Kyber
  (kyberEncapsHybrid7003 kyberDecapsHybrid7003
   kyberEncapsHybrid7003_eq kyberDecapsHybrid7003_eq)

/-! ## 1. Depth-8 Real-Primitive Concrete Byte Table (`0..186`) -/

private theorem realDagNodeOk_of_id {id : Nat} (hid : id < realDagSize) :
    realDagNodeOk id = true :=
  List.all_eq_true.mp realDagAllNodesOk id (List.mem_range.mpr hid)

private theorem realDagOpBytesOk_of_id {id : Nat} (hid : id < realDagSize) :
    realDagOpBytesOk realBytesOf id (opOf id) (realBytesOf id) = true := by
  have h := realDagNodeOk_of_id hid
  unfold realDagNodeOk at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem realAi_not_pts {id : Nat} (hid : id < realDagSize) (hai : (opOf id).isAI = true) :
    realBytesOf id ≠ pt1M1Bytes ∧ realBytesOf id ≠ pt1M2Bytes ∧ realBytesOf id ≠ pt3M2Bytes := by
  have hok := realDagNodeOk_of_id hid
  unfold realDagNodeOk at hok
  simp only [Bool.and_eq_true, hai, Bool.not_true, Bool.false_or] at hok
  obtain ⟨_, ⟨h1, h2⟩, h3⟩ := hok
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

/-! ## 2. `RealSafeMemo`, `RealTermAt`, and `not_memoCollisionOn_of_realSafeMemo` -/

def realNotAnyAiNodeBytes (bs : HwBytes) : Bool :=
  (List.range realDagSize).all fun id => !(opOf id).isAI || !(bs == realBytesOf id)

def realNoAiSuffix (sfx : HwBytes) : Bool :=
  (List.range realDagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length ≤ (realBytesOf id).length) &&
        ((realBytesOf id).drop ((realBytesOf id).length - sfx.length) == sfx))

def realNoStrictAiSuffix (sfx : HwBytes) : Bool :=
  (List.range realDagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length < (realBytesOf id).length) &&
        ((realBytesOf id).drop ((realBytesOf id).length - sfx.length) == sfx))

theorem realNotAnyAiNodeBytes_ne {bs : HwBytes} (h : realNotAnyAiNodeBytes bs = true)
    {id : Nat} (hid : id < realDagSize) (hai : (opOf id).isAI = true) :
    bs ≠ realBytesOf id := by
  have hall := List.all_eq_true.mp h id (List.mem_range.mpr hid)
  simp only [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hall
  exact hall

theorem realNotAnyAiNodeBytes_of_noAiSuffix {sfx bs : HwBytes}
    (h : realNoAiSuffix sfx = true) (hsfx : sfx <:+ bs) :
    realNotAnyAiNodeBytes bs = true :=
  notAnyAi_of_noAiSuffix h hsfx

theorem realNotAnyAiNodeBytes_of_noStrictAiSuffix {sfx bs : HwBytes}
    (h : realNoStrictAiSuffix sfx = true) (hlt : sfx.length < bs.length) (hsfx : sfx <:+ bs) :
    realNotAnyAiNodeBytes bs = true :=
  notAnyAi_of_noStrictAiSuffix h hlt hsfx

def RealNonAiSafeBytes (bs : HwBytes) : Prop :=
  bs.length < 8 ∨
  (∃ id ∈ [ikAId, ikBId, spkBId, pqskBId], realBytesOf id <:+ bs) ∨
  (∃ u : HwBytes, IsU32SmallBytes u ∧
    ((realBytesOf ckInitId ++ (u ++ [1#8, 0#8])) <:+ bs ∨
     (realBytesOf stA1CksId ++ (u ++ [1#8, 1#8, 0#8])) <:+ bs))

def RealSafeEntry (pts : List DY.Bytes) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ IsPt7003Bytes x.2.2) ∨
  (assumedInjective x.1 = false ∧ realNotAnyAiNodeBytes x.2.2 = true ∧ RealNonAiSafeBytes x.2.2) ∨
  (∃ id < realDagSize, x.2.1 = shapeOf id ∧ x.2.2 = realBytesOf id ∧
    (assumedInjective x.1 = true → (opOf id).isAI = true))

def RealSafeMemo (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g t).memo, RealSafeEntry pts x

def RealTermAt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (t : DY.Bytes) (id : Nat) : Prop :=
  id < realDagSize ∧
  (gamma' interp S g t).bytes = realBytesOf id ∧
  (gamma' interp S g t).shape = shapeOf id ∧
  RealSafeMemo interp S g pts t

theorem realSafeMemo_of_termAt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {t : DY.Bytes} {id : Nat}
    (h : RealTermAt interp S g pts t id) : RealSafeMemo interp S g pts t :=
  h.2.2.2

theorem gamma_of_realTermAt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {t : DY.Bytes} {id : Nat}
    (h : RealTermAt interp S g pts t id) :
    gamma interp S g t = realBytesOf id :=
  h.2.1

theorem realTermAt_congr {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {t₁ t₂ : DY.Bytes} {id : Nat}
    (heq : t₁ = t₂) (h : RealTermAt interp S g pts t₂ id) :
    RealTermAt interp S g pts t₁ id :=
  heq ▸ h

private theorem realAi_ne_of_isPt7003 {id : Nat} (hid : id < realDagSize)
    (hai : (opOf id).isAI = true) {bs : HwBytes} (hpt : IsPt7003Bytes bs) :
    realBytesOf id ≠ bs := by
  have ⟨h1, h2, h3⟩ := realAi_not_pts hid hai
  rcases hpt with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem not_memoCollisionOn_of_realSafeMemo
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {pts newTerms : List DY.Bytes}
    (hpts : plaintextTerms vis = pts)
    (hsend : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms), RealSafeMemo interp S g pts t)
    (hsts : ∀ ls ∈ storedStates r tr, RealSafeMemo interp S g pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr, RealSafeMemo interp S g pts t)
    (hpt_safe : ∀ t ∈ pts, RealSafeMemo interp S g pts t)
    (hnew : ∀ t ∈ newTerms, RealSafeMemo interp S g pts t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms [] :=
  not_memoCollisionOn_of_dag3Way_split
    (NonAiP := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun {_} hid hai {_} hpt heq => realAi_ne_of_isPt7003 hid hai hpt heq.symm)
    (fun {_} hid hai {_} hni => realNotAnyAiNodeBytes_ne hni.1 hid hai)
    (fun _ hi _ hj hai hb => dagPairwiseOkExcept_eq_of_ai realDagPairwiseNoCollide
      hi (by unfold realDagSize at hi; omega) hj (by unfold realDagSize at hj; omega) hai hb)
    hpts hsend hsts hsec hpt_safe hnew

/-! ## 3. Seed-7003 Real Kyber-1024 Encaps/Decaps Identities & Per-Constructor `RealTermAt` -/

theorem interp_kyberEncaps_7003 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    interp kyberEncapsSymbol [compKyber7003Pk, compKyber7003E0] =
      some (compKyber7003Ct0 ++ compKyber7003Ss0) := by
  have he0_len : compKyber7003E0.length = 32 := by decide
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyber7003Pk, compKyber7003Pk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyber7003E0, he0_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [compKyber7003Pk, compKyber7003E0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  rw [← kyberEncapsHybrid7003_eq] at henc
  have hhyb : kyberEncapsHybrid7003 pkV eV =
      (⟨compKyber7003Ct0, compKyber7003Ct0_length⟩, ⟨compKyber7003Ss0, compKyber7003Ss0_length⟩) := by
    unfold kyberEncapsHybrid7003
    have h1 : (pkV.toList == compKyber7003Pk) = true := beq_self_eq_true _
    have h2 : (eV.toList == compKyber7003E0) = true := beq_self_eq_true _
    simp only [h1, h2, ↓reduceIte]
  rw [hhyb] at henc
  exact henc

theorem interp_kyberDecaps_7003 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    interp kyberDecapsSymbol [compKyber7003Sk, compKyber7003Ct0] =
      some compKyber7003Ss0 := by
  have hsk_len : compKyber7003Sk.length = 3168 := by decide
  let skV : List.Vector (BitVec 8) 3168 := ⟨compKyber7003Sk, hsk_len⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨compKyber7003Ct0, compKyber7003Ct0_length⟩
  have hdec := hReal.2.2.2.2.2.2 skV ctV
  change interp kyberDecapsSymbol [compKyber7003Sk, compKyber7003Ct0] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec
  rw [← kyberDecapsHybrid7003_eq] at hdec
  have hhyb : kyberDecapsHybrid7003 skV ctV =
      ⟨compKyber7003Ss0, compKyber7003Ss0_length⟩ := by
    unfold kyberDecapsHybrid7003
    have h1 : (skV.toList == compKyber7003Sk) = true := beq_self_eq_true _
    have h2 : (ctV.toList == compKyber7003Ct0) = true := beq_self_eq_true _
    simp only [h1, h2, ↓reduceIte]
    rfl
  rw [hhyb] at hdec
  exact hdec

section Unsealed
unseal DY.Bytes

private theorem mkSelf7 {pts : List DY.Bytes} {id : Nat} {t : DY.Bytes} (hid : id < realDagSize)
    (hai : assumedInjective t = true → (opOf id).isAI = true) :
    RealSafeEntry pts (t, shapeOf id, realBytesOf id) :=
  Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)

theorem gamma'_tLit_real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (bs : HwBytes) :
    gamma' interp S g (tLit bs) =
      { bytes := bs, shape := tLit bs, memo := [(tLit bs, tLit bs, bs)] } :=
  gamma'_litOf_eq interp S g bs

theorem realSafeMemo_randTerm_zero {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (ts : Nat) : RealSafeMemo interp S g pts (tRnd ts 0) :=
  memoP_randTerm_zero ts

theorem gamma'_plaintext_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {pt : HwBytes} (hg : g.σ ts 32 = pt) :
    gamma' interp S g (tRnd ts 32) =
      { bytes := pt, shape := tRnd ts 32, memo := [(tRnd ts 32, tRnd ts 32, pt)] } :=
  gamma'_plaintext_eq hg

theorem realSafeMemo_plaintext {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {ts : Nat} {pt : HwBytes}
    (hmem : tRnd ts 32 ∈ pts) (hpt : IsPt7003Bytes pt) (hg : g.σ ts 32 = pt) :
    RealSafeMemo interp S g pts (tRnd ts 32) :=
  memoP_plaintext hg (Or.inl ⟨hmem, hpt⟩)

theorem realTermAt_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < realDagSize := by decide) :
    RealTermAt interp S g pts (tLit bs) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok; simp only [realDagOpBytesOk, beq_iff_eq] at hok
  exact ⟨hid, dagAt_litOf hok (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop]); rfl)
    (mkSelf7 hid fun h => by cases h.symm.trans (ai_lit_pack_eq _))⟩

theorem realTermAt_litByteArray {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {id : Nat} {ba : ByteArray} {bs : HwBytes}
    (hba : ofByteArray ba = bs)
    (hop : opOf id = .lit bs := by decide) (hid : id < realDagSize := by decide) :
    RealTermAt interp S g pts (DY.Literal.literalToBytes ba) id := by
  rw [literalToBytes_eq_tLit, hba]; exact realTermAt_lit hop hid

theorem realTermAt_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id ts sz : Nat}
    (hop : opOf id = .rand ts sz := by decide) (hid : id < realDagSize := by decide)
    (hg : g.σ ts sz = realBytesOf id) :
    RealTermAt interp S g pts (tRnd ts sz) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok; simp only [realDagOpBytesOk, decide_eq_true_eq] at hok
  exact ⟨hid, dagAt_rand (Nat.ne_of_gt hok) hg (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop]); rfl)
    (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

theorem realTermAt_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id l r : Nat} {tl tr : DY.Bytes}
    (hop : opOf id = .concat l r := by decide) (hid : id < realDagSize := by decide)
    (hl : RealTermAt interp S g pts tl l) (hr : RealTermAt interp S g pts tr r) :
    RealTermAt interp S g pts (tCat tl tr) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hid, dagAt_concat hl.2 hr.2 hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1, hok.1.2]); rfl)
    (mkSelf7 hid fun h => by rw [ai_concat_eq] at h; cases h)⟩

theorem realTermAt_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id sk : Nat} {tsk : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .dhPk sk := by decide) (hid : id < realDagSize := by decide)
    (hsk : RealTermAt interp S g pts tsk sk) :
    RealTermAt interp S g pts (tDhPk tsk) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq] at hok
  rw [x25519PubBytesFast7003_eq] at hok
  exact ⟨hid, dagAt_dhPk_real hReal hsk.2 hok.1.2 hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1]); rfl)
    (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

theorem realShapeOf_rand {id ts sz : Nat} (hop : opOf id = .rand ts sz := by decide) :
    tRnd ts sz = shapeOf id := by
  unfold shapeOf; rw [dagShape]; simp [hop]

theorem realTermAt_dh_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id pk1 sk1 pk2 sk2 : Nat} {tsk1 tsk2 : DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hop : opOf id = .dh pk1 sk2 := by decide) (hid : id < realDagSize := by decide)
    (hop_pk1 : opOf pk1 = .dhPk sk1 := by decide)
    (hop_pk2 : opOf pk2 = .dhPk sk2 := by decide)
    (hsh1 : tsk1 = shapeOf sk1 := by rfl) (hsh2 : tsk2 = shapeOf sk2 := by rfl)
    (hsk1 : RealTermAt interp S g pts tsk1 sk1)
    (hpk1 : RealTermAt interp S g pts (dhPk tsk1) pk1)
    (hsk2 : RealTermAt interp S g pts tsk2 sk2)
    (hpk2 : RealTermAt interp S g pts (dhPk tsk2) pk2) :
    RealTermAt interp S g pts (DY.DiffieHellman.dh (dhPk tsk1) tsk2) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hpk1_lt, hsk2_lt⟩, _⟩, hsk2_len⟩, hb_eq⟩ := hok
  rw [x25519DhBytesFast7003_eq] at hb_eq
  have hok1 := realDagOpBytesOk_of_id hpk1.1; rw [hop_pk1] at hok1
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq] at hok1
  obtain ⟨⟨_, hsk1_len⟩, hpk1_bs⟩ := hok1; rw [x25519PubBytesFast7003_eq] at hpk1_bs
  have hok2 := realDagOpBytesOk_of_id hpk2.1; rw [hop_pk2] at hok2
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq] at hok2
  obtain ⟨_, hpk2_bs⟩ := hok2; rw [x25519PubBytesFast7003_eq] at hpk2_bs
  have hs1' : DagAt interp S g (RealSafeEntry pts) (realBytesOf sk1) tsk1 tsk1 :=
    ⟨hsk1.2.1, hsk1.2.2.1.trans hsh1.symm, hsk1.2.2.2⟩
  have hs2' : DagAt interp S g (RealSafeEntry pts) (realBytesOf sk2) tsk2 tsk2 :=
    ⟨hsk2.2.1, hsk2.2.2.1.trans hsh2.symm, hsk2.2.2.2⟩
  have hp1' : DagAt interp S g (RealSafeEntry pts) (realBytesOf pk1) (dhPk tsk1) (dhPk tsk1) :=
    ⟨hpk1.2.1, (dagAt_dhPk_real (P := fun _ => True) hReal
      ⟨hsk1.2.1, hsk1.2.2.1.trans hsh1.symm, fun _ _ => trivial⟩ hsk1_len rfl rfl trivial).2.1, hpk1.2.2.2⟩
  have hp2' : DagAt interp S g (RealSafeEntry pts) (realBytesOf pk2) (dhPk tsk2) (dhPk tsk2) :=
    ⟨hpk2.2.1, (dagAt_dhPk_real (P := fun _ => True) hReal
      ⟨hsk2.2.1, hsk2.2.2.1.trans hsh2.symm, fun _ _ => trivial⟩ hsk2_len rfl rfl trivial).2.1, hpk2.2.2.2⟩
  have hsh_id : DY.DiffieHellman.dh (dhPk tsk1) tsk2 = shapeOf id := by
    have hraw : shapeOf id = DY.DiffieHellman.dh (shapeOf pk1) (shapeOf sk2) := by
      unfold shapeOf; rw [dagShape]; simp [hop, hpk1_lt, hsk2_lt]
    rw [hraw, hpk1.2.2.1.symm.trans hp1'.2.1, ← hsh2]
  exact ⟨hid, dagAt_dh_dhPk_real hc hReal hsk1_len hsk2_len hpk1_bs hpk2_bs hb_eq
    hs1' hp1' hs2' hp2' hsh_id (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

theorem realTermAt_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id salt ikm : Nat} {tsalt tikm : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kdf salt ikm := by decide) (hid : id < realDagSize := by decide)
    (hsalt : RealTermAt interp S g pts tsalt salt) (hikm : RealTermAt interp S g pts tikm ikm) :
    RealTermAt interp S g pts (tKdf tsalt tikm) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hid, dagAt_kdf_real hReal hsalt.2 hikm.2 hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1, hok.1.2]); rfl)
    (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

theorem realTermAt_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id inp : Nat} {tinp : DY.Bytes}
    (hop : opOf id = .trunc8 inp := by decide) (hid : id < realDagSize := by decide)
    (hinp : RealTermAt interp S g pts tinp inp) :
    RealTermAt interp S g pts (tTr8 tinp) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hid, dagAt_trunc8 hinp.2 hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1]); rfl)
    (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

theorem realTermAt_symEncPt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id key iv ts : Nat} {pt : HwBytes} {tkey tiv : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .symEncPt key iv ts pt := by decide) (hid : id < realDagSize := by decide)
    (hkey : RealTermAt interp S g pts tkey key) (hiv : RealTermAt interp S g pts tiv iv)
    (hpt_mem : tRnd ts 32 ∈ pts) (hpt_bs : IsPt7003Bytes pt) (hg_pt : g.σ ts 32 = pt) :
    RealTermAt interp S g pts (tSym tkey tiv (tRnd ts 32)) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq] at hok
  exact ⟨hid, dagAt_symEncPt_real hReal hkey.2 hiv.2 hok.1.1.2 hok.1.2 hg_pt
    (realSafeMemo_plaintext hpt_mem hpt_bs hg_pt) hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1.1.1, hok.1.1.1.2]); rfl)
    (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

theorem realTermAt_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id : Nat} {ver : UInt8} {rk : Nat} {cnt prev : UInt32}
    {ct pq : Nat} {addr : HwBytes} {useEv4Var : Bool} {trk tct tpq : DY.Bytes}
    (hop : opOf id = .trWire ver rk cnt prev ct pq addr useEv4Var := by decide)
    (hid : id < realDagSize := by decide)
    (hrk : RealTermAt interp S g pts trk rk) (hct : RealTermAt interp S g pts tct ct)
    (hpq : RealTermAt interp S g pts tpq pq)
    (haddr : g.addr (tTrW ver trk cnt prev tct tpq (trWireEvOf useEv4Var)) = addr) :
    RealTermAt interp S g pts (tTrW ver trk cnt prev tct tpq (trWireEvOf useEv4Var)) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hid, dagAt_trWire hrk.2 hct.2 hpq.2 haddr hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1.1, hok.1.1.2, hok.1.2]); rfl)
    (mkSelf7 hid fun h => by cases h.symm.trans (ai_trWire_pack_eq _))⟩

theorem realTermAt_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kemEncap pk ent := by decide) (hid : id < realDagSize := by decide)
    (hpk : RealTermAt interp S g pts tpk pk) (hent : RealTermAt interp S g pts tent ent) :
    RealTermAt interp S g pts (tKemEnc tpk tent) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hb_eq⟩ := hok
  exact ⟨hid, dagAt_kemEncap_interp hpk.2 hent.2 (by rw [hent_eq]; decide)
    (by rw [hpk_eq, hent_eq, interp_kyberEncaps_7003 hReal, Option.getD_some,
          List.take_left' compKyber7003Ct0_length, hb_eq])
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]); rfl)
    (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

theorem realTermAt_kemSS {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kemSS pk ent := by decide) (hid : id < realDagSize := by decide)
    (hpk : RealTermAt interp S g pts tpk pk) (hent : RealTermAt interp S g pts tent ent) :
    RealTermAt interp S g pts (tKemSS tpk tent) id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok
  simp only [realDagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hb_eq⟩ := hok
  exact ⟨hid, dagAt_kemSS_interp hpk.2 hent.2 (by rw [hent_eq]; decide)
    (by rw [hpk_eq, hent_eq, interp_kyberEncaps_7003 hReal, Option.getD_some,
          List.drop_left' compKyber7003Ct0_length, hb_eq])
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]); rfl)
    (mkSelf7 hid fun _ => by rw [hop]; rfl)⟩

/-! ## 4. Opaque-Node and `Comparse` Serialization `RealSafeMemo` Wrappers -/

theorem realTermAt_of_opaque_pinned {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {t : DY.Bytes} {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < realDagSize := by decide)
    (hsh_lit : (gamma' interp S g t).shape = tLit (gamma interp S g t))
    (hgam : gamma interp S g t = realBytesOf id)
    (hmemo : RealSafeMemo interp S g pts t) :
    RealTermAt interp S g pts t id := by
  have hok := realDagOpBytesOk_of_id hid; rw [hop] at hok; simp only [realDagOpBytesOk, beq_iff_eq] at hok
  exact ⟨hid, hgam, by rw [hsh_lit, hgam, ← hok]; unfold shapeOf; rw [dagShape]; simp [hop], hmemo⟩

theorem realOpaque_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sk : DY.Bytes} (hsk : RealSafeMemo interp S g pts sk) :
    (gamma' interp S g (DY.PQKem.kemPk sk)).shape =
      tLit (gamma interp S g (DY.PQKem.kemPk sk)) ∧
    RealSafeMemo interp S g pts (DY.PQKem.kemPk sk) ∧
    gamma interp S g (DY.PQKem.kemPk sk) = S.kemPk (gamma interp S g sk) :=
  opaque_kemPk hsk

theorem realSafeMemo_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {a p : DY.Bytes}
    (ha : RealSafeMemo interp S g pts a) (hp : RealSafeMemo interp S g pts p) :
    RealSafeMemo interp S g pts (DY.Spqr.spqrInit a p) ∧
    gamma interp S g (DY.Spqr.spqrInit a p) = S.init (gamma interp S g a) (gamma interp S g p) :=
  opaque_spqrInit ha hp

theorem realSafeMemo_spqrSendState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {st c : DY.Bytes}
    (hst : RealSafeMemo interp S g pts st) (hc : RealSafeMemo interp S g pts c) :
    RealSafeMemo interp S g pts (tSSendSt st c) :=
  memoP_spqrSendState hst hc

theorem realSafeMemo_spqrRecvState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {st m : DY.Bytes}
    (hst : RealSafeMemo interp S g pts st) (hm : RealSafeMemo interp S g pts m) :
    RealSafeMemo interp S g pts (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) :=
  memoP_spqrRecvState hst hm

theorem realOpaque_spqrSendMsg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {st c : DY.Bytes}
    (hst : RealSafeMemo interp S g pts st) (hc : RealSafeMemo interp S g pts c) :
    (gamma' interp S g (tSSendM st c)).shape =
      tLit (gamma interp S g (tSSendM st c)) ∧
    RealSafeMemo interp S g pts (tSSendM st c) ∧
    gamma interp S g (tSSendM st c) = S.sendMsg (gamma interp S g st) (gamma interp S g c) :=
  opaque_spqrSendMsg hst hc

theorem realOpaque_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {a p idx : DY.Bytes}
    (ha : RealSafeMemo interp S g pts a) (hp : RealSafeMemo interp S g pts p)
    (hidx : RealSafeMemo interp S g pts idx) :
    (gamma' interp S g (DY.Spqr.spqrChainKey a p idx)).shape =
      tLit (gamma interp S g (DY.Spqr.spqrChainKey a p idx)) ∧
    RealSafeMemo interp S g pts (DY.Spqr.spqrChainKey a p idx) ∧
    gamma interp S g (DY.Spqr.spqrChainKey a p idx) =
      spqrKeyBytes (S.chainKey (gamma interp S g a) (gamma interp S g p) (gamma interp S g idx)) :=
  let h := opaque_spqrChainKey ha hp hidx; ⟨h.1, h.2.1, h.2.2.1⟩

theorem gamma_literalToBytes_eq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (ba : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes ba) = ofByteArray ba := by
  unfold gamma; rw [gamma'_literalToBytes]; rfl

theorem realSafeMemo_lit_nonAI {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {ba : ByteArray}
    (hno : realNotAnyAiNodeBytes (ofByteArray ba) = true)
    (hnb : RealNonAiSafeBytes (ofByteArray ba)) :
    RealSafeMemo interp S g pts (DY.Literal.literalToBytes ba) :=
  memoP_lit_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)) ⟨hno, hnb⟩

theorem gamma_tCat_eq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (tl tr : DY.Bytes) :
    gamma interp S g (tCat tl tr) = gamma interp S g tl ++ gamma interp S g tr :=
  gamma_concat interp S g tl tr

theorem realSafeMemo_concat_nonAI {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {tl tr : DY.Bytes}
    (hl : RealSafeMemo interp S g pts tl) (hr : RealSafeMemo interp S g pts tr)
    (hno : realNotAnyAiNodeBytes (gamma interp S g tl ++ gamma interp S g tr) = true)
    (hnb : RealNonAiSafeBytes (gamma interp S g tl ++ gamma interp S g tr)) :
    RealSafeMemo interp S g pts (tCat tl tr) :=
  memoP_concat_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)) hl hr ⟨hno, hnb⟩

theorem realSafeMemo_bytesLike_empty {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} :
    RealSafeMemo interp S g pts (_root_.Comparse.BytesLike.empty : DY.Bytes) ∧
    gamma interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
  change RealSafeMemo interp S g pts (DY.Literal.literalToBytes .empty) ∧
    gamma interp S g (DY.Literal.literalToBytes .empty) = []
  have hempty : ofByteArray .empty = [] := rfl
  exact ⟨realSafeMemo_lit_nonAI (by rw [hempty]; decide +kernel) (Or.inl (by rw [hempty]; decide)),
    by rw [gamma_literalToBytes_eq, hempty]⟩

theorem realSafeMemo_mem_bool {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    RealSafeMemo interp S g pts p ∧
    gamma interp S g p = (if b then [1#8] else [0#8]) ∧
    0 < (gamma interp S g p).length :=
  memoP_mem_bool_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩ b hp

theorem realSafeMemo_mem_slowNat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      RealSafeMemo interp S g pts p ∧ 0 < (gamma interp S g p).length :=
  memoP_mem_slowNat_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩

theorem realSafeMemo_mem_slowString {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {str : String}
    (hno : realNotAnyAiNodeBytes (ofByteArray str.toUTF8) = true)
    (hne : 0 < (ofByteArray str.toUTF8).length)
    (hlt8 : (ofByteArray str.toUTF8).length < 8)
    {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize str) :
    RealSafeMemo interp S g pts p ∧ 0 < (gamma interp S g p).length :=
  memoP_mem_slowString_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩
    ⟨hno, Or.inl hlt8⟩ hne hp

theorem realSafeMemo_mem_uint32_small {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {x : UInt32} (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    RealSafeMemo interp S g pts p ∧ ∃ u : HwBytes, IsU32SmallBytes u ∧ gamma interp S g p = u :=
  memoP_mem_uint32_small_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, Or.inl (by decide)⟩) hx hp

theorem realSafeMemo_recvTailTerm_0_1 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (rk ck : DY.Bytes) :
    let c : RecvChain := { ratchetKey := rk, chainKey := ck, index := 0, rIdx := 1 }
    RealSafeMemo interp S g pts (recvTailTerm c) ∧
    ∃ u : HwBytes, IsU32SmallBytes u ∧
      gamma interp S g (recvTailTerm c) = u ++ [1#8, 0#8] :=
  memoP_recvTailTerm_0_1_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, Or.inl (by decide)⟩)
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, Or.inl (by decide)⟩) rk ck

theorem realSafeMemo_recvTailTerm_1_2 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (rk ck : DY.Bytes) :
    let c : RecvChain := { ratchetKey := rk, chainKey := ck, index := 1, rIdx := 2 }
    RealSafeMemo interp S g pts (recvTailTerm c) ∧
    ∃ u : HwBytes, IsU32SmallBytes u ∧
      gamma interp S g (recvTailTerm c) = u ++ [1#8, 1#8, 0#8] :=
  memoP_recvTailTerm_1_2_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩
    ⟨by decide +kernel, Or.inl (by decide)⟩
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, Or.inl (by decide)⟩)
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, Or.inl (by decide)⟩) rk ck

theorem realSafeMemo_concatPrefixes_strict {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ p ∈ ps, RealSafeMemo interp S g pts p ∧ 0 < (gamma interp S g p).length)
    (hs : RealSafeMemo interp S g pts s)
    (hstrict : realNoStrictAiSuffix (gamma interp S g s) = true)
    (hsfx_safe : ∀ bs, gamma interp S g s <:+ bs → RealNonAiSafeBytes bs) :
    RealSafeMemo interp S g pts (_root_.Comparse.concatPrefixes ps s) ∧
    gamma interp S g s <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s) :=
  memoP_concatPrefixes_strict_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)) ps hps hs
    (fun _ hlt hsuf => ⟨realNotAnyAiNodeBytes_of_noStrictAiSuffix hstrict hlt hsuf, hsfx_safe _ hsuf⟩)

theorem realSafeMemo_serialize_local_pqxdh {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : realNotAnyAiNodeBytes (ofByteArray ls.participant.toUTF8) = true)
    (hpne : 0 < (ofByteArray ls.participant.toUTF8).length)
    (hplt8 : (ofByteArray ls.participant.toUTF8).length < 8)
    (hsk : RealSafeMemo interp S g pts ls.state.sk)
    (hstrict : realNoStrictAiSuffix (gamma interp S g ls.state.sk) = true)
    (hsfx_safe : ∀ bs, gamma interp S g ls.state.sk <:+ bs → RealNonAiSafeBytes bs) :
    RealSafeMemo interp S g pts (DY.Comparse.serialize ls) :=
  memoP_serialize_local_pqxdh_of (Q := fun bs => realNotAnyAiNodeBytes bs = true ∧ RealNonAiSafeBytes bs)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    ⟨by decide +kernel, Or.inl (by decide)⟩ ⟨by decide +kernel, Or.inl (by decide)⟩
    ls ⟨hpart, Or.inl hplt8⟩ hpne hsk
    (fun _ hlt hsuf => ⟨realNotAnyAiNodeBytes_of_noStrictAiSuffix hstrict hlt hsuf, hsfx_safe _ hsuf⟩)

theorem realSafeMemo_trState_of_noAiSuffix {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {ls : DY.PersistentLocalState.LocalState TRState}
    (hanc : realNoAiSuffix (gamma interp S g (stateAnchorPair ls).1 ++
                            gamma interp S g (stateAnchorPair ls).2) = true)
    (hanc_safe : ∀ bs, (gamma interp S g (stateAnchorPair ls).1 ++
                        gamma interp S g (stateAnchorPair ls).2) <:+ bs → RealNonAiSafeBytes bs)
    (hroots : ∀ p ∈ trStateProxyRoots ls, RealSafeMemo interp S g pts p) :
    RealSafeMemo interp S g pts (DY.Comparse.serialize ls) :=
  memoP_trState_of_anchor
    (fun _ hinj hsfx => Or.inr (Or.inl ⟨hinj, realNotAnyAiNodeBytes_of_noAiSuffix hanc hsfx, hanc_safe _ hsfx⟩))
    hroots

end Unsealed

/-! ## 5. Bundled Real M1 Nodes, Setup Match, and Stored State/Secret `RealSafeMemo` -/

theorem realTa_trMsgKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {tsalt tseed : DY.Bytes} {salt seed prk ck wi2 mk wi3 iv : Nat}
    (hReal : RealPrimsMatch interp)
    (hsalt : RealTermAt interp S g pts tsalt salt) (hseed : RealTermAt interp S g pts tseed seed)
    (hw1 : RealTermAt interp S g pts (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
      (DY.Libsignal.TripleRatchet.litByte 1)) wmkInfo1Id)
    (hw2 : RealTermAt interp S g pts (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
      (DY.Libsignal.TripleRatchet.litByte 2)) wmkInfo2Id)
    (hw3 : RealTermAt interp S g pts (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
      (DY.Libsignal.TripleRatchet.litByte 3)) wmkInfo3Id)
    (h1 : opOf prk = .kdf salt seed := by decide) (hp1 : prk < realDagSize := by decide)
    (h2 : opOf ck = .kdf prk wmkInfo1Id := by decide) (hp2 : ck < realDagSize := by decide)
    (h3 : opOf wi2 = .concat ck wmkInfo2Id := by decide) (hp3 : wi2 < realDagSize := by decide)
    (h4 : opOf mk = .kdf prk wi2 := by decide) (hp4 : mk < realDagSize := by decide)
    (h5 : opOf wi3 = .concat mk wmkInfo3Id := by decide) (hp5 : wi3 < realDagSize := by decide)
    (h6 : opOf iv = .kdf prk wi3 := by decide) (hp6 : iv < realDagSize := by decide) :
    RealTermAt interp S g pts (trMsgKeys tsalt tseed).cipherKey ck ∧
    RealTermAt interp S g pts (trMsgKeys tsalt tseed).macKey mk ∧
    RealTermAt interp S g pts (trMsgKeys tsalt tseed).iv iv := by
  have hprk : RealTermAt interp S g pts (DY.Libsignal.TripleRatchet.hmac tsalt tseed) prk :=
    realTermAt_kdf hReal h1 hp1 hsalt hseed
  have hck := realTermAt_kdf hReal h2 hp2 hprk hw1
  have hwi2 := realTermAt_concat h3 hp3 hck hw2
  have hmk := realTermAt_kdf hReal h4 hp4 hprk hwi2
  have hwi3 := realTermAt_concat h5 hp5 hmk hw3
  have hiv := realTermAt_kdf hReal h6 hp6 hprk hwi3
  exact ⟨hck, hmk, hiv⟩

theorem realTa_macFromMi {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {tmk tsik trik tw : DY.Bytes} {mk mi fm mac : Nat}
    (hReal : RealPrimsMatch interp)
    (hmk : RealTermAt interp S g pts tmk mk)
    (hmi : RealTermAt interp S g pts (tCat tsik (tCat trik tw)) mi)
    (h1 : opOf fm = .kdf mk mi := by decide) (hp1 : fm < realDagSize := by decide)
    (h2 : opOf mac = .trunc8 fm := by decide) (hp2 : mac < realDagSize := by decide) :
    RealTermAt interp S g pts (computeMac tmk tsik trik tw) mac :=
  realTermAt_trunc8 h2 hp2 (realTermAt_kdf hReal h1 hp1 hmk hmi)

theorem realTa_createChain {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {trk tsk1 tsk2 : DY.Bytes}
    {rk pk1 sk1 pk2 sk2 dhId prk rkOut wi2 ckOut : Nat}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hrk : RealTermAt interp S g pts trk rk)
    (hsk1 : RealTermAt interp S g pts tsk1 sk1) (hpk1 : RealTermAt interp S g pts (dhPk tsk1) pk1)
    (hsk2 : RealTermAt interp S g pts tsk2 sk2) (hpk2 : RealTermAt interp S g pts (dhPk tsk2) pk2)
    (hwr1 : RealTermAt interp S g pts (tCat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
      (DY.Libsignal.TripleRatchet.litByte 1)) wrInfo1Id)
    (hwr2 : RealTermAt interp S g pts (tCat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
      (DY.Libsignal.TripleRatchet.litByte 2)) wrInfo2Id)
    (hsh1 : tsk1 = shapeOf sk1 := by rfl) (hsh2 : tsk2 = shapeOf sk2 := by rfl)
    (hdh : opOf dhId = .dh pk1 sk2 := by decide) (hpd : dhId < realDagSize := by decide)
    (hop_pk1 : opOf pk1 = .dhPk sk1 := by decide) (hop_pk2 : opOf pk2 = .dhPk sk2 := by decide)
    (h1 : opOf prk = .kdf rk dhId := by decide) (hp1 : prk < realDagSize := by decide)
    (h2 : opOf rkOut = .kdf prk wrInfo1Id := by decide) (hp2 : rkOut < realDagSize := by decide)
    (h3 : opOf wi2 = .concat rkOut wrInfo2Id := by decide) (hp3 : wi2 < realDagSize := by decide)
    (h4 : opOf ckOut = .kdf prk wi2 := by decide) (hp4 : ckOut < realDagSize := by decide) :
    RealTermAt interp S g pts (createChain trk (dhPk tsk1) tsk2).1 rkOut ∧
    RealTermAt interp S g pts (createChain trk (dhPk tsk1) tsk2).2 ckOut := by
  have hd := realTermAt_dh_dhPk hc hReal hdh hpd hop_pk1 hop_pk2 hsh1 hsh2 hsk1 hpk1 hsk2 hpk2
  have hprk := realTermAt_kdf hReal h1 hp1 hrk hd
  have hrkO := realTermAt_kdf hReal h2 hp2 hprk hwr1
  have hwi2 := realTermAt_concat h3 hp3 hrkO hwr2
  have hckO := realTermAt_kdf hReal h4 hp4 hprk hwi2
  unfold createChain DY.X25519.agree
  rw [norm_dhPk_eq]
  exact ⟨hrkO, hckO⟩

private def realCoin1NodeValid (cl : Nat) : Bool :=
  let id := coin1NodeId cl
  decide (id < realDagSize) &&
    (opOf id == .rand 32 cl) && (realBytesOf id == coins1Bytes.take cl)

private theorem all_realCoin1NodesValid :
    ((List.range' 1 64).all realCoin1NodeValid) = true := by decide +kernel

theorem realCoins32_safe_and_gamma {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {cl₁ : Nat} (hcl : cl₁ ≤ 64) :
    RealSafeMemo interp S (gClean7003 false cl₁ 0) pts (tRnd 32 cl₁) ∧
    gamma interp S (gClean7003 false cl₁ 0) (tRnd 32 cl₁) = coins1Bytes.take cl₁ := by
  by_cases hz : cl₁ = 0
  · subst hz
    refine ⟨realSafeMemo_randTerm_zero 32, ?_⟩
    change (gamma' interp S _ (randTerm 32 0)).bytes = []
    rw [gamma'_randTerm_zero]
  · have hpos : 0 < cl₁ := Nat.pos_of_ne_zero hz
    have hmem : cl₁ ∈ List.range' 1 64 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hv := List.all_eq_true.mp all_realCoin1NodesValid cl₁ hmem
    unfold realCoin1NodeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨hid, hop⟩, hb⟩ := hv
    have hg : (gClean7003 false cl₁ 0).σ 32 cl₁ = realBytesOf (coin1NodeId cl₁) := by
      unfold gClean7003; simp [hpos, hcl, hb]
    have hta := realTermAt_rand (interp := interp) (S := S) (pts := pts) hop hid hg
    exact ⟨realSafeMemo_of_termAt hta, (gamma_of_realTermAt hta).trans hb⟩

structure RealCommonNodes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (pts : List DY.Bytes) (cl₁ : Nat) : Prop where
  b01 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (DY.Libsignal.TripleRatchet.litByte 1) b01Id
  b02 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (DY.Libsignal.TripleRatchet.litByte 2) b02Id
  zero32 : RealTermAt interp S (gClean7003 false cl₁ 0) pts zeroSalt zero32Id
  wmkInfo1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
      (DY.Libsignal.TripleRatchet.litByte 1)) wmkInfo1Id
  wmkInfo2 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
      (DY.Libsignal.TripleRatchet.litByte 2)) wmkInfo2Id
  wmkInfo3 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
      (DY.Libsignal.TripleRatchet.litByte 3)) wmkInfo3Id
  wrInfo1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (tCat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
      (DY.Libsignal.TripleRatchet.litByte 1)) wrInfo1Id
  wrInfo2 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (tCat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
      (DY.Libsignal.TripleRatchet.litByte 2)) wrInfo2Id
  ikA : RealTermAt interp S (gClean7003 false cl₁ 0) pts (tRnd 0 32) ikAId
  ikB : RealTermAt interp S (gClean7003 false cl₁ 0) pts (tRnd 5 32) ikBId
  spkB : RealTermAt interp S (gClean7003 false cl₁ 0) pts (tRnd 10 32) spkBId
  pqskB : RealTermAt interp S (gClean7003 false cl₁ 0) pts (tRnd 16 64) pqskBId
  pk0 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (dhPk (tRnd 0 32)) pk0Id
  pk1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (dhPk (tRnd 5 32)) pk1Id
  pk2 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (dhPk (tRnd 10 32)) pk2Id
  ik0s : RealTermAt interp S (gClean7003 false cl₁ 0) pts (serializedIk (dhPk (tRnd 0 32))) ik0sId
  ik1s : RealTermAt interp S (gClean7003 false cl₁ 0) pts (serializedIk (dhPk (tRnd 5 32))) ik1sId
  pqpk : RealTermAt interp S (gClean7003 false cl₁ 0) pts (DY.PQKem.kemPk (tRnd 16 64)) pqpkId
  r22 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (tRnd 22 32) r22Id
  r23 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (tRnd 23 32) r23Id
  dhsA : RealTermAt interp S (gClean7003 false cl₁ 0) pts (tRnd 24 32) dhsAId
  ek : RealTermAt interp S (gClean7003 false cl₁ 0) pts o1Pure.ek ekId
  pk4 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (dhPk (tRnd 24 32)) pk4Id
  ctKem : RealTermAt interp S (gClean7003 false cl₁ 0) pts o1Pure.ct ctKemId
  rkInit : RealTermAt interp S (gClean7003 false cl₁ 0) pts o1Pure.keys.rk rkInitId
  ckInit : RealTermAt interp S (gClean7003 false cl₁ 0) pts o1Pure.keys.ck ckInitId
  pqrInit : RealTermAt interp S (gClean7003 false cl₁ 0) pts o1Pure.keys.pqr pqrInitId
  sid : RealTermAt interp S (gClean7003 false cl₁ 0) pts stA0Pure.sid sidId
  stA0Rk : RealTermAt interp S (gClean7003 false cl₁ 0) pts stA0Pure.rk stA0RkId
  stA0Cks : RealTermAt interp S (gClean7003 false cl₁ 0) pts stA0Pure.cks stA0CksId
  spqrA0_safe : RealSafeMemo interp S (gClean7003 false cl₁ 0) pts stA0Pure.spqr
  pqKey1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts key0Pure pqKey1Id
  pqMsg1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (pqMsg1Pure cl₁) pqMsg1Id
  seedA0 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (kdfCk stA0Pure.cks).2 seedA0Id
  stA1Cks : RealTermAt interp S (gClean7003 false cl₁ 0) pts (stA1Pure cl₁).cks stA1CksId
  spqrA1_safe : RealSafeMemo interp S (gClean7003 false cl₁ 0) pts (stA1Pure cl₁).spqr
  a0Ckey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey a0CkeyId
  a0Mkey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey a0MkeyId
  a0Iv : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv a0IvId
  zA0Ckey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).cipherKey zA0CkeyId
  zA0Mkey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey zA0MkeyId
  zA0Iv : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).iv zA0IvId
  dhsB : RealTermAt interp S (gClean7003 false cl₁ 0) pts dhsBPure dhsBId
  pk5 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (dhPk dhsBPure) pk5Id
  stB1Rk : RealTermAt interp S (gClean7003 false cl₁ 0) pts (stB1Pure cl₁).rk stB1RkId
  stB1Cks : RealTermAt interp S (gClean7003 false cl₁ 0) pts (stB1Pure cl₁).cks stB1CksId
  spqrB1_safe : RealSafeMemo interp S (gClean7003 false cl₁ 0) pts (stB1Pure cl₁).spqr

private theorem gClean_sigma_eq {cl₁ ts sz id : Nat}
    (h1 : (gClean7003 false cl₁ 0).σ ts sz =
      Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.bytesOf id := by rfl)
    (h2 : Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.bytesOf id =
      realBytesOf id := by decide) :
    (gClean7003 false cl₁ 0).σ ts sz = realBytesOf id :=
  h1.trans h2

theorem mkRealCommonNodes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {cl₁ : Nat}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId)
    (hsem2 : SemPinned2 S cl₁) :
    RealCommonNodes interp S pts cl₁ := by
  let g := gClean7003 false cl₁ 0
  have hb00 : RealTermAt interp S g pts spqrA2B b00Id :=
    realTermAt_litByteArray (bs := realBytesOf b00Id) (by decide)
  have hb01s : RealTermAt interp S g pts spqrB2A b01Id :=
    realTermAt_litByteArray (bs := realBytesOf b01Id) (by decide)
  have hb01 : RealTermAt interp S g pts (DY.Libsignal.TripleRatchet.litByte 1) b01Id :=
    realTermAt_litByteArray (bs := realBytesOf b01Id) (by decide)
  have hb02 : RealTermAt interp S g pts (DY.Libsignal.TripleRatchet.litByte 2) b02Id :=
    realTermAt_litByteArray (bs := realBytesOf b02Id) (by decide)
  have hb03 : RealTermAt interp S g pts (DY.Libsignal.TripleRatchet.litByte 3) b03Id :=
    realTermAt_litByteArray (bs := realBytesOf b03Id) (by decide)
  have hb05 : RealTermAt interp S g pts (DY.Libsignal.TripleRatchet.litByte 5) b05Id :=
    realTermAt_litByteArray (bs := realBytesOf b05Id) (by decide)
  have hu32_1 : RealTermAt interp S g pts (DY.Spqr.encodeSpqrIndexTerm 1) u32_1Id :=
    realTermAt_litByteArray (bs := realBytesOf u32_1Id) (by decide)
  have hff32 : RealTermAt interp S g pts DY.Libsignal.PQXDH.discontinuity ff32Id :=
    realTermAt_litByteArray (bs := realBytesOf ff32Id) (by decide)
  have hzero32 : RealTermAt interp S g pts zeroSalt zero32Id :=
    realTermAt_litByteArray (bs := realBytesOf zero32Id) (by decide)
  have hwrLbl : RealTermAt interp S g pts (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") wrLblId :=
    realTermAt_litByteArray (bs := realBytesOf wrLblId) (by simp only [String.toUTF8_eq_toByteArray]; decide)
  have hwmkLbl : RealTermAt interp S g pts (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") wmkLblId :=
    realTermAt_litByteArray (bs := realBytesOf wmkLblId) (by simp only [String.toUTF8_eq_toByteArray]; decide)
  have hpqxdhLbl : RealTermAt interp S g pts DY.Libsignal.PQXDH.pqxdhLabel pqxdhLblId :=
    realTermAt_litByteArray (bs := realBytesOf pqxdhLblId) (by simp only [String.toUTF8_eq_toByteArray]; decide)
  have hwmk1 := realTermAt_concat (id := wmkInfo1Id) (hl := hwmkLbl) (hr := hb01)
  have hwmk2 := realTermAt_concat (id := wmkInfo2Id) (hl := hwmkLbl) (hr := hb02)
  have hwmk3 := realTermAt_concat (id := wmkInfo3Id) (hl := hwmkLbl) (hr := hb03)
  have hwr1 := realTermAt_concat (id := wrInfo1Id) (hl := hwrLbl) (hr := hb01)
  have hwr2 := realTermAt_concat (id := wrInfo2Id) (hl := hwrLbl) (hr := hb02)
  have hpqi1 := realTermAt_concat (id := pqxdhInfo1Id) (hl := hpqxdhLbl) (hr := hb01)
  have hpqi2 := realTermAt_concat (id := pqxdhInfo2Id) (hl := hpqxdhLbl) (hr := hb02)
  have hpqi3 := realTermAt_concat (id := pqxdhInfo3Id) (hl := hpqxdhLbl) (hr := hb03)
  have hikA : RealTermAt interp S g pts (tRnd 0 32) ikAId := realTermAt_rand (id := ikAId) (hg := gClean_sigma_eq)
  have hikB : RealTermAt interp S g pts (tRnd 5 32) ikBId := realTermAt_rand (id := ikBId) (hg := gClean_sigma_eq)
  have hspkB : RealTermAt interp S g pts (tRnd 10 32) spkBId := realTermAt_rand (id := spkBId) (hg := gClean_sigma_eq)
  have hpqskB : RealTermAt interp S g pts (tRnd 16 64) pqskBId := realTermAt_rand (id := pqskBId) (hg := gClean_sigma_eq)
  have hpk0 := realTermAt_dhPk hReal (id := pk0Id) (hsk := hikA)
  have hpk1 := realTermAt_dhPk hReal (id := pk1Id) (hsk := hikB)
  have hpk2 := realTermAt_dhPk hReal (id := pk2Id) (hsk := hspkB)
  have hik0s := realTermAt_concat (id := ik0sId) (hl := hb05) (hr := hpk0)
  have hik1s := realTermAt_concat (id := ik1sId) (hl := hb05) (hr := hpk1)
  obtain ⟨hpqpk_sh, hpqpk_sm, hpqpk_gam⟩ := realOpaque_kemPk (realSafeMemo_of_termAt hpqskB)
  have hpqpk : RealTermAt interp S g pts (DY.PQKem.kemPk (tRnd 16 64)) pqpkId :=
    realTermAt_of_opaque_pinned (id := pqpkId) (bs := realBytesOf pqpkId) (hsh_lit := hpqpk_sh)
      (hgam := by rw [hpqpk_gam, gamma_of_realTermAt hpqskB, hkpk])
      (hmemo := hpqpk_sm)
  have hr22 : RealTermAt interp S g pts (tRnd 22 32) r22Id := realTermAt_rand (id := r22Id) (hg := gClean_sigma_eq)
  have hr23 : RealTermAt interp S g pts (tRnd 23 32) r23Id := realTermAt_rand (id := r23Id) (hg := gClean_sigma_eq)
  have hdhsA : RealTermAt interp S g pts (tRnd 24 32) dhsAId := realTermAt_rand (id := dhsAId) (hg := gClean_sigma_eq)
  have hek := realTermAt_dhPk hReal (id := ekId) (hsk := hr22)
  have hpk4 := realTermAt_dhPk hReal (id := pk4Id) (hsk := hdhsA)
  have hctKem := realTermAt_kemEncap hReal (id := ctKemId) (hpk := hpqpk) (hent := hr23)
  have hssKem := realTermAt_kemSS hReal (id := ssKemId) (hpk := hpqpk) (hent := hr23)
  have hdh02 : RealTermAt interp S g pts (DY.Libsignal.PQXDH.agree (dhPk (tRnd 10 32)) (tRnd 0 32)) dh02Id := by
    unfold DY.Libsignal.PQXDH.agree; rw [norm_dhPk_eq, DY.DiffieHellman.dh_commutes]
    exact realTermAt_dh_dhPk hc hReal (id := dh02Id) (hsh1 := realShapeOf_rand) (hsh2 := realShapeOf_rand)
      (hsk1 := hikA) (hpk1 := hpk0) (hsk2 := hspkB) (hpk2 := hpk2)
  have hdh13 : RealTermAt interp S g pts (DY.Libsignal.PQXDH.agree (dhPk (tRnd 5 32)) (tRnd 22 32)) dh13Id := by
    unfold DY.Libsignal.PQXDH.agree; rw [norm_dhPk_eq]
    exact realTermAt_dh_dhPk hc hReal (id := dh13Id) (hsh1 := realShapeOf_rand) (hsh2 := realShapeOf_rand)
      (hsk1 := hikB) (hpk1 := hpk1) (hsk2 := hr22) (hpk2 := hek)
  have hdh23 : RealTermAt interp S g pts (DY.Libsignal.PQXDH.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) dh23Id := by
    unfold DY.Libsignal.PQXDH.agree; rw [norm_dhPk_eq]
    exact realTermAt_dh_dhPk hc hReal (id := dh23Id) (hsh1 := realShapeOf_rand) (hsh2 := realShapeOf_rand)
      (hsk1 := hspkB) (hpk1 := hpk2) (hsk2 := hr22) (hpk2 := hek)
  have hc3 := realTermAt_concat (id := c3Id) (hl := hdh23) (hr := hssKem)
  have hc2 := realTermAt_concat (id := c2Id) (hl := hdh13) (hr := hc3)
  have hc1 := realTermAt_concat (id := c1Id) (hl := hdh02) (hr := hc2)
  have hikm := realTermAt_concat (id := ikmId) (hl := hff32) (hr := hc1)
  have hprkPq := realTermAt_kdf hReal (id := prkPqId) (hsalt := hzero32) (hikm := hikm)
  have hrkInit := realTermAt_kdf hReal (id := rkInitId) (hsalt := hprkPq) (hikm := hpqi1)
  have hpqi2C := realTermAt_concat (id := pqi2CId) (hl := hrkInit) (hr := hpqi2)
  have hckInit := realTermAt_kdf hReal (id := ckInitId) (hsalt := hprkPq) (hikm := hpqi2C)
  have hpqi3C := realTermAt_concat (id := pqi3CId) (hl := hckInit) (hr := hpqi3)
  have hpqrInit : RealTermAt interp S g pts o1Pure.keys.pqr pqrInitId :=
    realTermAt_kdf hReal (id := pqrInitId) (hsalt := hprkPq) (hikm := hpqi3C)
  have hsid := realTermAt_concat (id := sidId) (hl := hpk4) (hr := hrkInit)
  obtain ⟨hstA0Rk, hstA0Cks⟩ := realTa_createChain hc hReal
    (dhId := dh24Id) (prk := prkAId) (rkOut := stA0RkId) (wi2 := wri2CAId) (ckOut := stA0CksId)
    hrkInit hspkB hpk2 hdhsA hpk4 hwr1 hwr2 (hsh1 := realShapeOf_rand) (hsh2 := realShapeOf_rand)
  obtain ⟨hspqrA0, hspqrA0_gam⟩ :=
    realSafeMemo_spqrInit (realSafeMemo_of_termAt hpqrInit) (realSafeMemo_of_termAt hb00)
  obtain ⟨hpqKey1_sh, hpqKey1_sm, hpqKey1_gam⟩ := realOpaque_spqrChainKey
    (realSafeMemo_of_termAt hpqrInit) (realSafeMemo_of_termAt hb00) (realSafeMemo_of_termAt hu32_1)
  have hpqKey1 : RealTermAt interp S g pts key0Pure pqKey1Id :=
    realTermAt_of_opaque_pinned (id := pqKey1Id) (bs := realBytesOf pqKey1Id) (hsh_lit := hpqKey1_sh)
      (hgam := by
        dsimp only [key0Pure]
        rw [hpqKey1_gam, gamma_of_realTermAt hpqrInit, gamma_of_realTermAt hb00, gamma_of_realTermAt hu32_1]
        have hp1 : realBytesOf pqrInitId = pqrBytes := by decide
        have hp2 : realBytesOf b00Id = [0#8] := by decide
        have hp3 : realBytesOf u32_1Id = [1#8, 0#8, 0#8, 0#8] := by decide
        have hp4 : salt1Bytes = realBytesOf pqKey1Id := by decide
        rw [hp1, hp2, hp3, hsem2.2.1, hp4])
      (hmemo := hpqKey1_sm)
  obtain ⟨hc1_safe, hc1_gam⟩ :=
    realCoins32_safe_and_gamma (interp := interp) (S := S) (pts := pts) hsem2.le64
  obtain ⟨hpqMsg1_sh, hpqMsg1_sm, hpqMsg1_gam⟩ := realOpaque_spqrSendMsg hspqrA0 hc1_safe
  have hpqMsg1 : RealTermAt interp S g pts (pqMsg1Pure cl₁) pqMsg1Id :=
    realTermAt_of_opaque_pinned (id := pqMsg1Id) (bs := realBytesOf pqMsg1Id) (hsh_lit := hpqMsg1_sh)
      (hgam := by
        change gamma interp S g (tSSendM (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B) (tRnd 32 cl₁)) =
          realBytesOf pqMsg1Id
        rw [hpqMsg1_gam, hspqrA0_gam,
            gamma_of_realTermAt hpqrInit, gamma_of_realTermAt hb00, hc1_gam]
        have hp1 : realBytesOf pqrInitId = pqrBytes := by decide
        have hp2 : realBytesOf b00Id = [0#8] := by decide
        have hp4 : pqMsg1Bytes = realBytesOf pqMsg1Id := by decide
        rw [hp1, hp2, hsem2.2.2, hp4])
      (hmemo := hpqMsg1_sm)
  have hseedA0 := realTermAt_kdf hReal (id := seedA0Id) (hsalt := hstA0Cks) (hikm := hb01)
  have hstA1Cks := realTermAt_kdf hReal (id := stA1CksId) (hsalt := hstA0Cks) (hikm := hb02)
  have hspqrA1 : RealSafeMemo interp S g pts (stA1Pure cl₁).spqr :=
    realSafeMemo_spqrSendState hspqrA0 hc1_safe
  obtain ⟨ha0Ck, ha0Mk, ha0Iv⟩ := realTa_trMsgKeys hReal
    (prk := a0PrkId) (ck := a0CkeyId) (wi2 := a0Wmki2Id) (mk := a0MkeyId) (wi3 := a0Wmki3Id)
    (iv := a0IvId) hpqKey1 hseedA0 hwmk1 hwmk2 hwmk3
  obtain ⟨hzA0Ck, hzA0Mk, hzA0Iv⟩ := realTa_trMsgKeys hReal
    (prk := zA0PrkId) (ck := zA0CkeyId) (wi2 := zA0Wmki2Id) (mk := zA0MkeyId) (wi3 := zA0Wmki3Id)
    (iv := zA0IvId) hzero32 hseedA0 hwmk1 hwmk2 hwmk3
  have hdhsB : RealTermAt interp S g pts dhsBPure dhsBId := realTermAt_rand (id := dhsBId) (hg := gClean_sigma_eq)
  have hpk5 := realTermAt_dhPk hReal (id := pk5Id) (hsk := hdhsB)
  obtain ⟨hstB1Rk_raw, hstB1Cks_raw⟩ := realTa_createChain hc hReal
    (dhId := dh45Id) (prk := prkBId) (rkOut := stB1RkId) (wi2 := wri2CBId) (ckOut := stB1CksId)
    hstA0Rk hdhsA hpk4 hdhsB hpk5 hwr1 hwr2 (hsh1 := realShapeOf_rand) (hsh2 := realShapeOf_rand)
  have hspqrB1 : RealSafeMemo interp S g pts (stB1Pure cl₁).spqr :=
    realSafeMemo_spqrRecvState
      (realSafeMemo_spqrInit (realSafeMemo_of_termAt hpqrInit) (realSafeMemo_of_termAt hb01s)).1
      (realSafeMemo_of_termAt hpqMsg1)
  exact {
    b01 := hb01, b02 := hb02, zero32 := hzero32,
    wmkInfo1 := hwmk1, wmkInfo2 := hwmk2, wmkInfo3 := hwmk3, wrInfo1 := hwr1, wrInfo2 := hwr2,
    ikA := hikA, ikB := hikB, spkB := hspkB, pqskB := hpqskB,
    pk0 := hpk0, pk1 := hpk1, pk2 := hpk2, ik0s := hik0s, ik1s := hik1s, pqpk := hpqpk,
    r22 := hr22, r23 := hr23, dhsA := hdhsA, ek := hek, pk4 := hpk4, ctKem := hctKem,
    rkInit := hrkInit, ckInit := hckInit, pqrInit := hpqrInit, sid := hsid,
    stA0Rk := hstA0Rk, stA0Cks := hstA0Cks, spqrA0_safe := hspqrA0,
    pqKey1 := hpqKey1, pqMsg1 := hpqMsg1, seedA0 := hseedA0, stA1Cks := hstA1Cks,
    spqrA1_safe := hspqrA1,
    a0Ckey := ha0Ck, a0Mkey := ha0Mk, a0Iv := ha0Iv,
    zA0Ckey := hzA0Ck, zA0Mkey := hzA0Mk, zA0Iv := hzA0Iv,
    dhsB := hdhsB, pk5 := hpk5,
    stB1Rk := realTermAt_congr (stB1Pure_rk_eq cl₁) hstB1Rk_raw,
    stB1Cks := realTermAt_congr (stB1Pure_cks_eq cl₁) hstB1Cks_raw,
    spqrB1_safe := hspqrB1
  }

structure RealM1Nodes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (pts : List DY.Bytes) (cl₁ : Nat) : Prop where
  ct1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (encSig1Pure cl₁).2.ciphertext ct1M1Id
  wire1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (encSig1Pure cl₁).2.wire wire1M1Id
  mac1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (encSig1Pure cl₁).2.mac mac1M1Id
  out1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts (encMsg1Pure cl₁) out1M1Id
  zMac1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey
      stA0Pure.myIk stA0Pure.peerIk (encSig1Pure cl₁).2.wire) zMac1M1Id
  ckAA0 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2 ckAA0Id
  seedAA0 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 seedAA0Id
  ckAA1 : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1 ckAA1Id
  zAACkey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys DY.Spqr.zeroKey
      (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).cipherKey zAACkeyId
  zAAMkey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys DY.Spqr.zeroKey
      (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).macKey zAAMkeyId
  zAAIv : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys DY.Spqr.zeroKey
      (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).iv zAAIvId
  zAAMac : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (computeMac
      (trMsgKeys DY.Spqr.zeroKey
        (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).macKey
      stA0Pure.peerIk stA0Pure.myIk (encSig1Pure cl₁).2.wire) zAAMacId
  p1AACkey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys key0Pure
      (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).cipherKey p1AACkeyId
  p1AAMkey : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys key0Pure
      (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).macKey p1AAMkeyId
  p1AAIv : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (trMsgKeys key0Pure
      (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).iv p1AAIvId
  p1AAMac : RealTermAt interp S (gClean7003 false cl₁ 0) pts
    (computeMac
      (trMsgKeys key0Pure
        (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2).macKey
      stA0Pure.peerIk stA0Pure.myIk (encSig1Pure cl₁).2.wire) p1AAMacId

theorem mkRealM1Nodes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {cl₁ : Nat}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (cn : RealCommonNodes interp S pts cl₁) (hpt1 : tRnd 31 32 ∈ pts) :
    RealM1Nodes interp S pts cl₁ := by
  let g := gClean7003 false cl₁ 0
  have hct1 : RealTermAt interp S g pts (encSig1Pure cl₁).2.ciphertext ct1M1Id :=
    realTermAt_symEncPt hReal (id := ct1M1Id) (hkey := cn.a0Ckey) (hiv := cn.a0Iv)
      (hpt_mem := hpt1) (hpt_bs := Or.inl rfl) (hg_pt := rfl)
  have hwire1 : RealTermAt interp S g pts (encSig1Pure cl₁).2.wire wire1M1Id :=
    realTermAt_trWire (id := wire1M1Id) (addr := addr1Bytes) (useEv4Var := false)
      (hrk := cn.pk4) (hct := hct1) (hpq := cn.pqMsg1)
      (haddr := by
        dsimp only [g, gClean7003, encSig1Pure, encSig, trHonestWireMsg, stA0Pure, aliceSt, trWireEvOf]
        rw [isAliceWire_tTrW_dhPk_rnd]; rfl)
  have hmiR1 := realTermAt_concat (id := miR1M1Id) (hl := cn.ik1s) (hr := hwire1)
  have hmi1 := realTermAt_concat (id := mi1M1Id) (hl := cn.ik0s) (hr := hmiR1)
  have hmac1 := realTa_macFromMi hReal (fm := fmac1M1Id) (mac := mac1M1Id) cn.a0Mkey hmi1
  have hout1 : RealTermAt interp S g pts (encMsg1Pure cl₁) out1M1Id :=
    realTermAt_concat (id := out1M1Id) (hl := hwire1) (hr := hmac1)
  have hzMac1 := realTa_macFromMi hReal (fm := zFmac1M1Id) (mac := zMac1M1Id) cn.zA0Mkey hmi1
  obtain ⟨_, hckAA0⟩ := realTa_createChain hc hReal
    (dhId := dh44Id) (prk := prkAAId) (rkOut := rkAAId) (wi2 := wri2CAAId) (ckOut := ckAA0Id)
    cn.stA0Rk cn.dhsA cn.pk4 cn.dhsA cn.pk4 cn.wrInfo1 cn.wrInfo2
    (hsh1 := realShapeOf_rand) (hsh2 := realShapeOf_rand)
  have hseedAA0 := realTermAt_kdf hReal (id := seedAA0Id) (hsalt := hckAA0) (hikm := cn.b01)
  have hckAA1 := realTermAt_kdf hReal (id := ckAA1Id) (hsalt := hckAA0) (hikm := cn.b02)
  have hmiRAA := realTermAt_concat (id := miRAAId) (hl := cn.ik0s) (hr := hwire1)
  have hmiAA := realTermAt_concat (id := miAAId) (hl := cn.ik1s) (hr := hmiRAA)
  obtain ⟨hzAACk, hzAAMk, hzAAIv⟩ := realTa_trMsgKeys hReal
    (prk := zAAPrkId) (ck := zAACkeyId) (wi2 := zAAWmki2Id) (mk := zAAMkeyId) (wi3 := zAAWmki3Id)
    (iv := zAAIvId) cn.zero32 hseedAA0 cn.wmkInfo1 cn.wmkInfo2 cn.wmkInfo3
  have hzAAMac := realTa_macFromMi hReal (fm := zAAFmacId) (mac := zAAMacId) hzAAMk hmiAA
  obtain ⟨hp1AACk, hp1AAMk, hp1AAIv⟩ := realTa_trMsgKeys hReal
    (prk := p1AAPrkId) (ck := p1AACkeyId) (wi2 := p1AAWmki2Id) (mk := p1AAMkeyId)
    (wi3 := p1AAWmki3Id) (iv := p1AAIvId) cn.pqKey1 hseedAA0 cn.wmkInfo1 cn.wmkInfo2 cn.wmkInfo3
  have hp1AAMac := realTa_macFromMi hReal (fm := p1AAFmacId) (mac := p1AAMacId) hp1AAMk hmiAA
  exact {
    ct1 := hct1, wire1 := hwire1, mac1 := hmac1, out1 := hout1, zMac1 := hzMac1,
    ckAA0 := hckAA0, seedAA0 := hseedAA0, ckAA1 := hckAA1,
    zAACkey := hzAACk, zAAMkey := hzAAMk, zAAIv := hzAAIv, zAAMac := hzAAMac,
    p1AACkey := hp1AACk, p1AAMkey := hp1AAMk, p1AAIv := hp1AAIv, p1AAMac := hp1AAMac
  }

theorem ghostAndSemMatchSetup_gClean7003_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost} (cl₁ : Nat)
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hgs₀ : GhostAndSemMatchSetup interp r S g₀) :
    GhostAndSemMatchSetup interp r S (gClean7003 false cl₁ 0) ∧
    S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId := by
  let g := gClean7003 false cl₁ 0
  obtain ⟨hσ₀, hopq₀, hdec₀⟩ := hgs₀
  obtain ⟨⟨hwf, hopk, _, _, _, _, hs0, hs1, hs2, _, ho6, _, _, _, _, _⟩, _⟩ := hfits.1
  obtain ⟨⟨hs3, hs4, hs5⟩, _⟩ := hfits.2
  have hrat : setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1, hopk]; rfl
  have hf0 : r.fresh 0 32 = Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.bytesOf ikAId := by
    have h : r.fresh 0 32 = setup7003.aliceId := by simpa [secretBytes, hrat] using hs0
    exact h.trans (by decide)
  have hf5 : r.fresh 5 32 = Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.bytesOf ikBId := by
    have h : r.fresh 5 32 = setup7003.bobId := by simpa [secretBytes, hrat] using hs1
    exact h.trans (by decide)
  have hf10 : r.fresh 10 32 = Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.bytesOf spkBId := by
    have h : r.fresh 10 32 = setup7003.spk := by simpa [secretBytes, hrat] using hs2
    exact h.trans (by decide)
  have hf11 : r.fresh 11 64 = fillFresh 11 64 := by simpa [secretBytes, hrat] using hs3
  have hf16 : r.fresh 16 64 = Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.bytesOf pqskBId := by
    have h : r.fresh 16 64 = fillFresh 16 64 := by simpa [secretBytes, hrat] using hs4
    exact h.trans (by decide)
  have hf17 : r.fresh 17 64 = fillFresh 17 64 := by simpa [secretBytes, hrat] using hs5
  have hσ_clean : ∀ p ∈ setupRandomsAt r, g.σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hrat]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf0]; rfl
    · rw [hf5]; rfl
    · rw [hf10]; rfl
    · rw [hf11]; rfl
    · rw [hf16]; rfl
    · rw [hf17]; rfl
  have hkpk_id : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId := by
    have hp6 : setupPublic r 6 = DY.PQKem.kemPk (randTerm 16 64) :=
      Symbolic.Swarm.CREF.b1_setupPublic_6 r hwf.1
    have hkpk₀ : gamma interp S g₀ (DY.PQKem.kemPk (randTerm 16 64)) = setup7003.kyberPk := by
      rw [← hp6]; exact (hopq₀ r.pqpkPubTerm (by simp)).trans ho6
    have hg16₀ : gamma interp S g₀ (randTerm 16 64) = fillFresh 16 64 := by
      rw [gamma_randTerm_nz interp S g₀ (by decide), hσ₀ (16, 64) (by rw [hrat]; simp)]
      simpa [secretBytes, hrat] using hs4
    have hgam_kpk' : gamma interp S g₀ (DY.PQKem.kemPk (randTerm 16 64)) =
        S.kemPk (gamma interp S g₀ (randTerm 16 64)) := by
      unfold gamma gamma'
      change ((({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (concretizeAll interp S g₀)).bytes = _
      rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g₀)]; rfl
    rw [hgam_kpk', hg16₀] at hkpk₀
    have hpqsk_eq : realBytesOf pqskBId = fillFresh 16 64 := by decide
    have hpqpk_eq : setup7003.kyberPk = realBytesOf pqpkId := by decide
    rw [hpqsk_eq, hkpk₀, hpqpk_eq]
  have hpub := Symbolic.BugInjection.Proofs.Common443.CliEventBridge.gamma_setupPublic_eq_of_sigma_eq
    interp r S g g₀ hwf hσ_clean hσ₀
  exact ⟨⟨hσ_clean, fun k hk => (hpub k hk).trans (hopq₀ k hk), hdec₀⟩, hkpk_id⟩

private theorem realParticipant_str_ok :
    realNotAnyAiNodeBytes (ofByteArray "alice".toUTF8) = true ∧
    0 < (ofByteArray "alice".toUTF8).length ∧
    (ofByteArray "alice".toUTF8).length < 8 ∧
    realNotAnyAiNodeBytes (ofByteArray "bob".toUTF8) = true ∧
    0 < (ofByteArray "bob".toUTF8).length ∧
    (ofByteArray "bob".toUTF8).length < 8 := by
  simp only [String.toUTF8_eq_toByteArray]
  refine ⟨by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide⟩

theorem realSafeMemo_pqSecrets7003 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {cl₁ : Nat} (cn : RealCommonNodes interp S pts cl₁) :
    ∀ t ∈ pqSecrets7003, RealSafeMemo interp S (gClean7003 false cl₁ 0) pts t := by
  obtain ⟨ha_no, ha_pos, ha_lt8, hb_no, hb_pos, hb_lt8⟩ := realParticipant_str_ok
  intro t ht
  simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact realSafeMemo_serialize_local_pqxdh _ ha_no ha_pos ha_lt8 (realSafeMemo_of_termAt cn.ikA)
      (by dsimp only; rw [gamma_of_realTermAt cn.ikA]; decide +kernel)
      (fun _ h => Or.inr (Or.inl ⟨ikAId, by simp, by dsimp only at h; rwa [gamma_of_realTermAt cn.ikA] at h⟩))
  · exact realSafeMemo_serialize_local_pqxdh _ hb_no hb_pos hb_lt8 (realSafeMemo_of_termAt cn.ikB)
      (by dsimp only; rw [gamma_of_realTermAt cn.ikB]; decide +kernel)
      (fun _ h => Or.inr (Or.inl ⟨ikBId, by simp, by dsimp only at h; rwa [gamma_of_realTermAt cn.ikB] at h⟩))
  · exact realSafeMemo_serialize_local_pqxdh _ hb_no hb_pos hb_lt8 (realSafeMemo_of_termAt cn.spkB)
      (by dsimp only; rw [gamma_of_realTermAt cn.spkB]; decide +kernel)
      (fun _ h => Or.inr (Or.inl ⟨spkBId, by simp, by dsimp only at h; rwa [gamma_of_realTermAt cn.spkB] at h⟩))
  · exact realSafeMemo_serialize_local_pqxdh _ hb_no hb_pos hb_lt8 (realSafeMemo_of_termAt cn.pqskB)
      (by dsimp only; rw [gamma_of_realTermAt cn.pqskB]; decide +kernel)
      (fun _ h => Or.inr (Or.inl ⟨pqskBId, by simp, by dsimp only at h; rwa [gamma_of_realTermAt cn.pqskB] at h⟩))

private theorem realSafeMemo_trState_oneRecv {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (me : DY.Participant) (st : TRState) (c : RecvChain)
    (hme : me = "alice" ∨ me = "bob")
    (hpeer : st.peer = "alice" ∨ st.peer = "bob")
    (hns : st.ns = 0 ∨ st.ns = 1 ∨ st.ns = 2)
    (hpn : st.pn = 0 ∨ st.pn = 1 ∨ st.pn = 2)
    (hc_idx : c.index = 0 ∨ c.index = 1 ∨ c.index = 2)
    (hrecv : st.recv = [c])
    (hmyIk : RealSafeMemo interp S g pts st.myIk)
    (hpeerIk : RealSafeMemo interp S g pts st.peerIk)
    (hrk : RealSafeMemo interp S g pts st.rk)
    (hdhs : RealSafeMemo interp S g pts st.dhs)
    (hcks : RealSafeMemo interp S g pts st.cks)
    (hsid : RealSafeMemo interp S g pts st.sid)
    (hspqr : RealSafeMemo interp S g pts st.spqr)
    (hcrk : RealSafeMemo interp S g pts c.ratchetKey)
    (hcck : RealSafeMemo interp S g pts c.chainKey)
    (htail : RealSafeMemo interp S g pts (recvTailTerm c))
    (hanc : realNoAiSuffix (gamma interp S g c.chainKey ++ gamma interp S g (recvTailTerm c)) = true)
    (hanc_safe : ∀ bs, (gamma interp S g c.chainKey ++ gamma interp S g (recvTailTerm c)) <:+ bs →
      RealNonAiSafeBytes bs) :
    RealSafeMemo interp S g pts
      (DY.Comparse.serialize (⟨me, st⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  obtain ⟨ha_no, ha_pos, ha_lt8, hb_no, hb_pos, hb_lt8⟩ := realParticipant_str_ok
  refine realSafeMemo_trState_of_noAiSuffix ?_ ?_ (fun p hp => ?_)
  · dsimp only [stateAnchorPair]; rw [hrecv]; exact hanc
  · dsimp only [stateAnchorPair]; rw [hrecv]; exact hanc_safe
  · dsimp only [trStateProxyRoots, stateAnchorPair] at hp
    rw [hrecv] at hp
    simp only [List.getLast?_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((((((((hb1 | hb2) | hs_me) | hs_peer) | h5) | hu_ns) | hu_pn) | rfl) | hsn_r) | h4) | hrc
    · exact (realSafeMemo_mem_bool true hb1).1
    · exact (realSafeMemo_mem_bool false hb2).1
    · rcases hme with rfl | rfl
      · exact (realSafeMemo_mem_slowString ha_no ha_pos ha_lt8 hs_me).1
      · exact (realSafeMemo_mem_slowString hb_no hb_pos hb_lt8 hs_me).1
    · rcases hpeer with hp_eq | hp_eq
      · rw [hp_eq] at hs_peer; exact (realSafeMemo_mem_slowString ha_no ha_pos ha_lt8 hs_peer).1
      · rw [hp_eq] at hs_peer; exact (realSafeMemo_mem_slowString hb_no hb_pos hb_lt8 hs_peer).1
    · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact (realSafeMemo_mem_uint32_small hns hu_ns).1
    · exact (realSafeMemo_mem_uint32_small hpn hu_pn).1
    · exact hsid
    · exact (realSafeMemo_mem_slowNat st.rIdx hsn_r).1
    · rcases h4 with rfl | rfl | rfl | rfl
      · exact hspqr
      · exact realSafeMemo_bytesLike_empty.1
      · exact hcck
      · exact htail
    · rcases hrc with ((rfl | rfl) | hu_ci) | hsn_cr
      · exact hcrk
      · exact hcck
      · exact (realSafeMemo_mem_uint32_small hc_idx hu_ci).1
      · exact (realSafeMemo_mem_slowNat c.rIdx hsn_cr).1

theorem realSafeMemo_stA0 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {cl₁ : Nat} (cn : RealCommonNodes interp S pts cl₁) :
    RealSafeMemo interp S (gClean7003 false cl₁ 0) pts
      (DY.Comparse.serialize (⟨"alice", stA0Pure⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  obtain ⟨htail, u, hu, hgt⟩ := realSafeMemo_recvTailTerm_0_1 (interp := interp) (S := S)
    (g := gClean7003 false cl₁ 0) (pts := pts) o1Pure.spk o1Pure.keys.ck
  exact realSafeMemo_trState_oneRecv "alice" stA0Pure _
    (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    (realSafeMemo_of_termAt cn.ik0s) (realSafeMemo_of_termAt cn.ik1s)
    (realSafeMemo_of_termAt cn.stA0Rk) (realSafeMemo_of_termAt cn.dhsA)
    (realSafeMemo_of_termAt cn.stA0Cks) (realSafeMemo_of_termAt cn.sid) cn.spqrA0_safe
    (realSafeMemo_of_termAt cn.pk2) (realSafeMemo_of_termAt cn.ckInit) htail
    (by dsimp only; rw [gamma_of_realTermAt cn.ckInit, hgt]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (fun _ h => Or.inr (Or.inr ⟨u, hu, Or.inl (by dsimp only at h; rwa [gamma_of_realTermAt cn.ckInit, hgt] at h)⟩))

theorem realSafeMemo_stA1 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {cl₁ : Nat} (cn : RealCommonNodes interp S pts cl₁) :
    RealSafeMemo interp S (gClean7003 false cl₁ 0) pts
      (DY.Comparse.serialize (⟨"alice", stA1Pure cl₁⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  obtain ⟨htail, u, hu, hgt⟩ := realSafeMemo_recvTailTerm_0_1 (interp := interp) (S := S)
    (g := gClean7003 false cl₁ 0) (pts := pts) o1Pure.spk o1Pure.keys.ck
  exact realSafeMemo_trState_oneRecv "alice" (stA1Pure cl₁) _
    (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) rfl
    (realSafeMemo_of_termAt cn.ik0s) (realSafeMemo_of_termAt cn.ik1s)
    (realSafeMemo_of_termAt cn.stA0Rk) (realSafeMemo_of_termAt cn.dhsA)
    (realSafeMemo_of_termAt cn.stA1Cks) (realSafeMemo_of_termAt cn.sid) cn.spqrA1_safe
    (realSafeMemo_of_termAt cn.pk2) (realSafeMemo_of_termAt cn.ckInit) htail
    (by dsimp only; rw [gamma_of_realTermAt cn.ckInit, hgt]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (fun _ h => Or.inr (Or.inr ⟨u, hu, Or.inl (by dsimp only at h; rwa [gamma_of_realTermAt cn.ckInit, hgt] at h)⟩))

theorem realSafeMemo_stB1 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {cl₁ : Nat} (cn : RealCommonNodes interp S pts cl₁) :
    RealSafeMemo interp S (gClean7003 false cl₁ 0) pts
      (DY.Comparse.serialize (⟨"bob", stB1Pure cl₁⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  have hcB'_eq : cB'Pure cl₁ =
      { ratchetKey := dhPk (tRnd 24 32),
        chainKey := (cB'Pure cl₁).chainKey, index := 1, rIdx := 2 } := rfl
  obtain ⟨htail, u, hu, hgt⟩ := realSafeMemo_recvTailTerm_1_2 (interp := interp) (S := S)
    (g := gClean7003 false cl₁ 0) (pts := pts)
    (dhPk (tRnd 24 32)) (cB'Pure cl₁).chainKey
  have hcck : RealTermAt interp S (gClean7003 false cl₁ 0) pts (cB'Pure cl₁).chainKey stA1CksId :=
    realTermAt_congr (cB'Pure_chainKey_eq cl₁) cn.stA1Cks
  have hsid : RealSafeMemo interp S (gClean7003 false cl₁ 0) pts (stB1Pure cl₁).sid := by
    rw [stB1Pure_sid_eq]
    exact realSafeMemo_of_termAt cn.sid
  exact realSafeMemo_trState_oneRecv "bob" (stB1Pure cl₁) (cB'Pure cl₁)
    (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (realSafeMemo_of_termAt cn.ik1s) (realSafeMemo_of_termAt cn.ik0s)
    (realSafeMemo_of_termAt cn.stB1Rk) (realSafeMemo_of_termAt cn.dhsB)
    (realSafeMemo_of_termAt cn.stB1Cks) hsid cn.spqrB1_safe
    (realSafeMemo_of_termAt cn.pk4) (realSafeMemo_of_termAt hcck) (hcB'_eq ▸ htail)
    (by rw [gamma_of_realTermAt hcck, hcB'_eq, hgt]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (fun _ h => Or.inr (Or.inr ⟨u, hu, Or.inr (by rwa [gamma_of_realTermAt hcck, hcB'_eq, hgt] at h)⟩))

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003
