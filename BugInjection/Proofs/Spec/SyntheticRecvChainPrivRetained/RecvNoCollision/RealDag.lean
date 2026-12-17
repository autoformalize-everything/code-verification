/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
public import BugInjection.Proofs.Spec.Common443.CompRMemoKnown
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import BugInjection.Proofs.Spec.Common.RealDagTermKit
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert0
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert1
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert2
import BugInjection.Proofs.Spec.Common443.CompC2KdfInjRest

/-!
# Real-Primitive Certified 198-Node DAG & `SafeMemo2Real` (`RecvNoCollision/RealDag.lean`)

Assembles the sharded leaf certificates (`RealDagCert0..2`) for the 198-node DAG (`DagData.dagOp`)
under real SHA-256/HMAC, real X25519 (`Fin 7`), real AES-256-CBC, and real Kyber-1024.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (aesCbcEncryptSymbol canonicalVariation)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion lit litByte
   hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys computeMac)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost VisEntry TrialCtx MemoCollisionOn
   gamma' gamma randTerm litOf clamp assumedInjective prefixTerms plaintextTerms trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt1_length)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo (MemoOK)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown (assumedInjective_lit)
open Symbolic.BugInjection.Proofs.Common443.CompC2KdfInjRest
  (assumedInjective_concat assumedInjective_trWire)
open Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit
  (memoP_lit_short memoP_bool_serialize memoP_slowNat_serialize memoP_slowString_party
   memoP_uint32_serialize memoP_recvTail memoP_trState_of_dr memoP_symDec memoP_trialTerms)
open Symbolic.BugInjection.Proofs.Common.RealDagTermKit
  (dagAt_lit dagAt_litOf dagAt_rand dagAt_concat dagAt_dhPk_interp dagAt_dh_dhPk_interp
   dagAt_kdf_real dagAt_trunc8 dagAt_symEncPt_interp dagAt_trWire dagAt_kemEncap_interp
   dagAt_kemSS_interp memoP_randTerm_zero memoP_plaintext opaque_kemPk opaque_spqrInit
   memoP_spqrRecvState memoP_spqrSend not_suffix_0100_of_drop_ne
   not_memoCollisionOn_of_dagSafeEntry2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprPubOfIdx rcprDhByIdx rcprLookupPub rcprAesPerm)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.I0Laws
  (rcprPointIdx_rcprLookupPub rcprDhByIdx_comm rcprAesPermFast_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (ev0_coins_facts rcprKyberPk_eq ev0KyberEnt_eq_e1 interp_kyberEncaps_rcpr
   real_pub_of_secretIdx real_dh_of_idx)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
  (DagOp evalDagShapeAux dagShape dagShape_unfold SafeEntry bucketNoCollision_sound)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagSize dagOp wmkInfo1Id wmkInfo2Id wmkInfo3Id)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
  (r0 isKdfOp isConcatOp isLitOp isRandOp isDhPkOp isKemEncapOp isKemSSOp checkDhRand
   lit_of_isLitOp)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes realDagBytes_eq_lt142 dagOpBytesOkReal dagNodeOkReal hmacSha256Fast_eq_realDagTabled)

export Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes realDagBytes_eq_lt142 dagOpBytesOkReal dagNodeOkReal)

theorem realDag_nodes_ok : ∀ i < dagSize, dagNodeOkReal dagOp realDagBytes i = true := by
  intro i hi
  by_cases h100 : i < 100
  · exact List.all_eq_true.mp RealDagCert0.realDag_nodes_ok_lo i (List.mem_range.mpr h100)
  · have hhi := List.all_eq_true.mp RealDagCert1.realDag_nodes_ok_hi (i - 100) (List.mem_range.mpr (by omega))
    rwa [show 100 + (i - 100) = i by omega] at hhi

theorem realDag_no_collision :
    ∀ i < dagSize, ∀ j < dagSize, ((dagOp i).isAI = true ∨ (dagOp j).isAI = true) →
      realDagBytes i = realDagBytes j → i = j := by
  intro i hi j hj hai hbs; obtain ⟨heq, hnc⟩ := RealDagCert2.allRealDagEntries_ok
  exact bucketNoCollision_sound hnc
    (by rw [heq]; exact List.mem_map_of_mem (List.mem_range.mpr hi))
    (by rw [hbs, heq]; exact List.mem_map_of_mem (List.mem_range.mpr hj)) hai

theorem realDag_no_ai_0100_sfx {id : Nat} (hid : id < dagSize) (hai : (dagOp id).isAI = true) :
    ¬ ([0x01#8, 0x00#8] <:+ realDagBytes id) := by
  have hn := realDag_nodes_ok id hid; unfold dagNodeOkReal at hn
  simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
    hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hn
  exact not_suffix_0100_of_drop_ne hn.2.2

/-! ## 2. `SafeMemoReal` & `TermAtReal` Combinators -/

def SafeMemoReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry dagSize dagOp realDagBytes pts) b

def TermAtReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) (id : Nat) : Prop :=
  id < dagSize ∧ (gamma' interp S g b).bytes = realDagBytes id ∧
  (gamma' interp S g b).shape = dagShape dagOp dagSize id ∧ SafeMemoReal interp S g pts b

theorem TermAtReal.safeMemo {interp S g pts b id} (h : TermAtReal interp S g pts b id) :
    SafeMemoReal interp S g pts b := h.2.2.2

theorem TermAtReal.gamma_eq {interp S g pts b id} (h : TermAtReal interp S g pts b id) :
    gamma interp S g b = realDagBytes id := h.2.1

private theorem topo_real : ∀ i < dagSize, (dagOp i).childrenLt i = true := fun i hi => by
  have h := realDag_nodes_ok i hi; unfold dagNodeOkReal at h
  simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq, Bool.and_eq_true] at h
  exact h.1.1.1

theorem bytesOkReal_of_lt {id : Nat} (hid : id < dagSize) :
    dagOpBytesOkReal realDagBytes (dagOp id) (realDagBytes id) = true := by
  have h := realDag_nodes_ok id hid; unfold dagNodeOkReal at h
  simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq, Bool.and_eq_true] at h
  exact h.1.2

private theorem mkSelf {pts : List Bytes} {id : Nat} {b : Bytes} (hid : id < dagSize)
    (hai : assumedInjective b = true → (dagOp id).isAI = true) :
    SafeEntry dagSize dagOp realDagBytes pts (b, dagShape dagOp dagSize id, realDagBytes id) :=
  Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)

theorem safeMemoReal_plaintext {interp S g pts} {ts : Nat}
    (hmem : randTerm ts 32 ∈ pts) (hlen : (g.σ ts 32).length < 8) :
    SafeMemoReal interp S g pts (randTerm ts 32) :=
  memoP_plaintext rfl (Or.inl ⟨hmem, hlen⟩)

theorem safeMemoReal_randTerm_zero {interp S g pts} (ts : Nat) :
    SafeMemoReal interp S g pts (randTerm ts 0) :=
  memoP_randTerm_zero ts

theorem safeMemoReal_lit_short {interp S g pts} {ba : ByteArray} (hlen : ba.size < 8) :
    SafeMemoReal interp S g pts (DY.Literal.literalToBytes ba) :=
  memoP_lit_short (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩)) hlen

theorem safeMemoReal_symDec {interp S g pts} {k iv ct m : Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m) (hct : SafeMemoReal interp S g pts ct) :
    SafeMemoReal interp S g pts m :=
  memoP_symDec hdec hct

theorem termAtReal_lit {interp S g pts} {ba : ByteArray} {id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .lit (DY.Libsignal.Composed.Refinement.ofByteArray ba)) :
    TermAtReal interp S g pts (DY.Literal.literalToBytes ba) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_lit hbok.symm
    (by rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop])
    (mkSelf hid fun h => by rw [assumedInjective_lit] at h; cases h)⟩

theorem termAtReal_litOf {interp S g pts} {v : HwBytes} {id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .lit v) : TermAtReal interp S g pts (litOf v) id := by
  have hv_all : ∀ l : HwBytes, DY.Libsignal.Composed.Refinement.ofByteArray ⟨(l.map UInt8.ofBitVec).toArray⟩ = l := fun l => by
    induction l with | nil => rfl | cons b bs ih => exact congrArg (b :: ·) ih
  have hv := hv_all v
  rw [← hv, ← Symbolic.BugInjection.Proofs.Common.RealDagTermKit.literalToBytes_eq_litOf]
  exact termAtReal_lit hid (hop.trans (congrArg DagOp.lit hv.symm))

theorem randTerm_eq_realDagShape {ts sz id : Nat} (hid : id < dagSize) (hop : dagOp id = .rand ts sz) :
    randTerm ts sz = dagShape dagOp dagSize id := by
  rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]

theorem termAtReal_rand {interp S g pts} {ts sz id : Nat} (hid : id < dagSize)
    (hop : dagOp id = .rand ts sz) (hσ : g.σ ts sz = realDagBytes id) :
    TermAtReal interp S g pts (randTerm ts sz) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; simp only [dagOpBytesOkReal, decide_eq_true_eq] at hbok
  exact ⟨hid, dagAt_rand hbok hσ (randTerm_eq_realDagShape hid hop)
    (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtReal_concat {interp S g pts} {a b : Bytes} {l r id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .concat l r)
    (ha : TermAtReal interp S g pts a l) (hb : TermAtReal interp S g pts b r) :
    TermAtReal interp S g pts (DY.Concat.concat a b) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_concat ha.2 hb.2 hbok.symm
    (by rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelf hid fun h => by rw [assumedInjective_concat] at h; cases h)⟩

theorem termAtReal_dhPk {interp S g pts} (hReal : RealPrimsMatch interp) {sk : Bytes} {s id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .dhPk s) (hs : TermAtReal interp S g pts sk s) :
    TermAtReal interp S g pts (dhPk sk) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok
  simp only [dagOpBytesOkReal, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hbok
  obtain ⟨⟨idx, hidx⟩, hv⟩ := hbok
  have hlkp : rcprLookupPub (clamp (realDagBytes s)) = rcprPubOfIdx idx := by
    unfold rcprLookupPub; rw [hidx]; rfl
  exact ⟨hid, dagAt_dhPk_interp hs.2 (by rw [real_pub_of_secretIdx hReal hidx, ← hlkp, ← hv])
    (by rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtReal_dh {interp S g pts} (hReal : RealPrimsMatch interp)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .dh pk1_id s2_id)
    (hop_pk1 : dagOp pk1_id = .dhPk s1_id) (hop_pk2 : dagOp pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape dagOp dagSize s1_id) (hsh2 : sk2 = dagShape dagOp dagSize s2_id)
    (hs1 : TermAtReal interp S g pts sk1 s1_id) (hp1 : TermAtReal interp S g pts (dhPk sk1) pk1_id)
    (hs2 : TermAtReal interp S g pts sk2 s2_id) (hp2 : TermAtReal interp S g pts (dhPk sk2) pk2_id) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk sk1) sk2) id := by
  subst hsh1 hsh2
  have hbpk1 := bytesOkReal_of_lt hp1.1; rw [hop_pk1] at hbpk1
  simp only [dagOpBytesOkReal, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hbpk1
  obtain ⟨⟨i1, hi1⟩, hv_pk1⟩ := hbpk1
  have hbpk2 := bytesOkReal_of_lt hp2.1; rw [hop_pk2] at hbpk2
  simp only [dagOpBytesOkReal, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hbpk2
  obtain ⟨⟨i2, hi2⟩, hv_pk2⟩ := hbpk2
  have hpk1_idx : realDagBytes pk1_id = rcprPubOfIdx i1 := by rw [hv_pk1]; unfold rcprLookupPub; rw [hi1]; rfl
  have hpk2_idx : realDagBytes pk2_id = rcprPubOfIdx i2 := by rw [hv_pk2]; unfold rcprLookupPub; rw [hi2]; rfl
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; dsimp only [dagOpBytesOkReal] at hbok
  rw [hv_pk1, rcprPointIdx_rcprLookupPub, hi2, hi1] at hbok
  obtain ⟨hhit, hbok_eq⟩ := Bool.and_eq_true_iff.mp hbok
  have hlkp_id : realDagBytes id = rcprDhByIdx i2 i1 := beq_iff_eq.mp hbok_eq
  have hsh_pk1 : dagShape dagOp dagSize pk1_id = dhPk (dagShape dagOp dagSize s1_id) := by
    rw [dagShape_unfold topo_real hp1.1]; simp only [evalDagShapeAux, hop_pk1]; rfl
  have hsh_pk2 : dagShape dagOp dagSize pk2_id = dhPk (dagShape dagOp dagSize s2_id) := by
    rw [dagShape_unfold topo_real hp2.1]; simp only [evalDagShapeAux, hop_pk2]; rfl
  have hsh_id : DY.DiffieHellman.dh (dhPk (dagShape dagOp dagSize s1_id)) (dagShape dagOp dagSize s2_id) =
      dagShape dagOp dagSize id := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]
    change _ = DY.DiffieHellman.dh (dagShape dagOp dagSize pk1_id) (dagShape dagOp dagSize s2_id); rw [hsh_pk1]
  exact ⟨hid, dagAt_dh_dhPk_interp hs1.2 ⟨hp1.2.1, hp1.2.2.1.trans hsh_pk1, hp1.2.2.2⟩
    hs2.2 ⟨hp2.2.1, hp2.2.2.1.trans hsh_pk2, hp2.2.2.2⟩
    (by rw [real_dh_of_idx hReal hi2 hpk1_idx hhit, ← hlkp_id])
    (by rw [real_dh_of_idx hReal hi1 hpk2_idx ((RealDagBase.rcprDhPairOk_symm i2 i1).symm.trans hhit),
            rcprDhByIdx_comm, ← hlkp_id])
    hsh_id (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtReal_dh_symm {interp S g pts} (hReal : RealPrimsMatch interp)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .dh pk1_id s2_id)
    (hop_pk1 : dagOp pk1_id = .dhPk s1_id) (hop_pk2 : dagOp pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape dagOp dagSize s1_id) (hsh2 : sk2 = dagShape dagOp dagSize s2_id)
    (hs1 : TermAtReal interp S g pts sk1 s1_id) (hp1 : TermAtReal interp S g pts (dhPk sk1) pk1_id)
    (hs2 : TermAtReal interp S g pts sk2 s2_id) (hp2 : TermAtReal interp S g pts (dhPk sk2) pk2_id) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk sk2) sk1) id := by
  rw [DY.DiffieHellman.dh_commutes]
  exact termAtReal_dh hReal hid hop hop_pk1 hop_pk2 hsh1 hsh2 hs1 hp1 hs2 hp2

theorem termAtReal_kdf {interp S g pts} (hReal : RealPrimsMatch interp)
    {a b : Bytes} {a_id b_id id : Nat} (hid : id < dagSize) (hop : dagOp id = .kdf a_id b_id)
    (ha : TermAtReal interp S g pts a a_id) (hb : TermAtReal interp S g pts b b_id) :
    TermAtReal interp S g pts (DY.KdfExtract.kdfExtract a b) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_kdf_real hReal ha.2 hb.2 ((hmacSha256Fast_eq_realDagTabled _ _).trans hbok.symm)
    (by rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtReal_trunc8 {interp S g pts} {a : Bytes} {a_id id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .trunc8 a_id) (ha : TermAtReal interp S g pts a a_id) :
    TermAtReal interp S g pts (DY.Trunc.trunc8 a) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_trunc8 ha.2 hbok.symm
    (by rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelf hid fun _ => by rw [hop]; rfl)⟩

private theorem interp_aesEnc_eq_rcprAesPerm {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {k iv pt : HwBytes} (hk : k.length = 32) (hiv : 16 ≤ iv.length) :
    (interp aesCbcEncryptSymbol [pt, k, iv.take 16]).getD [] = rcprAesPerm k (iv.take 16) pt := by
  rw [hReal.2.1 pt k (iv.take 16) hk (by simp [Nat.min_eq_left hiv]), Option.getD_some]; rfl

theorem termAtReal_symEncPt {interp S g pts} (hReal : RealPrimsMatch interp)
    {k iv : Bytes} {k_id iv_id ptTs id : Nat} {ptBs : HwBytes}
    (hid : id < dagSize) (hop : dagOp id = .symEncPt k_id iv_id ptTs ptBs)
    (hk : TermAtReal interp S g pts k k_id) (hiv : TermAtReal interp S g pts iv iv_id)
    (hpt_mem : randTerm ptTs 32 ∈ pts) (hσ : g.σ ptTs 32 = ptBs) (hlen : ptBs.length < 8) :
    TermAtReal interp S g pts (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok
  simp only [dagOpBytesOkReal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbok
  obtain ⟨⟨hk_len, hiv_len⟩, hv⟩ := hbok
  exact ⟨hid, dagAt_symEncPt_interp hk.2 hiv.2 hσ (safeMemoReal_plaintext hpt_mem (hσ ▸ hlen))
    (by rw [interp_aesEnc_eq_rcprAesPerm hReal hk_len hiv_len, ← rcprAesPermFast_eq, ← hv])
    (by rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtReal_trWire {interp S g pts} {rk ct pq : Bytes} {cnt prev : UInt32}
    {rk_id ct_id pq_id id : Nat} {addr : HwBytes}
    (hid : id < dagSize) (hop : dagOp id = .trWire messageVersion rk_id cnt prev ct_id pq_id addr)
    (hrk : TermAtReal interp S g pts rk rk_id) (hct : TermAtReal interp S g pts ct ct_id)
    (hpq : TermAtReal interp S g pts pq pq_id) (haddr : g.addr (trHonestWireMsg rk cnt prev ct pq) = addr) :
    TermAtReal interp S g pts (trHonestWireMsg rk cnt prev ct pq) id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_trWire hrk.2 hct.2 hpq.2 haddr hbok.symm
    (by rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelf hid fun h => by cases h.symm.trans (assumedInjective_trWire _ _ _ _ _ _ _))⟩

theorem termAtReal_kemEncap {interp S g pts} (hReal : RealPrimsMatch interp)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hid1 : id1 < dagSize) (hop1 : dagOp id1 = .kemEncap p_id e_id)
    (hid2 : id2 < dagSize) (hop2 : dagOp id2 = .kemSS p_id e_id)
    (hp : TermAtReal interp S g pts pk p_id) (he : TermAtReal interp S g pts e e_id) :
    TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  have hbok1 := bytesOkReal_of_lt hid1; rw [hop1] at hbok1
  simp only [dagOpBytesOkReal, Bool.and_eq_true, beq_iff_eq] at hbok1
  obtain ⟨⟨hpk_bs, he_bs⟩, hv1⟩ := hbok1
  have hbok2 := bytesOkReal_of_lt hid2; rw [hop2] at hbok2
  simp only [dagOpBytesOkReal, Bool.and_eq_true, beq_iff_eq] at hbok2
  obtain ⟨_, hv2⟩ := hbok2
  have hpk_eq : realDagBytes p_id = rcprSetup.kyberPk := hpk_bs.trans rcprKyberPk_eq.symm
  have he_eq : realDagBytes e_id = Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0KyberEnt :=
    he_bs.trans ev0KyberEnt_eq_e1.symm
  have helen : (realDagBytes e_id).length = 32 := he_eq ▸ ev0_coins_facts.2.2.2.1
  have henc := interp_kyberEncaps_rcpr hReal
  exact ⟨⟨hid1, dagAt_kemEncap_interp hp.2 he.2 helen
      (by rw [hpk_eq, he_eq, henc, Option.getD_some, List.take_left' compKyberCt1_length, ← hv1])
      (by rw [dagShape_unfold topo_real hid1]; simp only [evalDagShapeAux, hop1]; rfl)
      (mkSelf hid1 fun _ => by rw [hop1]; rfl)⟩,
    ⟨hid2, dagAt_kemSS_interp hp.2 he.2 helen
      (by rw [hpk_eq, he_eq, henc, Option.getD_some, List.drop_left' compKyberCt1_length, ← hv2])
      (by rw [dagShape_unfold topo_real hid2]; simp only [evalDagShapeAux, hop2]; rfl)
      (mkSelf hid2 fun _ => by rw [hop2]; rfl)⟩⟩

theorem termAtReal_of_opaque {interp S g pts} {b : Bytes} {v : HwBytes} {id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .lit v)
    (hbs : (gamma' interp S g b).bytes = v) (hsh_b : (gamma' interp S g b).shape = litOf v)
    (hsm : SafeMemoReal interp S g pts b) : TermAtReal interp S g pts b id := by
  have hbok := bytesOkReal_of_lt hid; rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape dagOp dagSize id = litOf v := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]
  exact ⟨hid, hbs.trans hbok.symm, hsh_b.trans hsh.symm, hsm⟩

theorem safeMemoReal_kemPk {interp S g pts} {sk : Bytes} (hsk : SafeMemoReal interp S g pts sk) :
    SafeMemoReal interp S g pts (DY.PQKem.kemPk sk) := (opaque_kemPk hsk).2.1

theorem safeMemoReal_spqrInit {interp S g pts} {k p : Bytes}
    (hk : SafeMemoReal interp S g pts k) (hp : SafeMemoReal interp S g pts p) :
    SafeMemoReal interp S g pts (DY.Spqr.spqrInit k p) := (opaque_spqrInit hk hp).1

theorem safeMemoReal_spqrSend {interp S g pts} {st coins : Bytes}
    (hst : SafeMemoReal interp S g pts st) (hc : SafeMemoReal interp S g pts coins) :
    SafeMemoReal interp S g pts (DY.Spqr.spqrSend st coins).1 ∧
    SafeMemoReal interp S g pts (DY.Spqr.spqrSend st coins).2.1 ∧
    SafeMemoReal interp S g pts (DY.Spqr.spqrSend st coins).2.2 :=
  memoP_spqrSend (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩)) hst hc

theorem safeMemoReal_spqrRecvState_pack {interp S g pts} {st msg : Bytes}
    (hst : SafeMemoReal interp S g pts st) (hm : SafeMemoReal interp S g pts msg) :
    SafeMemoReal interp S g pts (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF Bytes).pack) :=
  memoP_spqrRecvState hst hm

/-! ## 3. Bool-Checked `TermAtReal` Helpers & Trial Builders -/

theorem termAtReal_lit_b {interp S g pts} {ba : ByteArray} {id : Nat}
    (hok : (decide (id < dagSize) && isLitOp (dagOp id) (DY.Libsignal.Composed.Refinement.ofByteArray ba)) = true) :
    TermAtReal interp S g pts (DY.Literal.literalToBytes ba) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact termAtReal_lit hok.1 (lit_of_isLitOp hok.2)

theorem termAtReal_strLit {interp S g pts} {s : String} {id : Nat} (hid : id < dagSize)
    (hop : isLitOp (dagOp id) (DY.Libsignal.Composed.Refinement.ofByteArray s.toList.utf8Encode) = true) :
    TermAtReal interp S g pts (lit s) id := by
  have hs : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact termAtReal_lit hid (by rw [hs]; exact lit_of_isLitOp hop)

theorem termAtReal_litOf_b {interp S g pts} {id : Nat} {bs : HwBytes}
    (hid : id < dagSize) (hop : isLitOp (dagOp id) bs = true) :
    TermAtReal interp S g pts (litOf bs) id := termAtReal_litOf hid (lit_of_isLitOp hop)

theorem termAtReal_rand_b {interp S g pts} {ts sz id : Nat} (hσ : g.σ ts sz = realDagBytes id)
    (hok : (decide (id < dagSize) && isRandOp (dagOp id) ts sz) = true) :
    TermAtReal interp S g pts (randTerm ts sz) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtReal_rand hok.1
    (by cases h : dagOp id <;> simp [isRandOp, h] at hok; obtain ⟨rfl, rfl⟩ := hok.2; rfl) hσ

theorem termAtReal_concat_b {interp S g pts} {a b : Bytes} {la rb id : Nat}
    (hok : (decide (id < dagSize) && isConcatOp (dagOp id) la rb) = true)
    (ha : TermAtReal interp S g pts a la) (hb : TermAtReal interp S g pts b rb) :
    TermAtReal interp S g pts (DY.Concat.concat a b) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtReal_concat hok.1
    (by cases h : dagOp id <;> simp [isConcatOp, h] at hok; obtain ⟨rfl, rfl⟩ := hok.2; rfl) ha hb

theorem termAtReal_dhPk_b {interp S g pts} (hReal : RealPrimsMatch interp) {sk : Bytes} {s id : Nat}
    (hok : (decide (id < dagSize) && isDhPkOp (dagOp id) s) = true)
    (hs : TermAtReal interp S g pts sk s) : TermAtReal interp S g pts (dhPk sk) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtReal_dhPk hReal hok.1 (by cases h : dagOp id <;> simp [isDhPkOp, h] at hok; rw [hok.2]) hs

private theorem unpack_checkDhRand_real {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true) :
    id < dagSize ∧ s1 < dagSize ∧ s2 < dagSize ∧ dagOp id = .dh pk1 s2 ∧
    dagOp pk1 = .dhPk s1 ∧ dagOp pk2 = .dhPk s2 ∧ dagOp s1 = .rand ts1 32 ∧ dagOp s2 = .rand ts2 32 := by
  unfold checkDhRand at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hid, hs1⟩, hs2⟩, hd⟩, hpk1⟩, hpk2⟩, hr1⟩, hr2⟩ := hok
  exact ⟨hid, hs1, hs2,
    by cases h : dagOp id <;> simp [HandshakeWalk.isDhOp, h] at hd; obtain ⟨rfl, rfl⟩ := hd; rfl,
    by cases h : dagOp pk1 <;> simp [isDhPkOp, h] at hpk1; rw [hpk1],
    by cases h : dagOp pk2 <;> simp [isDhPkOp, h] at hpk2; rw [hpk2],
    by cases h : dagOp s1 <;> simp [isRandOp, h] at hr1; obtain ⟨rfl, rfl⟩ := hr1; rfl,
    by cases h : dagOp s2 <;> simp [isRandOp, h] at hr2; obtain ⟨rfl, rfl⟩ := hr2; rfl⟩

theorem termAtReal_dh_b {interp S g pts} (hReal : RealPrimsMatch interp)
    {s1 pk1 s2 pk2 id ts1 ts2 : Nat} (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true)
    (hs1 : TermAtReal interp S g pts (randTerm ts1 32) s1) (hp1 : TermAtReal interp S g pts (dhPk (randTerm ts1 32)) pk1)
    (hs2 : TermAtReal interp S g pts (randTerm ts2 32) s2) (hp2 : TermAtReal interp S g pts (dhPk (randTerm ts2 32)) pk2) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk (randTerm ts1 32)) (randTerm ts2 32)) id := by
  obtain ⟨hid, hs1_lt, hs2_lt, hd, hpk1, hpk2, hr1, hr2⟩ := unpack_checkDhRand_real hok
  exact termAtReal_dh hReal hid hd hpk1 hpk2
    (randTerm_eq_realDagShape hs1_lt hr1) (randTerm_eq_realDagShape hs2_lt hr2) hs1 hp1 hs2 hp2

theorem termAtReal_dh_symm_b {interp S g pts} (hReal : RealPrimsMatch interp)
    {s1 pk1 s2 pk2 id ts1 ts2 : Nat} (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true)
    (hs1 : TermAtReal interp S g pts (randTerm ts1 32) s1) (hp1 : TermAtReal interp S g pts (dhPk (randTerm ts1 32)) pk1)
    (hs2 : TermAtReal interp S g pts (randTerm ts2 32) s2) (hp2 : TermAtReal interp S g pts (dhPk (randTerm ts2 32)) pk2) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk (randTerm ts2 32)) (randTerm ts1 32)) id := by
  obtain ⟨hid, hs1_lt, hs2_lt, hd, hpk1, hpk2, hr1, hr2⟩ := unpack_checkDhRand_real hok
  exact termAtReal_dh_symm hReal hid hd hpk1 hpk2
    (randTerm_eq_realDagShape hs1_lt hr1) (randTerm_eq_realDagShape hs2_lt hr2) hs1 hp1 hs2 hp2

theorem termAtReal_kdf_b {interp S g pts} (hReal : RealPrimsMatch interp)
    {salt ikm : Bytes} {s i id : Nat} (hok : (decide (id < dagSize) && isKdfOp (dagOp id) s i) = true)
    (hs : TermAtReal interp S g pts salt s) (hi : TermAtReal interp S g pts ikm i) :
    TermAtReal interp S g pts (DY.KdfExtract.kdfExtract salt ikm) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtReal_kdf hReal hok.1
    (by cases h : dagOp id <;> simp [isKdfOp, h] at hok; obtain ⟨rfl, rfl⟩ := hok.2; rfl) hs hi

theorem termAtReal_kemEncap_b {interp S g pts} (hReal : RealPrimsMatch interp)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hok : (decide (id1 < dagSize) && isKemEncapOp (dagOp id1) p_id e_id &&
            decide (id2 < dagSize) && isKemSSOp (dagOp id2) p_id e_id) = true)
    (hp : TermAtReal interp S g pts pk p_id) (he : TermAtReal interp S g pts e e_id) :
    TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hid1, hop1⟩, hid2⟩, hop2⟩ := hok
  exact termAtReal_kemEncap hReal hid1
    (by cases h : dagOp id1 <;> simp [isKemEncapOp, h] at hop1; obtain ⟨rfl, rfl⟩ := hop1; rfl)
    hid2 (by cases h : dagOp id2 <;> simp [isKemSSOp, h] at hop2; obtain ⟨rfl, rfl⟩ := hop2; rfl) hp he

theorem wmkInfo_termAtReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) :
    TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) wmkInfo1Id ∧
    TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) wmkInfo2Id ∧
    TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) wmkInfo3Id := by
  have tlbl : TermAtReal interp S g pts (lit "WhisperMessageKeys") 11 := termAtReal_strLit (by decide) (by decide +kernel)
  exact ⟨termAtReal_concat_b (by decide +kernel) tlbl (termAtReal_lit_b (id := 2) (by decide +kernel)),
         termAtReal_concat_b (by decide +kernel) tlbl (termAtReal_lit_b (id := 3) (by decide +kernel)),
         termAtReal_concat_b (by decide +kernel) tlbl (termAtReal_lit_b (id := 4) (by decide +kernel))⟩

theorem termAtReal_computeMac {interp S g pts} (hReal : RealPrimsMatch interp)
    {mk pIk mIk w : Bytes} {mk_id pIk_id mIk_id w_id c1_id c2_id h_id t_id : Nat}
    (hc1 : c1_id < dagSize ∧ dagOp c1_id = .concat mIk_id w_id)
    (hc2 : c2_id < dagSize ∧ dagOp c2_id = .concat pIk_id c1_id)
    (hh : h_id < dagSize ∧ dagOp h_id = .kdf mk_id c2_id)
    (ht : t_id < dagSize ∧ dagOp t_id = .trunc8 h_id)
    (hmk : TermAtReal interp S g pts mk mk_id) (hpIk : TermAtReal interp S g pts pIk pIk_id)
    (hmIk : TermAtReal interp S g pts mIk mIk_id) (hw : TermAtReal interp S g pts w w_id) :
    TermAtReal interp S g pts (computeMac mk pIk mIk w) t_id :=
  termAtReal_trunc8 ht.1 ht.2 (termAtReal_kdf hReal hh.1 hh.2 hmk
    (termAtReal_concat hc2.1 hc2.2 hpIk (termAtReal_concat hc1.1 hc1.2 hmIk hw)))

theorem termAtReal_trMsgKeys {interp S g pts} (hReal : RealPrimsMatch interp)
    {salt seed : Bytes} {info1_id info2_id info3_id salt_id seed_id prk_id ck_id c2_id mk_id c3_id iv_id : Nat}
    (hi1 : TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) info1_id)
    (hi2 : TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) info2_id)
    (hi3 : TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) info3_id)
    (hprk : prk_id < dagSize ∧ dagOp prk_id = .kdf salt_id seed_id)
    (hck : ck_id < dagSize ∧ dagOp ck_id = .kdf prk_id info1_id)
    (hc2 : c2_id < dagSize ∧ dagOp c2_id = .concat ck_id info2_id)
    (hmk : mk_id < dagSize ∧ dagOp mk_id = .kdf prk_id c2_id)
    (hc3 : c3_id < dagSize ∧ dagOp c3_id = .concat mk_id info3_id)
    (hiv : iv_id < dagSize ∧ dagOp iv_id = .kdf prk_id c3_id)
    (hsalt : TermAtReal interp S g pts salt salt_id) (hseed : TermAtReal interp S g pts seed seed_id) :
    TermAtReal interp S g pts (trMsgKeys salt seed).cipherKey ck_id ∧
    TermAtReal interp S g pts (trMsgKeys salt seed).macKey mk_id ∧
    TermAtReal interp S g pts (trMsgKeys salt seed).iv iv_id := by
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac; dsimp only
  have tprk := termAtReal_kdf hReal hprk.1 hprk.2 hsalt hseed
  have tck := termAtReal_kdf hReal hck.1 hck.2 tprk hi1
  have tmk := termAtReal_kdf hReal hmk.1 hmk.2 tprk (termAtReal_concat hc2.1 hc2.2 tck hi2)
  exact ⟨tck, tmk, termAtReal_kdf hReal hiv.1 hiv.2 tprk (termAtReal_concat hc3.1 hc3.2 tmk hi3)⟩

theorem safeMemoReal_trialTerms {interp S g pts} {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeMemoReal interp S g pts t)
    (hct : SafeMemoReal interp S g pts msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoReal interp S g pts (trMsgKeys salt seed).cipherKey ∧
      SafeMemoReal interp S g pts (trMsgKeys salt seed).macKey ∧
      SafeMemoReal interp S g pts (trMsgKeys salt seed).iv ∧
      SafeMemoReal interp S g pts (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoReal interp S g pts t :=
  memoP_trialTerms hextra hct hbody

/-! ## 4. `SafeMemo2Real` & `TRState` Serialization Closure -/

def SafeEntry2Real (pts : List Bytes) (x : Bytes × Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧ (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ id < dagSize, x.2.1 = dagShape dagOp dagSize id ∧ x.2.2 = realDagBytes id ∧
    (assumedInjective x.1 = true → (dagOp id).isAI = true))

def SafeMemo2Real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry2Real pts) b

theorem safeMemoReal_toSafeMemo2Real {interp S g pts} {b : Bytes}
    (h : SafeMemoReal interp S g pts b) : SafeMemo2Real interp S g pts b := fun x hx =>
  match h x hx with
  | .inl hpt => .inl hpt
  | .inr (.inl ⟨hnai, .inl hlt⟩) => .inr (.inl ⟨hnai, .inl hlt⟩)
  | .inr (.inl ⟨hnai, .inr ⟨_, hd⟩⟩) => .inr (.inl ⟨hnai, .inr ⟨x.2.2.take (x.2.2.length - 2), by rw [← hd, List.take_append_drop]⟩⟩)
  | .inr (.inr hdag) => .inr (.inr hdag)

theorem not_memoCollisionOn_of_safeMemo2_real
    {interp S g} {known : Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List Bytes}
    (hPref : ∀ t ∈ prefixTerms r0 tr vis, SafeMemo2Real interp S g (plaintextTerms vis ++ newPts) t)
    (hNew : ∀ t ∈ newTerms, SafeMemo2Real interp S g (plaintextTerms vis ++ newPts) t) :
    ¬ MemoCollisionOn interp r0 S g known tr vis newTerms newPts :=
  not_memoCollisionOn_of_dagSafeEntry2
    (fun {_} hid hai => by
      have hn := realDag_nodes_ok _ hid; unfold dagNodeOkReal at hn
      simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
        hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.2.1)
    realDag_no_ai_0100_sfx realDag_no_collision hPref hNew

theorem safeMemoReal_bool_serialize {interp S g pts} (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      SafeMemoReal interp S g pts u :=
  memoP_bool_serialize (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩)) b

theorem safeMemoReal_slowNat_serialize {interp S g pts} :
    ∀ (n : Nat) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      SafeMemoReal interp S g pts u :=
  memoP_slowNat_serialize (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩))

theorem safeMemoReal_slowString_party {interp S g pts} {p : String}
    (hp : p = "alice" ∨ p = "bob") :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize p,
      SafeMemoReal interp S g pts u :=
  memoP_slowString_party (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩)) hp

theorem safeMemoReal_uint32_serialize {interp S g pts} (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x,
      SafeMemoReal interp S g pts u :=
  memoP_uint32_serialize (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩)) x

theorem safeMemo2Real_recvTail {interp S g pts} {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    SafeMemo2Real interp S g pts (recvTailTerm c) ∧
      [0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c) :=
  memoP_recvTail
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩))
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inr h2⟩)) hr

theorem safeMemo2Real_trState_of_dr {interp S g pts}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant) (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoReal interp S g pts ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      SafeMemoReal interp S g pts u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      SafeMemoReal interp S g pts c.ratchetKey ∧ SafeMemoReal interp S g pts c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast) (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemo2Real interp S g pts (DY.Comparse.serialize ls) :=
  memoP_trState_of_dr
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩))
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inr h2⟩))
    hpart hdr hp_party hp_peer
    (safeMemoReal_toSafeMemo2Real hspqr)
    (fun u hu => safeMemoReal_toSafeMemo2Real (hcore u hu))
    (fun c hc => ⟨safeMemoReal_toSafeMemo2Real (hrecv c hc).1,
                  safeMemoReal_toSafeMemo2Real (hrecv c hc).2⟩)
    hlast hrIdx

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
