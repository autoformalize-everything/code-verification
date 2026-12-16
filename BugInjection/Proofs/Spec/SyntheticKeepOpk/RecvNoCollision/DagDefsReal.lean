/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDefs
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
import BugInjection.Proofs.Spec.Common.RealDagTermKit
import BugInjection.Proofs.Spec.Common443.CompC2KdfInjRest
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
# Real-Primitive Certified DAG Combinators and `SafeMemo2R` (`DagDefsReal.lean`)
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion lit litByte hmac
   hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys kdfCk computeMac)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost VisEntry TrialCtx trialTerms
   gamma' gamma randTerm litOf clamp trWireBytes assumedInjective MemoCollisionOn
   prefixTerms plaintextTerms)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberPk)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo (MemoOK)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown (assumedInjective_lit)
open Symbolic.BugInjection.Proofs.Common443.CompC2KdfInjRest (assumedInjective_concat assumedInjective_trWire)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_trWireMsg gamma'_trunc8 gamma_concat)
open Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit
  (memoP_lit_short memoP_symDec memoP_trialTerms memoP_recvTail memoP_trState_of_dr)
open Symbolic.BugInjection.Proofs.Common.RealDagTermKit
  (DagAt dagAt_lit dagAt_rand dagAt_concat dagAt_dhPk_interp dagAt_dh_dhPk_interp
   dagAt_kdf_interp dagAt_trunc8 dagAt_symEncPt_interp dagAt_trWire
   dagAt_kemEncap_interp dagAt_kemSS_interp memoP_plaintext opaque_kemPk opaque_spqrInit
   memoP_spqrRecvState memoP_spqrSend not_memoCollisionOn_of_dagSafeEntry2)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encMsg recvSt)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0
  (keepOpkSecretIdx keepOpkLookupPub keepOpkLookupDh keepOpkAesPerm
   keepOpkKyberE0 keepOpkKyberE1 keepOpkKyberEncaps)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
  (koDhHitBool koHmacTabled interp_x25519Pub_of_secretIdx interp_x25519Dh_of_hit
   hmac_real_eq_koHmacTabled interp_aesEnc_eq_keepOpkAesPerm interp_kyberEncaps_real_ko)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs
  (DagOp evalDagShapeAux dagShape dagShape_unfold keepOpkLookupDh_comm SafeEntry SafeEntry2
   append_inj_right_len trWireBytes_canonical_pq_inj)

/-! ## 1. Per-Node Real-Primitive Table-Hit Certificate -/

def dagOpBytesRealOk (bytesOf : Nat → HwBytes) (id : Nat) (op : DagOp) : Bool :=
  let v := bytesOf id
  match op with
  | .rand _ sz => decide (sz ≠ 0)
  | .lit bs => v == bs
  | .concat l r => v == bytesOf l ++ bytesOf r
  | .dhPk s => v == keepOpkLookupPub (clamp (bytesOf s))
  | .dh pk sk => v == keepOpkLookupDh (clamp (bytesOf sk)) (bytesOf pk)
  | .kdf a b => v == koHmacTabled (bytesOf a) (bytesOf b)
  | .symEncPt k iv _ ptBs => v == keepOpkAesPerm (bytesOf k) ((bytesOf iv).take 16) ptBs
  | .trunc8 a => v == (bytesOf a).take 8
  | .trWire ver rk cnt prev ct pq addr =>
      v == trWireBytes addr canonicalVariation
        { version := ver.toNat, ratchetKey := bytesOf rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bytesOf ct } (bytesOf pq)
  | .kemEncap _ e => decide ((bytesOf e).length = 32) && v == (keepOpkKyberEncaps (bytesOf e)).take 1568
  | .kemSS _ e => decide ((bytesOf e).length = 32) && v == (keepOpkKyberEncaps (bytesOf e)).drop 1568

def dagNodeRealOk (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes) (id : Nat) : Bool :=
  match opOf id with
  | .dhPk s => (keepOpkSecretIdx (clamp (bytesOf s))).isSome
  | .dh pk1 s2 =>
      koDhHitBool (clamp (bytesOf s2)) (bytesOf pk1) &&
      match opOf pk1 with
      | .dhPk s1 => koDhHitBool (clamp (bytesOf s1)) (keepOpkLookupPub (clamp (bytesOf s2)))
      | _ => false
  | .kdf a b => koHmacTabled (bytesOf a) (bytesOf b) == bytesOf id
  | .symEncPt k iv _ _ => decide ((bytesOf k).length = 32 ∧ 16 ≤ (bytesOf iv).length)
  | .kemEncap p e | .kemSS p e =>
      (bytesOf p == compKyberPk) && ((bytesOf e == keepOpkKyberE0) || (bytesOf e == keepOpkKyberE1))
  | _ => true

def dagNodeRealFullOk (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes) (id : Nat) : Bool :=
  let op := opOf id; let v := bytesOf id
  op.childrenLt id && decide (v.length < 2048) && dagOpBytesRealOk bytesOf id op && dagNodeRealOk opOf bytesOf id &&
  (!op.isAI || (decide (8 ≤ v.length) && !(decide (38 ≤ v.length) && (v.drop (v.length - 2) == [0x01#8, 0x00#8]))))

/-! ## 2. Real-Primitive `SafeMemoR` and `TermAtR` -/

def SafeMemoR (interp : ExternInterpretation) (dagSize : Nat)
    (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry dagSize opOf bytesOf pts) b

def TermAtR (interp : ExternInterpretation) (dagSize : Nat)
    (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) (b : Bytes) (id : Nat) : Prop :=
  id < dagSize ∧ (gamma' interp S g b).bytes = bytesOf id ∧
  (gamma' interp S g b).shape = dagShape opOf dagSize id ∧ SafeMemoR interp dagSize opOf bytesOf S g pts b

theorem TermAtR.safeMemo {interp : ExternInterpretation} {dagSize : Nat}
    {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtR interp dagSize opOf bytesOf S g pts b id) :
    SafeMemoR interp dagSize opOf bytesOf S g pts b := h.2.2.2

theorem TermAtR.gamma_eq {interp : ExternInterpretation} {dagSize : Nat}
    {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtR interp dagSize opOf bytesOf S g pts b id) :
    gamma interp S g b = bytesOf id := h.2.1

section Combinators

variable {interp : ExternInterpretation} {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
variable {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}

theorem safeMemoR_plaintext {ts : Nat} (hmem : randTerm ts 32 ∈ pts) (hlen : (g.σ ts 32).length < 8) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (randTerm ts 32) :=
  memoP_plaintext rfl (Or.inl ⟨hmem, hlen⟩)

theorem safeMemoR_symDec {k iv ct m : Bytes} (hdec : DY.SymEnc.symDec k iv ct = some m)
    (hct : SafeMemoR interp dagSize opOf bytesOf S g pts ct) :
    SafeMemoR interp dagSize opOf bytesOf S g pts m :=
  memoP_symDec hdec hct

theorem safeMemoR_lit_short {ba : ByteArray} (hlen : ba.size < 8) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Literal.literalToBytes ba) :=
  memoP_lit_short (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩)) hlen

private theorem nodes_parts (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true) {id : Nat} (hid : id < dagSize) :
    (opOf id).childrenLt id = true ∧ dagOpBytesRealOk bytesOf id (opOf id) = true ∧ dagNodeRealOk opOf bytesOf id = true := by
  have h := hNodes id hid; unfold dagNodeRealFullOk at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.2, h.1.2⟩

private theorem mkSelfR {id : Nat} {b : Bytes} (hid : id < dagSize)
    (hai : assumedInjective b = true → (opOf id).isAI = true) :
    SafeEntry dagSize opOf bytesOf pts (b, dagShape opOf dagSize id, bytesOf id) :=
  Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)

theorem termAtR_lit (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {ba : ByteArray} {id : Nat} (hid : id < dagSize)
    (hop : opOf id = .lit (DY.Libsignal.Composed.Refinement.ofByteArray ba)) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.Literal.literalToBytes ba) id := by
  have hbok := (nodes_parts hNodes hid).2.1; rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_lit hbok.symm
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop])
    (mkSelfR hid fun h => by rw [assumedInjective_lit] at h; cases h)⟩

theorem termAtR_rand (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {ts sz id : Nat} (hid : id < dagSize) (hop : opOf id = .rand ts sz) (hσ : g.σ ts sz = bytesOf id) :
    TermAtR interp dagSize opOf bytesOf S g pts (randTerm ts sz) id := by
  have hbok := (nodes_parts hNodes hid).2.1; rw [hop] at hbok; simp only [dagOpBytesRealOk, decide_eq_true_eq] at hbok
  exact ⟨hid, dagAt_rand hbok hσ
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop])
    (mkSelfR hid fun _ => by rw [hop]; rfl)⟩

theorem termAtR_concat (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {a b : Bytes} {l r id : Nat} (hid : id < dagSize) (hop : opOf id = .concat l r)
    (ha : TermAtR interp dagSize opOf bytesOf S g pts a l) (hb : TermAtR interp dagSize opOf bytesOf S g pts b r) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.Concat.concat a b) id := by
  have hbok := (nodes_parts hNodes hid).2.1; rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_concat ha.2 hb.2 hbok.symm
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelfR hid fun h => by rw [assumedInjective_concat] at h; cases h)⟩

theorem termAtR_dhPk (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {sk : Bytes} {s id : Nat} (hid : id < dagSize) (hop : opOf id = .dhPk s)
    (hs : TermAtR interp dagSize opOf bytesOf S g pts sk s) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.DiffieHellman.dhPk sk) id := by
  have ⟨_, hbok, hrok⟩ := nodes_parts hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok; unfold dagNodeRealOk at hrok; rw [hop] at hrok
  exact ⟨hid, dagAt_dhPk_interp hs.2 ((interp_x25519Pub_of_secretIdx hReal hrok).trans hbok.symm)
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelfR hid fun _ => by rw [hop]; rfl)⟩

theorem termAtR_dh (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : opOf id = .dh pk1_id s2_id)
    (hop_pk1 : opOf pk1_id = .dhPk s1_id) (hop_pk2 : opOf pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape opOf dagSize s1_id) (hsh2 : sk2 = dagShape opOf dagSize s2_id)
    (hs1 : TermAtR interp dagSize opOf bytesOf S g pts sk1 s1_id)
    (hp1 : TermAtR interp dagSize opOf bytesOf S g pts (DY.DiffieHellman.dhPk sk1) pk1_id)
    (hs2 : TermAtR interp dagSize opOf bytesOf S g pts sk2 s2_id)
    (hp2 : TermAtR interp dagSize opOf bytesOf S g pts (DY.DiffieHellman.dhPk sk2) pk2_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk sk1) sk2) id := by
  subst hsh1 hsh2
  have ⟨_, hbok, hrok⟩ := nodes_parts hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hbpk1 := (nodes_parts hNodes hp1.1).2.1; rw [hop_pk1] at hbpk1; simp only [dagOpBytesRealOk, beq_iff_eq] at hbpk1
  have hbpk2 := (nodes_parts hNodes hp2.1).2.1; rw [hop_pk2] at hbpk2; simp only [dagOpBytesRealOk, beq_iff_eq] at hbpk2
  unfold dagNodeRealOk at hrok; rw [hop] at hrok; dsimp only at hrok; rw [hop_pk1] at hrok
  obtain ⟨hrok1, hrok2⟩ := Bool.and_eq_true_iff.mp hrok
  have hsh_pk1 : dagShape opOf dagSize pk1_id = dhPk (dagShape opOf dagSize s1_id) := by
    rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hp1.1]; simp only [evalDagShapeAux, hop_pk1]; rfl
  have hsh_pk2 : dagShape opOf dagSize pk2_id = dhPk (dagShape opOf dagSize s2_id) := by
    rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hp2.1]; simp only [evalDagShapeAux, hop_pk2]; rfl
  have hsh_id : DY.DiffieHellman.dh (dhPk (dagShape opOf dagSize s1_id)) (dagShape opOf dagSize s2_id) =
      dagShape opOf dagSize id := by
    rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]
    change _ = DY.DiffieHellman.dh (dagShape opOf dagSize pk1_id) (dagShape opOf dagSize s2_id); rw [hsh_pk1]
  exact ⟨hid, dagAt_dh_dhPk_interp hs1.2 ⟨hp1.2.1, hp1.2.2.1.trans hsh_pk1, hp1.2.2.2⟩
    hs2.2 ⟨hp2.2.1, hp2.2.2.1.trans hsh_pk2, hp2.2.2.2⟩
    ((interp_x25519Dh_of_hit hReal hrok1).trans hbok.symm)
    (by rw [hbpk2, interp_x25519Dh_of_hit hReal hrok2, keepOpkLookupDh_comm, ← hbpk1, ← hbok])
    hsh_id (mkSelfR hid fun _ => by rw [hop]; rfl)⟩

theorem termAtR_kdf (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {a b : Bytes} {a_id b_id id : Nat} (hid : id < dagSize) (hop : opOf id = .kdf a_id b_id)
    (ha : TermAtR interp dagSize opOf bytesOf S g pts a a_id) (hb : TermAtR interp dagSize opOf bytesOf S g pts b b_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.KdfExtract.kdfExtract a b) id := by
  have hrok := (nodes_parts hNodes hid).2.2; unfold dagNodeRealOk at hrok; rw [hop] at hrok
  exact ⟨hid, dagAt_kdf_interp ha.2 hb.2 ((hmac_real_eq_koHmacTabled hReal _ _).trans (beq_iff_eq.mp hrok))
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelfR hid fun _ => by rw [hop]; rfl)⟩

theorem termAtR_trunc8 (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {a : Bytes} {a_id id : Nat} (hid : id < dagSize) (hop : opOf id = .trunc8 a_id)
    (ha : TermAtR interp dagSize opOf bytesOf S g pts a a_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.Trunc.trunc8 a) id := by
  have hbok := (nodes_parts hNodes hid).2.1; rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_trunc8 ha.2 hbok.symm
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelfR hid fun _ => by rw [hop]; rfl)⟩

theorem termAtR_symEncPt (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {k iv : Bytes} {k_id iv_id ptTs id : Nat} {ptBs : HwBytes}
    (hid : id < dagSize) (hop : opOf id = .symEncPt k_id iv_id ptTs ptBs)
    (hk : TermAtR interp dagSize opOf bytesOf S g pts k k_id) (hiv : TermAtR interp dagSize opOf bytesOf S g pts iv iv_id)
    (hpt_mem : randTerm ptTs 32 ∈ pts) (hσ : g.σ ptTs 32 = ptBs) (hlen : ptBs.length < 8) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) id := by
  have ⟨_, hbok, hrok⟩ := nodes_parts hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok; unfold dagNodeRealOk at hrok; rw [hop] at hrok
  obtain ⟨hk_len, hiv_len⟩ := of_decide_eq_true hrok
  exact ⟨hid, dagAt_symEncPt_interp hk.2 hiv.2 hσ (safeMemoR_plaintext hpt_mem (hσ ▸ hlen))
    ((interp_aesEnc_eq_keepOpkAesPerm hReal hk_len hiv_len).trans hbok.symm)
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelfR hid fun _ => by rw [hop]; rfl)⟩

theorem termAtR_trWire (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {rk ct pq : Bytes} {cnt prev : UInt32} {rk_id ct_id pq_id id : Nat} {addr : HwBytes}
    (hid : id < dagSize) (hop : opOf id = .trWire messageVersion rk_id cnt prev ct_id pq_id addr)
    (hrk : TermAtR interp dagSize opOf bytesOf S g pts rk rk_id)
    (hct : TermAtR interp dagSize opOf bytesOf S g pts ct ct_id)
    (hpq : TermAtR interp dagSize opOf bytesOf S g pts pq pq_id)
    (haddr : g.addr (trHonestWireMsg rk cnt prev ct pq) = addr) :
    TermAtR interp dagSize opOf bytesOf S g pts (trHonestWireMsg rk cnt prev ct pq) id := by
  have hbok := (nodes_parts hNodes hid).2.1; rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  exact ⟨hid, dagAt_trWire hrk.2 hct.2 hpq.2 haddr hbok.symm
    (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]; rfl)
    (mkSelfR hid fun h => by cases h.symm.trans (assumedInjective_trWire _ _ _ _ _ _ _))⟩

theorem termAtR_kemEncap (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hid1 : id1 < dagSize) (hop1 : opOf id1 = .kemEncap p_id e_id)
    (hid2 : id2 < dagSize) (hop2 : opOf id2 = .kemSS p_id e_id)
    (hp : TermAtR interp dagSize opOf bytesOf S g pts pk p_id) (he : TermAtR interp dagSize opOf bytesOf S g pts e e_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      TermAtR interp dagSize opOf bytesOf S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  have ⟨_, hbok1, hrok1⟩ := nodes_parts hNodes hid1
  rw [hop1] at hbok1; simp only [dagOpBytesRealOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbok1
  have hbok2 := (nodes_parts hNodes hid2).2.1; rw [hop2] at hbok2
  simp only [dagOpBytesRealOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbok2
  unfold dagNodeRealOk at hrok1; rw [hop1] at hrok1; obtain ⟨hpk_b, he_b⟩ := Bool.and_eq_true_iff.mp hrok1
  have henc_ko := interp_kyberEncaps_real_ko hReal (beq_iff_eq.mp hpk_b) he_b
  exact ⟨⟨hid1, dagAt_kemEncap_interp hp.2 he.2 hbok1.1 (by rw [henc_ko, Option.getD_some, ← hbok1.2])
      (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid1]; simp only [evalDagShapeAux, hop1]; rfl)
      (mkSelfR hid1 fun _ => by rw [hop1]; rfl)⟩,
    ⟨hid2, dagAt_kemSS_interp hp.2 he.2 hbok1.1 (by rw [henc_ko, Option.getD_some, ← hbok2.2])
      (by rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid2]; simp only [evalDagShapeAux, hop2]; rfl)
      (mkSelfR hid2 fun _ => by rw [hop2]; rfl)⟩⟩

theorem termAtR_of_opaque (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {b : Bytes} {v : HwBytes} {id : Nat} (hid : id < dagSize) (hop : opOf id = .lit v)
    (hbs : (gamma' interp S g b).bytes = v) (hsh_b : (gamma' interp S g b).shape = litOf v)
    (hsm : SafeMemoR interp dagSize opOf bytesOf S g pts b) :
    TermAtR interp dagSize opOf bytesOf S g pts b id := by
  have hbok := (nodes_parts hNodes hid).2.1; rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id = litOf v := by
    rw [dagShape_unfold (fun i hi => (nodes_parts hNodes hi).1) hid]; simp only [evalDagShapeAux, hop]
  exact ⟨hid, hbs.trans hbok.symm, hsh_b.trans hsh.symm, hsm⟩

theorem safeMemoR_kemPk {sk : Bytes} (hsk : SafeMemoR interp dagSize opOf bytesOf S g pts sk) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.PQKem.kemPk sk) := (opaque_kemPk hsk).2.1

theorem safeMemoR_spqrInit {k p : Bytes} (hk : SafeMemoR interp dagSize opOf bytesOf S g pts k)
    (hp : SafeMemoR interp dagSize opOf bytesOf S g pts p) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrInit k p) := (opaque_spqrInit hk hp).1

theorem safeMemoR_recvSt {st msg : Bytes} (hst : SafeMemoR interp dagSize opOf bytesOf S g pts st)
    (hmsg : SafeMemoR interp dagSize opOf bytesOf S g pts msg) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (recvSt st msg) := memoP_spqrRecvState hst hmsg

theorem safeMemoR_spqrSend {st coins : Bytes}
    (hst : SafeMemoR interp dagSize opOf bytesOf S g pts st) (hc : SafeMemoR interp dagSize opOf bytesOf S g pts coins) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrSend st coins).1 ∧
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrSend st coins).2.1 ∧
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrSend st coins).2.2 :=
  memoP_spqrSend (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩)) hst hc

theorem termAtR_computeMac (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {mk pIk mIk w : Bytes} {mk_id pIk_id mIk_id w_id c1_id c2_id h_id t_id : Nat}
    (hc1 : c1_id < dagSize ∧ opOf c1_id = .concat mIk_id w_id) (hc2 : c2_id < dagSize ∧ opOf c2_id = .concat pIk_id c1_id)
    (hh : h_id < dagSize ∧ opOf h_id = .kdf mk_id c2_id) (ht : t_id < dagSize ∧ opOf t_id = .trunc8 h_id)
    (hmk : TermAtR interp dagSize opOf bytesOf S g pts mk mk_id) (hpIk : TermAtR interp dagSize opOf bytesOf S g pts pIk pIk_id)
    (hmIk : TermAtR interp dagSize opOf bytesOf S g pts mIk mIk_id) (hw : TermAtR interp dagSize opOf bytesOf S g pts w w_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (computeMac mk pIk mIk w) t_id :=
  termAtR_trunc8 hNodes ht.1 ht.2 (termAtR_kdf hReal hNodes hh.1 hh.2 hmk
    (termAtR_concat hNodes hc2.1 hc2.2 hpIk (termAtR_concat hNodes hc1.1 hc1.2 hmIk hw)))

theorem termAtR_trMsgKeys (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {salt seed : Bytes} {info1_id info2_id info3_id salt_id seed_id prk_id ck_id c2_id mk_id c3_id iv_id : Nat}
    (hi1 : TermAtR interp dagSize opOf bytesOf S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) info1_id)
    (hi2 : TermAtR interp dagSize opOf bytesOf S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) info2_id)
    (hi3 : TermAtR interp dagSize opOf bytesOf S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) info3_id)
    (hprk : prk_id < dagSize ∧ opOf prk_id = .kdf salt_id seed_id) (hck : ck_id < dagSize ∧ opOf ck_id = .kdf prk_id info1_id)
    (hc2 : c2_id < dagSize ∧ opOf c2_id = .concat ck_id info2_id) (hmk : mk_id < dagSize ∧ opOf mk_id = .kdf prk_id c2_id)
    (hc3 : c3_id < dagSize ∧ opOf c3_id = .concat mk_id info3_id) (hiv : iv_id < dagSize ∧ opOf iv_id = .kdf prk_id c3_id)
    (hsalt : TermAtR interp dagSize opOf bytesOf S g pts salt salt_id) (hseed : TermAtR interp dagSize opOf bytesOf S g pts seed seed_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).cipherKey ck_id ∧
    TermAtR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).macKey mk_id ∧
    TermAtR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).iv iv_id := by
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac; dsimp only
  have tprk := termAtR_kdf hReal hNodes hprk.1 hprk.2 hsalt hseed
  have tck := termAtR_kdf hReal hNodes hck.1 hck.2 tprk hi1
  have tmk := termAtR_kdf hReal hNodes hmk.1 hmk.2 tprk (termAtR_concat hNodes hc2.1 hc2.2 tck hi2)
  exact ⟨tck, tmk, termAtR_kdf hReal hNodes hiv.1 hiv.2 tprk (termAtR_concat hNodes hc3.1 hc3.2 tmk hi3)⟩

theorem safeMemoR_trialTerms {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeMemoR interp dagSize opOf bytesOf S g pts t)
    (hct : SafeMemoR interp dagSize opOf bytesOf S g pts msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).cipherKey ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).macKey ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).iv ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoR interp dagSize opOf bytesOf S g pts t :=
  memoP_trialTerms hextra hct hbody

end Combinators

/-! ## 3. `SafeMemo2R`, `not_memoCollisionOn_of_safeMemo2R`, and `TRState` Serialization -/

section StateSafe

variable {interp : ExternInterpretation} {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}

def SafeMemo2R (interp : ExternInterpretation) (dagSize : Nat)
    (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry2 dagSize opOf bytesOf pts) b

theorem safeMemoR_toSafeMemo2R {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {b : Bytes}
    (h : SafeMemoR interp dagSize opOf bytesOf S g pts b) : SafeMemo2R interp dagSize opOf bytesOf S g pts b := fun x hx => by
  rcases h x hx with hpt | ⟨hnai, hlt | ⟨_, hd⟩⟩ | hdag
  · exact Or.inl hpt
  · exact Or.inr (Or.inl ⟨hnai, Or.inl hlt⟩)
  · exact Or.inr (Or.inl ⟨hnai, Or.inr ⟨x.2.2.take (x.2.2.length - 2), by rw [← hd, List.take_append_drop]⟩⟩)
  · exact Or.inr (Or.inr hdag)

theorem not_memoCollisionOn_of_safeMemo2R
    (hNodes : ∀ id < dagSize, dagNodeRealFullOk opOf bytesOf id = true)
    (hNoColl : ∀ id₁ < dagSize, ∀ id₂ < dagSize, ((opOf id₁).isAI = true ∨ (opOf id₂).isAI = true) → bytesOf id₁ = bytesOf id₂ → id₁ = id₂)
    (hNo0100 : ∀ {id : Nat}, id < dagSize → (opOf id).isAI = true → ¬ ([0x01#8, 0x00#8] <:+ bytesOf id))
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {known : Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List Bytes}
    (hPref : ∀ t ∈ prefixTerms r tr vis, SafeMemo2R interp dagSize opOf bytesOf S g (plaintextTerms vis ++ newPts) t)
    (hNew : ∀ t ∈ newTerms, SafeMemo2R interp dagSize opOf bytesOf S g (plaintextTerms vis ++ newPts) t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts :=
  not_memoCollisionOn_of_dagSafeEntry2
    (fun {_} hid hai => by
      have hn := hNodes _ hid; unfold dagNodeRealFullOk at hn
      simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.2.1)
    hNo0100 hNoColl hPref hNew

theorem safeMemo2R_recvTail {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    SafeMemo2R interp dagSize opOf bytesOf S g pts (recvTailTerm c) ∧ [0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c) :=
  memoP_recvTail
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩))
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inr h2⟩)) hr

theorem safeMemo2R_trState_of_dr {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant) (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob") (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoR interp dagSize opOf bytesOf S g pts ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk, ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid], SafeMemoR interp dagSize opOf bytesOf S g pts u)
    (hrecv : ∀ c ∈ ls₀.state.recv, SafeMemoR interp dagSize opOf bytesOf S g pts c.ratchetKey ∧ SafeMemoR interp dagSize opOf bytesOf S g pts c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast) (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemo2R interp dagSize opOf bytesOf S g pts (DY.Comparse.serialize ls) :=
  memoP_trState_of_dr
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inl h2⟩))
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, Or.inr h2⟩))
    hpart hdr hp_party hp_peer
    (safeMemoR_toSafeMemo2R hspqr)
    (fun u hu => safeMemoR_toSafeMemo2R (hcore u hu))
    (fun c hc => ⟨safeMemoR_toSafeMemo2R (hrecv c hc).1, safeMemoR_toSafeMemo2R (hrecv c hc).2⟩)
    hlast hrIdx

end StateSafe

/-! ## 4. Shapes & Pinning `pqMsg` from `encMsg` Bytes Given `ct` -/

theorem spqrSend_shapesR (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (spqr coins : Bytes) :
    (gamma' interp S g (DY.Spqr.spqrSend spqr coins).2.1).shape = litOf (gamma interp S g (DY.Spqr.spqrSend spqr coins).2.1) ∧
    (gamma' interp S g (DY.Spqr.spqrSend spqr coins).2.2).shape = litOf (gamma interp S g (DY.Spqr.spqrSend spqr coins).2.2) := by
  unfold DY.Spqr.spqrSend; dsimp only; split <;> constructor <;>
    (unfold gamma gamma'; try dsimp only [DY.Spqr.spqrChainKey]
     first
       | rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S) (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]
       | rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S) (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]
       | rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S) (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]
     rfl)

theorem encMsg_pins_pqMsg_of_ct {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {coins pq pt : Bytes} {rk₀ addr₀ pqm₀ ct₀ wire₀ mac₀ : HwBytes}
    (hmsg : gamma interp S g (encMsg st coins pq pt) = wire₀ ++ mac₀) (hmac_len : mac₀.length = 8)
    (hrk : gamma interp S g (dhPk st.dhs) = rk₀)
    (hct : gamma interp S g (DY.SymEnc.symEnc (trMsgKeys pq (kdfCk st.cks).2).cipherKey (trMsgKeys pq (kdfCk st.cks).2).iv pt) = ct₀)
    (haddr : g.addr (trHonestWireMsg (dhPk st.dhs) st.ns st.pn
      (DY.SymEnc.symEnc (trMsgKeys pq (kdfCk st.cks).2).cipherKey (trMsgKeys pq (kdfCk st.cks).2).iv pt)
      (DY.Spqr.spqrSend st.spqr coins).2.2) = addr₀)
    (hwire₀ : trWireBytes addr₀ canonicalVariation
      { version := messageVersion.toNat, ratchetKey := rk₀, counter := st.ns.toNat, previousCounter := st.pn.toNat, ciphertext := ct₀ } pqm₀ = wire₀)
    (hwire₀_lt : wire₀.length < 2048) :
    gamma interp S g (DY.Spqr.spqrSend st.spqr coins).2.2 = pqm₀ := by
  set pqm := (DY.Spqr.spqrSend st.spqr coins).2.2; set keys := trMsgKeys pq (kdfCk st.cks).2
  set wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn (DY.SymEnc.symEnc keys.cipherKey keys.iv pt) pqm
  unfold encMsg at hmsg; rw [gamma_concat] at hmsg
  have hgmac_len : (gamma interp S g (computeMac keys.macKey st.myIk st.peerIk wire)).length = 8 := by
    unfold computeMac hmac gamma
    rw [gamma'_trunc8]
    have hkd := Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound.ms_pack_kdf interp S g
      ⟨keys.macKey, DY.Concat.concat st.myIk (DY.Concat.concat st.peerIk wire)⟩
    change gamma' interp S g (DY.KdfExtract.kdfExtract _ _) = _ at hkd
    dsimp only [DY.Libsignal.Composed.Refinement.node]
    rw [hkd]
    dsimp only [DY.Libsignal.Composed.Refinement.gKdf0,
      DY.Libsignal.Composed.Refinement.concretizeKdf, DY.Libsignal.Composed.Refinement.node]
    rw [List.length_take, length_hmacWith_32]; decide
  obtain ⟨hwire_eq, _⟩ := append_inj_right_len hmsg (hgmac_len.trans hmac_len.symm)
  have hgw : gamma interp S g wire = trWireBytes addr₀ canonicalVariation
      { version := messageVersion.toNat, ratchetKey := rk₀, counter := st.ns.toNat, previousCounter := st.pn.toNat, ciphertext := ct₀ } (gamma interp S g pqm) := by
    unfold gamma; dsimp only [wire, trHonestWireMsg]; rw [gamma'_trWireMsg]
    dsimp only [DY.Libsignal.Composed.Refinement.node]
    change trWireBytes (g.addr wire) canonicalVariation
        { version := messageVersion.toNat, ratchetKey := gamma interp S g (dhPk st.dhs),
          counter := st.ns.toNat, previousCounter := st.pn.toNat,
          ciphertext := gamma interp S g (DY.SymEnc.symEnc keys.cipherKey keys.iv pt) } (gamma interp S g pqm) = _
    rw [haddr, hrk, hct]; rfl
  exact trWireBytes_canonical_pq_inj (hwire₀.symm ▸ hwire₀_lt) (hgw.symm.trans (hwire_eq.trans hwire₀.symm))

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal
