/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWordSpec
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-! # `LeafIO` and op-shape bounds for `atomicSig` (`MacroWordAtomic`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWordAtomic

open _root_.ReductionDsl (Sig Ty Ops atomicSig bits)
open _root_.MainSecurity (BitCodec instBitCodecUnit instBitCodecBool instBitCodecNat
  instBitCodecOption instBitCodecProd instBitCodecSum instBitCodecList instBitCodecVector
  instBitCodecEmpty instBitCodecUInt32 instBitCodecParty instBitCodecPublicKey
  instBitCodecIdentityKey instBitCodecPrivateKey instBitCodecKeyPair instBitCodecChainKey
  instBitCodecMessageKeyGenerator instBitCodecSenderChain instBitCodecReceiverChain
  instBitCodecSessionState instBitCodecGhostState instBitCodecEpochGhost instBitCodecBinState
  instSigCodecAtomic)
open Computational.Proofs.MainSecurity.BitCodecProofs (encodeList)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open _root_.CryptoVerification.E2E (BinState)
open DslBitCodecProofs (tyNodes encode_nat_length_le encodeList_const_length encode_vector_const_length)
open MacroWordSpec (LeafIO)

theorem encodeList_le_sum {α : Type} [BitCodec α] (f : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, (BitCodec.encode x).length + 1 ≤ 768 * f x) →
      (BitCodec.encode l).length ≤ 768 * (l.map f).sum + 1
  | [], _ => by change ([false] : List Bool).length ≤ _; simp
  | x :: xs, h => by
      have ih := encodeList_le_sum f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have := h x List.mem_cons_self
      change (true :: (BitCodec.encode x ++ encodeList xs)).length ≤ _
      change (encodeList xs).length ≤ _ at ih
      rw [List.length_cons, List.length_append, List.map_cons, List.sum_cons]; omega

theorem opt_le {α : Type} [BitCodec α] (c : Nat) (h : ∀ x : α, (BitCodec.encode x).length ≤ c) :
    ∀ o : Option α, (BitCodec.encode o).length ≤ c + 1
  | none => by change ([false] : List Bool).length ≤ _; simp
  | some x => by change (true :: BitCodec.encode x).length ≤ _; have := h x; rw [List.length_cons]; omega

theorem party_len (p : Party) : (BitCodec.encode p).length = 1 := rfl

theorem pk_len (k : PublicKey) : (BitCodec.encode k).length = 256 := by
  change (BitCodec.encode (α := List.Vector (BitVec 8) 32) k.bytes).length = 256
  rw [encode_vector_const_length 8 (fun _ => by simp)]

theorem idk_len (k : IdentityKey) : (BitCodec.encode k).length = 256 := pk_len k.publicKey

theorem sk_len (k : PrivateKey) : (BitCodec.encode k).length = 256 := by
  change (BitCodec.encode (α := List.Vector (BitVec 8) 32) k.bytes).length = 256
  rw [encode_vector_const_length 8 (fun _ => by simp)]

theorem kp_len (k : KeyPair) : (BitCodec.encode k).length = 512 := by
  change (BitCodec.encode k.publicKey ++ BitCodec.encode k.privateKey).length = 512
  rw [List.length_append, pk_len, sk_len]

theorem ck_len (c : ChainKey) : (BitCodec.encode c).length = 288 := by
  change (BitCodec.encode c.key ++ BitCodec.encode c.index).length = 288; simp

theorem sc_len (c : SenderChain) : (BitCodec.encode c).length = 800 := by
  change (BitCodec.encode c.ratchetKey ++ BitCodec.encode c.chainKey).length = 800
  rw [List.length_append, kp_len, ck_len]

theorem bytes_len (l : List (BitVec 8)) : (BitCodec.encode l).length = l.length * 9 + 1 :=
  encodeList_const_length (α := BitVec 8) 8 (fun _ => by simp) l

theorem nat_io (n : Nat) : (BitCodec.encode n).length + 1 ≤ 768 * (bits n / 256 + 1) := by
  have := encode_nat_length_le n; omega

theorem mkg_len (m : MessageKeyGenerator) : (BitCodec.encode m).length = m.seed.length * 9 + 33 := by
  change (BitCodec.encode m.seed ++ BitCodec.encode m.counter).length = _
  rw [List.length_append, bytes_len]; simp

theorem rc_io (rc : ReceiverChain) :
    (BitCodec.encode rc).length + 1 ≤
      768 * (8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum) := by
  change (BitCodec.encode rc.senderRatchetKey ++ (BitCodec.encode rc.chainKey ++ BitCodec.encode rc.messageKeys)).length + 1 ≤ _
  have := opt_le 288 (fun c => (ck_len c).le) rc.chainKey
  have := encodeList_le_sum (fun mk : MessageKeyGenerator => (mk.seed.length + 31) / 32 + 2)
    rc.messageKeys (fun mk _ => by rw [mkg_len]; omega)
  rw [List.length_append, List.length_append, pk_len]; omega

theorem session_len (s : SessionState (List (BitVec 8))) :
    (BitCodec.encode s).length ≤
      1636 + 768 * (s.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
        s.pqRatchetState.length * 9 + 1 := by
  change (BitCodec.encode s.sessionVersion ++ (BitCodec.encode s.localIdentity ++
    (BitCodec.encode s.remoteIdentity ++ (BitCodec.encode s.rootKey ++
    (BitCodec.encode s.previousCounter ++ (BitCodec.encode s.senderChain ++
    (BitCodec.encode s.receiverChains ++ (BitCodec.encode s.pendingPreKey ++
    BitCodec.encode s.pqRatchetState)))))))).length ≤ _
  have := opt_le 256 (fun k => (idk_len k).le) s.remoteIdentity
  have := opt_le 800 (fun c => (sc_len c).le) s.senderChain
  have := encodeList_le_sum (fun rc : ReceiverChain =>
    8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum) s.receiverChains (fun rc _ => rc_io rc)
  have h8 : (BitCodec.encode s.pendingPreKey).length = 1 := rfl
  simp only [List.length_append, idk_len, bytes_len, h8]
  simp only [BitCodec.encode, List.length_ofFn] at *; omega

theorem ghostSt_len (g : GhostState (List (BitVec 8))) :
    (BitCodec.encode g).length ≤ 768 * _root_.ReductionDsl.ghostStIo g := by
  change (BitCodec.encode g.party ++ (BitCodec.encode g.session ++
    (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))).length ≤ _
  have := session_len g.session; have := nat_io g.epoch
  have := encodeList_le_sum (fun e : Nat => bits e / 256 + 1) g.chainEpochs (fun e _ => nat_io e)
  unfold _root_.ReductionDsl.ghostStIo; simp only [List.length_append, party_len]; omega

theorem binSt_len (bs : BinState) :
    (BitCodec.encode bs).length ≤ 768 * _root_.ReductionDsl.binStIo bs := by
  change (BitCodec.encode bs.party ++ (BitCodec.encode bs.bytes ++
    (BitCodec.encode bs.epochs.epoch ++ BitCodec.encode bs.epochs.chains))).length ≤ _
  have := nat_io bs.epochs.epoch
  have := encodeList_le_sum (fun p : PublicKey × Nat => 3 + bits p.2 / 256) bs.epochs.chains (fun p _ => by
    change (BitCodec.encode p.1 ++ BitCodec.encode p.2).length + 1 ≤ _
    have := nat_io p.2; rw [List.length_append, pk_len]; omega)
  unfold _root_.ReductionDsl.binStIo; simp only [List.length_append, party_len, bytes_len]; omega

theorem atomicLeafIO (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) : LeafIO (atomicSig ℓ Pt) where
  len_le b v := by
    cases b with
    | pbytes _ =>
      change (BitCodec.encode (α := List UInt8) v).length ≤ 768 * ((v.length + 31) / 32 + 1)
      rw [encodeList_const_length (α := UInt8) 8 (fun _ => by simp) v]; omega
    | bytes _ =>
      change (BitCodec.encode (α := List (BitVec 8)) v).length ≤ 768 * ((v.length + 31) / 32 + 1)
      rw [bytes_len]; omega
    | pu32 => change (BitCodec.encode (α := BitVec 32) v.toBitVec).length ≤ 768 * 1; simp
    | u8 => change (BitCodec.encode (α := BitVec 8) v).length ≤ 768 * 1; simp
    | u32 => change (BitCodec.encode (α := BitVec 32) v).length ≤ 768 * 1; simp
    | u64 => change (BitCodec.encode (α := BitVec 64) v).length ≤ 768 * 1; simp
    | bv128 => change (BitCodec.encode (α := BitVec 128) v).length ≤ 768 * 1; simp
    | bv256 => change (BitCodec.encode (α := BitVec 256) v).length ≤ 768 * 1; simp
    | bv512 => change (BitCodec.encode (α := BitVec 512) v).length ≤ 768 * 2; simp
    | fin _ => change (BitCodec.encode (α := Nat) v.val).length ≤ 768 * (bits v.val / 256 + 1); have := nat_io v.val; omega
    | pk => change (BitCodec.encode (α := PublicKey) v).length ≤ 768 * 2; rw [pk_len]; omega
    | idKey => change (BitCodec.encode (α := IdentityKey) v).length ≤ 768 * 2; rw [idk_len]; omega
    | plain =>
      change (BitCodec.encode (α := List.Vector (BitVec 8) ℓ) v).length ≤ 768 * (ℓ / 32 + 1)
      rw [encode_vector_const_length 8 (fun _ => by simp)]; omega
    | pt => change (BitCodec.encode v).length ≤ 768 * 1; have := hPt v; omega
    | ghostSt => exact ghostSt_len v
    | binSt => exact binSt_len v
  pos b v := by
    cases b <;> simp [_root_.ReductionDsl.AtomicSort.io, _root_.ReductionDsl.ghostStIo, _root_.ReductionDsl.binStIo] <;> omega

theorem atomicLeafIO_empty (ℓ : Nat) : LeafIO (atomicSig ℓ Empty) := atomicLeafIO ℓ Empty (fun p => p.elim)

@[expose] def OpsShape {S : Sig} (O : Ops S) (Kn : Nat) : Prop :=
  ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl ∧ tyNodes (O.dom o) ≤ Kn ∧ tyNodes (O.cod o) ≤ Kn

theorem OpsShape.mono {S : Sig} {O : Ops S} {K K' : Nat} (h : OpsShape O K) (hK : K ≤ K') :
    OpsShape O K' := fun o => ⟨(h o).1, (h o).2.1, (h o).2.2.1.trans hK, (h o).2.2.2.trans hK⟩

theorem OpsShape.sum {S : Sig} {O₁ O₂ : Ops S} {K : Nat} (h₁ : OpsShape O₁ K) (h₂ : OpsShape O₂ K) :
    OpsShape (Ops.sum O₁ O₂) K
  | .inl o => h₁ o
  | .inr o => h₂ o

theorem OpsShape.noTbl {S : Sig} {O : Ops S} {K : Nat} (h : OpsShape O K) :
    ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl := fun o => ⟨(h o).1, (h o).2.1⟩

theorem OpsShape.nodes {S : Sig} {O : Ops S} {K : Nat} (h : OpsShape O K) :
    ∀ o, tyNodes (O.dom o) ≤ K ∧ tyNodes (O.cod o) ≤ K := fun o => ⟨(h o).2.2.1, (h o).2.2.2⟩

@[expose] def noTblB {S : Sig} : Ty S → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t => noTblB t
  | .prod t u | .sum t u => noTblB t && noTblB u
  | .tbl _ => false

theorem noTbl_of_noTblB {S : Sig} : ∀ (t : Ty S), noTblB t = true → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .list t, h => noTbl_of_noTblB t h
  | .prod t u, h | .sum t u, h => by
      simp only [noTblB, Bool.and_eq_true] at h; exact ⟨noTbl_of_noTblB t h.1, noTbl_of_noTblB u h.2⟩
  | .tbl _, h => by simp [noTblB] at h

theorem shape_of {S : Sig} {d c : Ty S} {K : Nat} (h1 : noTblB d = true) (h2 : noTblB c = true)
    (h3 : Nat.ble (tyNodes d) K = true) (h4 : Nat.ble (tyNodes c) K = true) :
    d.NoTbl ∧ c.NoTbl ∧ tyNodes d ≤ K ∧ tyNodes c ≤ K :=
  ⟨noTbl_of_noTblB d h1, noTbl_of_noTblB c h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4⟩

@[expose] def opShapeB {S : Sig} (O : Ops S) (K : Nat) (o : O.Op) : Bool :=
  noTblB (O.dom o) && noTblB (O.cod o) && Nat.ble (tyNodes (O.dom o)) K && Nat.ble (tyNodes (O.cod o)) K

theorem OpsShape.of_opShapeB {S : Sig} {O : Ops S} {K : Nat} (h : ∀ o, opShapeB O K o = true) :
    OpsShape O K := fun o => by
  have := h o; simp only [opShapeB, Bool.and_eq_true] at this
  exact shape_of this.1.1.1 this.1.1.2 this.1.2 this.2

theorem pureOps_shapeB (ℓ : Nat) (Pt : Type) : ∀ o, opShapeB (_root_.ReductionDsl.atomicPureOps ℓ Pt) 54 o = true := by
  intro o; cases o <;> rfl

theorem pureOps_shape (ℓ : Nat) (Pt : Type) : OpsShape (_root_.ReductionDsl.atomicPureOps ℓ Pt) 54 :=
  OpsShape.of_opShapeB (pureOps_shapeB ℓ Pt)

theorem pqAtomicOps_shape : OpsShape _root_.ReductionDsl.pqAtomicOps 54 := pureOps_shape 0 Empty

end Computational.Proofs.WordRAM.Compile.MacroWordAtomic
