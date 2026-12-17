/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementSpkModel  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size -- proof-setup: allow-public-import

/-!
# Tier-2 Key Encoders

Injective `.nat` table-key encoders for curve points (`ptKeyE`) and bounded wire messages
(`wireKeyE`, `spkWireKeyE`) over `ReductionDsl.atomicSessionOps`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift (cost_tier2PtEncOp cost_tier2PureOp
  eval_tier2PtEncOp eval_tier2PureOp tier2PtEncOp tier2PureOp)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open ReductionDsl (AtomicPureOp B Env Expr PtT Ty atomicSessionOps atomicSig bits bytesToWordLE)

namespace Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys

/-- Maximum byte length of any honest Double Ratchet + SPQR wire message. -/
@[expose] def spkMaxWireLen (ℓ : ℕ) : ℕ :=
  32 * (ℓ / 32) + 450

@[expose] def spkWireChunks (ℓ : ℕ) : ℕ :=
  4 * (ℓ / 32) + 57

/-! ## Little-endian 64-bit limb packing -/

@[expose] def chunk64Nat (bs : Bytes) (off : ℕ) : ℕ :=
  (bytesToWordLE 64 ((bs.drop off).take 8)).toNat

private theorem chunk64Nat_lt (bs : Bytes) (off : ℕ) : chunk64Nat bs off < 2 ^ 64 :=
  (bytesToWordLE 64 ((bs.drop off).take 8)).isLt

@[expose] def packChunks (bs : Bytes) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, off => chunk64Nat bs off + 2 ^ 64 * packChunks bs k (off + 8)

private theorem extractLsb'_bytesToWordLE64 (bs : Bytes) (j : ℕ)
    (hj : j < bs.length) (h8 : j < 8) :
    (bytesToWordLE 64 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [bytesToWordLE, hi, show i < 64 by omega]
    | succ j =>
      have hcons : ((bytesToWordLE 64 rest <<< 8) ||| b.zeroExtend 64).extractLsb'
          (8 * (j + 1)) 8 = (bytesToWordLE 64 rest).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb : b.getLsbD (8 * (j + 1) + i) = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        simp [hb, show ¬ (8 * (j + 1) + i < 8) by omega,
          show 8 * (j + 1) + i < 64 by omega, show 8 * (j + 1) + i - 8 = 8 * j + i by omega]
      exact hcons.trans (ih j (by simpa using hj) (by omega))

private theorem chunk64Nat_eq_at {bs₁ bs₂ : Bytes} :
    ∀ {k off q : ℕ}, q < k → packChunks bs₁ k off = packChunks bs₂ k off →
      chunk64Nat bs₁ (off + 8 * q) = chunk64Nat bs₂ (off + 8 * q)
  | 0, _, _, hq, _ => absurd hq (Nat.not_lt_zero _)
  | k + 1, off, 0, _, hp => by
    simp only [packChunks] at hp
    have := chunk64Nat_lt bs₁ off; have := chunk64Nat_lt bs₂ off
    simpa [Nat.mul_zero, Nat.add_zero] using (by omega : chunk64Nat bs₁ off = chunk64Nat bs₂ off)
  | k + 1, off, q + 1, hq, hp => by
    simp only [packChunks] at hp
    have := chunk64Nat_lt bs₁ off; have := chunk64Nat_lt bs₂ off
    simpa [show (off + 8) + 8 * q = off + 8 * (q + 1) by omega] using
      chunk64Nat_eq_at (bs₁ := bs₁) (bs₂ := bs₂) (k := k) (off := off + 8) (q := q)
        (by omega) (by omega)

private theorem eq_of_length_eq_of_packChunks_eq {bs₁ bs₂ : Bytes} {K : ℕ}
    (hlen : bs₁.length = bs₂.length) (hK : bs₁.length ≤ 8 * K)
    (hp : packChunks bs₁ K 0 = packChunks bs₂ K 0) : bs₁ = bs₂ := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hch := chunk64Nat_eq_at (bs₁ := bs₁) (bs₂ := bs₂) (off := 0) (q := i / 8) (by omega) hp
  simp only [Nat.zero_add, chunk64Nat] at hch
  have e1 := extractLsb'_bytesToWordLE64 ((bs₁.drop (8 * (i / 8))).take 8) (i % 8)
    (by simp; omega) (by omega)
  have e2 := extractLsb'_bytesToWordLE64 ((bs₂.drop (8 * (i / 8))).take 8) (i % 8)
    (by simp; omega) (by omega)
  rw [BitVec.eq_of_toNat_eq hch] at e1
  have hget := e1.symm.trans e2
  simp only [List.getElem_take, List.getElem_drop, Nat.div_add_mod] at hget
  exact hget

/-! ## Pure key encoders -/

/-- Pure `Pt → ℕ` key encoding packing the 33-byte serialized public key in 5 limbs. -/
@[expose] def ptKeyVal {Pt : Type} (encT : Pt → PublicKey) (Q : Pt) : ℕ :=
  packChunks (encT Q).serialize 5 0

theorem publicKey_serialize_length (pk : PublicKey) : pk.serialize.length = 33 := by
  simp [PublicKey.serialize]

theorem publicKey_serialize_injective : Function.Injective PublicKey.serialize := by
  intro ⟨a⟩ ⟨b⟩ h
  simp only [PublicKey.serialize, List.cons.injEq, true_and] at h
  exact congrArg PublicKey.mk (List.Vector.eq a b h)

theorem ptKeyVal_injective {Pt : Type} {encT : Pt → PublicKey} (hinj : Function.Injective encT) :
    Function.Injective (ptKeyVal encT) := fun _ _ h =>
  hinj (publicKey_serialize_injective (eq_of_length_eq_of_packChunks_eq (K := 5)
    (by simp [publicKey_serialize_length]) (by simp [publicKey_serialize_length]) h))

/-- Pure bounded-wire key encoding returning `none` when `W < c.length`. -/
@[expose] def wireKeyVal (W n : ℕ) (c : Bytes) : Option ℕ :=
  if c.length ≤ W then some (c.length + 2 ^ 64 * packChunks c n 0) else none

theorem wireKeyVal_eq_some_of_le {W n : ℕ} {c : Bytes} (hc : c.length ≤ W) :
    wireKeyVal W n c = some (c.length + 2 ^ 64 * packChunks c n 0) := by
  simp [wireKeyVal, hc]

theorem wireKeyVal_eq_none_of_gt {W n : ℕ} {c : Bytes} (hc : W < c.length) :
    wireKeyVal W n c = none := by
  simp [wireKeyVal, show ¬ c.length ≤ W by omega]

abbrev spkWireKeyVal (ℓ : ℕ) : Bytes → Option ℕ :=
  wireKeyVal (spkMaxWireLen ℓ) (spkWireChunks ℓ)

theorem spkWireKeyVal_injective {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) {c₁ c₂ : Bytes} {k : ℕ}
    (h1 : spkWireKeyVal ℓ c₁ = some k) (h2 : spkWireKeyVal ℓ c₂ = some k) : c₁ = c₂ := by
  unfold spkWireKeyVal wireKeyVal at h1 h2
  split_ifs at h1 h2 with hc1 hc2
  simp only [Option.some.injEq] at h1 h2
  have hW64 : spkMaxWireLen ℓ < 2 ^ 64 := by unfold spkMaxWireLen; omega
  have hWn : spkMaxWireLen ℓ ≤ 8 * spkWireChunks ℓ := by unfold spkMaxWireLen spkWireChunks; omega
  have heq := h1.trans h2.symm
  exact eq_of_length_eq_of_packChunks_eq (K := spkWireChunks ℓ) (by omega) (by omega) (by omega)

private theorem spk_bits_bounds {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) :
    bits (spkMaxWireLen ℓ) ≤ 21 ∧ bits (spkWireChunks ℓ) ≤ 18 ∧ bits (8 * spkWireChunks ℓ) ≤ 21 :=
  ⟨(ReductionDsl.bits_mono (b := 2 ^ 20) (by unfold spkMaxWireLen; omega)).trans (by decide),
   (ReductionDsl.bits_mono (b := 2 ^ 17 - 1) (by unfold spkWireChunks; omega)).trans (by decide),
   (ReductionDsl.bits_mono (b := 2 ^ 20) (by unfold spkWireChunks; omega)).trans (by decide)⟩

/-! ## DSL key-encoder expressions -/

section DslEncoders

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {Γ : List (Ty (atomicSig ℓ Pt))}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose] def chunk64NatE (w : ℕ+) (off : ℕ) (bsE : Expr AOps Γ (B w)) : Expr AOps Γ .nat :=
  tier2PureOp .u64ToNat
    (tier2PureOp .bytesToU64Le
      (tier2PureOp (.bytesTakeK w 8)
        (tier2PureOp (.bytesDrop w) (.pair (.nat off) bsE))))

local notation "mkChunk64" => chunk64NatE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[simp] theorem eval_chunk64NatE (w : ℕ+) (off : ℕ) (bsE : Expr AOps Γ (B w)) (ρ : Env Γ) :
    (mkChunk64 w off bsE).eval ρ = chunk64Nat (bsE.eval ρ) off := rfl

private theorem cost_chunk64NatE (w : ℕ+) (off : ℕ) (bsE : Expr AOps Γ (B w)) :
    (mkChunk64 w off bsE).cost = bsE.cost + bits off + 2 * (w : ℕ) + 82 := by
  dsimp only [chunk64NatE]
  rw [cost_tier2PureOp, cost_tier2PureOp, cost_tier2PureOp, cost_tier2PureOp]
  simp only [AtomicPureOp.cost, Expr.cost, PNat.val_ofNat]; omega

@[expose] def packChunksVar0E (w : ℕ+) : ℕ → ℕ → Expr AOps (B w :: Γ) .nat
  | 0, _ => .nat 0
  | n + 1, off => .add (chunk64NatE w off .v0) (.mulK (2 ^ 64) (packChunksVar0E w n (off + 8)))

local notation "mkPack0" => packChunksVar0E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)

@[simp] theorem eval_packChunksVar0E (w : ℕ+) (bs : Bytes) (ρ : Env Γ) :
    ∀ (n off : ℕ), (mkPack0 w n off).eval (.cons bs ρ) = packChunks bs n off
  | 0, _ => rfl
  | n + 1, off => by
    simp only [packChunksVar0E, Expr.eval, eval_chunk64NatE, Expr.v0, Env.get,
      eval_packChunksVar0E w bs ρ n (off + 8), packChunks]

private theorem cost_packChunksVar0E (w : ℕ+) :
    ∀ (n off : ℕ), (mkPack0 w n off).cost ≤
        n * (bits (off + 8 * n) + 2 * (w : ℕ) + 150) + 1
  | 0, _ => by simp [packChunksVar0E, Expr.cost, show bits 0 = 1 by decide]
  | n + 1, off => by
    have ih := cost_packChunksVar0E w n (off + 8)
    have hch := cost_chunk64NatE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w off (.v0 : Expr AOps (B w :: Γ) (B w))
    have := ReductionDsl.bits_mono (show off ≤ off + 8 * (n + 1) by omega)
    have : bits (2 ^ 64) ≤ 65 := by decide
    rw [show (off + 8) + 8 * n = off + 8 * (n + 1) by omega] at ih
    dsimp only [packChunksVar0E, Expr.cost, Expr.v0] at hch ⊢
    rw [Nat.succ_mul]; omega

/-- DSL expression computing `ptKeyVal encT` over `atomicSessionOps`. -/
@[expose] def ptKeyE (qE : Expr AOps Γ PtT) : Expr AOps Γ .nat :=
  .letE (tier2PureOp .pkSerialize (tier2PtEncOp .ptEncPk qE)) (packChunksVar0E 33 5 0)

local notation "mkPtKey" => ptKeyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[simp] theorem eval_ptKeyE (qE : Expr AOps Γ PtT) (ρ : Env Γ) :
    (mkPtKey qE).eval ρ = ptKeyVal encT (qE.eval ρ) :=
  eval_packChunksVar0E 33 (encT (qE.eval ρ)).serialize ρ 5 0

theorem cost_ptKeyE (qE : Expr AOps Γ PtT) :
    (mkPtKey qE).cost ≤ qE.cost + 1160 := by
  have hp := cost_packChunksVar0E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ) 33 5 0
  have : bits (0 + 8 * 5) ≤ 6 := by decide
  simp only [PNat.val_ofNat] at hp
  change qE.cost + 4 + 33 + (packChunksVar0E 33 5 0).cost + 1 ≤ qE.cost + 1160; omega

@[expose] def unitListPow2E : ℕ → Expr AOps Γ (.list .unit)
  | 0 => .cons .unit .nil
  | d + 1 => .letE (unitListPow2E d) (.appendL (2 ^ (d + 1)) .v0 .v0)

local notation "mkPow2" => unitListPow2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)

@[simp] theorem eval_unitListPow2E (ρ : Env Γ) :
    ∀ d : ℕ, (mkPow2 d).eval ρ = List.replicate (2 ^ d) ()
  | 0 => rfl
  | d + 1 => by
    simp only [unitListPow2E, Expr.eval, eval_unitListPow2E ρ d, Expr.v0, Env.get,
      ← List.replicate_add, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]
    exact List.take_of_length_le (by simp)

private theorem cost_unitListPow2E :
    ∀ d : ℕ, (mkPow2 d).cost ≤ 2 * 2 ^ d + 4 * d + 3
  | 0 => by simp [unitListPow2E, Expr.cost]
  | d + 1 => by
    have := cost_unitListPow2E d
    have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    dsimp only [unitListPow2E, Expr.cost, Expr.v0]; omega

private theorem size_unitListPow2E :
    ∀ d : ℕ, (mkPow2 d).size ≤ d * (bits (2 ^ d) + 6) + 3
  | 0 => by simp [unitListPow2E, Expr.size]
  | d + 1 => by
    have := size_unitListPow2E d
    have := Nat.mul_le_mul_left d (Nat.add_le_add_right
      (ReductionDsl.bits_mono (Nat.pow_le_pow_right (show 0 < 2 by decide) (show d ≤ d + 1 by omega))) 6)
    dsimp only [unitListPow2E, Expr.size, Expr.v0]; rw [Nat.succ_mul]; omega

@[expose] def packFoldBodyE :
    Expr AOps (.unit :: .prod .nat .nat :: B 32 :: Γ) (.prod .nat .nat) :=
  .letE (.sub (.snd .v1) (.nat 8))
    (.pair
      (.add
        (tier2PureOp .u64ToNat
          (tier2PureOp .bytesToU64Le
            (tier2PureOp (.bytesTakeK 32 8)
              (tier2PureOp (.bytesDrop 32) (.pair .v0 .v3)))))
        (.mulK (2 ^ 64) (.fst .v2)))
      .v0)

local notation "mkFoldBody" => packFoldBodyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)

private theorem cost_packFoldBodyE : (mkFoldBody).cost = 226 := by
  dsimp only [packFoldBodyE, tier2PureOp, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
    ReductionDsl.atomicPureOps, ReductionDsl.Ops.sum, Sum.elim, AtomicPureOp.cost]
  decide

private theorem size_packFoldBodyE : (mkFoldBody).size ≤ 90 := by
  dsimp only [packFoldBodyE, tier2PureOp, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
    ReductionDsl.atomicPureOps, ReductionDsl.Ops.sum, Sum.elim, AtomicPureOp.opSize]
  decide

private theorem foldr_replicate_packStep (bs : Bytes) :
    ∀ (m off : ℕ),
      (List.replicate m ()).foldr
        (fun _ (p : ℕ × ℕ) => (chunk64Nat bs (p.2 - 8) + 2 ^ 64 * p.1, p.2 - 8))
        (0, off + 8 * m) = (packChunks bs m off, off)
  | 0, _ => by simp [packChunks]
  | m + 1, off => by
    rw [List.replicate_succ, List.foldr_cons, show off + 8 * (m + 1) = (off + 8) + 8 * m by omega,
      foldr_replicate_packStep bs m (off + 8)]
    simp [show (off + 8) - 8 = off by omega, packChunks]

@[expose] def packChunksFoldVar0E : ℕ → Expr AOps (B 32 :: Γ) .nat
  | 0 => .nat 0
  | m + 1 =>
    .fst (.foldrB (m + 1)
      (.take (.nat (m + 1)) (unitListPow2E (bits (m + 1))))
      (.pair (.nat 0) (.nat (8 * (m + 1))))
      packFoldBodyE)

local notation "mkPackFold" => packChunksFoldVar0E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)

@[simp] theorem eval_packChunksFoldVar0E (bs : Bytes) (ρ : Env Γ) :
    ∀ n : ℕ, (mkPackFold n).eval (.cons bs ρ) = packChunks bs n 0
  | 0 => rfl
  | m + 1 => by
    have hpow : m + 1 ≤ 2 ^ bits (m + 1) :=
      Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (m + 1))
    have hbody : ∀ (x : Unit) (acc : ℕ × ℕ),
        (mkFoldBody).eval (.cons x (.cons acc (.cons bs ρ))) =
          (chunk64Nat bs (acc.2 - 8) + 2 ^ 64 * acc.1, acc.2 - 8) := fun _ _ => rfl
    simp only [packChunksFoldVar0E, Expr.eval, eval_unitListPow2E, List.take_replicate,
      Nat.min_eq_left hpow, Nat.min_self, hbody]
    simpa only [Nat.zero_add] using congrArg Prod.fst (foldr_replicate_packStep bs (m + 1) 0)

private theorem cost_packChunksFoldVar0E :
    ∀ n : ℕ, (mkPackFold n).cost ≤ 231 * n + 5 * bits n + bits (8 * n) + 8
  | 0 => by simp [packChunksFoldVar0E, Expr.cost, show bits 0 = 1 by decide]
  | m + 1 => by
    have := cost_unitListPow2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := B 32 :: Γ) (bits (m + 1))
    have : 2 ^ bits (m + 1) ≤ 2 * (m + 1) := by
      unfold bits; rw [Nat.pow_succ]
      have := Nat.pow_log_le_self 2 (show m + 1 ≠ 0 by omega); omega
    have hb := cost_packFoldBodyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
    have h0 : bits 0 = 1 := by decide
    dsimp only [packChunksFoldVar0E, Expr.cost]; rw [hb, h0]; omega

/-- DSL expression computing `wireKeyVal W n` in logarithmic AST size via `foldrB`. -/
@[expose] def wireKeyE (W n : ℕ) (cE : Expr AOps Γ (B 32)) : Expr AOps Γ (.opt .nat) :=
  .letE cE
    (.letE (tier2PureOp (.bytesLen 32) .v0)
      (.ite (.lt (.nat W) .v0)
        .none
        (.some (.add .v0 (.mulK (2 ^ 64)
          (.letE (.var (.succ .zero)) (packChunksFoldVar0E n)))))))

local notation "mkWireKey" => wireKeyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[simp] theorem eval_wireKeyE (W n : ℕ) (cE : Expr AOps Γ (B 32)) (ρ : Env Γ) :
    (mkWireKey W n cE).eval ρ = wireKeyVal W n (cE.eval ρ) := by
  unfold wireKeyVal
  change (if decide (W < (cE.eval ρ).length) = true then none
    else some ((cE.eval ρ).length + 2 ^ 64 * (packChunksFoldVar0E n).eval (.cons (cE.eval ρ) _))) = _
  rw [eval_packChunksFoldVar0E]; by_cases hgt : W < (cE.eval ρ).length <;> simp [hgt]

private theorem cost_wireKeyE (W n : ℕ) (cE : Expr AOps Γ (B 32)) :
    (mkWireKey W n cE).cost ≤ cE.cost + bits W + 231 * n + 5 * bits n + bits (8 * n) + 95 := by
  have hp := cost_packChunksFoldVar0E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := .nat :: B 32 :: Γ) n
  have : bits (32 : ℕ) ≤ 6 := by decide
  have : bits (2 ^ 64) ≤ 65 := by decide
  have hl := cost_tier2PureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := B 32 :: Γ) (.bytesLen 32) .v0
  simp only [AtomicPureOp.cost, PNat.val_ofNat, Expr.cost, Expr.v0] at hl
  dsimp only [wireKeyE]; simp only [Expr.cost, Expr.v0] at hp ⊢; omega

@[expose] def spkWireKeyE (cE : Expr AOps Γ (B 32)) : Expr AOps Γ (.opt .nat) :=
  wireKeyE (spkMaxWireLen ℓ) (spkWireChunks ℓ) cE

local notation "mkSpkWireKey" => spkWireKeyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[simp] theorem eval_spkWireKeyE (cE : Expr AOps Γ (B 32)) (ρ : Env Γ) :
    (mkSpkWireKey cE).eval ρ = spkWireKeyVal ℓ (cE.eval ρ) :=
  eval_wireKeyE _ _ cE ρ

theorem cost_spkWireKeyE_of_lt (hℓ : ℓ < 10 ^ 6) (cE : Expr AOps Γ (B 32)) :
    (mkSpkWireKey cE).cost ≤ cE.cost + 30 * ℓ + 14000 := by
  have := cost_wireKeyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (spkMaxWireLen ℓ) (spkWireChunks ℓ) cE
  obtain ⟨_, _, _⟩ := spk_bits_bounds hℓ
  have : 231 * spkWireChunks ℓ = 924 * (ℓ / 32) + 13167 := by unfold spkWireChunks; ring
  dsimp only [spkWireKeyE]; omega

theorem size_spkWireKeyE_of_lt (hℓ : ℓ < 10 ^ 6) (cE : Expr AOps Γ (B 32)) :
    (mkSpkWireKey cE).size ≤ cE.size + 800 := by
  obtain ⟨_, hbn, _⟩ := spk_bits_bounds hℓ
  have : bits (2 ^ 64) ≤ 65 := by decide
  have : bits 0 = 1 := by decide
  dsimp only [spkWireKeyE, wireKeyE]
  cases hn : spkWireChunks ℓ with
  | zero => unfold spkWireChunks at hn; omega
  | succ m =>
    rw [← hn]
    have := size_unitListPow2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := B 32 :: .nat :: B 32 :: Γ) (bits (spkWireChunks ℓ))
    have : bits (2 ^ bits (spkWireChunks ℓ)) ≤ 19 :=
      (ReductionDsl.bits_mono (Nat.pow_le_pow_right (by decide) hbn)).trans (by decide)
    have := Nat.mul_le_mul hbn (show bits (2 ^ bits (spkWireChunks ℓ)) + 6 ≤ 25 by omega)
    have := size_packFoldBodyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := .nat :: B 32 :: Γ)
    have hlen : (tier2PureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bytesLen 32) (.v0 : Expr AOps (B 32 :: Γ) (B 32))).size = 2 := rfl
    have : (packChunksFoldVar0E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (Γ := .nat :: B 32 :: Γ) (spkWireChunks ℓ)).size ≤ 620 := by
      rw [hn]; dsimp only [packChunksFoldVar0E, Expr.size]; rw [← hn]; omega
    dsimp only [Expr.size, Expr.v0] at hlen ⊢; omega

end DslEncoders

end Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys
