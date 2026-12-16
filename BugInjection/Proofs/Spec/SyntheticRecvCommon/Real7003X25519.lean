/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CompI7003
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified RFC 7748 X25519 Table Cache for `compI7003` (`setup_seed = 7003`)

Certifies all 6 recorded setup private keys and 5 recorded Diffie-Hellman pairs in
`CompI7003` against real RFC 7748 `x25519` via `rfl_kernel` (reusing `CompHooks0RealX25519.x25519Fast`).
Handles the `DY.Libsignal.Composed.Refinement.clamp` normalization inside `CompI7003.compSecretIdx`
via `clampScalar_clamp`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003X25519

open scoped LibsignalBinary.Proofs.Common.RflKernel
open VerifiedLibraries.Common (clampScalar clampScalarBytes leBytesToNat)
open CryptoGames.Ratchet (X25519Fn)
open CryptoGames.LibsignalSession (PubKeyFn)
open CryptoGames.RFC7748 (
  decodeU255 x25519 x25519Basepoint x25519PubFromSecretRef x25519Pubkey x25519Ref
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (clamp clampByte leBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  x25519Fast x25519Fast_eq x25519Fast_length
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (
  bytesToNat compDhByIdx compLookupPub compPubOfIdx compPubOfOpt compSecretIdx
)

public section
set_option autoImplicit false

private theorem leBytes_bytesToNat : ∀ bs : HwBytes, leBytes bs.length (bytesToNat bs) = bs
  | [] => rfl
  | b :: bs => by
    have h1 : BitVec.ofNat 8 (b.toNat + 256 * bytesToNat bs) = b := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have h2 : (b.toNat + 256 * bytesToNat bs) / 256 = bytesToNat bs := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    simp only [List.length_cons, leBytes, bytesToNat, h1, h2, leBytes_bytesToNat bs]

private theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih (v / 256)]

private theorem clamp_byte0 (b : BitVec 8) : (b &&& 0xf8#8) &&& 0xf8#8 = b &&& 0xf8#8 := by
  revert b; decide

private theorem clamp_byte31 (b : BitVec 8) :
    (((b &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 = (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

private theorem clampScalarBytes_clamp {s : HwBytes} (hs : s.length = 32) :
    clampScalarBytes (clamp s) = clampScalarBytes s := by
  unfold clampScalarBytes clamp
  simp only [hs, ↓reduceIte]
  have hlen : (s.mapIdx clampByte).length = 32 := by simp [hs]
  have h0_m : (s.mapIdx clampByte).getD 0 0#8 = clampByte 0 (s[0]'(by omega)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem_mapIdx]
  have h0_s : s.getD 0 0#8 = s[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h31_m : (s.mapIdx clampByte).getD 31 0#8 = clampByte 31 (s[31]'(by omega)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem_mapIdx]
  have h31_s : s.getD 31 0#8 = s[31]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hb0 : ((s.mapIdx clampByte).getD 0 0#8) &&& 0xf8#8 = (s.getD 0 0#8) &&& 0xf8#8 := by
    rw [h0_m, h0_s]; exact clamp_byte0 (s[0]'(by omega))
  have hb31 : (((s.mapIdx clampByte).getD 31 0#8) &&& 0x7f#8) ||| 0x40#8 =
      ((s.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8 := by
    rw [h31_m, h31_s]; exact clamp_byte31 (s[31]'(by omega))
  have hmid : ((s.mapIdx clampByte).drop 1).take 30 = (s.drop 1).take 30 := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      have hi : i < 30 := by simp [hs] at h2; exact h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_mapIdx, clampByte]
      have hne31 : 1 + i ≠ 31 := by omega
      simp [hne31]
  rw [hb0, hb31, hmid]

private theorem clampScalar_clamp {s : HwBytes} (hs : s.length = 32) :
    clampScalar (clamp s) = clampScalar s := by
  have hcl : (clamp s).length = 32 := by simp [clamp, hs]
  unfold clampScalar
  rw [List.take_of_length_le (by omega : (clamp s).length ≤ 32),
      List.take_of_length_le (by omega : s.length ≤ 32)]
  exact congrArg leBytesToNat (clampScalarBytes_clamp hs)

private theorem x25519_clamp {s u : HwBytes} (hs : s.length = 32) :
    x25519 (clamp s) u = x25519 s u := by
  unfold x25519
  rw [clampScalar_clamp hs]

/-! ## Recorded 6 Setup Keys (`setup_seed = 7003`) -/

@[expose] def compSecretNatOfIdx7003 (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x7286310c6b658471e11ebd4485207c4c5275282cb596c5a906ca4573898e4460
  | 1 => 0x6a16a7f00349c4fd8edf07ba9b66f84449c3bff2b555b1ce8bb69a2ede284848
  | 2 => 0x4519907308a55597a4de98a907fde84e730967c561fe0e9c99bdea26d9472ac8
  | 3 => 0x59bc7510b3d2d6a1804dab877fca3b18417756446631596e8a4c403ab71b6d48
  | 4 => 0x6bc4eeb6128b7f6d083f5ab6e2ffd1eaae0b7aeb811e7784d651c787ec1822c8
  | _ => 0x6ed24d47021506af37bdb42f9be02955f166a99eb814489f19354db373c86270

@[expose] def compSecretOfIdx7003 (i : Fin 6) : HwBytes :=
  leBytes 32 (compSecretNatOfIdx7003 i)

theorem compSecretOfIdx7003_length (i : Fin 6) : (compSecretOfIdx7003 i).length = 32 :=
  leBytes_length 32 (compSecretNatOfIdx7003 i)

@[expose] def compSecretVecOfIdx7003 (i : Fin 6) : List.Vector (BitVec 8) 32 :=
  ⟨compSecretOfIdx7003 i, compSecretOfIdx7003_length i⟩

private theorem ite_beq_some {n m : Nat} {a i : Fin 6} {rest : Option (Fin 6)}
    (h : (if n == m then some a else rest) = some i) :
    (n = m ∧ i = a) ∨ rest = some i := by
  cases hnm : (n == m)
  · rw [hnm] at h; exact Or.inr h
  · rw [hnm] at h; injection h with h'; exact Or.inl ⟨beq_iff_eq.mp hnm, h'.symm⟩

theorem compSecretIdx7003_some {s : HwBytes} {i : Fin 6} (h : compSecretIdx s = some i) :
    s.length = 32 ∧ clamp s = compSecretOfIdx7003 i := by
  unfold compSecretIdx at h
  cases hlen : (s.length == 32)
  · rw [hlen] at h; cases h
  · rw [hlen] at h
    dsimp only at h
    have hsLen : s.length = 32 := beq_iff_eq.mp hlen
    have hclLen : (clamp s).length = 32 := by simp [clamp, hsLen]
    have hnat : bytesToNat (clamp s) = compSecretNatOfIdx7003 i := by
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      cases h
    have hle := leBytes_bytesToNat (clamp s)
    rw [hclLen] at hle
    exact ⟨hsLen, hle.symm.trans (congrArg (leBytes 32) hnat)⟩

private theorem compSetupKeys7003_cert :
    ((List.finRange 6).all fun i =>
      decide (compSecretIdx (compSecretOfIdx7003 i) = some i) &&
      decide (CryptoGames.Ratchet.clampScalar (compSecretVecOfIdx7003 i) = compSecretVecOfIdx7003 i) &&
      decide (x25519Fast (compSecretOfIdx7003 i) x25519Basepoint = compPubOfIdx i)) = true := by
  rfl_kernel

private theorem compSetupKeys7003_cert_at (i : Fin 6) :
    compSecretIdx (compSecretOfIdx7003 i) = some i ∧
    CryptoGames.Ratchet.clampScalar (compSecretVecOfIdx7003 i) = compSecretVecOfIdx7003 i ∧
    x25519Fast (compSecretOfIdx7003 i) x25519Basepoint = compPubOfIdx i := by
  have hall := List.all_eq_true.mp compSetupKeys7003_cert i (List.mem_finRange i)
  rcases (Bool.and_eq_true _ _).mp hall with ⟨h12, h3⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩

/-! ## Certified Table-Accelerated `x25519PubFast7003` and `x25519DhFast7003` -/

theorem compPubOfIdx7003_length (i : Fin 6) : (compPubOfIdx i).length = 32 := by
  unfold compPubOfIdx
  repeat (first | exact leBytes_length 32 _ | split)

@[expose] def x25519PubFast7003 : PubKeyFn :=
  fun sec =>
    match compSecretIdx sec.toList with
    | some i => ⟨compPubOfIdx i, compPubOfIdx7003_length i⟩
    | none => ⟨x25519Fast sec.toList x25519Basepoint, x25519Fast_length sec.toList x25519Basepoint⟩

theorem x25519PubFast7003_eq_ref : x25519PubFast7003 = x25519PubFromSecretRef := by
  funext sec
  apply List.Vector.eq
  unfold x25519PubFast7003 x25519PubFromSecretRef
  cases h : compSecretIdx sec.toList with
  | none =>
    dsimp only [x25519Pubkey]
    exact x25519Fast_eq sec.toList x25519Basepoint
  | some i =>
    change compPubOfIdx i = x25519 sec.toList x25519Basepoint
    obtain ⟨hsLen, hcl⟩ := compSecretIdx7003_some h
    rcases compSetupKeys7003_cert_at i with ⟨_, _, hpub⟩
    exact hpub.symm.trans ((x25519Fast_eq (compSecretOfIdx7003 i) x25519Basepoint).trans
      ((congrArg (x25519 · x25519Basepoint) hcl.symm).trans (x25519_clamp hsLen)))

@[expose] def compCanonicalU7003 (j : Fin 6) : Nat :=
  match j.val with
  | 0 => 0x6f70c3a23cdfd99e2f2fcd891a46c9b60277d75d5b9b32678f590412e87ce654
  | 1 => 0x39db4be71a22438b40690e54576b0595cef2ba17dcb76b9bfdfcbbe5e3f0a46f
  | 2 => 0x37fb2de762f64d0b08d8e5a2c0abbfe09c8485bbe6bf0d7eb2c4fb8e7d6043a9
  | 3 => 0x4191d00ca5dd02c28c8762756784ce34df71893c8f43045b330e89b246e2d794
  | 4 => 0x5f76647da8f9eff37b43185e2b9537442e866cbb05f716eb3c69e9038c94c31d
  | _ => 0x1cd39fadc085052bd43f40d71f98ea8e78c6aff64bac6e587f231e78128fb958

@[expose] def compCanonicalPointIdxOfU7003 (u : Nat) : Option (Fin 6) :=
  (List.finRange 6).find? (fun j => u == compCanonicalU7003 j)

private theorem compPubU7003_cert :
    ((List.finRange 6).all fun j =>
      decide (compCanonicalU7003 j = decodeU255 (compPubOfIdx j))) = true := by
  rfl_kernel

private theorem compCanonicalPointIdxOfU7003_some {u : Nat} {j : Fin 6}
    (h : compCanonicalPointIdxOfU7003 u = some j) :
    u = decodeU255 (compPubOfIdx j) := by
  unfold compCanonicalPointIdxOfU7003 at h
  have hpred : (u == compCanonicalU7003 j) = true :=
    @List.find?_some _ (fun k => u == compCanonicalU7003 k) _ _ h
  have hu : u = compCanonicalU7003 j := beq_iff_eq.mp hpred
  have hj := of_decide_eq_true (List.all_eq_true.mp compPubU7003_cert j (List.mem_finRange j))
  exact hu.trans hj

@[expose] def compDhCertPair7003 (i j : Fin 6) : Bool :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  (lo == 0 && hi == 2) ||
  (lo == 1 && hi == 3) ||
  (lo == 2 && hi == 3) ||
  (lo == 2 && hi == 4) ||
  (lo == 4 && hi == 5)

private theorem compDhPairs7003_cert :
    ((List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        !(compDhCertPair7003 i j) ||
        decide (x25519Fast (compSecretOfIdx7003 i) (compPubOfIdx j) = compDhByIdx i j)) = true := by
  rfl_kernel

private theorem compDhPairs7003_cert_at {i j : Fin 6} (hp : compDhCertPair7003 i j = true) :
    x25519Fast (compSecretOfIdx7003 i) (compPubOfIdx j) = compDhByIdx i j := by
  have hi := List.all_eq_true.mp compDhPairs7003_cert i (List.mem_finRange i)
  have hij := List.all_eq_true.mp hi j (List.mem_finRange j)
  rw [hp] at hij
  exact of_decide_eq_true hij

theorem compDhByIdx7003_length (i j : Fin 6) : (compDhByIdx i j).length = 32 := by
  revert i j; decide

@[expose] def x25519DhFast7003 : X25519Fn :=
  fun sec pub =>
    match compSecretIdx sec.toList, compCanonicalPointIdxOfU7003 (decodeU255 pub.toList) with
    | some i, some j =>
      if compDhCertPair7003 i j then
        ⟨compDhByIdx i j, compDhByIdx7003_length i j⟩
      else
        ⟨x25519Fast sec.toList pub.toList, x25519Fast_length sec.toList pub.toList⟩
    | _, _ =>
      ⟨x25519Fast sec.toList pub.toList, x25519Fast_length sec.toList pub.toList⟩

theorem x25519DhFast7003_eq_ref : x25519DhFast7003 = x25519Ref := by
  funext sec pub
  apply List.Vector.eq
  unfold x25519DhFast7003 x25519Ref
  cases hs : compSecretIdx sec.toList with
  | none =>
    exact x25519Fast_eq sec.toList pub.toList
  | some i =>
    cases hp : compCanonicalPointIdxOfU7003 (decodeU255 pub.toList) with
    | none =>
      exact x25519Fast_eq sec.toList pub.toList
    | some j =>
      dsimp only
      cases hcert : compDhCertPair7003 i j with
      | false =>
        exact x25519Fast_eq sec.toList pub.toList
      | true =>
        change compDhByIdx i j = x25519 sec.toList pub.toList
        obtain ⟨hsLen, hcl⟩ := compSecretIdx7003_some hs
        have hpub := compCanonicalPointIdxOfU7003_some hp
        have hdh := compDhPairs7003_cert_at hcert
        have hx : x25519 (compSecretOfIdx7003 i) (compPubOfIdx j) = x25519 sec.toList pub.toList := by
          rw [← hcl, x25519_clamp hsLen]
          unfold x25519
          rw [← hpub]
        exact hdh.symm.trans ((x25519Fast_eq (compSecretOfIdx7003 i) (compPubOfIdx j)).trans hx)

end

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003X25519
