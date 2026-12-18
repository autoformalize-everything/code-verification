/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import LibsignalBinary.Proofs.Crypto.Spec
public import GeneratedLean.LibsignalCliBinPlacement -- proof-setup: allow-public-import
import ProofLib.Process.FastElfCore
import ProofLib.Process.FastPlacementCore
meta import Lean

/-!
# Concrete `cliElfBytes` `.symtab` + `.strtab` Certificate (`LibsignalBinary.Proofs.CliElfSymtab`)

Discharges `fastCheckSampleNttSymtab cliElfBytes 1523448 0x124590 libsignalCliBinPl = true` in an
isolated `CliElfLib` leaf module (`parallel` with `CliElfCarve`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.CliElfSymtab

open CryptoVerification.SignalSession (cliElfBytes)
open LibsignalBinary.Generated (libsignalCliBinPl)
open LibsignalBinary.Proofs.Crypto.Spec (
  SymTrie headU64B collectFuncSyms fastStartsWith updateCountsForBucket walkSortedStrtab
  asciiNulBytes fastCheckSampleNttSymtab
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym kyberKeyGenSym
)

private theorem sym_kyberEncaps : libsignalCliBinPl.symAddr kyberEncapsSym = 0x2d95bc#64 := by
  fast_pl
private theorem sym_kyberDecaps : libsignalCliBinPl.symAddr kyberDecapsSym = 0x2d95ac#64 := by
  fast_pl
private theorem sym_mlkemFromSeed : libsignalCliBinPl.symAddr mlkemFromSeedSym = 0x2d5588#64 := by
  fast_pl
private theorem sym_mlkemEncaps1 : libsignalCliBinPl.symAddr mlkemEncaps1Sym = 0x2d61c4#64 := by
  fast_pl
private theorem sym_mlkemDecaps : libsignalCliBinPl.symAddr mlkemDecapsSym = 0x2d9598#64 := by
  fast_pl
private theorem sym_kyberKeyGen : libsignalCliBinPl.symAddr kyberKeyGenSym = 0x2d95cc#64 := by
  fast_pl

/-! ## 1. Zero-Unpack `ChunkTree` Decomposition of `FileBytes` -/

private inductive ChunkTree where
  | u8    (v : Nat)
  | u16   (v : Nat)
  | u32   (v : Nat)
  | u64   (v : Nat)
  | u128  (v : Nat)
  | u256  (v : Nat)
  | u512  (v : Nat)
  | u1024 (v : Nat)
  | u2048 (v : Nat)
  | u4096 (v : Nat)
  | node  (len : Nat) (l r : ChunkTree)

private def ChunkTree.len : ChunkTree → Nat
  | .u8 _ => 8
  | .u16 _ => 16
  | .u32 _ => 32
  | .u64 _ => 64
  | .u128 _ => 128
  | .u256 _ => 256
  | .u512 _ => 512
  | .u1024 _ => 1024
  | .u2048 _ => 2048
  | .u4096 _ => 4096
  | .node len _ _ => len

private def ChunkTree.valid : ChunkTree → Bool
  | .node len l r => Nat.beq len (l.len + r.len) && l.valid && r.valid
  | _ => true

private def ChunkTree.eval : ChunkTree → List (BitVec 8) → List (BitVec 8)
  | .u8 v, tail    => AsmCore.Process.FileBytes.unpack8 v tail
  | .u16 v, tail   => AsmCore.Process.FileBytes.unpack16 v tail
  | .u32 v, tail   => AsmCore.Process.FileBytes.unpack32 v tail
  | .u64 v, tail   => AsmCore.Process.FileBytes.unpack64 v tail
  | .u128 v, tail  => AsmCore.Process.FileBytes.unpack128 v tail
  | .u256 v, tail  => AsmCore.Process.FileBytes.unpack256 v tail
  | .u512 v, tail  => AsmCore.Process.FileBytes.unpack512 v tail
  | .u1024 v, tail => AsmCore.Process.FileBytes.unpack1024 v tail
  | .u2048 v, tail => AsmCore.Process.FileBytes.unpack2048 v tail
  | .u4096 v, tail => AsmCore.Process.FileBytes.unpack4096 v tail
  | .node _ l r, tail => AsmCore.Process.FileBytes.concat l.eval r.eval tail

private theorem unpack8_append (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack8 v tail =
      AsmCore.Process.FileBytes.unpack8 v [] ++ tail := rfl

private theorem unpack8_length (v : Nat) (tail : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack8 v tail).length = 8 + tail.length := by
  simp [AsmCore.Process.FileBytes.unpack8]; omega

private theorem unpackPair_append {f : Nat → List (BitVec 8) → List (BitVec 8)} {base : Nat}
    (hf : ∀ v tail, f v tail = f v [] ++ tail) (v : Nat) (tail : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpackPair f base v tail =
      AsmCore.Process.FileBytes.unpackPair f base v [] ++ tail := by
  unfold AsmCore.Process.FileBytes.unpackPair
  rw [hf (Nat.mod v base), hf (Nat.div v base), hf (Nat.mod v base) (f (Nat.div v base) []),
      List.append_assoc]

private theorem unpackPair_length {f : Nat → List (BitVec 8) → List (BitVec 8)} {n base : Nat}
    (hf : ∀ v tail, (f v tail).length = n + tail.length) (v : Nat) (tail : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpackPair f base v tail).length = (n + n) + tail.length := by
  unfold AsmCore.Process.FileBytes.unpackPair
  rw [hf, hf]; omega

private theorem unpack16_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack16 v t = AsmCore.Process.FileBytes.unpack16 v [] ++ t :=
  unpackPair_append unpack8_append v t
private theorem unpack32_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack32 v t = AsmCore.Process.FileBytes.unpack32 v [] ++ t :=
  unpackPair_append unpack16_append v t
private theorem unpack64_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack64 v t = AsmCore.Process.FileBytes.unpack64 v [] ++ t :=
  unpackPair_append unpack32_append v t
private theorem unpack128_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack128 v t = AsmCore.Process.FileBytes.unpack128 v [] ++ t :=
  unpackPair_append unpack64_append v t
private theorem unpack256_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack256 v t = AsmCore.Process.FileBytes.unpack256 v [] ++ t :=
  unpackPair_append unpack128_append v t
private theorem unpack512_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack512 v t = AsmCore.Process.FileBytes.unpack512 v [] ++ t :=
  unpackPair_append unpack256_append v t
private theorem unpack1024_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack1024 v t = AsmCore.Process.FileBytes.unpack1024 v [] ++ t :=
  unpackPair_append unpack512_append v t
private theorem unpack2048_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack2048 v t = AsmCore.Process.FileBytes.unpack2048 v [] ++ t :=
  unpackPair_append unpack1024_append v t
private theorem unpack4096_append (v : Nat) (t : List (BitVec 8)) :
    AsmCore.Process.FileBytes.unpack4096 v t = AsmCore.Process.FileBytes.unpack4096 v [] ++ t :=
  unpackPair_append unpack2048_append v t

private theorem unpack16_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack16 v t).length = 16 + t.length :=
  unpackPair_length unpack8_length v t
private theorem unpack32_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack32 v t).length = 32 + t.length :=
  unpackPair_length unpack16_length v t
private theorem unpack64_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack64 v t).length = 64 + t.length :=
  unpackPair_length unpack32_length v t
private theorem unpack128_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack128 v t).length = 128 + t.length :=
  unpackPair_length unpack64_length v t
private theorem unpack256_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack256 v t).length = 256 + t.length :=
  unpackPair_length unpack128_length v t
private theorem unpack512_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack512 v t).length = 512 + t.length :=
  unpackPair_length unpack256_length v t
private theorem unpack1024_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack1024 v t).length = 1024 + t.length :=
  unpackPair_length unpack512_length v t
private theorem unpack2048_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack2048 v t).length = 2048 + t.length :=
  unpackPair_length unpack1024_length v t
private theorem unpack4096_length (v : Nat) (t : List (BitVec 8)) :
    (AsmCore.Process.FileBytes.unpack4096 v t).length = 4096 + t.length :=
  unpackPair_length unpack2048_length v t

private theorem ChunkTree.eval_append :
    ∀ (t : ChunkTree) (tail : List (BitVec 8)), t.eval tail = t.eval [] ++ tail
  | .u8 v, t => unpack8_append v t
  | .u16 v, t => unpack16_append v t
  | .u32 v, t => unpack32_append v t
  | .u64 v, t => unpack64_append v t
  | .u128 v, t => unpack128_append v t
  | .u256 v, t => unpack256_append v t
  | .u512 v, t => unpack512_append v t
  | .u1024 v, t => unpack1024_append v t
  | .u2048 v, t => unpack2048_append v t
  | .u4096 v, t => unpack4096_append v t
  | .node _ l r, t => by
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat]
    rw [ChunkTree.eval_append l, ChunkTree.eval_append r,
        ChunkTree.eval_append l (r.eval []), List.append_assoc]

private theorem ChunkTree.eval_length :
    ∀ (t : ChunkTree) (tail : List (BitVec 8)),
      t.valid = true → (t.eval tail).length = t.len + tail.length
  | .u8 v, t, _ => unpack8_length v t
  | .u16 v, t, _ => unpack16_length v t
  | .u32 v, t, _ => unpack32_length v t
  | .u64 v, t, _ => unpack64_length v t
  | .u128 v, t, _ => unpack128_length v t
  | .u256 v, t, _ => unpack256_length v t
  | .u512 v, t, _ => unpack512_length v t
  | .u1024 v, t, _ => unpack1024_length v t
  | .u2048 v, t, _ => unpack2048_length v t
  | .u4096 v, t, _ => unpack4096_length v t
  | .node len l r, t, hv => by
    simp only [ChunkTree.valid, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨hlen, hvl⟩, hvr⟩
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat, ChunkTree.len]
    rw [ChunkTree.eval_length l _ hvl, ChunkTree.eval_length r _ hvr]
    omega

/-- Drop `n` bytes from `t.eval tail` without unpacking any skipped left subtree. -/
private noncomputable def ChunkTree.dropList : Nat → ChunkTree → List (BitVec 8) → List (BitVec 8)
  | 0, t, tail => t.eval tail
  | n, .node _ l r, tail =>
    if n ≥ l.len then r.dropList (n - l.len) tail
    else l.dropList n (r.eval tail)
  | n, t, tail =>
    if n ≥ t.len then FastElfCore.fastDropBytes (n - t.len) tail
    else FastElfCore.fastDropBytes n (t.eval tail)

private theorem ChunkTree.dropList_eq_drop :
    ∀ (t : ChunkTree) (n : Nat) (tail : List (BitVec 8)),
      t.valid = true → (t.eval tail).drop n = t.dropList n tail
  | t, 0, tail, _ => by simp [ChunkTree.dropList]
  | .node len l r, n + 1, tail, hv => by
    simp only [ChunkTree.valid, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨_, hvl⟩, hvr⟩
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat, ChunkTree.dropList]
    rw [ChunkTree.eval_append l (r.eval tail), List.drop_append]
    have hll : (l.eval []).length = l.len := by simpa using ChunkTree.eval_length l [] hvl
    split
    · next hge =>
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
      exact ChunkTree.dropList_eq_drop r (n + 1 - l.len) tail hvr
    · next hlt =>
      rw [hll, show n + 1 - l.len = 0 by omega, List.drop_zero, ← List.drop_append_of_le_length (by rw [hll]; omega)]
      rw [← ChunkTree.eval_append l (r.eval tail)]
      exact ChunkTree.dropList_eq_drop l (n + 1) (r.eval tail) hvl
  | .u8 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u8 v) tail, List.drop_append]
      have hll : ((ChunkTree.u8 v).eval []).length = (ChunkTree.u8 v).len := by
        simpa using ChunkTree.eval_length (.u8 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u16 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u16 v) tail, List.drop_append]
      have hll : ((ChunkTree.u16 v).eval []).length = (ChunkTree.u16 v).len := by
        simpa using ChunkTree.eval_length (.u16 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u32 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u32 v) tail, List.drop_append]
      have hll : ((ChunkTree.u32 v).eval []).length = (ChunkTree.u32 v).len := by
        simpa using ChunkTree.eval_length (.u32 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u64 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u64 v) tail, List.drop_append]
      have hll : ((ChunkTree.u64 v).eval []).length = (ChunkTree.u64 v).len := by
        simpa using ChunkTree.eval_length (.u64 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u128 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u128 v) tail, List.drop_append]
      have hll : ((ChunkTree.u128 v).eval []).length = (ChunkTree.u128 v).len := by
        simpa using ChunkTree.eval_length (.u128 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u256 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u256 v) tail, List.drop_append]
      have hll : ((ChunkTree.u256 v).eval []).length = (ChunkTree.u256 v).len := by
        simpa using ChunkTree.eval_length (.u256 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u512 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u512 v) tail, List.drop_append]
      have hll : ((ChunkTree.u512 v).eval []).length = (ChunkTree.u512 v).len := by
        simpa using ChunkTree.eval_length (.u512 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u1024 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u1024 v) tail, List.drop_append]
      have hll : ((ChunkTree.u1024 v).eval []).length = (ChunkTree.u1024 v).len := by
        simpa using ChunkTree.eval_length (.u1024 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u2048 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u2048 v) tail, List.drop_append]
      have hll : ((ChunkTree.u2048 v).eval []).length = (ChunkTree.u2048 v).len := by
        simpa using ChunkTree.eval_length (.u2048 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl
  | .u4096 v, n + 1, tail, hv => by
    simp only [ChunkTree.dropList, FastElfCore.fastDropBytes_eq_drop]
    split
    · next hge =>
      rw [ChunkTree.eval_append (.u4096 v) tail, List.drop_append]
      have hll : ((ChunkTree.u4096 v).eval []).length = (ChunkTree.u4096 v).len := by
        simpa using ChunkTree.eval_length (.u4096 v) [] hv
      rw [hll, List.drop_eq_nil_of_le (by rw [hll]; omega), List.nil_append]
    · rfl

/-- Take the first `n` bytes from `t.eval tail` without unpacking any unneeded right subtree. -/
private def ChunkTree.takeList : Nat → ChunkTree → List (BitVec 8) → List (BitVec 8)
  | 0, _, _ => []
  | n, .node _ l r, tail =>
    if n ≤ l.len then l.takeList n []
    else l.eval (r.takeList (n - l.len) tail)
  | n, .u4096 v, tail =>
    if n ≤ 64 then
      (AsmCore.Process.FileBytes.unpack64
        (Nat.mod (Nat.mod (Nat.mod (Nat.mod (Nat.mod (Nat.mod v
          AsmCore.Process.FileBytes.base2048)
          AsmCore.Process.FileBytes.base1024)
          AsmCore.Process.FileBytes.base512)
          AsmCore.Process.FileBytes.base256)
          AsmCore.Process.FileBytes.base128)
          AsmCore.Process.FileBytes.base64) []).take n
    else (AsmCore.Process.FileBytes.unpack4096 v tail).take n
  | n, t, tail => (t.eval tail).take n

private theorem take_unpackPair_le {f : Nat → List (BitVec 8) → List (BitVec 8)} {half base : Nat}
    (hf_app : ∀ v tail, f v tail = f v [] ++ tail)
    (hf_len : ∀ v tail, (f v tail).length = half + tail.length)
    (v : Nat) (tail : List (BitVec 8)) {n : Nat} (hn : n ≤ half) :
    (AsmCore.Process.FileBytes.unpackPair f base v tail).take n = (f (Nat.mod v base) []).take n := by
  unfold AsmCore.Process.FileBytes.unpackPair
  rw [hf_app (Nat.mod v base), List.take_append_of_le_length]
  have h0 : (f (Nat.mod v base) []).length = half := by simpa using hf_len (Nat.mod v base) []
  omega

private theorem ChunkTree.takeList_eq_take :
    ∀ (t : ChunkTree) (n : Nat) (tail : List (BitVec 8)),
      t.valid = true → (t.eval tail).take n = t.takeList n tail
  | _, 0, _, _ => by simp [ChunkTree.takeList]
  | .node len l r, n + 1, tail, hv => by
    simp only [ChunkTree.valid, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨_, hvl⟩, hvr⟩
    simp only [ChunkTree.eval, AsmCore.Process.FileBytes.concat, ChunkTree.takeList]
    have hll : (l.eval []).length = l.len := by simpa using ChunkTree.eval_length l [] hvl
    split
    · next hle =>
      rw [ChunkTree.eval_append l (r.eval tail), List.take_append_of_le_length (by omega)]
      exact ChunkTree.takeList_eq_take l (n + 1) [] hvl
    · next hgt =>
      rw [ChunkTree.eval_append l (r.eval tail), List.take_append,
          List.take_of_length_le (by omega), hll,
          ← ChunkTree.eval_append l ((r.eval tail).take (n + 1 - l.len)),
          ChunkTree.takeList_eq_take r (n + 1 - l.len) tail hvr]
  | .u4096 v, n + 1, tail, _ => by
    simp only [ChunkTree.eval, ChunkTree.takeList]
    split
    · next hle =>
      rw [AsmCore.Process.FileBytes.unpack4096,
          take_unpackPair_le unpack2048_append unpack2048_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack2048,
          take_unpackPair_le unpack1024_append unpack1024_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack1024,
          take_unpackPair_le unpack512_append unpack512_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack512,
          take_unpackPair_le unpack256_append unpack256_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack256,
          take_unpackPair_le unpack128_append unpack128_length _ _ (by omega),
          AsmCore.Process.FileBytes.unpack128,
          take_unpackPair_le unpack64_append unpack64_length _ _ (by omega)]
    · rfl
  | .u8 _, _ + 1, _, _ => rfl
  | .u16 _, _ + 1, _, _ => rfl
  | .u32 _, _ + 1, _, _ => rfl
  | .u64 _, _ + 1, _, _ => rfl
  | .u128 _, _ + 1, _, _ => rfl
  | .u256 _, _ + 1, _, _ => rfl
  | .u512 _, _ + 1, _, _ => rfl
  | .u1024 _, _ + 1, _, _ => rfl
  | .u2048 _, _ + 1, _, _ => rfl

private theorem eval_node_fn (len : Nat) (l r : ChunkTree)
    (f g : List (BitVec 8) → List (BitVec 8)) (hl : l.eval = f) (hr : r.eval = g) :
    (ChunkTree.node len l r).eval = AsmCore.Process.FileBytes.concat f g := by
  subst hl; subst hr; funext tail; rfl

private theorem eval_u8_fn (v : Nat) : (ChunkTree.u8 v).eval = AsmCore.Process.FileBytes.unpack8 v := by funext t; rfl
private theorem eval_u16_fn (v : Nat) : (ChunkTree.u16 v).eval = AsmCore.Process.FileBytes.unpack16 v := by funext t; rfl
private theorem eval_u32_fn (v : Nat) : (ChunkTree.u32 v).eval = AsmCore.Process.FileBytes.unpack32 v := by funext t; rfl
private theorem eval_u64_fn (v : Nat) : (ChunkTree.u64 v).eval = AsmCore.Process.FileBytes.unpack64 v := by funext t; rfl
private theorem eval_u128_fn (v : Nat) : (ChunkTree.u128 v).eval = AsmCore.Process.FileBytes.unpack128 v := by funext t; rfl
private theorem eval_u256_fn (v : Nat) : (ChunkTree.u256 v).eval = AsmCore.Process.FileBytes.unpack256 v := by funext t; rfl
private theorem eval_u512_fn (v : Nat) : (ChunkTree.u512 v).eval = AsmCore.Process.FileBytes.unpack512 v := by funext t; rfl
private theorem eval_u1024_fn (v : Nat) : (ChunkTree.u1024 v).eval = AsmCore.Process.FileBytes.unpack1024 v := by funext t; rfl
private theorem eval_u2048_fn (v : Nat) : (ChunkTree.u2048 v).eval = AsmCore.Process.FileBytes.unpack2048 v := by funext t; rfl
private theorem eval_u4096_fn (v : Nat) : (ChunkTree.u4096 v).eval = AsmCore.Process.FileBytes.unpack4096 v := by funext t; rfl

open Lean Meta Elab Term in
private meta partial def parseFileBytesTree (e : Expr) : MetaM (Expr × Nat × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.concat 2 then
    let f := ec.getArg! 0
    let g := ec.getArg! 1
    let (lt, ll, hl) ← parseFileBytesTree f
    let (rt, rl, hr) ← parseFileBytesTree g
    let tot := ll + rl
    let totE := mkRawNatLit tot
    let nodeE := mkApp3 (mkConst ``ChunkTree.node) totE lt rt
    let prf := mkAppN (mkConst ``eval_node_fn) #[totE, lt, rt, f, g, hl, hr]
    return (nodeE, tot, prf)
  let mkLeaf (ctor eqLem : Name) (n : Nat) (v : Expr) : Expr × Nat × Expr :=
    (mkApp (mkConst ctor) v, n, mkApp (mkConst eqLem) v)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack4096 1 then
    return mkLeaf ``ChunkTree.u4096 ``eval_u4096_fn 4096 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack2048 1 then
    return mkLeaf ``ChunkTree.u2048 ``eval_u2048_fn 2048 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack1024 1 then
    return mkLeaf ``ChunkTree.u1024 ``eval_u1024_fn 1024 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack512 1 then
    return mkLeaf ``ChunkTree.u512 ``eval_u512_fn 512 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack256 1 then
    return mkLeaf ``ChunkTree.u256 ``eval_u256_fn 256 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack128 1 then
    return mkLeaf ``ChunkTree.u128 ``eval_u128_fn 128 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack64 1 then
    return mkLeaf ``ChunkTree.u64 ``eval_u64_fn 64 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack32 1 then
    return mkLeaf ``ChunkTree.u32 ``eval_u32_fn 32 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack16 1 then
    return mkLeaf ``ChunkTree.u16 ``eval_u16_fn 16 (ec.getArg! 0)
  if ec.isAppOfArity ``AsmCore.Process.FileBytes.unpack8 1 then
    return mkLeaf ``ChunkTree.u8 ``eval_u8_fn 8 (ec.getArg! 0)
  throwError "parseFileBytesTree: unexpected FileBytes node `{ec}`"

open Lean Meta Elab Term in
local elab "cli_elf_chunk_tree%" : term => do
  let some val := (← getConstInfo ``cliElfBytes).value?
    | throwError "cli_elf_chunk_tree%: cliElfBytes has no value"
  let vc := val.cleanupAnnotations
  unless vc.isApp do throwError "cli_elf_chunk_tree%: expected application"
  let (treeExpr, _, _) ← parseFileBytesTree vc.appFn!
  return treeExpr

open Lean Meta Elab Term in
local elab "cli_elf_tree_eq_proof%" : term => do
  let some val := (← getConstInfo ``cliElfBytes).value?
    | throwError "cli_elf_tree_eq_proof%: cliElfBytes has no value"
  let vc := val.cleanupAnnotations
  unless vc.isApp do throwError "cli_elf_tree_eq_proof%: expected application"
  let (_, _, fnEq) ← parseFileBytesTree vc.appFn!
  let hApp ← mkAppM ``congrFun #[fnEq, vc.appArg!]
  mkAppM ``Eq.symm #[hApp]

private def cliElfTree : ChunkTree := cli_elf_chunk_tree%

private theorem cliElfTree_valid : cliElfTree.valid = true := by rfl

private theorem cliElfBytes_eq_tree : cliElfBytes = cliElfTree.eval [] := by
  exact cli_elf_tree_eq_proof%

private theorem cliElfBytes_length : cliElfBytes.length = 1523448 := by
  rw [cliElfBytes_eq_tree, ChunkTree.eval_length cliElfTree [] cliElfTree_valid]
  rfl

private theorem cliElfBytes_take64 : cliElfBytes.take 64 = cliElfTree.takeList 64 [] := by
  rw [cliElfBytes_eq_tree, ChunkTree.takeList_eq_take cliElfTree 64 [] cliElfTree_valid]

/-! ## 2. Total `SymTrie` Insertion, Single-Match `collectFuncSymsFast`, & Prefix-Filtered Strtab Walk -/

private def symTriePrefInv : SymTrie → Nat → Nat → Prop
  | .empty, _, _ => True
  | .leaf k _, bit, pref => k / 2 ^ bit = pref
  | .branch _ _, 0, _ => False
  | .branch l r, bit + 1, pref => symTriePrefInv l bit (2 * pref) ∧ symTriePrefInv r bit (2 * pref + 1)

private theorem symTrieInsert_empty (bit off : Nat) (v : BitVec 64) :
    SymTrie.insertAt bit off v .empty = some (.leaf off [v]) := by
  cases bit <;> rfl

private theorem div_pow_bit_split {x bit pref : Nat} (h : x / 2 ^ (bit + 1) = pref) :
    (Nat.beq ((x >>> bit) &&& 1) 0 = true → x / 2 ^ bit = 2 * pref) ∧
    (Nat.beq ((x >>> bit) &&& 1) 0 = false → x / 2 ^ bit = 2 * pref + 1) := by
  have hbit : ((x >>> bit) &&& 1) = (x / 2 ^ bit) % 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hdiv : (x / 2 ^ bit) / 2 = pref := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact h
  constructor
  · intro hb
    have h0 : (x / 2 ^ bit) % 2 = 0 := by rw [← hbit]; exact Nat.eq_of_beq_eq_true hb
    omega
  · intro hb
    have hne : (x / 2 ^ bit) % 2 ≠ 0 := by
      intro hz; rw [← hbit] at hz; simp [hz] at hb
    omega

private def symTrieInsertTotal : Nat → Nat → BitVec 64 → SymTrie → SymTrie
  | 0, off, v, .empty => .leaf off [v]
  | 0, _, v, .leaf k vs => .leaf k (v :: vs)
  | 0, _, _, .branch l r => .branch l r
  | _ + 1, off, v, .empty => .leaf off [v]
  | bit + 1, off, v, .branch l r =>
    bif Nat.beq ((off >>> bit) &&& 1) 0 then
      .branch (symTrieInsertTotal bit off v l) r
    else
      .branch l (symTrieInsertTotal bit off v r)
  | bit + 1, off, v, .leaf k vs =>
    bif Nat.beq off k then
      .leaf k (v :: vs)
    else
      match Nat.beq ((k >>> bit) &&& 1) 0, Nat.beq ((off >>> bit) &&& 1) 0 with
      | true,  true  => .branch (symTrieInsertTotal bit off v (.leaf k vs)) .empty
      | true,  false => .branch (.leaf k vs) (.leaf off [v])
      | false, true  => .branch (.leaf off [v]) (.leaf k vs)
      | false, false => .branch .empty (symTrieInsertTotal bit off v (.leaf k vs))

private theorem symTrieInsertTotal_spec :
    ∀ (bit pref off : Nat) (v : BitVec 64) (tr : SymTrie),
      off / 2 ^ bit = pref → symTriePrefInv tr bit pref →
      SymTrie.insertAt bit off v tr = some (symTrieInsertTotal bit off v tr) ∧
        symTriePrefInv (symTrieInsertTotal bit off v tr) bit pref
  | 0, pref, off, v, .empty, hoff, _ => ⟨rfl, hoff⟩
  | 0, pref, off, v, .leaf k vs, hoff, hk => by
    have heq : off = k := by
      change k / 2 ^ 0 = pref at hk
      rw [Nat.pow_zero, Nat.div_one] at hoff hk
      exact hoff.trans hk.symm
    subst heq; exact ⟨by simp [SymTrie.insertAt, symTrieInsertTotal], hk⟩
  | 0, _, _, _, .branch _ _, _, hinv => hinv.elim
  | _ + 1, pref, off, v, .empty, hoff, _ => ⟨rfl, hoff⟩
  | bit + 1, pref, off, v, .branch l r, hoff, ⟨hl, hr⟩ => by
    have hs := div_pow_bit_split hoff
    unfold SymTrie.insertAt symTrieInsertTotal
    cases hb : Nat.beq ((off >>> bit) &&& 1) 0 with
    | true =>
      simp only [Bool.cond_true]
      obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref) off v l (hs.1 hb) hl
      rw [heq]; exact ⟨rfl, hinv', hr⟩
    | false =>
      simp only [Bool.cond_false]
      obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref + 1) off v r (hs.2 hb) hr
      rw [heq]; exact ⟨rfl, hl, hinv'⟩
  | bit + 1, pref, off, v, .leaf k vs, hoff, hk => by
    have hso := div_pow_bit_split hoff
    have hsk := div_pow_bit_split hk
    unfold SymTrie.insertAt symTrieInsertTotal
    cases hok : Nat.beq off k with
    | true => simp only [Bool.cond_true, true_and]; exact hk
    | false =>
      simp only [Bool.cond_false]
      cases hkb : Nat.beq ((k >>> bit) &&& 1) 0 <;> cases hob : Nat.beq ((off >>> bit) &&& 1) 0
      · simp only [Bool.cond_false]
        obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref + 1) off v (.leaf k vs) (hso.2 hob) (hsk.2 hkb)
        rw [heq]; exact ⟨rfl, trivial, hinv'⟩
      · simp only [Bool.cond_false, Bool.cond_true, symTrieInsert_empty, Option.map, true_and]
        exact ⟨hso.1 hob, hsk.2 hkb⟩
      · simp only [Bool.cond_true, Bool.cond_false, symTrieInsert_empty, Option.map, true_and]
        exact ⟨hsk.1 hkb, hso.2 hob⟩
      · simp only [Bool.cond_true]
        obtain ⟨heq, hinv'⟩ := symTrieInsertTotal_spec bit (2 * pref) off v (.leaf k vs) (hso.1 hob) (hsk.1 hkb)
        rw [heq]; exact ⟨rfl, hinv', trivial⟩

private def drop16Raw : List (BitVec 8) → List (BitVec 8)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs => xs
  | _ => []

private theorem drop24Raw_cons8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (s8 : List (BitVec 8)) :
    FastElfCore.drop24Raw (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: s8) = drop16Raw s8 := by
  rcases s8 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7,
    _ | ⟨c8, _ | ⟨c9, _ | ⟨c10, _ | ⟨c11, _ | ⟨c12, _ | ⟨c13, _ | ⟨c14, _ | ⟨c15, xs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals rfl

private noncomputable def collectFuncSymsFast (strSize depth : Nat) :
    Nat → List (BitVec 8) → SymTrie → Option (SymTrie × List (BitVec 8))
  | 0, cur, tr => some (tr, cur)
  | n + 1, b0 :: b1 :: b2 :: b3 :: b4 :: _ :: b6 :: b7 :: s8, tr =>
    FastElfCore.withList (drop16Raw s8) fun nextCur =>
    bif Nat.beq (b4.toFin.val &&& 0xf) 2 then
      bif !(Nat.beq (b6.toFin.val ||| (b7.toFin.val <<< 8)) 0) then
        FastElfCore.withNat
          (((b0.toFin.val ||| (b1.toFin.val <<< 8)) ||| (b2.toFin.val <<< 16)) ||| (b3.toFin.val <<< 24))
          fun stName =>
        bif Nat.beq stName 0 then
          collectFuncSymsFast strSize depth n nextCur tr
        else bif Nat.blt stName strSize then
          let stVal := headU64B s8
          collectFuncSymsFast strSize depth n nextCur (symTrieInsertTotal depth stName stVal tr)
        else none
      else collectFuncSymsFast strSize depth n nextCur tr
    else collectFuncSymsFast strSize depth n nextCur tr
  | n + 1, cur, tr => collectFuncSyms strSize depth (n + 1) cur tr

private theorem collectFuncSymsFast_eq (strSize depth : Nat) (hsz : strSize ≤ 2 ^ depth) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (tr : SymTrie),
      symTriePrefInv tr depth 0 →
      collectFuncSyms strSize depth n cur tr = collectFuncSymsFast strSize depth n cur tr
  | 0, _, _, _ => rfl
  | n + 1, cur, tr, hinv => by
    rcases cur with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, s8⟩⟩⟩⟩⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · unfold collectFuncSyms collectFuncSymsFast
      simp only [FastElfCore.withList_eq, FastElfCore.withNat_eq, drop24Raw_cons8,
        FastElfCore.drop4Raw, FastElfCore.drop8Raw, FastElfCore.drop8StepRaw, FastElfCore.pairStep,
        FastElfCore.headU16NonZeroB, FastElfCore.headU32B]
      by_cases h1 : Nat.beq (b4.toFin.val &&& 0xf) 2 = true
      · simp only [h1, Bool.cond_true]
        by_cases h2 : (!(Nat.beq (b6.toFin.val ||| (b7.toFin.val <<< 8)) 0)) = true
        · simp only [h2, Bool.cond_true]
          let stName := ((b0.toFin.val ||| (b1.toFin.val <<< 8)) ||| (b2.toFin.val <<< 16)) ||| (b3.toFin.val <<< 24)
          change (bif Nat.beq stName 0 then _ else bif Nat.blt stName strSize then _ else none) =
                 (bif Nat.beq stName 0 then _ else bif Nat.blt stName strSize then _ else none)
          by_cases h3 : Nat.beq stName 0 = true
          · simp only [h3, Bool.cond_true]
            exact collectFuncSymsFast_eq strSize depth hsz n (drop16Raw s8) tr hinv
          · simp only [Bool.eq_false_iff.mpr h3, Bool.cond_false]
            by_cases h4 : Nat.blt stName strSize = true
            · simp only [h4, Bool.cond_true]
              have hlt : stName < strSize := Nat.blt_eq.mp h4
              have hdiv0 : stName / 2 ^ depth = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hsz)
              obtain ⟨hins, hinv'⟩ := symTrieInsertTotal_spec depth 0 stName (headU64B s8) tr hdiv0 hinv
              rw [hins]
              exact collectFuncSymsFast_eq strSize depth hsz n (drop16Raw s8) _ hinv'
            · simp only [Bool.eq_false_iff.mpr h4, Bool.cond_false]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.cond_false]
          exact collectFuncSymsFast_eq strSize depth hsz n (drop16Raw s8) tr hinv
      · simp only [Bool.eq_false_iff.mpr h1, Bool.cond_false]
        exact collectFuncSymsFast_eq strSize depth hsz n (drop16Raw s8) tr hinv

private theorem collectFuncSymsFast_prefInv (strSize depth : Nat) (hsz : strSize ≤ 2 ^ depth) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (tr tr' : SymTrie) (rem : List (BitVec 8)),
      symTriePrefInv tr depth 0 →
      collectFuncSymsFast strSize depth n cur tr = some (tr', rem) →
      symTriePrefInv tr' depth 0
  | 0, _, _, _, _, hinv, h => by cases h; exact hinv
  | n + 1, cur, tr, tr', rem, hinv, h => by
    rw [← collectFuncSymsFast_eq strSize depth hsz (n + 1) cur tr hinv] at h
    unfold collectFuncSyms at h
    simp only [FastElfCore.withList_eq, FastElfCore.withNat_eq] at h
    cases hd4 : FastElfCore.drop4Raw cur with
    | nil => rw [hd4] at h; cases h
    | cons b4 s5 =>
      rw [hd4] at h
      by_cases h1 : Nat.beq (b4.toFin.val &&& 0xf) 2 = true
      · simp only [h1, Bool.cond_true] at h
        cases s5 with
        | nil => cases h
        | cons _ s6 =>
          by_cases h2 : FastElfCore.headU16NonZeroB s6 = true
          · simp only [h2, Bool.cond_true] at h
            by_cases h3 : Nat.beq (FastElfCore.headU32B cur) 0 = true
            · simp only [h3, Bool.cond_true] at h
              rw [collectFuncSymsFast_eq strSize depth hsz n _ tr hinv] at h
              exact collectFuncSymsFast_prefInv strSize depth hsz n _ tr tr' rem hinv h
            · simp only [Bool.eq_false_iff.mpr h3, Bool.cond_false] at h
              by_cases h4 : Nat.blt (FastElfCore.headU32B cur) strSize = true
              · simp only [h4, Bool.cond_true] at h
                have hdiv0 : FastElfCore.headU32B cur / 2 ^ depth = 0 :=
                  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.blt_eq.mp h4) hsz)
                obtain ⟨hins, hinv'⟩ := symTrieInsertTotal_spec depth 0 _ (headU64B (FastElfCore.drop8Raw cur)) tr hdiv0 hinv
                rw [hins] at h; dsimp only at h
                rw [collectFuncSymsFast_eq strSize depth hsz n _ _ hinv'] at h
                exact collectFuncSymsFast_prefInv strSize depth hsz n _ _ tr' rem hinv' h
              · simp only [Bool.eq_false_iff.mpr h4, Bool.cond_false] at h; cases h
          · simp only [Bool.eq_false_iff.mpr h2, Bool.cond_false] at h
            rw [collectFuncSymsFast_eq strSize depth hsz n _ tr hinv] at h
            exact collectFuncSymsFast_prefInv strSize depth hsz n _ tr tr' rem hinv h
      · simp only [Bool.eq_false_iff.mpr h1, Bool.cond_false] at h
        rw [collectFuncSymsFast_eq strSize depth hsz n _ tr hinv] at h
        exact collectFuncSymsFast_prefInv strSize depth hsz n _ tr tr' rem hinv h

private def updateCountsPre (rem : Nat) (cur : List (BitVec 8)) (vals : List (BitVec 64)) :
    List (Nat × List (BitVec 8) × BitVec 64) → List Nat → Option (List Nat)
  | [], [] => some []
  | (patLen, pat, expAddr) :: ts, c :: cs =>
    bif Nat.ble patLen rem && fastStartsWith pat cur then
      match vals with
      | [v] =>
        if v == expAddr && c == 0 then
          (updateCountsPre rem cur vals ts cs).map ((c + 1) :: ·)
        else none
      | _ => none
    else
      (updateCountsPre rem cur vals ts cs).map (c :: ·)
  | _, _ => none

private theorem updateCountsPre_eq (rem : Nat) (cur : List (BitVec 8)) (vals : List (BitVec 64)) :
    ∀ (ts : List (List (BitVec 8) × BitVec 64)) (cs : List Nat),
      updateCountsForBucket rem cur vals ts cs =
        updateCountsPre rem cur vals (ts.map fun p => (p.1.length, p.1, p.2)) cs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (pat, expAddr) :: ts, c :: cs => by
    simp only [updateCountsForBucket, updateCountsPre, List.map_cons]
    rw [updateCountsPre_eq rem cur vals ts cs]
    cases hble : Nat.ble pat.length rem <;> cases hsw : fastStartsWith pat cur
    · have hnot : ¬ (pat.length ≤ rem) := by
        intro h; have := Nat.ble_eq.mpr h; rw [hble] at this; exact Bool.false_ne_true this
      simp [hnot]
    · have hnot : ¬ (pat.length ≤ rem) := by
        intro h; have := Nat.ble_eq.mpr h; rw [hble] at this; exact Bool.false_ne_true this
      simp [hnot]
    · simp
    · have hle : pat.length ≤ rem := Nat.ble_eq.mp hble
      simp [hle]; rfl

private theorem updateCountsPre_length (rem : Nat) (cur : List (BitVec 8)) (vals : List (BitVec 64)) :
    ∀ (ts : List (Nat × List (BitVec 8) × BitVec 64)) (cs cs' : List Nat),
      updateCountsPre rem cur vals ts cs = some cs' → cs.length = cs'.length
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | (patLen, pat, expAddr) :: ts, c :: cs, cs', h => by
    simp only [updateCountsPre] at h
    cases hcond : (Nat.ble patLen rem && fastStartsWith pat cur)
    · simp only [hcond, Bool.cond_false] at h
      cases hu : updateCountsPre rem cur vals ts cs with
      | none => rw [hu] at h; cases h
      | some rs => rw [hu] at h; cases h; simp [updateCountsPre_length rem cur vals ts cs rs hu]
    · simp only [hcond, Bool.cond_true] at h
      cases vals with
      | nil => cases h
      | cons v vs =>
        cases vs with
        | cons _ _ => cases h
        | nil =>
          by_cases hvc : (v == expAddr && c == 0) = true
          · simp only [hvc, ↓reduceIte] at h
            cases hu : updateCountsPre rem cur [v] ts cs with
            | none => rw [hu] at h; cases h
            | some rs =>
              rw [hu] at h; simp only [Option.map_some, Option.some.injEq] at h
              subst h; simp [updateCountsPre_length rem cur [v] ts cs rs hu]
          · simp only [hvc] at h
            cases h

private def hasMlKemPrefix : List (BitVec 8) → Bool
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: _ :: _ :: _ :: _ :: b10 :: _ =>
    Nat.beq 95 b0.toFin.val && Nat.beq 82 b1.toFin.val &&
    Nat.beq 78 b2.toFin.val && Nat.beq 118 b3.toFin.val &&
    ((Nat.beq 78 b4.toFin.val && Nat.beq 102 b10.toFin.val) ||
     (Nat.beq 77 b4.toFin.val && Nat.beq 115 b5.toFin.val))
  | _ => false

private theorem fastStartsWith_imp_eq {p c : BitVec 8} {ps cs : List (BitVec 8)}
    (h : fastStartsWith (p :: ps) (c :: cs) = true) :
    p.toFin.val = c.toFin.val ∧ fastStartsWith ps cs = true := by
  unfold fastStartsWith at h
  cases hb : Nat.beq p.toFin.val c.toFin.val with
  | false => rw [hb] at h; cases h
  | true => rw [hb] at h; exact ⟨Nat.eq_of_beq_eq_true hb, h⟩

private theorem fastStartsWith_preserves_prefix {pat cur : List (BitVec 8)}
    (h : fastStartsWith pat cur = true) (hp : hasMlKemPrefix pat = true) :
    hasMlKemPrefix cur = true := by
  rcases pat with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, ps⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | cases hp | skip
  rcases cur with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | ⟨c9, _ | ⟨c10, cs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; cases h
  · obtain ⟨e0, h⟩ := fastStartsWith_imp_eq h; obtain ⟨e1, h⟩ := fastStartsWith_imp_eq h
    obtain ⟨e2, h⟩ := fastStartsWith_imp_eq h; obtain ⟨e3, h⟩ := fastStartsWith_imp_eq h
    obtain ⟨e4, h⟩ := fastStartsWith_imp_eq h; obtain ⟨e5, h⟩ := fastStartsWith_imp_eq h
    obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h
    obtain ⟨_, h⟩ := fastStartsWith_imp_eq h; obtain ⟨_, h⟩ := fastStartsWith_imp_eq h
    obtain ⟨e10, _⟩ := fastStartsWith_imp_eq h
    simp only [hasMlKemPrefix, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e10]; exact hp

private theorem fastStartsWith_false_of_prefix {pat cur : List (BitVec 8)}
    (hp : hasMlKemPrefix pat = true) (hc : hasMlKemPrefix cur = false) :
    fastStartsWith pat cur = false := by
  cases h : fastStartsWith pat cur with
  | false => rfl
  | true => rw [fastStartsWith_preserves_prefix h hp] at hc; cases hc

private theorem updateCountsPre_skip_prefix (rem : Nat) (cur : List (BitVec 8))
    (vals : List (BitVec 64)) (hc : hasMlKemPrefix cur = false) :
    ∀ (ts : List (Nat × List (BitVec 8) × BitVec 64)) (cs : List Nat),
      ts.length = cs.length →
      (∀ t ∈ ts, hasMlKemPrefix t.2.1 = true) →
      updateCountsPre rem cur vals ts cs = some cs
  | [], [], _, _ => rfl
  | (patLen, pat, expAddr) :: ts, c :: cs, hlen, hpre => by
    have hsw : fastStartsWith pat cur = false :=
      fastStartsWith_false_of_prefix (hpre _ (List.Mem.head _)) hc
    simp only [updateCountsPre, hsw, Bool.and_false, Bool.cond_false]
    rw [updateCountsPre_skip_prefix rem cur vals hc ts cs (Nat.succ.inj hlen)
          (fun t ht => hpre t (List.Mem.tail _ ht))]
    rfl

private noncomputable def walkSortedStrtabPre (strSize : Nat)
    (targets : List (Nat × List (BitVec 8) × BitVec 64)) :
    Nat → List (BitVec 8) → List (Nat × List (BitVec 64)) → List Nat → Bool
  | _, _, [], counts => counts.all (· == 1)
  | prevOff, cur, (off, vals) :: rest, counts =>
    bif Nat.blt off prevOff || !Nat.blt off strSize then false
    else
      FastElfCore.withList (FastElfCore.fastDropBytes (off - prevOff) cur) fun cur' =>
      bif hasMlKemPrefix cur' then
        match updateCountsPre (strSize - off) cur' vals targets counts with
        | none => false
        | some counts' => walkSortedStrtabPre strSize targets off cur' rest counts'
      else
        walkSortedStrtabPre strSize targets off cur' rest counts

private theorem blt_or_not_blt_eq (off prevOff strSize : Nat) :
    (Nat.blt off prevOff || !Nat.blt off strSize) = (decide (off < prevOff) || decide (off ≥ strSize)) := by
  by_cases h1 : off < prevOff <;> by_cases h2 : off < strSize
  · have hb1 : Nat.blt off prevOff = true := Nat.blt_eq.mpr h1
    have hge : ¬(off ≥ strSize) := by omega
    simp [hb1, h1, hge]
  · have hb1 : Nat.blt off prevOff = true := Nat.blt_eq.mpr h1
    have hge : off ≥ strSize := by omega
    simp [hb1, h1, hge]
  · have hb1 : Nat.blt off prevOff = false := by cases h : Nat.blt off prevOff with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) h1
    have hb2 : Nat.blt off strSize = true := Nat.blt_eq.mpr h2
    have hge : ¬(off ≥ strSize) := by omega
    simp [hb1, hb2, h1, hge]
  · have hb1 : Nat.blt off prevOff = false := by cases h : Nat.blt off prevOff with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) h1
    have hb2 : Nat.blt off strSize = false := by cases h : Nat.blt off strSize with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) h2
    have hge : off ≥ strSize := by omega
    simp [hb1, hb2, h1, hge]

private theorem walkSortedStrtabPre_eq (strSize : Nat)
    (targets : List (List (BitVec 8) × BitVec 64))
    (targetsPre : List (Nat × List (BitVec 8) × BitVec 64))
    (hteq : (targets.map fun p => (p.1.length, p.1, p.2)) = targetsPre)
    (hpre : ∀ t ∈ targetsPre, hasMlKemPrefix t.2.1 = true) :
    ∀ (prevOff : Nat) (cur : List (BitVec 8)) (xs : List (Nat × List (BitVec 64))) (counts : List Nat),
      targetsPre.length = counts.length →
      walkSortedStrtab strSize targets prevOff cur xs counts =
        walkSortedStrtabPre strSize targetsPre prevOff cur xs counts
  | _, _, [], _, _ => rfl
  | prevOff, cur, (off, vals) :: rest, counts, hlen => by
    simp only [walkSortedStrtab, walkSortedStrtabPre, FastElfCore.withList_eq, blt_or_not_blt_eq]
    cases hcond : (decide (off < prevOff) || decide (off ≥ strSize)) with
    | true => simp only [↓reduceIte, Bool.cond_true]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      rw [updateCountsPre_eq, hteq]
      generalize FastElfCore.fastDropBytes (off - prevOff) cur = cur'
      cases hp : hasMlKemPrefix cur' with
      | false =>
        simp only [Bool.cond_false]
        rw [updateCountsPre_skip_prefix (strSize - off) cur' vals hp targetsPre counts hlen hpre]
        exact walkSortedStrtabPre_eq strSize targets targetsPre hteq hpre off cur' rest counts hlen
      | true =>
        simp only [Bool.cond_true]
        cases hupd : updateCountsPre (strSize - off) cur' vals targetsPre counts with
        | none => rfl
        | some counts' =>
          have hlen' : targetsPre.length = counts'.length :=
            hlen.trans (updateCountsPre_length _ _ _ _ _ _ hupd)
          exact walkSortedStrtabPre_eq strSize targets targetsPre hteq hpre off cur' rest counts' hlen'

private theorem drop_drop_take_shdr (eShoff symStart n : Nat) (hge : symStart ≤ eShoff) :
    ((cliElfBytes.drop symStart).drop (eShoff - symStart)).take n =
      (cliElfTree.dropList eShoff []).take n := by
  rw [List.drop_drop, Nat.add_sub_cancel' hge,
      cliElfBytes_eq_tree, ChunkTree.dropList_eq_drop cliElfTree eShoff [] cliElfTree_valid]

private theorem cliElfBytes_drop_sym :
    cliElfBytes.drop 0x124590 = cliElfTree.dropList 0x124590 [] := by
  rw [cliElfBytes_eq_tree, ChunkTree.dropList_eq_drop cliElfTree 0x124590 [] cliElfTree_valid]

private def cliEhdrSummary (ehdr : List (BitVec 8)) : Nat × Nat × Nat :=
  (AsmCore.Process.listReadU64LE ehdr 40,
   AsmCore.Process.listReadU16LE ehdr 58,
   AsmCore.Process.listReadU16LE ehdr 60)

private def cliShdrSummary (shTable : List (BitVec 8)) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) × Nat × Nat × Nat × Nat :=
  let strSh := shTable.drop (20 * 64)
  (AsmCore.Process.findSymtabShdr 21 shTable,
   AsmCore.Process.listReadU32LE strSh 4,
   AsmCore.Process.listReadU64LE strSh 8,
   AsmCore.Process.listReadU64LE strSh 24,
   AsmCore.Process.listReadU64LE strSh 32)

private theorem cli_ehdr_summary :
    cliEhdrSummary (cliElfTree.takeList 64 []) = (1522104, 64, 21) := rfl

set_option maxRecDepth 20000 in
private theorem cli_shdr_summary :
    cliShdrSummary ((cliElfTree.dropList 1522104 []).take (21 * 64)) =
      (some (0, 1197456, 147336, 20, 5504, 24), 3, 0, 1344977, 177127) := rfl

private def asciiNatsToBv8Nul : List Nat → List (BitVec 8)
  | [] => [0#8]
  | n :: ns => BitVec.ofNat 8 n :: asciiNatsToBv8Nul ns

private theorem asciiNulBytes_of_asciiNats (s : String) (ns : List Nat)
    (hAscii : AtomSep.ObjLink.FastStrCore.allAsciiNats ns = true)
    (hEq : s = String.ofList (AtomSep.ObjLink.FastStrCore.asciiNatsToChars ns)) :
    asciiNulBytes s = asciiNatsToBv8Nul ns := by
  rw [hEq]; clear hEq s; unfold asciiNulBytes; rw [String.toList_ofList]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [AtomSep.ObjLink.FastStrCore.allAsciiNats, Bool.and_eq_true] at hAscii
    have hn : n < 128 := by simpa [Nat.blt_eq] using hAscii.1
    have hval : (Char.ofNat n).toNat = n := by
      have hv : n.isValidChar := Or.inl (by omega)
      simp [Char.ofNat, Char.ofNatAux, hv]
    simp only [AtomSep.ObjLink.FastStrCore.asciiNatsToChars, List.map_cons,
      List.cons_append, hval, asciiNatsToBv8Nul, ih hAscii.2]

open Lean Meta Elab Term in
local elab "str_nats% " s:str : term => do
  let natTy : Expr := Lean.mkConst `Nat
  let nilE : Expr := Lean.mkApp (Lean.mkConst `List.nil [Lean.Level.zero]) natTy
  let consC : Expr := Lean.mkConst `List.cons [Lean.Level.zero]
  let mut acc : Expr := nilE
  for c in s.getString.toList.reverse do
    acc := Lean.mkApp3 consC natTy (Lean.mkRawNatLit c.toNat) acc
  return acc

open Lean Meta Elab Term in
local elab "str_nul_bytes% " s:str : term => do
  let bytes := s.getString.toList.map (fun c => c.toNat) ++ [0]
  let bv8 : Expr := Lean.mkApp (Lean.mkConst `BitVec) (Lean.mkRawNatLit 8)
  let nilE : Expr := Lean.mkApp (Lean.mkConst `List.nil [Lean.Level.zero]) bv8
  let consC : Expr := Lean.mkConst `List.cons [Lean.Level.zero]
  let mut acc : Expr := nilE
  for b in bytes.reverse do
    let bE : Expr := Lean.mkApp2 (Lean.mkConst `BitVec.ofNat) (Lean.mkRawNatLit 8) (Lean.mkRawNatLit b)
    acc := Lean.mkApp3 consC bv8 bE acc
  return acc

private theorem ascii_kyberEncaps :
    asciiNulBytes kyberEncapsSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate" :=
  asciiNulBytes_of_asciiNats kyberEncapsSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate") rfl rfl
private theorem ascii_kyberDecaps :
    asciiNulBytes kyberDecapsSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" :=
  asciiNulBytes_of_asciiNats kyberDecapsSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate") rfl rfl
private theorem ascii_mlkemFromSeed :
    asciiNulBytes mlkemFromSeedSym = str_nul_bytes% "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed" :=
  asciiNulBytes_of_asciiNats mlkemFromSeedSym (str_nats% "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed") rfl rfl
private theorem ascii_mlkemEncaps1 :
    asciiNulBytes mlkemEncaps1Sym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1" :=
  asciiNulBytes_of_asciiNats mlkemEncaps1Sym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1") rfl rfl
private theorem ascii_mlkemDecaps :
    asciiNulBytes mlkemDecapsSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key" :=
  asciiNulBytes_of_asciiNats mlkemDecapsSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key") rfl rfl
private theorem ascii_kyberKeyGen :
    asciiNulBytes kyberKeyGenSym = str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" :=
  asciiNulBytes_of_asciiNats kyberKeyGenSym (str_nats% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair") rfl rfl

private def cliTargetsPre : List (Nat × List (BitVec 8) × BitVec 64) :=
  [(68, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate", 0x2d95bc#64),
   (68, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate", 0x2d95ac#64),
   (104, str_nul_bytes% "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed", 0x2d5588#64),
   (75, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1", 0x2d61c4#64),
   (89, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key", 0x2d9598#64),
   (74, str_nul_bytes% "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair", 0x2d95cc#64)]

private theorem cliTargetsPre_eq :
    ([(asciiNulBytes kyberEncapsSym, 0x2d95bc#64),
      (asciiNulBytes kyberDecapsSym, 0x2d95ac#64),
      (asciiNulBytes mlkemFromSeedSym, 0x2d5588#64),
      (asciiNulBytes mlkemEncaps1Sym, 0x2d61c4#64),
      (asciiNulBytes mlkemDecapsSym, 0x2d9598#64),
      (asciiNulBytes kyberKeyGenSym, 0x2d95cc#64)].map fun p => (p.1.length, p.1, p.2)) =
      cliTargetsPre := by
  rw [ascii_kyberEncaps, ascii_kyberDecaps, ascii_mlkemFromSeed,
      ascii_mlkemEncaps1, ascii_mlkemDecaps, ascii_kyberKeyGen]
  rfl

private theorem cliTargetsPre_prefix :
    ∀ t ∈ cliTargetsPre, hasMlKemPrefix t.2.1 = true := by
  intro t ht
  simp only [cliTargetsPre, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fastCheckSampleNttSymtab_reduce
    (elfBytes ehdr shTable atSym : List (BitVec 8)) (pl : AtomSep.ObjLink.LinkPlacement)
    (hlen : elfBytes.length = 1523448)
    (hehdr : elfBytes.take 64 = ehdr)
    (hdrop : elfBytes.drop 0x124590 = atSym)
    (hehdrSum : cliEhdrSummary ehdr = (1522104, 64, 21))
    (hshTable : (atSym.drop (1522104 - 0x124590)).take (21 * 64) = shTable)
    (hshdrSum : cliShdrSummary shTable =
      (some (0, 1197456, 147336, 20, 5504, 24), 3, 0, 1344977, 177127))
    (h0 : pl.symAddr kyberEncapsSym = 0x2d95bc#64)
    (h1 : pl.symAddr kyberDecapsSym = 0x2d95ac#64)
    (h2 : pl.symAddr mlkemFromSeedSym = 0x2d5588#64)
    (h3 : pl.symAddr mlkemEncaps1Sym = 0x2d61c4#64)
    (h4 : pl.symAddr mlkemDecapsSym = 0x2d9598#64)
    (h5 : pl.symAddr kyberKeyGenSym = 0x2d95cc#64)
    (hbody :
      (match collectFuncSymsFast 177127 20 5504 atSym .empty with
       | none => false
       | some (tr1, atGlob) =>
         match collectFuncSymsFast 177127 20 635 atGlob tr1 with
         | none => false
         | some (tr, afterSym) =>
           FastElfCore.withList (FastElfCore.fastDropBytes 185 afterSym) fun atStr =>
             walkSortedStrtabPre 177127 cliTargetsPre 0 atStr (tr.toListAux []) [0, 0, 0, 0, 0, 0])
      = true) :
    fastCheckSampleNttSymtab elfBytes 1523448 0x124590 pl = true := by
  have he1 : AsmCore.Process.listReadU64LE ehdr 40 = 1522104 := congrArg Prod.fst hehdrSum
  have he2 : AsmCore.Process.listReadU16LE ehdr 58 = 64 := congrArg (fun p => p.2.1) hehdrSum
  have he3 : AsmCore.Process.listReadU16LE ehdr 60 = 21 := congrArg (fun p => p.2.2) hehdrSum
  have hs0 : AsmCore.Process.findSymtabShdr 21 shTable = some (0, 1197456, 147336, 20, 5504, 24) :=
    congrArg Prod.fst hshdrSum
  have hs1 : AsmCore.Process.listReadU32LE (shTable.drop (20 * 64)) 4 = 3 :=
    congrArg (fun p => p.2.1) hshdrSum
  have hs2 : AsmCore.Process.listReadU64LE (shTable.drop (20 * 64)) 8 = 0 :=
    congrArg (fun p => p.2.2.1) hshdrSum
  have hs3 : AsmCore.Process.listReadU64LE (shTable.drop (20 * 64)) 24 = 1344977 :=
    congrArg (fun p => p.2.2.2.1) hshdrSum
  have hs4 : AsmCore.Process.listReadU64LE (shTable.drop (20 * 64)) 32 = 177127 :=
    congrArg (fun p => p.2.2.2.2) hshdrSum
  unfold fastCheckSampleNttSymtab
  rw [FastElfCore.fastLenAndDropBytes_eq, hlen, hdrop, FastElfCore.fastTake_eq_take, hehdr]
  dsimp only
  rw [he1, he2, he3]
  rw [FastElfCore.fastDropBytes_eq_drop, FastElfCore.fastTake_eq_take, hshTable, hs0]
  dsimp only
  rw [hs1, hs2, hs3, hs4, h0, h1, h2, h3, h4, h5]
  have hif1 : ((1523448 != 1523448 || decide (1523448 < 64) || decide (0x124590 > 1523448)) = true) = False := by decide
  have hif2 : ((1522104 == 0 || 21 == 0 || 64 != 64 || decide (1522104 < 0x124590) || decide (1522104 + 21 * 64 > 1523448)) = true) = False := by decide
  have hif3 : (((0 &&& 0x800) != 0 || 24 != 24 || 147336 % 24 != 0 || decide (5504 > 147336 / 24) ||
      1197456 != 0x124590 || decide (0x124590 + 147336 / 24 * 24 > 1344977) ||
      decide (20 ≥ 21) || 3 != 3 || (0 &&& 0x800) != 0 ||
      decide (1344977 + 177127 > 1523448)) = true) = False := by decide
  simp only [hif1, hif2, hif3, ↓reduceIte]
  rw [show (if 177127 ≤ 1048576 then 20 else 32) = 20 by decide,
      show 147336 / 24 - 5504 = 635 by decide,
      show 1344977 - (0x124590 + 147336 / 24 * 24) = 185 by decide]
  have hsz : 177127 ≤ 2 ^ 20 := by decide
  rw [collectFuncSymsFast_eq 177127 20 hsz 5504 atSym .empty trivial]
  cases h1c : collectFuncSymsFast 177127 20 5504 atSym .empty with
  | none => rw [h1c] at hbody; exact hbody
  | some p1 =>
    rcases p1 with ⟨tr1, atGlob⟩
    dsimp only
    have hinv1 : symTriePrefInv tr1 20 0 := collectFuncSymsFast_prefInv 177127 20 hsz 5504 atSym .empty tr1 atGlob trivial h1c
    rw [collectFuncSymsFast_eq 177127 20 hsz 635 atGlob tr1 hinv1]
    cases h2c : collectFuncSymsFast 177127 20 635 atGlob tr1 with
    | none => rw [h1c] at hbody; dsimp only at hbody; rw [h2c] at hbody; exact hbody
    | some p2 =>
      rcases p2 with ⟨tr, afterSym⟩
      dsimp only
      rw [h1c] at hbody; dsimp only at hbody
      rw [h2c] at hbody; dsimp only at hbody
      simp only [FastElfCore.withList_eq] at hbody ⊢
      rw [walkSortedStrtabPre_eq 177127 _ cliTargetsPre cliTargetsPre_eq cliTargetsPre_prefix _ _ _ _ rfl]
      exact hbody

set_option maxRecDepth 2000000 in
private theorem cli_symtab_body_ok :
    (match collectFuncSymsFast 177127 20 5504 (cliElfTree.dropList 0x124590 []) .empty with
     | none => false
     | some (tr1, atGlob) =>
       match collectFuncSymsFast 177127 20 635 atGlob tr1 with
       | none => false
       | some (tr, afterSym) =>
         FastElfCore.withList (FastElfCore.fastDropBytes 185 afterSym) fun atStr =>
           walkSortedStrtabPre 177127 cliTargetsPre 0 atStr (tr.toListAux []) [0, 0, 0, 0, 0, 0])
    = true := by exact_refl_true

/-- Kernel-verified `.symtab` + `.strtab` witness for the 5 `SampleNTT` entry points in
`cliElfBytes` (`0-sorry`). -/
theorem libsignalCliBin_symtab_ok :
    fastCheckSampleNttSymtab cliElfBytes 1523448 0x124590 libsignalCliBinPl = true :=
  fastCheckSampleNttSymtab_reduce
    cliElfBytes (cliElfTree.takeList 64 []) ((cliElfTree.dropList 1522104 []).take (21 * 64))
    (cliElfTree.dropList 0x124590 []) libsignalCliBinPl
    cliElfBytes_length cliElfBytes_take64 cliElfBytes_drop_sym cli_ehdr_summary
    (by rw [← cliElfBytes_drop_sym]; exact drop_drop_take_shdr 1522104 0x124590 (21 * 64) (by decide))
    cli_shdr_summary
    sym_kyberEncaps sym_kyberDecaps sym_mlkemFromSeed sym_mlkemEncaps1 sym_mlkemDecaps sym_kyberKeyGen
    cli_symtab_body_ok

end LibsignalBinary.Proofs.CliElfSymtab
