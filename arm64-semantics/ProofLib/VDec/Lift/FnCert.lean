/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnLift

/-!
# Linear Byte-Chunk & Per-Block `decide +kernel` Certificate Composer (`VDec.Lift.FnCert`)

- **Layer / Role**: Untrusted proof infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**:
  - Replaces `O(N^2)` global `word32OfBytesLE atom.bytes off` list-index scans in `checkFnMachAtom`
    with a single `O(N)` linear pass matching `atom.bytes` against per-block byte chunks plus
    independent `O(|block|)` per-block decode (`checkFnMachBlockBytes`) and lift
    (`liftFnBlockFast`) certificates composed via `List.Forall₂`.
  - Produces the exact same `checkFnDecompiled atom m hints fn = true` certificate consumed by
    `VDec.Lift.liftFnAtom_sound`, requiring zero changes to downstream proofs.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 AtomSep AtomSep.ObjLink VDec.IR

/-- Pointwise relation over two equal-length lists (zero-overhead `List.Forall₂` replacement). -/
inductive ListForall2 {α β : Type _} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall2 R [] []
  | cons {a : α} {b : β} {xs : List α} {ys : List β} :
      R a b → ListForall2 R xs ys → ListForall2 R (a :: xs) (b :: ys)

theorem ListForall2.append {α β : Type _} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : ListForall2 R xs1 ys1) (h2 : ListForall2 R xs2 ys2) :
    ListForall2 R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

theorem ListForall2.append_zipIdx {α β : Type _} {R : α × Nat → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β} {k : Nat} (k2 : Nat)
    (h1 : ListForall2 R (xs1.zipIdx k) ys1)
    (h2 : ListForall2 R (xs2.zipIdx k2) ys2)
    (hk : k + xs1.length = k2 := by decide +kernel) :
    ListForall2 R ((xs1 ++ xs2).zipIdx k) (ys1 ++ ys2) := by
  rw [List.zipIdx_append, hk]
  exact h1.append h2

/-! ## 1. Linear Byte-Chunk Matching & Fast Structural Equality Helpers -/

/-- Match `pre` as a prefix of `xs` in one linear pass, returning the remaining suffix.
    Uses 1-cons structural recursion (`List.rec`, zero `List.brecOn` overhead) and primitive
    `Nat.beq` on `BitVec.toNat`. -/
@[expose] def matchBytesPrefix : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8))
  | rest, [] => some rest
  | b :: rest, c :: cs =>
      match Nat.beq b.toNat c.toNat with
      | true => matchBytesPrefix rest cs
      | false => none
  | [], _ :: _ => none

/-- Match `pre` as a prefix of `xs` while simultaneously accumulating `off + pre.length` in one
    linear pass (avoiding a second `List.length` pass in `chunksMatchStartOffs`). -/
@[expose] def matchBytesPrefixLen (off : Nat) :
    List (BitVec 8) → List (BitVec 8) → Option (Nat × List (BitVec 8))
  | rest, [] => some (off, rest)
  | b :: rest, c :: cs =>
      match Nat.beq b.toNat c.toNat with
      | true => matchBytesPrefixLen (off + 1) rest cs
      | false => none
  | [], _ :: _ => none

/-- Match `xs` in one linear pass against `(gap_i, blkBytes_i)` chunks followed by `tail`. -/
@[expose] def eqBytesGapped :
    List (BitVec 8) → List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) → Bool
  | rest, [], tail =>
      match matchBytesPrefix rest tail with
      | some [] => true
      | _ => false
  | rest, (gap, bs) :: chs, tail =>
      match matchBytesPrefix rest gap with
      | some rest1 =>
          match matchBytesPrefix rest1 bs with
          | some rest2 => eqBytesGapped rest2 chs tail
          | none => false
      | none => false

/-- Check that cumulative byte offsets of `(gap_i, blkBytes_i)` chunks match every block's `startOff`. -/
@[expose] def chunksMatchStartOffs :
    Nat → List (List (BitVec 8) × List (BitVec 8)) → List FnMachBlock → Bool
  | _, [], [] => true
  | off, (gap, bs) :: chs, b :: blks =>
      let blkOff := off + gap.length
      Nat.beq b.startOff blkOff && chunksMatchStartOffs (blkOff + bs.length) chs blks
  | _, _, _ => false

/-- Fused single-pass check equivalent to `eqBytesGapped xs chunks tail && chunksMatchStartOffs off chunks blks`,
    eliminating the second `gap.length`/`bs.length` traversal over all atom bytes. -/
@[expose] def eqBytesGappedWithOffs (off : Nat) :
    List (BitVec 8) → List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) →
    List FnMachBlock → Bool
  | rest, [], tail, [] =>
      match matchBytesPrefix rest tail with
      | some [] => true
      | _ => false
  | rest, (gap, bs) :: chs, tail, b :: blks =>
      match matchBytesPrefixLen off rest gap with
      | some (blkOff, rest1) =>
          match Nat.beq b.startOff blkOff with
          | false => false
          | true =>
              match matchBytesPrefixLen blkOff rest1 bs with
              | some (nextOff, rest2) => eqBytesGappedWithOffs nextOff rest2 chs tail blks
              | none => false
      | none => false
  | _, _, _, _ => false

private theorem byte_eq_of_nat_beq {b c : BitVec 8} (h : Nat.beq b.toNat c.toNat = true) : b = c :=
  BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)

theorem matchBytesPrefix_eq : ∀ {xs pre rest : List (BitVec 8)},
    matchBytesPrefix xs pre = some rest → xs = pre ++ rest
  | rest, [], _, h => by simp [matchBytesPrefix] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [matchBytesPrefix] at h
  | b :: xs, c :: cs, rest, h => by
      unfold matchBytesPrefix at h
      split at h
      · rename_i heq
        rw [byte_eq_of_nat_beq heq, matchBytesPrefix_eq h]; rfl
      · cases h

private theorem matchBytesPrefixLen_eq : ∀ {off off' : Nat} {xs pre rest : List (BitVec 8)},
    matchBytesPrefixLen off xs pre = some (off', rest) →
    xs = pre ++ rest ∧ off' = off + pre.length
  | _, _, rest, [], _, h => by simp [matchBytesPrefixLen] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | _, _, [], _ :: _, _, h => by simp [matchBytesPrefixLen] at h
  | off, off', b :: xs, c :: cs, rest, h => by
      unfold matchBytesPrefixLen at h
      split at h
      · rename_i heq
        have ⟨hxs, hoff⟩ := matchBytesPrefixLen_eq h
        refine ⟨?_, ?_⟩
        · rw [byte_eq_of_nat_beq heq, hxs]; rfl
        · simp [hoff]; omega
      · cases h

theorem eqBytesGapped_eq : ∀ {xs tail : List (BitVec 8)}
    {chunks : List (List (BitVec 8) × List (BitVec 8))},
    eqBytesGapped xs chunks tail = true →
    xs = (chunks.flatMap fun p => p.1 ++ p.2) ++ tail
  | xs, tail, [], h => by
      unfold eqBytesGapped at h
      cases hm : matchBytesPrefix xs tail with
      | none => simp [hm] at h
      | some r =>
          cases r with
          | nil => simpa using matchBytesPrefix_eq hm
          | cons _ _ => simp [hm] at h
  | xs, tail, (gap, bs) :: chs, h => by
      unfold eqBytesGapped at h
      cases h1 : matchBytesPrefix xs gap with
      | none => simp [h1] at h
      | some rest1 =>
          simp only [h1] at h
          cases h2 : matchBytesPrefix rest1 bs with
          | none => simp [h2] at h
          | some rest2 =>
              simp only [h2] at h
              rw [matchBytesPrefix_eq h1, matchBytesPrefix_eq h2, eqBytesGapped_eq h]
              simp [List.append_assoc]

theorem eqBytesGappedWithOffs_eq : ∀ {off : Nat} {xs tail : List (BitVec 8)}
    {chunks : List (List (BitVec 8) × List (BitVec 8))} {blks : List FnMachBlock},
    eqBytesGappedWithOffs off xs chunks tail blks = true →
    xs = (chunks.flatMap fun p => p.1 ++ p.2) ++ tail ∧ chunksMatchStartOffs off chunks blks = true
  | _, xs, tail, [], [], h => by
      unfold eqBytesGappedWithOffs at h
      cases hm : matchBytesPrefix xs tail with
      | none => simp [hm] at h
      | some r =>
          cases r with
          | nil => exact ⟨by simpa using matchBytesPrefix_eq hm, rfl⟩
          | cons _ _ => simp [hm] at h
  | _, _, _, [], _ :: _, h => by simp [eqBytesGappedWithOffs] at h
  | _, _, _, _ :: _, [], h => by simp [eqBytesGappedWithOffs] at h
  | off, xs, tail, (gap, bs) :: chs, b :: blks, h => by
      unfold eqBytesGappedWithOffs at h
      cases h1 : matchBytesPrefixLen off xs gap with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨blkOff, rest1⟩
          simp only [h1] at h
          cases hoff : Nat.beq b.startOff blkOff with
          | false => simp [hoff] at h
          | true =>
              simp only [hoff] at h
              cases h2 : matchBytesPrefixLen blkOff rest1 bs with
              | none => simp [h2] at h
              | some p2 =>
                  rcases p2 with ⟨nextOff, rest2⟩
                  simp only [h2] at h
                  have ⟨hxs1, hlen1⟩ := matchBytesPrefixLen_eq h1
                  have ⟨hxs2, hlen2⟩ := matchBytesPrefixLen_eq h2
                  have ⟨hxs3, hchk⟩ := eqBytesGappedWithOffs_eq h
                  refine ⟨?_, ?_⟩
                  · rw [hxs1, hxs2, hxs3]; simp [List.append_assoc]
                  · unfold chunksMatchStartOffs
                    dsimp only []
                    rw [← hlen1, ← hlen2]
                    simp [hoff, hchk]

/-- Fast structural `List UInt8` equality (1-step `List.rec` + `Nat.beq`, zero `Decidable` proofs). -/
@[expose] def fastUInt8ListBeq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
      match Nat.beq x.toBitVec.toNat y.toBitVec.toNat with
      | true => fastUInt8ListBeq xs ys
      | false => false
  | _, _ => false

/-- Fast structural `String` equality (avoids `List.decEq` / `UInt8.decEq` proof allocation). -/
@[expose] def fastStrBeq (a b : String) : Bool :=
  fastUInt8ListBeq a.toByteArray.data.toList b.toByteArray.data.toList

@[expose] def fastBoolBeq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

@[expose] def fastIntBeq : Int → Int → Bool
  | .ofNat n, .ofNat m => Nat.beq n m
  | .negSucc n, .negSucc m => Nat.beq n m
  | _, _ => false

/-- Fast `AtomId` equality checking `idx` (`Nat.beq`) BEFORE `unit` (`String`). -/
@[expose] def fastAtomIdBeq (a b : AtomId) : Bool :=
  match Nat.beq a.idx b.idx with
  | false => false
  | true => fastStrBeq a.unit b.unit

/-- Fast `TargetRef` equality checking `Nat`/`Bool` discriminants BEFORE `String`. -/
@[expose] def fastTargetRefBeq : TargetRef → TargetRef → Bool
  | .atom id1 o1, .atom id2 o2 =>
      match Nat.beq o1 o2 with
      | false => false
      | true => fastAtomIdBeq id1 id2
  | .sym n1 w1, .sym n2 w2 =>
      match fastBoolBeq w1 w2 with
      | false => false
      | true => fastStrBeq n1 n2
  | _, _ => false

/-- Direct 1-step `List` indexing without `GetElem?` typeclass dispatch. -/
@[expose] def listGetFast {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetFast xs n

private theorem fastUInt8ListBeq_eq : ∀ xs ys : List UInt8,
    fastUInt8ListBeq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      unfold fastUInt8ListBeq
      cases h : Nat.beq x.toBitVec.toNat y.toBitVec.toNat with
      | true =>
          have hxy : x = y :=
            UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))
          subst hxy
          rw [fastUInt8ListBeq_eq xs ys]
          by_cases hxs : xs = ys <;> simp [hxs]
      | false =>
          have hne : x ≠ y := fun hxy => by
            subst hxy; simp [Nat.beq_refl] at h
          simp [hne]

private theorem fastStrBeq_eq (a b : String) : fastStrBeq a b = (a == b) := by
  unfold fastStrBeq
  rw [fastUInt8ListBeq_eq]
  rcases a with ⟨⟨⟨as⟩⟩, ha⟩
  rcases b with ⟨⟨⟨bs⟩⟩, hb⟩
  by_cases h : as = bs
  · subst h; simp
  · have hne : (String.ofByteArray ⟨⟨as⟩⟩ ha) ≠ (String.ofByteArray ⟨⟨bs⟩⟩ hb) := fun heq =>
      h (congrArg (fun s => s.toByteArray.data.toList) heq)
    simp [h, beq_false_of_ne hne]

private theorem fastBoolBeq_eq : ∀ a b : Bool, fastBoolBeq a b = (a == b)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

private theorem fastIntBeq_eq : ∀ a b : Int, fastIntBeq a b = (a == b)
  | .ofNat n, .ofNat m => by
      unfold fastIntBeq; dsimp only []
      cases h : Nat.beq n m with
      | true => rw [Nat.eq_of_beq_eq_true h]; simp
      | false =>
          have hne : Int.ofNat n ≠ Int.ofNat m := fun heq =>
            Nat.ne_of_beq_eq_false h (Int.ofNat.inj heq)
          exact (beq_false_of_ne hne).symm
  | .negSucc n, .negSucc m => by
      unfold fastIntBeq; dsimp only []
      cases h : Nat.beq n m with
      | true => rw [Nat.eq_of_beq_eq_true h]; simp
      | false =>
          have hne : Int.negSucc n ≠ Int.negSucc m := fun heq =>
            Nat.ne_of_beq_eq_false h (Int.negSucc.inj heq)
          exact (beq_false_of_ne hne).symm
  | .ofNat _, .negSucc _ => rfl
  | .negSucc _, .ofNat _ => rfl

private theorem fastAtomIdBeq_eq (a b : AtomId) : fastAtomIdBeq a b = (a == b) := by
  rcases a with ⟨u1, i1⟩; rcases b with ⟨u2, i2⟩
  unfold fastAtomIdBeq
  change (match Nat.beq i1 i2 with | false => false | true => fastStrBeq u1 u2) =
    (u1 == u2 && i1 == i2)
  rw [fastStrBeq_eq]
  cases hi : Nat.beq i1 i2 with
  | true =>
      have : i1 = i2 := Nat.eq_of_beq_eq_true hi
      subst this; simp
  | false =>
      have : (i1 == i2) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hi)
      simp [this]

private theorem fastTargetRefBeq_eq : ∀ a b : TargetRef, fastTargetRefBeq a b = (a == b)
  | .atom id1 o1, .atom id2 o2 => by
      unfold fastTargetRefBeq
      change (match Nat.beq o1 o2 with | false => false | true => fastAtomIdBeq id1 id2) =
        (id1 == id2 && o1 == o2)
      rw [fastAtomIdBeq_eq]
      cases ho : Nat.beq o1 o2 with
      | true =>
          have : o1 = o2 := Nat.eq_of_beq_eq_true ho
          subst this; simp
      | false =>
          have : (o1 == o2) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false ho)
          simp [this]
  | .sym n1 w1, .sym n2 w2 => by
      unfold fastTargetRefBeq
      change (match fastBoolBeq w1 w2 with | false => false | true => fastStrBeq n1 n2) =
        (n1 == n2 && w1 == w2)
      rw [fastBoolBeq_eq, fastStrBeq_eq]
      cases w1 <;> cases w2 <;> simp
  | .atom _ _, .sym _ _ => rfl
  | .sym _ _, .atom _ _ => rfl

private theorem listGetFast_eq {α : Type} : ∀ (xs : List α) (n : Nat),
    listGetFast xs n = xs[n]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => listGetFast_eq xs n

/-! ## 2. Per-Block `O(1)`-Per-Instruction Byte-Slice Checker -/

/-- Assemble a 32-bit little-endian instruction word directly from 4 consecutive bytes. -/
@[expose] def word32Of4Bytes (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b3 ++ b2 ++ b1 ++ b0

theorem word32OfBytesLE_append_cons4 (pre : List (BitVec 8)) (b0 b1 b2 b3 : BitVec 8)
    (post : List (BitVec 8)) :
    word32OfBytesLE (pre ++ b0 :: b1 :: b2 :: b3 :: post) pre.length = word32Of4Bytes b0 b1 b2 b3 := by
  simp only [word32OfBytesLE, word32Of4Bytes, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (by omega : pre.length ≤ pre.length + 1),
    List.getElem?_append_right (by omega : pre.length ≤ pre.length + 2),
    List.getElem?_append_right (by omega : pre.length ≤ pre.length + 3)]
  have h0 : pre.length - pre.length = 0 := Nat.sub_self _
  have h1 : pre.length + 1 - pre.length = 1 := by omega
  have h2 : pre.length + 2 - pre.length = 2 := by omega
  have h3 : pre.length + 3 - pre.length = 3 := by omega
  rw [h0, h1, h2, h3]
  rfl

/-- Check one 4-byte `FnMachInst` against its pre-fetched 32-bit instruction word `w` at byte offset `off`. -/
@[expose] def checkFnMachInstWord (relocs : List RelocSite) (off : Nat) (w : BitVec 32)
    (mi : FnMachInst) : Bool :=
  if !(decide (off % 4 = 0)) then false
  else
    match mi.reloc with
    | .none =>
        (relocSiteAt relocs off).isNone && (Arm64.decode w == some mi.inst)
    | .call26 _ target argCount retCount _ addend vargCount vretCount
    | .call26Sret _ target argCount retCount _ addend vargCount vretCount =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .call26) &&
            (r.addend == addend) &&
            validCallAddend target addend &&
            (r.target == target) &&
            ((w &&& 0xfc000000#32) == 0x94000000#32) &&
            decide (argCount ≤ 8) &&
            decide (retCount ≤ 2) &&
            decide (vargCount ≤ 8) &&
            decide (vretCount ≤ 8)
        | none => false
    | .jump26 _ target argCount addend vargCount
    | .jump26Sret _ target argCount addend vargCount =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .jump26) &&
            (r.addend == addend) &&
            validCallAddend target addend &&
            (r.target == target) &&
            ((w &&& 0xfc000000#32) == 0x14000000#32) &&
            decide (argCount ≤ 8) &&
            decide (vargCount ≤ 8)
        | none => false
    | .adrpAdd _ _ _ _ | .gotPair _ _ _ | .stackProbeLoop _ _ _ => false
    | .adrpPage _ target addend rd =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .adrpHi21) &&
            (r.target == target) &&
            (r.addend == addend) &&
            notRelaxableAdrpAt relocs off r &&
            ((w &&& 0x9f000000#32) == 0x90000000#32) &&
            (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
            (rd != .xzr) &&
            (w.extractLsb' 0 5 != 31#5)
        | none => false
    | .addLo12 _ target addend rd rn =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .addLo12) &&
            (r.target == target) &&
            (r.addend == addend) &&
            notRelaxableAddLo12At relocs off r &&
            ((w &&& 0xffc00000#32) == 0x91000000#32) &&
            (Reg.fromSPBits (w.extractLsb' 0 5) == rd) &&
            (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
            (rd != .sp) &&
            (rn != .sp)
        | none => false
    | .adrGotPage _ target rd =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .adrGotPage) &&
            (r.target == target) &&
            (r.addend == 0) &&
            notRelaxableAdrGotAt relocs off r &&
            ((w &&& 0x9f000000#32) == 0x90000000#32) &&
            (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
            (rd != .xzr) &&
            (w.extractLsb' 0 5 != 31#5)
        | none => false
    | .ld64GotLo12 _ target rt rn =>
        match relocSiteAt relocs off with
        | some r =>
            (r.kind == .ld64GotLo12Nc) &&
            (r.target == target) &&
            (r.addend == 0) &&
            notRelaxableGotLdrAt relocs off r &&
            ((w &&& 0xffc00000#32) == 0xf9400000#32) &&
            (Reg.fromZRBits (w.extractLsb' 0 5) == rt) &&
            (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
            (rt != .xzr) &&
            (rn != .sp) &&
            (w.extractLsb' 0 5 != 31#5) &&
            (w.extractLsb' 5 5 != 31#5)
        | none => false
    | .ldstLo12 _ target addend kind =>
        match isLdstLo12Kind kind, AtomSep.lo12RelocScale? kind, relocSiteAt relocs off with
        | true, some scale, some r =>
            (r.kind == kind) &&
            (r.target == target) &&
            (r.addend == addend) &&
            (Arm64.decode w == some mi.inst) &&
            (AtomSep.decodeLo12MemWord? scale w 0#64 == some mi.inst)
        | _, _, _ => false
    | .blr argCount retCount _ _ vargCount vretCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (retCount ≤ 2) &&
        decide (vargCount ≤ 8) &&
        decide (vretCount ≤ 8)
    | .tailBr argCount vargCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (vargCount ≤ 8)
    | .adrAnchor anchorOff =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        match mi.inst with
        | .adr false rd imm =>
            (BitVec.ofNat 64 off + imm == BitVec.ofNat 64 anchorOff) &&
            (rd != .sp) &&
            (rd != .xzr)
        | _ => false
    | .jumpTable cases =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        (match mi.inst with
         | .br rn => (rn != .sp) && (rn != .xzr)
         | _ => false) &&
        !cases.isEmpty
    | .selfCall _ argCount retCount _ _ vargCount vretCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (retCount ≤ 2) &&
        decide (vargCount ≤ 8) &&
        decide (vretCount ≤ 8) &&
        match mi.inst with
        | .bl imm => BitVec.ofNat 64 off + imm == 0#64
        | _ => false
    | .selfTailCall _ argCount _ vargCount =>
        (relocSiteAt relocs off).isNone &&
        (Arm64.decode w == some mi.inst) &&
        decide (argCount ≤ 8) &&
        decide (vargCount ≤ 8) &&
        match mi.inst with
        | .b imm => BitVec.ofNat 64 off + imm == 0#64
        | _ => false

/-- Check one 8-byte `.adrpAdd` or `.gotPair` `FnMachInst` against its two pre-fetched 32-bit words `(w0, w1)` at `off`. -/
@[expose] def checkFnMachInstWords2 (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32)
    (mi : FnMachInst) : Bool :=
  if !(decide (off % 4 = 0)) then false
  else
    match mi.reloc with
    | .adrpAdd _ target addend rd =>
        match relaxableAdrpAddWords relocs off w0 w1 with
        | some (rdBits, r) =>
            (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
            (r.target == target) &&
            (r.addend == addend)
        | none => false
    | .gotPair _ target rd =>
        match relaxableGotPairWords relocs off w0 w1 with
        | some (rdBits, r) =>
            (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
            (r.target == target) &&
            (rd != .xzr)
        | none => false
    | _ => false

/-- Check one 16-byte `.stackProbeLoop` `FnMachInst` against its four pre-fetched 32-bit words
    `(w0, w1, w2, w3)` at `off`. -/
@[expose] def checkFnMachInstWords4 (relocs : List RelocSite) (off : Nat)
    (w0 w1 w2 w3 : BitVec 32) (mi : FnMachInst) : Bool :=
  if !(decide (off % 4 = 0)) then false
  else
    match mi.reloc with
    | .stackProbeLoop limReg stepPages strBeforeCmp =>
        (relocSiteAt relocs off).isNone &&
        (relocSiteAt relocs (off + 4)).isNone &&
        (relocSiteAt relocs (off + 8)).isNone &&
        (relocSiteAt relocs (off + 12)).isNone &&
        checkStackProbeWords limReg stepPages strBeforeCmp w0 w1 w2 w3
    | _ => false

/-- Linear single-pass checker of a byte slice against a list of `FnMachInst`s. -/
@[expose] def checkFnMachBytes (relocs : List RelocSite) :
    Nat → List (BitVec 8) → List FnMachInst → Bool
  | _, [], [] => true
  | off, bs, mi :: miRest =>
      match mi.reloc with
      | .adrpAdd _ _ _ _ | .gotPair _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              checkFnMachInstWords2 relocs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi &&
              checkFnMachBytes relocs (off + 8) bsRest miRest
          | _ => false
      | .stackProbeLoop _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              checkFnMachInstWords4 relocs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
                (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi &&
              checkFnMachBytes relocs (off + 16) bsRest miRest
          | _ => false
      | _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              checkFnMachInstWord relocs off (word32Of4Bytes b0 b1 b2 b3) mi &&
              checkFnMachBytes relocs (off + 4) bsRest miRest
          | _ => false
  | _, _, _ => false

/-! ## 2b. Linear `O(N + |relocs|)` Sorted Relocation Cursor -/

/-- Auxiliary strict-monotonicity check: every entry in `rs` has offset strictly greater than
    the preceding entry, starting above `prev`. -/
@[expose] def relocsStrictlySortedAux (prev : Nat) : List RelocSite → Bool
  | [] => true
  | r :: rest => Nat.blt prev r.offset && relocsStrictlySortedAux r.offset rest

/-- Check in a single `O(|rs|)` pass that relocation offsets in `rs` are strictly increasing. -/
@[expose] def relocsStrictlySorted : List RelocSite → Bool
  | [] => true
  | r :: rest => relocsStrictlySortedAux r.offset rest

/-- Drop all leading relocation entries with `r.offset < off`. -/
@[expose] def advanceRelocs (off : Nat) : List RelocSite → List RelocSite
  | [] => []
  | r :: rest =>
      match Nat.blt r.offset off with
      | true => advanceRelocs off rest
      | false => r :: rest

/-- Advance `rs` to `off` and inspect whether a relocation sits at `off`.
    Returns `(some r, rest)` when `r.offset == off`, or `(none, rs')` where `rs'` starts at the
    first relocation with offset `> off`. -/
@[expose] def peekRelocAt (off : Nat) (rs : List RelocSite) : Option RelocSite × List RelocSite :=
  match advanceRelocs off rs with
  | [] => (none, [])
  | r :: rest =>
      match Nat.beq r.offset off with
      | true => (some r, rest)
      | false => (none, r :: rest)

/-- Cursor invariant: `cur` is strictly sorted and agrees with `orig` on all `relocSiteAt`
    queries at offsets `≥ bound`. -/
def RelocCursorInv (orig cur : List RelocSite) (bound : Nat) : Prop :=
  relocsStrictlySorted cur = true ∧
  ∀ q, bound ≤ q → relocSiteAt cur q = relocSiteAt orig q

theorem relocsStrictlySortedAux_spec :
    ∀ {prev : Nat} {rs : List RelocSite},
      relocsStrictlySortedAux prev rs = true →
      relocsStrictlySorted rs = true ∧ ∀ r ∈ rs, prev < r.offset
  | _, [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | prev, r :: rest, h => by
      simp only [relocsStrictlySortedAux, Bool.and_eq_true] at h
      obtain ⟨hltb, hrest⟩ := h
      have hlt : prev < r.offset := Nat.blt_eq.mp hltb
      have ⟨_, hall⟩ := relocsStrictlySortedAux_spec hrest
      refine ⟨hrest, fun r' hr' => ?_⟩
      cases hr' with
      | head => exact hlt
      | tail _ hmem => exact Nat.lt_trans hlt (hall r' hmem)

theorem relocsStrictlySorted_tail {r : RelocSite} {rest : List RelocSite}
    (h : relocsStrictlySorted (r :: rest) = true) :
    relocsStrictlySorted rest = true ∧ ∀ r' ∈ rest, r.offset < r'.offset :=
  relocsStrictlySortedAux_spec h

theorem relocSiteAt_eq_none_of_all_gt {rs : List RelocSite} {q : Nat}
    (hgt : ∀ r ∈ rs, q < r.offset) :
    relocSiteAt rs q = none := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      have hlt : q < r.offset := hgt r (List.mem_cons_self ..)
      have hne : (r.offset == q) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
      simp only [relocSiteAt, List.find?_cons, hne]
      exact ih (fun r' hr' => hgt r' (List.mem_cons_of_mem r hr'))

theorem relocsStrictlySorted_advanceRelocs (off : Nat) :
    ∀ {rs : List RelocSite},
      relocsStrictlySorted rs = true →
      relocsStrictlySorted (advanceRelocs off rs) = true
  | [], _ => rfl
  | r :: rest, h => by
      unfold advanceRelocs
      split
      · exact relocsStrictlySorted_advanceRelocs off (relocsStrictlySorted_tail h).1
      · exact h

theorem relocSiteAt_advanceRelocs (off q : Nat) (hq : off ≤ q) :
    ∀ (rs : List RelocSite),
      relocSiteAt (advanceRelocs off rs) q = relocSiteAt rs q
  | [] => rfl
  | r :: rest => by
      unfold advanceRelocs
      split
      · rename_i hltb
        have hlt : r.offset < off := Nat.blt_eq.mp hltb
        have hne : (r.offset == q) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hq))
        rw [relocSiteAt_advanceRelocs off q hq rest]
        simp only [relocSiteAt, List.find?_cons, hne]
      · rfl

theorem advanceRelocs_head_ge (off : Nat) :
    ∀ {rs : List RelocSite} {r : RelocSite} {rest : List RelocSite},
      advanceRelocs off rs = r :: rest → off ≤ r.offset
  | [], _, _, h => by simp [advanceRelocs] at h
  | r0 :: rest0, r, rest, h => by
      unfold advanceRelocs at h
      split at h
      · exact advanceRelocs_head_ge off h
      · rename_i hgeb
        cases h
        have hnot : ¬r0.offset < off := fun hlt => by
          have : Nat.blt r0.offset off = true := Nat.blt_eq.mpr hlt
          rw [this] at hgeb; cases hgeb
        exact Nat.le_of_not_lt hnot

theorem RelocCursorInv.of_sorted {rs : List RelocSite}
    (h : relocsStrictlySorted rs = true) :
    RelocCursorInv rs rs 0 :=
  ⟨h, fun _ _ => rfl⟩

theorem RelocCursorInv.mono {orig cur : List RelocSite} {b1 b2 : Nat}
    (hinv : RelocCursorInv orig cur b1) (hle : b1 ≤ b2) :
    RelocCursorInv orig cur b2 :=
  ⟨hinv.1, fun q hq => hinv.2 q (Nat.le_trans hle hq)⟩

theorem RelocCursorInv.advance {orig cur : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig cur bound) (hoff : bound ≤ off) :
    RelocCursorInv orig (advanceRelocs off cur) off :=
  ⟨relocsStrictlySorted_advanceRelocs off hinv.1, fun q hq => by
    rw [relocSiteAt_advanceRelocs off q hq cur]
    exact hinv.2 q (Nat.le_trans hoff hq)⟩

theorem advanceRelocs_cases_relocSiteAt {orig rs : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig rs bound) (hoff : bound ≤ off) :
    match advanceRelocs off rs with
    | [] => relocSiteAt orig off = none
    | r :: rest =>
        if r.offset == off then
          relocSiteAt orig off = some r ∧ RelocCursorInv orig rest (off + 1)
        else
          relocSiteAt orig off = none := by
  have hadv := hinv.advance hoff
  cases h : advanceRelocs off rs with
  | nil =>
      have hq := hadv.2 off (Nat.le_refl _)
      rw [h] at hq
      exact hq.symm
  | cons r rest =>
      have hq := hadv.2 off (Nat.le_refl _)
      rw [h] at hq
      have hge : off ≤ r.offset := advanceRelocs_head_ge off h
      have hsorted : relocsStrictlySorted (r :: rest) = true := by rw [← h]; exact hadv.1
      by_cases heq : (r.offset == off) = true
      · simp only [heq, ↓reduceIte]
        have hfind : relocSiteAt (r :: rest) off = some r := by
          simp only [relocSiteAt, List.find?_cons, heq]
        have hr_off : r.offset = off := beq_iff_eq.mp heq
        refine ⟨by rw [← hq, hfind], ?_, ?_⟩
        · exact (relocsStrictlySorted_tail hsorted).1
        · intro q hq'
          have hne : (r.offset == q) = false := beq_false_of_ne (by omega)
          have hq_orig := hadv.2 q (by omega)
          rw [h] at hq_orig
          simp only [relocSiteAt, List.find?_cons, hne] at hq_orig
          exact hq_orig
      · have hfalse : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hne : r.offset ≠ off := fun h' => heq (beq_iff_eq.mpr h')
        have hlt : off < r.offset := Nat.lt_of_le_of_ne hge hne.symm
        have hall : ∀ r' ∈ r :: rest, off < r'.offset := by
          intro r' hr'
          cases hr' with
          | head => exact hlt
          | tail _ hmem => exact Nat.lt_trans hlt ((relocsStrictlySorted_tail hsorted).2 r' hmem)
        have hnone : relocSiteAt (r :: rest) off = none := relocSiteAt_eq_none_of_all_gt hall
        rw [← hq, hnone]

/-- Exact equivalence: on a strictly sorted cursor satisfying `RelocCursorInv orig rs bound`,
    `(peekRelocAt off rs).1` equals `relocSiteAt orig off` for every `off ≥ bound`. -/
theorem peekRelocAt_fst_eq {orig rs : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig rs bound) (hoff : bound ≤ off) :
    (peekRelocAt off rs).1 = relocSiteAt orig off := by
  have hcase := advanceRelocs_cases_relocSiteAt hinv hoff
  unfold peekRelocAt
  cases h : advanceRelocs off rs with
  | nil => simp only [h] at hcase; exact hcase.symm
  | cons r rest =>
      simp only [h] at hcase ⊢
      cases hbeq : Nat.beq r.offset off
      · have hfalse : (r.offset == off) = false := beq_false_of_ne (fun he => by rw [he, Nat.beq_refl] at hbeq; cases hbeq)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hcase
        exact hcase.symm
      · have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hbeq)
        simp only [heq, ↓reduceIte] at hcase
        exact hcase.1.symm

/-- Advancing via `peekRelocAt off rs` preserves `RelocCursorInv` at `off + 1`. -/
theorem peekRelocAt_snd_inv {orig rs : List RelocSite} {bound off : Nat}
    (hinv : RelocCursorInv orig rs bound) (hoff : bound ≤ off) :
    RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) := by
  have hcase := advanceRelocs_cases_relocSiteAt hinv hoff
  have hadv := hinv.advance hoff
  unfold peekRelocAt
  cases h : advanceRelocs off rs with
  | nil =>
      rw [h] at hadv
      exact hadv.mono (Nat.le_succ off)
  | cons r rest =>
      simp only [h] at hcase ⊢
      cases hbeq : Nat.beq r.offset off
      · rw [h] at hadv
        exact hadv.mono (Nat.le_succ off)
      · have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hbeq)
        simp only [heq, ↓reduceIte] at hcase
        exact hcase.2

/-- Direct sorted-list equivalence between `(peekRelocAt off rs).1` and `relocSiteAt rs off`. -/
theorem peekRelocAt_eq_relocSiteAt {rs : List RelocSite} {off : Nat}
    (hsorted : relocsStrictlySorted rs = true) :
    (peekRelocAt off rs).1 = relocSiteAt rs off :=
  peekRelocAt_fst_eq (RelocCursorInv.of_sorted hsorted) (Nat.zero_le off)

/-- Helper for `.adrpAdd` relaxation check given pre-fetched relocation sites `(r1?, r2?)`. -/
@[expose] def relaxableAdrpAddFromSites (r1? r2? : Option RelocSite) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  match r1? with
  | none => none
  | some r1 =>
    if r1.kind != .adrpHi21 then none
    else
      match r2? with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .addLo12 &&
           r1.target == r2.target &&
           r1.addend == r2.addend &&
           isAdrpWord w0 &&
           isAdrpWord (0x90000000#32 ||| rd) &&
           isAddImm64Word w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Helper for `notRelaxableAdrpAt` given pre-fetched relocation site `r2?` at `off + 4`. -/
@[expose] def notRelaxableAdrpFromNext (r2? : Option RelocSite) (r : RelocSite) : Bool :=
  match r2? with
  | some r2 => !(r2.kind == .addLo12 && r2.target == r.target && r2.addend == r.addend)
  | none => true

/-- Helper for `notRelaxableAddLo12At` given pre-fetched relocation site `r1?` at `off - 4`. -/
@[expose] def notRelaxableAddLo12FromPrev (off : Nat) (r1? : Option RelocSite) (r : RelocSite) : Bool :=
  if decide (off < 4) then true
  else
    match r1? with
    | some r1 => !(r1.kind == .adrpHi21 && r1.target == r.target && r1.addend == r.addend)
    | none => true

/-- Helper for `.gotPair` relaxation check given pre-fetched relocation sites `(r1?, r2?)`. -/
@[expose] def relaxableGotPairFromSites (r1? r2? : Option RelocSite) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  match r1? with
  | none => none
  | some r1 =>
    if r1.kind != .adrGotPage || r1.addend != 0 then none
    else
      match r2? with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .ld64GotLo12Nc &&
           r1.target == r2.target &&
           r2.addend == 0 &&
           isAdrpWord w0 &&
           Arm64.Obj.isLdr64UnsignedWord w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Helper for `notRelaxableAdrGotAt` given pre-fetched relocation site `r2?` at `off + 4`. -/
@[expose] def notRelaxableAdrGotFromNext (r2? : Option RelocSite) (r : RelocSite) : Bool :=
  if r.addend != 0 then true
  else
    match r2? with
    | some r2 => !(r2.kind == .ld64GotLo12Nc && r2.target == r.target && r2.addend == 0)
    | none => true

/-- Helper for `notRelaxableGotLdrAt` given pre-fetched relocation site `r1?` at `off - 4`. -/
@[expose] def notRelaxableGotLdrFromPrev (off : Nat) (r1? : Option RelocSite) (r : RelocSite) : Bool :=
  if r.addend != 0 || decide (off < 4) then true
  else
    match r1? with
    | some r1 => !(r1.kind == .adrGotPage && r1.target == r.target && r1.addend == 0)
    | none => true

/-- Check one 4-byte `FnMachInst` against its pre-fetched 32-bit word `w` at byte offset `off`
    using a sorted relocation cursor `rs` positioned at `≤ off - 4`.
    Pattern-matches `advanceRelocs` directly so kernel reduction never nests cursor thunks. -/
@[expose] def checkFnMachInstWordCursor (rs : List RelocSite) (off : Nat) (w : BitVec 32)
    (mi : FnMachInst) : Bool × List RelocSite :=
  if !(decide (off % 4 = 0)) then (false, rs)
  else
    match mi.reloc with
    | .none =>
        match advanceRelocs off rs with
        | [] => (Arm64.decode w == some mi.inst, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (Arm64.decode w == some mi.inst, r :: rest)
    | .call26 _ target argCount retCount _ addend vargCount vretCount
    | .call26Sret _ target argCount retCount _ addend vargCount vretCount =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .call26) &&
               (r.addend == addend) &&
               validCallAddend target addend &&
               (r.target == target) &&
               ((w &&& 0xfc000000#32) == 0x94000000#32) &&
               decide (argCount ≤ 8) &&
               decide (retCount ≤ 2) &&
               decide (vargCount ≤ 8) &&
               decide (vretCount ≤ 8), r :: rest)
            else (false, r :: rest)
    | .jump26 _ target argCount addend vargCount
    | .jump26Sret _ target argCount addend vargCount =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .jump26) &&
               (r.addend == addend) &&
               validCallAddend target addend &&
               (r.target == target) &&
               ((w &&& 0xfc000000#32) == 0x14000000#32) &&
               decide (argCount ≤ 8) &&
               decide (vargCount ≤ 8), r :: rest)
            else (false, r :: rest)
    | .adrpAdd _ _ _ _ | .gotPair _ _ _ | .stackProbeLoop _ _ _ => (false, rs)
    | .adrpPage _ target addend rd =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .adrpHi21) &&
               (r.target == target) &&
               (r.addend == addend) &&
               notRelaxableAdrpFromNext (peekRelocAt (off + 4) rest).1 r &&
               ((w &&& 0x9f000000#32) == 0x90000000#32) &&
               (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
               (rd != .xzr) &&
               (w.extractLsb' 0 5 != 31#5), r :: rest)
            else (false, r :: rest)
    | .addLo12 _ target addend rd rn =>
        match (if decide (off < 4) then (none, rs) else peekRelocAt (off - 4) rs) with
        | (rPrev?, rs1) =>
            match advanceRelocs off rs1 with
            | [] => (false, [])
            | r :: rest =>
                if r.offset == off then
                  ((r.kind == .addLo12) &&
                   (r.target == target) &&
                   (r.addend == addend) &&
                   notRelaxableAddLo12FromPrev off rPrev? r &&
                   ((w &&& 0xffc00000#32) == 0x91000000#32) &&
                   (Reg.fromSPBits (w.extractLsb' 0 5) == rd) &&
                   (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
                   (rd != .sp) &&
                   (rn != .sp), r :: rest)
                else (false, r :: rest)
    | .adrGotPage _ target rd =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              ((r.kind == .adrGotPage) &&
               (r.target == target) &&
               (r.addend == 0) &&
               notRelaxableAdrGotFromNext (peekRelocAt (off + 4) rest).1 r &&
               ((w &&& 0x9f000000#32) == 0x90000000#32) &&
               (Reg.fromZRBits (w.extractLsb' 0 5) == rd) &&
               (rd != .xzr) &&
               (w.extractLsb' 0 5 != 31#5), r :: rest)
            else (false, r :: rest)
    | .ld64GotLo12 _ target rt rn =>
        match (if decide (off < 4) then (none, rs) else peekRelocAt (off - 4) rs) with
        | (rPrev?, rs1) =>
            match advanceRelocs off rs1 with
            | [] => (false, [])
            | r :: rest =>
                if r.offset == off then
                  ((r.kind == .ld64GotLo12Nc) &&
                   (r.target == target) &&
                   (r.addend == 0) &&
                   notRelaxableGotLdrFromPrev off rPrev? r &&
                   ((w &&& 0xffc00000#32) == 0xf9400000#32) &&
                   (Reg.fromZRBits (w.extractLsb' 0 5) == rt) &&
                   (Reg.fromSPBits (w.extractLsb' 5 5) == rn) &&
                   (rt != .xzr) &&
                   (rn != .sp) &&
                   (w.extractLsb' 0 5 != 31#5) &&
                   (w.extractLsb' 5 5 != 31#5), r :: rest)
                else (false, r :: rest)
    | .ldstLo12 _ target addend kind =>
        match advanceRelocs off rs with
        | [] => (false, [])
        | r :: rest =>
            if r.offset == off then
              match isLdstLo12Kind kind, AtomSep.lo12RelocScale? kind with
              | true, some scale =>
                  ((r.kind == kind) &&
                   (r.target == target) &&
                   (r.addend == addend) &&
                   (Arm64.decode w == some mi.inst) &&
                   (AtomSep.decodeLo12MemWord? scale w 0#64 == some mi.inst), r :: rest)
              | _, _ => (false, r :: rest)
            else (false, r :: rest)
    | .blr argCount retCount _ _ vargCount vretCount =>
        match advanceRelocs off rs with
        | [] =>
            ((Arm64.decode w == some mi.inst) &&
             decide (argCount ≤ 8) &&
             decide (retCount ≤ 2) &&
             decide (vargCount ≤ 8) &&
             decide (vretCount ≤ 8), [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else
              ((Arm64.decode w == some mi.inst) &&
               decide (argCount ≤ 8) &&
               decide (retCount ≤ 2) &&
               decide (vargCount ≤ 8) &&
               decide (vretCount ≤ 8), r :: rest)
    | .tailBr argCount vargCount =>
        match advanceRelocs off rs with
        | [] =>
            ((Arm64.decode w == some mi.inst) &&
             decide (argCount ≤ 8) &&
             decide (vargCount ≤ 8), [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else
              ((Arm64.decode w == some mi.inst) &&
               decide (argCount ≤ 8) &&
               decide (vargCount ≤ 8), r :: rest)
    | .adrAnchor anchorOff =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          match mi.inst with
          | .adr false rd imm =>
              (BitVec.ofNat 64 off + imm == BitVec.ofNat 64 anchorOff) &&
              (rd != .sp) &&
              (rd != .xzr)
          | _ => false
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)
    | .jumpTable cases =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          (match mi.inst with
           | .br rn => (rn != .sp) && (rn != .xzr)
           | _ => false) &&
          !cases.isEmpty
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)
    | .selfCall _ argCount retCount _ _ vargCount vretCount =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          decide (argCount ≤ 8) &&
          decide (retCount ≤ 2) &&
          decide (vargCount ≤ 8) &&
          decide (vretCount ≤ 8) &&
          match mi.inst with
          | .bl imm => BitVec.ofNat 64 off + imm == 0#64
          | _ => false
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)
    | .selfTailCall _ argCount _ vargCount =>
        let ok :=
          (Arm64.decode w == some mi.inst) &&
          decide (argCount ≤ 8) &&
          decide (vargCount ≤ 8) &&
          match mi.inst with
          | .b imm => BitVec.ofNat 64 off + imm == 0#64
          | _ => false
        match advanceRelocs off rs with
        | [] => (ok, [])
        | r :: rest =>
            if r.offset == off then (false, r :: rest)
            else (ok, r :: rest)

/-- Check one 8-byte `.adrpAdd` `FnMachInst` against `(w0, w1)` at `off` using a sorted
    relocation cursor `rs` positioned at `≤ off - 4`.
    Returns `(ok, rsAt4)` where `rsAt4` is advanced to `off + 4` (ready for `off + 8`). -/
@[expose] def checkFnMachInstWords2Cursor (rs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32)
    (mi : FnMachInst) : Bool × List RelocSite :=
  if !(decide (off % 4 = 0)) then (false, rs)
  else
    match mi.reloc with
    | .adrpAdd _ target addend rd =>
        match peekRelocAt off rs with
        | (r1?, rs1) =>
            match advanceRelocs (off + 4) rs1 with
            | [] => (false, [])
            | r2 :: rest2 =>
                let r2? := if r2.offset == off + 4 then some r2 else none
                let ok :=
                  match relaxableAdrpAddFromSites r1? r2? w0 w1 with
                  | some (rdBits, r) =>
                      (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
                      (r.target == target) &&
                      (r.addend == addend)
                  | none => false
                (ok, r2 :: rest2)
    | .gotPair _ target rd =>
        match peekRelocAt off rs with
        | (r1?, rs1) =>
            match advanceRelocs (off + 4) rs1 with
            | [] => (false, [])
            | r2 :: rest2 =>
                let r2? := if r2.offset == off + 4 then some r2 else none
                let ok :=
                  match relaxableGotPairFromSites r1? r2? w0 w1 with
                  | some (rdBits, r) =>
                      (Reg.fromZRBits (rdBits.setWidth 5) == rd) &&
                      (r.target == target) &&
                      (rd != .xzr)
                  | none => false
                (ok, r2 :: rest2)
    | _ => (false, rs)

/-- Check one 16-byte `.stackProbeLoop` `FnMachInst` against `(w0, w1, w2, w3)` at `off` using a
    sorted relocation cursor `rs` positioned at `≤ off - 4`.
    Returns `(ok, rsAt12)` where `rsAt12` is advanced to `off + 12` (ready for `off + 16`). -/
@[expose] def checkFnMachInstWords4Cursor (rs : List RelocSite) (off : Nat)
    (w0 w1 w2 w3 : BitVec 32) (mi : FnMachInst) : Bool × List RelocSite :=
  if !(decide (off % 4 = 0)) then (false, rs)
  else
    match mi.reloc with
    | .stackProbeLoop limReg stepPages strBeforeCmp =>
        let (r0?, rs0) := peekRelocAt off rs
        let (r1?, rs1) := peekRelocAt (off + 4) rs0
        let (r2?, rs2) := peekRelocAt (off + 8) rs1
        match advanceRelocs (off + 12) rs2 with
        | [] =>
            let ok := r0?.isNone && r1?.isNone && r2?.isNone &&
              checkStackProbeWords limReg stepPages strBeforeCmp w0 w1 w2 w3
            (ok, [])
        | r3 :: rest3 =>
            let r3None := !(r3.offset == off + 12)
            let ok := r0?.isNone && r1?.isNone && r2?.isNone && r3None &&
              checkStackProbeWords limReg stepPages strBeforeCmp w0 w1 w2 w3
            (ok, r3 :: rest3)
    | _ => (false, rs)


/-! ## Fast Nat-level AArch64 decode checker (`FastDecode`) -/

namespace FastDecode

@[expose] def regZR? : Reg → Option Nat
  | .gpr r => match Nat.blt r.toFin.val 31 with | true => some r.toFin.val | false => none
  | .xzr => some 31
  | .sp => none

@[expose] def regSP? : Reg → Option Nat
  | .gpr r => match Nat.blt r.toFin.val 31 with | true => some r.toFin.val | false => none
  | .sp => some 31
  | .xzr => none

@[expose] def boolNat : Bool → Nat | false => 0 | true => 1
@[expose] def sfBit : RegWidth → Nat | .W32 => 0 | .W64 => 1

@[expose] def addSubOpBits : AddSubOp → Nat
  | .ADD => 0 | .ADDS => 1 | .SUB => 2 | .SUBS => 3

@[expose] def logicalOpOpc : LogicalOp → Nat
  | .AND | .BIC => 0 | .ORR | .ORN => 1 | .EOR | .EON => 2 | .ANDS | .BICS => 3

@[expose] def logicalOpN : LogicalOp → Nat
  | .AND | .ORR | .EOR | .ANDS => 0 | .BIC | .ORN | .EON | .BICS => 1

@[expose] def shiftTypeNat : ShiftType → Nat
  | .LSL => 0 | .LSR => 1 | .ASR => 2 | .ROR => 3

@[expose] def extendTypeNat : ExtendType → Nat
  | .UXTB => 0 | .UXTH => 1 | .UXTW => 2 | .UXTX => 3
  | .SXTB => 4 | .SXTH => 5 | .SXTW => 6 | .SXTX => 7

@[expose] def condCodeNat : CondCode → Nat
  | .EQ => 0  | .NE => 1  | .CS => 2  | .CC => 3
  | .MI => 4  | .PL => 5  | .VS => 6  | .VC => 7
  | .HI => 8  | .LS => 9  | .GE => 10 | .LT => 11
  | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

@[expose] def condSelectOpBit : CondSelectOp → Nat
  | .CSEL | .CSINC => 0 | .CSINV | .CSNEG => 1

@[expose] def condSelectO2Bit : CondSelectOp → Nat
  | .CSEL | .CSINV => 0 | .CSINC | .CSNEG => 1

@[expose] def unsignedImm12? (scale : Nat) (off : BitVec 64) : Option Nat :=
  let u := off.toFin.val
  let mask := (1 <<< scale) - 1
  match Nat.beq (Nat.land u mask) 0 with
  | false => none
  | true =>
      let imm := Nat.shiftRight u scale
      match Nat.blt imm 4096 with
      | true => some imm
      | false => none

@[expose] def signedImm? (bits scale : Nat) (off : BitVec 64) : Option Nat :=
  let u := off.toFin.val
  let mask := (1 <<< scale) - 1
  match Nat.beq (Nat.land u mask) 0 with
  | false => none
  | true =>
      let half := 1 <<< (bits - 1 + scale)
      match Nat.blt u half with
      | true => some (Nat.shiftRight u scale)
      | false =>
          match Nat.ble (0x10000000000000000 - half) u with
          | true => some (Nat.land (Nat.shiftRight u scale) ((1 <<< bits) - 1))
          | false => none

@[expose] def encodeLoadStoreAddr (sizeBits opc rt : Nat) : AddrMode → Option Nat
  | .Offset base off =>
      match regSP? base, unsignedImm12? sizeBits off with
      | some rn, some imm12 =>
          some (0x39000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm12 <<< 10) ||| (rn <<< 5) ||| rt)
      | _, _ => none
  | .UnscaledOffset base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x38000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (0 <<< 10) ||| (rn <<< 5) ||| rt)
      | _, _ => none
  | .PostIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          match Nat.beq rn 31 || !Nat.beq rt rn with
          | true =>
              some (0x38000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (1 <<< 10) ||| (rn <<< 5) ||| rt)
          | false => none
      | _, _ => none
  | .PreIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          match Nat.beq rn 31 || !Nat.beq rt rn with
          | true =>
              some (0x38000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (3 <<< 10) ||| (rn <<< 5) ||| rt)
          | false => none
      | _, _ => none
  | .RegOffset base index ext amount =>
      match regSP? base, regZR? index with
      | some rn, some rm =>
          let extN := extendTypeNat ext
          match Nat.beq (Nat.land extN 2) 2 with
          | false => none
          | true =>
              let sBit? : Option Nat :=
                match Nat.beq amount 0 with
                | true => some 0
                | false =>
                    match !Nat.beq sizeBits 0 && Nat.beq amount sizeBits with
                    | true => some 1
                    | false => none
              match sBit? with
              | some sBit =>
                  some (0x38200800 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (rm <<< 16) |||
                        (extN <<< 13) ||| (sBit <<< 12) ||| (rn <<< 5) ||| rt)
              | none => none
      | _, _ => none

@[expose] def encodeSimdLoadStoreAddr (sizeBits opc scale vt : Nat) : AddrMode → Option Nat
  | .Offset base off =>
      match regSP? base, unsignedImm12? scale off with
      | some rn, some imm12 =>
          some (0x3d000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm12 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .UnscaledOffset base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x3c000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (0 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .PostIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x3c000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (1 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .PreIndex base off =>
      match regSP? base, signedImm? 9 0 off with
      | some rn, some imm9 =>
          some (0x3c000000 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (imm9 <<< 12) ||| (3 <<< 10) ||| (rn <<< 5) ||| vt)
      | _, _ => none
  | .RegOffset base index ext amount =>
      match regSP? base, regZR? index with
      | some rn, some rm =>
          let extN := extendTypeNat ext
          match Nat.beq (Nat.land extN 2) 2 with
          | false => none
          | true =>
              let sBit? : Option Nat :=
                match Nat.beq amount 0 with
                | true => some 0
                | false =>
                    match !Nat.beq scale 0 && Nat.beq amount scale with
                    | true => some 1
                    | false => none
              match sBit? with
              | some sBit =>
                  some (0x3c200800 ||| (sizeBits <<< 30) ||| (opc <<< 22) ||| (rm <<< 16) |||
                        (extN <<< 13) ||| (sBit <<< 12) ||| (rn <<< 5) ||| vt)
              | none => none
      | _, _ => none

@[expose] def encodePairAddr (baseWord opc isLoad scale rt1 rt2 : Nat) : AddrMode → Option Nat
  | .Offset base off =>
      match regSP? base, signedImm? 7 scale off with
      | some rn, some imm7 =>
          some (baseWord ||| (opc <<< 30) ||| (2 <<< 23) ||| (isLoad <<< 22) |||
                (imm7 <<< 15) ||| (rt2 <<< 10) ||| (rn <<< 5) ||| rt1)
      | _, _ => none
  | .PostIndex base off =>
      match regSP? base, signedImm? 7 scale off with
      | some rn, some imm7 =>
          some (baseWord ||| (opc <<< 30) ||| (1 <<< 23) ||| (isLoad <<< 22) |||
                (imm7 <<< 15) ||| (rt2 <<< 10) ||| (rn <<< 5) ||| rt1)
      | _, _ => none
  | .PreIndex base off =>
      match regSP? base, signedImm? 7 scale off with
      | some rn, some imm7 =>
          some (baseWord ||| (opc <<< 30) ||| (3 <<< 23) ||| (isLoad <<< 22) |||
                (imm7 <<< 15) ||| (rt2 <<< 10) ||| (rn <<< 5) ||| rt1)
      | _, _ => none
  | _ => none

@[expose] def encodeFastNat : Instr → Option Nat
  | .nop => some 0xd503201f
  | .adr page rd offset =>
      match regZR? rd, signedImm? 21 (match page with | true => 12 | false => 0) offset with
      | some rdN, some imm21 =>
          let immlo := Nat.land imm21 3
          let immhi := Nat.shiftRight imm21 2
          some (0x10000000 ||| (boolNat page <<< 31) ||| (immlo <<< 29) ||| (immhi <<< 5) ||| rdN)
      | _, _ => none
  | .addSubImm width op rd rn imm12 sh =>
      let rd? := match op.setsFlags with | true => regZR? rd | false => regSP? rd
      match rd?, regSP? rn with
      | some rdN, some rnN =>
          some (0x11000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                (boolNat sh <<< 22) ||| (imm12.toFin.val <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _ => none
  | .moveWide width op rd imm16 hw =>
      match regZR? rd, Nat.beq (hw % 16) 0 with
      | some rdN, true =>
          let hwBits := hw / 16
          let okHw := match width with | .W64 => Nat.blt hwBits 4 | .W32 => Nat.blt hwBits 2
          match okHw with
          | false => none
          | true =>
              let opc := match op with | .MOVN => 0 | .MOVZ => 2 | .MOVK => 3
              some (0x12800000 ||| (sfBit width <<< 31) ||| (opc <<< 29) |||
                    (hwBits <<< 21) ||| (imm16.toFin.val <<< 5) ||| rdN)
      | _, _ => none
  | .bitfield width op rd rn immr imms =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match Nat.blt immr lim && Nat.blt imms lim, regZR? rd, regZR? rn with
      | true, some rdN, some rnN =>
          let opc := match op with | .SBFM => 0 | .BFM => 1 | .UBFM => 2
          let sf := sfBit width
          some (0x13000000 ||| (sf <<< 31) ||| (opc <<< 29) ||| (sf <<< 22) |||
                (immr <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .extr width rd rn rm imms =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match Nat.blt imms lim, regZR? rd, regZR? rn, regZR? rm with
      | true, some rdN, some rnN, some rmN =>
          let sf := sfBit width
          some (0x13800000 ||| (sf <<< 31) ||| (sf <<< 22) |||
                (rmN <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _, _ => none
  | .b offset =>
      match signedImm? 26 2 offset with
      | some imm26 => some (0x14000000 ||| imm26)
      | none => none
  | .bl offset =>
      match signedImm? 26 2 offset with
      | some imm26 => some (0x94000000 ||| imm26)
      | none => none
  | .cbz width isNonZero rt offset =>
      match regZR? rt, signedImm? 19 2 offset with
      | some rtN, some imm19 =>
          some (0x34000000 ||| (sfBit width <<< 31) ||| (boolNat isNonZero <<< 24) |||
                (imm19 <<< 5) ||| rtN)
      | _, _ => none
  | .tbz width isNonZero rt bitPos offset =>
      let okBit := match width with
        | .W32 => Nat.blt bitPos 32
        | .W64 => Nat.ble 32 bitPos && Nat.blt bitPos 64
      match okBit, regZR? rt, signedImm? 14 2 offset with
      | true, some rtN, some imm14 =>
          let b40 := Nat.land bitPos 31
          some (0x36000000 ||| (sfBit width <<< 31) ||| (boolNat isNonZero <<< 24) |||
                (b40 <<< 19) ||| (imm14 <<< 5) ||| rtN)
      | _, _, _ => none
  | .bCond cond offset =>
      match signedImm? 19 2 offset with
      | some imm19 => some (0x54000000 ||| (imm19 <<< 5) ||| condCodeNat cond)
      | none => none
  | .br rn =>
      match regZR? rn with | some rnN => some (0xd61f0000 ||| (rnN <<< 5)) | none => none
  | .blr rn =>
      match regZR? rn with | some rnN => some (0xd63f0000 ||| (rnN <<< 5)) | none => none
  | .ret rn =>
      match regZR? rn with | some rnN => some (0xd65f0000 ||| (rnN <<< 5)) | none => none
  | .logicalShift width op rd rn rm shift imm6 =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match Nat.blt imm6 lim, regZR? rd, regZR? rn, regZR? rm with
      | true, some rdN, some rnN, some rmN =>
          some (0x0a000000 ||| (sfBit width <<< 31) ||| (logicalOpOpc op <<< 29) |||
                (shiftTypeNat shift <<< 22) ||| (logicalOpN op <<< 21) |||
                (rmN <<< 16) ||| (imm6 <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _, _ => none
  | .addSubShift width op rd rn rm shift imm6 =>
      let lim := match width with | .W64 => 64 | .W32 => 32
      match shift with
      | .ROR => none
      | _ =>
          match Nat.blt imm6 lim, regZR? rd, regZR? rn, regZR? rm with
          | true, some rdN, some rnN, some rmN =>
              some (0x0b000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                    (shiftTypeNat shift <<< 22) ||| (rmN <<< 16) ||| (imm6 <<< 10) |||
                    (rnN <<< 5) ||| rdN)
          | _, _, _, _ => none
  | .addSubExt width op rd rn rm ext imm3 =>
      let rd? := match op.setsFlags with | true => regZR? rd | false => regSP? rd
      match Nat.ble imm3 4, rd?, regSP? rn, regZR? rm with
      | true, some rdN, some rnN, some rmN =>
          some (0x0b200000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (imm3 <<< 10) |||
                (rnN <<< 5) ||| rdN)
      | _, _, _, _ => none
  | .addSubCarry width op rd rn rm =>
      match regZR? rd, regZR? rn, regZR? rm with
      | some rdN, some rnN, some rmN =>
          some (0x1a000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
                (rmN <<< 16) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .condCompareReg width isSub rn rm nzcv cond =>
      match regZR? rn, regZR? rm with
      | some rnN, some rmN =>
          some (0x3a400000 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
                (rmN <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val)
      | _, _ => none
  | .condCompareImm width isSub rn imm5 nzcv cond =>
      match regZR? rn with
      | some rnN =>
          some (0x3a400800 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
                (imm5.toFin.val <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val)
      | none => none
  | .condSelect width op rd rn rm cond =>
      match regZR? rd, regZR? rn, regZR? rm with
      | some rdN, some rnN, some rmN =>
          some (0x1a800000 ||| (sfBit width <<< 31) ||| (condSelectOpBit op <<< 30) |||
                (rmN <<< 16) ||| (condCodeNat cond <<< 12) |||
                (condSelectO2Bit op <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .dataProc1 width op rd rn =>
      match regZR? rd, regZR? rn with
      | some rdN, some rnN =>
          let opc? : Option Nat := match width, op with
            | _, .RBIT => some 0
            | _, .REV16 => some 1
            | .W64, .REV32 => some 2
            | .W32, .REV => some 2
            | .W64, .REV => some 3
            | _, .CLZ => some 4
            | _, .CLS => some 5
            | .W32, .REV32 => none
          match opc? with
          | some opc => some (0x5ac00000 ||| (sfBit width <<< 31) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN)
          | none => none
      | _, _ => none
  | .dataProc2 width op rd rn rm =>
      match regZR? rd, regZR? rn, regZR? rm with
      | some rdN, some rnN, some rmN =>
          let opc := match op with
            | .UDIV => 2 | .SDIV => 3 | .LSLV => 8 | .LSRV => 9 | .ASRV => 10 | .RORV => 11
          some (0x1ac00000 ||| (sfBit width <<< 31) ||| (rmN <<< 16) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN)
      | _, _, _ => none
  | .dataProc3 width op rd rn rm ra =>
      match regZR? rd, regZR? rn, regZR? rm, regZR? ra with
      | some rdN, some rnN, some rmN, some raN =>
          let tail := (rmN <<< 16) ||| (raN <<< 10) ||| (rnN <<< 5) ||| rdN
          match width, op with
          | _, .MADD => some (0x1b000000 ||| (sfBit width <<< 31) ||| tail)
          | _, .MSUB => some (0x1b008000 ||| (sfBit width <<< 31) ||| tail)
          | .W64, .SMADDL => some (0x9b200000 ||| tail)
          | .W64, .SMSUBL => some (0x9b208000 ||| tail)
          | .W64, .UMADDL => some (0x9ba00000 ||| tail)
          | .W64, .UMSUBL => some (0x9ba08000 ||| tail)
          | .W64, .SMULH => match Nat.beq raN 31 with | true => some (0x9b400000 ||| tail) | false => none
          | .W64, .UMULH => match Nat.beq raN 31 with | true => some (0x9bc00000 ||| tail) | false => none
          | .W32, _ => none
      | _, _, _, _ => none
  | .ldp width signed rt1 rt2 addr =>
      match regZR? rt1, regZR? rt2 with
      | some t1, some t2 =>
          match Nat.beq t1 t2 with
          | true => none
          | false =>
              let opcScale? : Option (Nat × Nat) := match width, signed with
                | .W32, false => some (0, 2)
                | .W64, true  => some (1, 2)
                | .W64, false => some (2, 3)
                | _, _ => none
              match opcScale? with
              | none => none
              | some (opc, scale) =>
                  match addr with
                  | .PostIndex base _ | .PreIndex base _ =>
                      match regSP? base with
                      | some rn =>
                          match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                          | true => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
                          | false => none
                      | none => none
                  | .Offset _ _ => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
                  | _ => none
      | _, _ => none
  | .stp width rt1 rt2 addr =>
      match regZR? rt1, regZR? rt2 with
      | some t1, some t2 =>
          let (opc, scale) := match width with | .W32 => (0, 2) | .W64 => (2, 3)
          match addr with
          | .PostIndex base _ | .PreIndex base _ =>
              match regSP? base with
              | some rn =>
                  match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                  | true => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
                  | false => none
              | none => none
          | .Offset _ _ => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
          | _ => none
      | _, _ => none
  | .ldr width memWidth signed rt addr =>
      match regZR? rt with
      | some rtN =>
          let szOpc? : Option (Nat × Nat) := match width, memWidth, signed with
            | .W32, .B8,  false => some (0, 1)
            | .W64, .B8,  true  => some (0, 2)
            | .W32, .B8,  true  => some (0, 3)
            | .W32, .H16, false => some (1, 1)
            | .W64, .H16, true  => some (1, 2)
            | .W32, .H16, true  => some (1, 3)
            | .W32, .W32, false => some (2, 1)
            | .W64, .W32, true  => some (2, 2)
            | .W64, .X64, false => some (3, 1)
            | _, _, _ => none
          match szOpc? with
          | some (sz, opc) => encodeLoadStoreAddr sz opc rtN addr
          | none => none
      | none => none
  | .str memWidth rt addr =>
      match regZR? rt with
      | some rtN =>
          let sz := match memWidth with | .B8 => 0 | .H16 => 1 | .W32 => 2 | .X64 => 3
          encodeLoadStoreAddr sz 0 rtN addr
      | none => none
  | .ldpSimd sz vt1 vt2 addr =>
      match Nat.beq vt1.toFin.val vt2.toFin.val with
      | true => none
      | false =>
          let opcScale? : Option (Nat × Nat) := match sz with
            | .S32 => some (0, 2) | .D64 => some (1, 3) | .Q128 => some (2, 4) | _ => none
          match opcScale? with
          | some (opc, scale) => encodePairAddr 0x2c000000 opc 1 scale vt1.toFin.val vt2.toFin.val addr
          | none => none
  | .stpSimd sz vt1 vt2 addr =>
      let opcScale? : Option (Nat × Nat) := match sz with
        | .S32 => some (0, 2) | .D64 => some (1, 3) | .Q128 => some (2, 4) | _ => none
      match opcScale? with
      | some (opc, scale) => encodePairAddr 0x2c000000 opc 0 scale vt1.toFin.val vt2.toFin.val addr
      | none => none
  | .ldrSimd sz vt addr =>
      let (sb, opc, scale) := match sz with
        | .B8 => (0, 1, 0) | .H16 => (1, 1, 1) | .S32 => (2, 1, 2) | .D64 => (3, 1, 3) | .Q128 => (0, 3, 4)
      encodeSimdLoadStoreAddr sb opc scale vt.toFin.val addr
  | .strSimd sz vt addr =>
      let (sb, opc, scale) := match sz with
        | .B8 => (0, 0, 0) | .H16 => (1, 0, 1) | .S32 => (2, 0, 2) | .D64 => (3, 0, 3) | .Q128 => (0, 2, 4)
      encodeSimdLoadStoreAddr sb opc scale vt.toFin.val addr
  | .fmovGprVec sfBit ftype rmode opcode rn rd =>
      some (0x1e200000 ||| (boolNat sfBit <<< 31) ||| (ftype.toFin.val <<< 22) |||
            (rmode.toFin.val <<< 19) ||| (opcode.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdImmShift q op immh immb opcode rn rd =>
      some (0x0f000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
            (immh.toFin.val <<< 19) ||| (immb.toFin.val <<< 16) |||
            (opcode.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdInsDup q op imm5 imm4 rn rd =>
      some (0x0e000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
            (imm5.toFin.val <<< 16) ||| (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdThreeSame q u size rm opcode rn rd =>
      some (0x0e200400 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
            (size.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) |||
            (opcode.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdTwoRegMisc q u size opcode rn rd =>
      some (0x0e200800 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
            (size.toFin.val <<< 22) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdPermute q size rm opcode rn rd =>
      some (0x0e000800 ||| (boolNat q <<< 30) ||| (size.toFin.val <<< 22) |||
            (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | .simdExt q rm imm4 rn rd =>
      some (0x2e000000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
            (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val)
  | _ => none

@[expose] def checkLogicalImmOpc (wNat : Nat) (width : RegWidth) (opc : Nat)
    (rd rn : Reg) (mask : BitVec 64) : Bool :=
  let rd? := match Nat.beq opc 3 with | true => regZR? rd | false => regSP? rd
  match rd?, regZR? rn with
  | some rdN, some rnN =>
      let fixed := 0x12000000 ||| (sfBit width <<< 31) ||| (opc <<< 29) ||| (rnN <<< 5) ||| rdN
      match Nat.beq (Nat.land wNat 0xff8003ff) fixed with
      | false => false
      | true =>
          let immN := Nat.beq (Nat.land (Nat.shiftRight wNat 22) 1) 1
          let okN := match width with | .W64 => true | .W32 => !immN
          match okN with
          | false => false
          | true =>
              let immr := BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 16) 63)
              let imms := BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 10) 63)
              match decodeBitMasks immN imms immr with
              | some m => Nat.beq m.toFin.val mask.toFin.val
              | none => false
  | _, _ => false

@[expose] def checkLogicalImmFast (wNat : Nat) (width : RegWidth) (op : LogicalOp)
    (rd rn : Reg) (mask : BitVec 64) : Bool :=
  match op with
  | .AND  => checkLogicalImmOpc wNat width 0 rd rn mask
  | .ORR  => checkLogicalImmOpc wNat width 1 rd rn mask
  | .EOR  => checkLogicalImmOpc wNat width 2 rd rn mask
  | .ANDS => checkLogicalImmOpc wNat width 3 rd rn mask
  | _ => false

@[expose] def word32NatOf4Bytes (b0 b1 b2 b3 : BitVec 8) : Nat :=
  Nat.lor b0.toFin.val
    (Nat.lor (Nat.shiftLeft b1.toFin.val 8)
      (Nat.lor (Nat.shiftLeft b2.toFin.val 16) (Nat.shiftLeft b3.toFin.val 24)))

@[expose] def checkDecodeBytes4Fast (b0 b1 b2 b3 : BitVec 8) (inst : Instr) : Bool :=
  let wNat := word32NatOf4Bytes b0 b1 b2 b3
  match inst with
  | .logicalImm width op rd rn mask =>
      match checkLogicalImmFast wNat width op rd rn mask with
      | true => true
      | false => Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst
  | _ =>
      match encodeFastNat inst with
      | some expected =>
          match Nat.beq wNat expected with
          | true => true
          | false => Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst
      | none => Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst

/-! ### Bit-packing soundness helpers -/

private theorem bv32_ofNat_lor (a b : Nat) :
    BitVec.ofNat 32 (a ||| b) = BitVec.ofNat 32 a ||| BitVec.ofNat 32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_mask_ne {w m1 p1 m2 p2 : BitVec 32}
    (hw : (w &&& m1) = p1) (hdisj : ((p1 &&& m2) == (p2 &&& m1)) = false) :
    ((w &&& m2) == p2) = false := by
  cases h : ((w &&& m2) == p2)
  · rfl
  · exfalso
    have h2 : w &&& m2 = p2 := beq_iff_eq.mp h
    have heq : p1 &&& m2 = p2 &&& m1 := by
      rw [← hw, ← h2, BitVec.and_assoc, BitVec.and_comm m1 m2, ← BitVec.and_assoc]
    rw [heq, beq_self_eq_true] at hdisj; cases hdisj

private theorem bv32_eq_ne {w m1 p1 c : BitVec 32}
    (hw : (w &&& m1) = p1) (hdisj : ((c &&& m1) == p1) = false) :
    (w == c) = false := by
  cases h : (w == c)
  · rfl
  · exfalso; have h2 : w = c := beq_iff_eq.mp h; subst h2
    rw [hw, beq_self_eq_true] at hdisj; cases hdisj

private theorem bv32_mask_eq {w m1 p1 m2 p2 : BitVec 32}
    (hw : (w &&& m1) = p1) (hsub : (m2 &&& m1) = m2) (hval : (p1 &&& m2) = p2) :
    ((w &&& m2) == p2) = true := by
  have : w &&& m2 = p2 := by
    calc w &&& m2 = w &&& (m2 &&& m1) := by rw [hsub]
      _ = (w &&& m1) &&& m2 := by rw [BitVec.and_comm m2 m1, BitVec.and_assoc]
      _ = p1 &&& m2 := by rw [hw]
      _ = p2 := hval
  rw [this, beq_self_eq_true]

private theorem bv32_and_shift_zero {x len lo : Nat} {m : BitVec 32}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 ((2 ^ len - 1) <<< lo) &&& m) = 0#32) :
    (BitVec.ofNat 32 (x <<< lo) &&& m) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  have hi := congrArg (fun v => v.getLsbD i) hdisj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.zero_testBit,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi32, decide_true, Bool.true_and] at hi ⊢
  cases hm : m.getLsbD i
  · simp
  · simp only [hm, Bool.and_true] at hi ⊢
    by_cases hge : lo ≤ i
    · by_cases hlt : i - lo < len
      · simp [hge, hlt] at hi
      · simp only [hge, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
    · simp [hge]

private theorem bv32_and_zero {x len : Nat} {m : BitVec 32}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 (2 ^ len - 1) &&& m) = 0#32) :
    (BitVec.ofNat 32 x &&& m) = 0#32 := by
  simpa using bv32_and_shift_zero (x := x) (len := len) (lo := 0) hx (by simpa using hdisj)

private theorem bv32_extract_shift_zero {x len lo eLo eLen : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 ((2 ^ len - 1) <<< lo)).extractLsb' eLo eLen = 0#eLen) :
    (BitVec.ofNat 32 (x <<< lo)).extractLsb' eLo eLen = 0#eLen := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLen
  have hi := congrArg (fun v => v.getLsbD i) hdisj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.zero_testBit,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hiLen, decide_true, Bool.true_and] at hi ⊢
  by_cases h32 : eLo + i < 32
  · simp only [h32, decide_true, Bool.true_and] at hi ⊢
    by_cases hge : lo ≤ eLo + i
    · simp only [hge, decide_true, Bool.true_and] at hi ⊢
      have hnot : ¬(eLo + i - lo < len) := by intro h; simp [h] at hi
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hnot)))
    · simp [hge]
  · simp [h32]

private theorem bv32_extract_zero {x len eLo eLen : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 (2 ^ len - 1)).extractLsb' eLo eLen = 0#eLen) :
    (BitVec.ofNat 32 x).extractLsb' eLo eLen = 0#eLen := by
  simpa using bv32_extract_shift_zero (x := x) (len := len) (lo := 0) hx (by simpa using hdisj)

private theorem bv32_extract_shift_self {x len lo : Nat} (hfit : lo + len ≤ 32) :
    (BitVec.ofNat 32 (x <<< lo)).extractLsb' lo len = BitVec.ofNat len x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLen
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft]
  have h2 : lo + i < 32 := by omega
  have h3 : lo ≤ lo + i := Nat.le_add_right lo i
  have h4 : lo + i - lo = i := Nat.add_sub_cancel_left lo i
  simp [hiLen, h2, h3, h4]

private theorem bv32_extract_self0 {x len : Nat} (_hx : x < 2 ^ len) (hfit : len ≤ 32) :
    (BitVec.ofNat 32 x).extractLsb' 0 len = BitVec.ofNat len x := by
  simpa using bv32_extract_shift_self (x := x) (len := len) (lo := 0) (by omega)

private theorem bv32_getLsbD_shift_zero {x len lo k : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 ((2 ^ len - 1) <<< lo)).getLsbD k = false) :
    (BitVec.ofNat 32 (x <<< lo)).getLsbD k = false := by
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at hdisj ⊢
  by_cases h32 : k < 32
  · simp only [h32, decide_true, Bool.true_and] at hdisj ⊢
    by_cases hge : lo ≤ k
    · simp only [hge, decide_true, Bool.true_and] at hdisj ⊢
      have hnot : ¬(k - lo < len) := by intro h; simp [h] at hdisj
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hnot)))
    · simp [hge]
  · simp [h32]

private theorem bv32_getLsbD_zero' {x len k : Nat}
    (hx : x < 2 ^ len) (hdisj : (BitVec.ofNat 32 (2 ^ len - 1)).getLsbD k = false) :
    (BitVec.ofNat 32 x).getLsbD k = false := by
  simpa using bv32_getLsbD_shift_zero (x := x) (len := len) (lo := 0) hx (by simpa using hdisj)

private theorem bv32_getLsbD_boolNat_self (b : Bool) {lo : Nat} (h : lo < 32) :
    (BitVec.ofNat 32 (boolNat b <<< lo)).getLsbD lo = b := by
  cases b <;> simp [boolNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, h]

private theorem bv32_getLsbD_sfBit_self (w : RegWidth) :
    (BitVec.ofNat 32 (sfBit w <<< 31)).getLsbD 31 = w.toBool := by cases w <;> decide

private theorem bv32_getLsbD_sfBit22_self (w : RegWidth) :
    (BitVec.ofNat 32 (sfBit w <<< 22)).getLsbD 22 = w.toBool := by cases w <;> decide

private theorem boolNat_lt (b : Bool) : boolNat b < 2 ^ 1 := by cases b <;> decide
private theorem sfBit_lt (w : RegWidth) : sfBit w < 2 ^ 1 := by cases w <;> decide
private theorem addSubOpBits_lt (op : AddSubOp) : addSubOpBits op < 2 ^ 2 := by cases op <;> decide
private theorem logicalOpOpc_lt (op : LogicalOp) : logicalOpOpc op < 2 ^ 2 := by cases op <;> decide
private theorem logicalOpN_lt (op : LogicalOp) : logicalOpN op < 2 ^ 1 := by cases op <;> decide
private theorem shiftTypeNat_lt (s : ShiftType) : shiftTypeNat s < 2 ^ 2 := by cases s <;> decide
private theorem extendTypeNat_lt (e : ExtendType) : extendTypeNat e < 2 ^ 3 := by cases e <;> decide
private theorem condCodeNat_lt (c : CondCode) : condCodeNat c < 2 ^ 4 := by cases c <;> decide
private theorem condSelectOpBit_lt (op : CondSelectOp) : condSelectOpBit op < 2 ^ 1 := by cases op <;> decide
private theorem condSelectO2Bit_lt (op : CondSelectOp) : condSelectO2Bit op < 2 ^ 1 := by cases op <;> decide

private theorem bv_ofNat_toFin {w : Nat} (v : BitVec w) : BitVec.ofNat w v.toFin.val = v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.isLt

private theorem regZR_sound {r : Reg} {n : Nat} (h : regZR? r = some n) :
    n < 2 ^ 5 ∧ Reg.fromZRBits (BitVec.ofNat 5 n) = r := by
  cases r with
  | gpr idx =>
    dsimp only [regZR?] at h; split at h
    · rename_i hlt; injection h with h; subst h
      have h31 : idx.toFin.val < 31 := Nat.blt_eq.mp hlt
      refine ⟨by omega, ?_⟩
      simp only [Reg.fromZRBits]
      have hne : BitVec.ofNat 5 idx.toFin.val ≠ 31#5 := by
        intro heq; have hval := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hval; omega
      have hbeq : (BitVec.ofNat 5 idx.toFin.val == 31#5) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact bv_ofNat_toFin idx
    · cases h
  | xzr => injection h with h; subst h; exact ⟨by decide, rfl⟩
  | sp => cases h

private theorem regSP_sound {r : Reg} {n : Nat} (h : regSP? r = some n) :
    n < 2 ^ 5 ∧ Reg.fromSPBits (BitVec.ofNat 5 n) = r := by
  cases r with
  | gpr idx =>
    dsimp only [regSP?] at h; split at h
    · rename_i hlt; injection h with h; subst h
      have h31 : idx.toFin.val < 31 := Nat.blt_eq.mp hlt
      refine ⟨by omega, ?_⟩
      simp only [Reg.fromSPBits]
      have hne : BitVec.ofNat 5 idx.toFin.val ≠ 31#5 := by
        intro heq; have hval := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hval; omega
      have hbeq : (BitVec.ofNat 5 idx.toFin.val == 31#5) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact bv_ofNat_toFin idx
    · cases h
  | sp => injection h with h; subst h; exact ⟨by decide, rfl⟩
  | xzr => cases h

private theorem unsignedImm12_sound {scale : Nat} {off : BitVec 64} {imm : Nat}
    (_hscale : scale ≤ 4) (h : unsignedImm12? scale off = some imm) :
    imm < 2 ^ 12 ∧ ((BitVec.ofNat 12 imm).zeroExtend 64) <<< scale = off := by
  dsimp only [unsignedImm12?] at h; split at h
  · cases h
  · rename_i hmod; split at h
    · rename_i hlt; injection h with h; subst h
      have himm : Nat.shiftRight off.toFin.val scale < 4096 := Nat.blt_eq.mp hlt
      have hmask : (1 <<< scale) - 1 = 2 ^ scale - 1 := by simp [Nat.shiftLeft_eq]
      have hdiv : off.toFin.val % 2 ^ scale = 0 := by
        have := Nat.eq_of_beq_eq_true hmod
        change (off.toFin.val &&& ((1 <<< scale) - 1)) = 0 at this
        rwa [hmask, Nat.and_two_pow_sub_one_eq_mod] at this
      have hsr : Nat.shiftRight off.toFin.val scale = off.toFin.val / 2 ^ scale := Nat.shiftRight_eq_div_pow _ _
      refine ⟨himm, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h1 : (Nat.shiftRight off.toFin.val scale) % 2 ^ 12 = off.toFin.val / 2 ^ scale := by
        rw [hsr]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (off.toFin.val / 2 ^ scale) % 2 ^ 64 = off.toFin.val / 2 ^ scale := Nat.mod_eq_of_lt (by omega)
      have h3 : (off.toFin.val / 2 ^ scale) <<< scale = off.toFin.val := by
        rw [Nat.shiftLeft_eq]
        have := Nat.div_add_mod off.toFin.val (2 ^ scale)
        rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this
      rw [h1, h2, h3]; change off.toFin.val % 2 ^ 64 = off.toFin.val; exact Nat.mod_eq_of_lt off.isLt
    · cases h

private theorem signedImm_sound {bits scale : Nat} {off : BitVec 64} {imm : Nat}
    (hbits : 2 ≤ bits) (hfit : bits + scale ≤ 40) (h : signedImm? bits scale off = some imm) :
    imm < 2 ^ bits ∧ ((BitVec.ofNat bits imm).signExtend 64) <<< scale = off := by
  dsimp only [signedImm?] at h; split at h
  · cases h
  · rename_i hmod
    have hmask : (1 <<< scale) - 1 = 2 ^ scale - 1 := by simp [Nat.shiftLeft_eq]
    have hdiv : off.toFin.val % 2 ^ scale = 0 := by
      have := Nat.eq_of_beq_eq_true hmod
      change (off.toFin.val &&& ((1 <<< scale) - 1)) = 0 at this
      rwa [hmask, Nat.and_two_pow_sub_one_eq_mod] at this
    have hhalf_eq : 1 <<< (bits - 1 + scale) = 2 ^ (bits - 1) * 2 ^ scale := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add]
    have hpow_bits : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
      have h1 : bits = (bits - 1) + 1 := by omega
      calc 2 ^ bits = 2 ^ ((bits - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (bits - 1) * 2 := Nat.pow_succ _ _
    split at h
    · rename_i hlt; injection h with h
      have hlt' : off.toFin.val < 2 ^ (bits - 1) * 2 ^ scale := by
        have := Nat.blt_eq.mp hlt; rw [hhalf_eq] at this; exact this
      have hsr : imm = off.toFin.val / 2 ^ scale := by rw [← h]; exact Nat.shiftRight_eq_div_pow _ _
      have himm_half : imm < 2 ^ (bits - 1) := by
        rw [hsr]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      refine ⟨by omega, ?_⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi64
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat,
        hi64, decide_true, Bool.true_and]
      by_cases his : i < scale
      · simp only [his, decide_true, Bool.not_true, Bool.false_and]
        have htb : off.toFin.val.testBit i = false := by
          have := Nat.testBit_mod_two_pow off.toFin.val scale i
          rw [hdiv, Nat.zero_testBit] at this; simpa [his] using this.symm
        exact htb.symm
      · have hj : i - scale < 64 := by omega
        simp only [his, decide_false, Bool.not_false, Bool.true_and, hj, decide_true]
        by_cases hjb : i - scale < bits
        · simp only [hjb, ↓reduceIte, decide_true, Bool.true_and, hsr, Nat.testBit_div_two_pow]
          have : i - scale + scale = i := by omega
          rw [this]; rfl
        · have hmsb : bits - 1 < bits := by omega
          simp only [hjb, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
            hmsb, decide_true, Bool.true_and]
          have hf1 : imm.testBit (bits - 1) = false := Nat.testBit_lt_two_pow himm_half
          have hf2 : off.toFin.val.testBit i = false := by
            apply Nat.testBit_lt_two_pow
            calc off.toFin.val < 2 ^ (bits - 1) * 2 ^ scale := hlt'
              _ = 2 ^ (bits - 1 + scale) := (Nat.pow_add 2 _ _).symm
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          rw [hf1]; exact hf2.symm
    · split at h
      · rename_i hge; injection h with h
        have hle : 2 ^ 64 - 2 ^ (bits - 1) * 2 ^ scale ≤ off.toFin.val := by
          have := Nat.ble_eq.mp hge; rw [hhalf_eq] at this; exact this
        have hsr : imm = (off.toFin.val / 2 ^ scale) % 2 ^ bits := by
          rw [← h]; change (off.toFin.val >>> scale) &&& ((1 <<< bits) - 1) = _
          rw [Nat.shiftRight_eq_div_pow]
          have h1 : (1 <<< bits) - 1 = 2 ^ bits - 1 := by simp [Nat.shiftLeft_eq]
          rw [h1, Nat.and_two_pow_sub_one_eq_mod]
        refine ⟨by rw [hsr]; exact Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
        apply BitVec.eq_of_getLsbD_eq; intro i hi64
        simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat,
          hi64, decide_true, Bool.true_and]
        by_cases his : i < scale
        · simp only [his, decide_true, Bool.not_true, Bool.false_and]
          have htb : off.toFin.val.testBit i = false := by
            have := Nat.testBit_mod_two_pow off.toFin.val scale i
            rw [hdiv, Nat.zero_testBit] at this; simpa [his] using this.symm
          exact htb.symm
        · have hj : i - scale < 64 := by omega
          simp only [his, decide_false, Bool.not_false, Bool.true_and, hj, decide_true]
          by_cases hjb : i - scale < bits
          · simp only [hjb, ↓reduceIte, decide_true, Bool.true_and, hsr, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
            have : i - scale + scale = i := by omega
            rw [this]; rfl
          · have hmsb : bits - 1 < bits := by omega
            simp only [hjb, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
              hmsb, decide_true, Bool.true_and, hsr, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
            have hbit_true : ∀ k, bits - 1 + scale ≤ k → k < 64 → off.toFin.val.testBit k = true := by
              intro k hk1 hk2
              have hrem : off.toFin.val / 2 ^ k = (2 ^ 64 - 1) / 2 ^ k := by
                have hlo : 2 ^ 64 - 2 ^ k ≤ off.toFin.val := by
                  have hpk : 2 ^ (bits - 1) * 2 ^ scale ≤ 2 ^ k := by
                    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hk1
                  omega
                have hhi : off.toFin.val < 2 ^ 64 := off.isLt
                have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
                rcases Nat.pow_dvd_pow 2 (by omega : k ≤ 64) with ⟨q, hq⟩
                have h1 : (2 ^ 64 - 2 ^ k) / 2 ^ k = q - 1 := by
                  have : 2 ^ 64 - 2 ^ k = 2 ^ k * (q - 1) := by rw [hq, Nat.mul_sub_left_distrib, Nat.mul_one]
                  rw [this, Nat.mul_div_cancel_left _ hpow_pos]
                have h2 : (2 ^ 64 - 1) / 2 ^ k = q - 1 := by
                  have : 2 ^ 64 - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
                    rw [hq]; cases q with | zero => simp at hq | succ q' => simp [Nat.mul_succ]; omega
                  rw [this, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.add_zero]
                have h3 : (2 ^ 64 - 2 ^ k) / 2 ^ k ≤ off.toFin.val / 2 ^ k := Nat.div_le_div_right hlo
                have h4 : off.toFin.val / 2 ^ k ≤ (2 ^ 64 - 1) / 2 ^ k := Nat.div_le_div_right (by omega)
                omega
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hrem]
              have : (2 ^ 64 - 1).testBit k = true := by rw [Nat.testBit_two_pow_sub_one]; simp [hk2]
              simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using this
            rw [hbit_true (bits - 1 + scale) (by omega) (by omega)]
            exact (hbit_true i (by omega) hi64).symm
      · cases h

private theorem addSubOp_ofBits_eq (op : AddSubOp) :
    AddSubOp.ofBits ((BitVec.ofNat 32 (addSubOpBits op <<< 29)).getLsbD 30)
                    ((BitVec.ofNat 32 (addSubOpBits op <<< 29)).getLsbD 29) = op := by cases op <;> decide

private theorem logicalOp_ofBits_eq (op : LogicalOp) :
    LogicalOp.ofBits (BitVec.ofNat 2 (logicalOpOpc op))
                     ((BitVec.ofNat 32 (logicalOpN op <<< 21)).getLsbD 21) = op := by cases op <;> decide

private theorem shiftType_ofBits_eq (s : ShiftType) :
    ShiftType.ofBits (BitVec.ofNat 2 (shiftTypeNat s)) = s := by cases s <;> decide

private theorem extendType_ofBits_eq (e : ExtendType) :
    ExtendType.ofBits (BitVec.ofNat 3 (extendTypeNat e)) = e := by cases e <;> decide

private theorem condCode_ofBits_eq (c : CondCode) :
    CondCode.ofBits (BitVec.ofNat 4 (condCodeNat c)) = c := by cases c <;> decide

private theorem condSelectOp_ofBits_eq (op : CondSelectOp) :
    CondSelectOp.ofBits ((BitVec.ofNat 32 (condSelectOpBit op <<< 30)).getLsbD 30)
                        ((BitVec.ofNat 32 (condSelectO2Bit op <<< 10)).getLsbD 10) = op := by cases op <;> decide

private theorem regWidth_ofBool_toBool (w : RegWidth) : RegWidth.ofBool w.toBool = w := by cases w <;> rfl

private theorem adr_imm21_concat {imm21 : Nat} :
    (BitVec.ofNat 19 (Nat.shiftRight imm21 2) ++ BitVec.ofNat 2 (Nat.land imm21 3)) =
    BitVec.ofNat 21 imm21 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h2 : i < 2
  · simp only [h2, ↓reduceIte, decide_true, Bool.true_and]
    change (imm21 &&& 3).testBit i = imm21.testBit i
    rw [Nat.testBit_and]
    have h3 : (3 : Nat).testBit i = true := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
    simp [h3]
  · have h19 : i - 2 < 19 := by omega
    simp only [h2, ↓reduceIte, h19, decide_true, Bool.true_and]
    change (imm21 >>> 2).testBit (i - 2) = imm21.testBit i
    rw [Nat.testBit_shiftRight]; congr 1; omega

private theorem bv5_beq_of_nat {a b : Nat} (ha : a < 32) (hb : b < 32) :
    (BitVec.ofNat 5 a == BitVec.ofNat 5 b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := Nat.ne_of_beq_eq_false h
    apply beq_false_of_ne; intro heq
    have hval := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact hne hval
  · rw [Nat.eq_of_beq_eq_true h, beq_self_eq_true]

private theorem bv5_bne_of_nat {a b : Nat} (ha : a < 32) (hb : b < 32) :
    (BitVec.ofNat 5 a != BitVec.ofNat 5 b) = !Nat.beq a b := by
  simp only [bne, bv5_beq_of_nat ha hb]

private theorem bv32_ne_of_extract {w : BitVec 32} (m p : BitVec 32) {s o : Nat}
    (h1 : (w.extractLsb' 30 2).toNat = s) (h2 : (w.extractLsb' 22 2).toNat = o)
    (hm1 : m.extractLsb' 30 2 = 3#2) (hm2 : m.extractLsb' 22 2 = 3#2)
    (hp1 : (p.extractLsb' 30 2).toNat = 3) (hp2 : (p.extractLsb' 22 2).toNat = 2)
    (hne : !(s == 3 && o == 2) = true) :
    ((w &&& m) == p) = false := by
  cases h : ((w &&& m) == p)
  · rfl
  · exfalso
    have heq := beq_iff_eq.mp h
    have he1 : (w &&& m).extractLsb' 30 2 = w.extractLsb' 30 2 := by
      rw [BitVec.extractLsb'_and, hm1]; exact BitVec.and_allOnes
    have he2 : (w &&& m).extractLsb' 22 2 = w.extractLsb' 22 2 := by
      rw [BitVec.extractLsb'_and, hm2]; exact BitVec.and_allOnes
    have hs3 : s = 3 := by rw [← h1, ← he1, heq, hp1]
    have ho2 : o = 2 := by rw [← h2, ← he2, heq, hp2]
    subst hs3; subst ho2; simp at hne

private theorem word32Of4Bytes_eq_ofNat (b0 b1 b2 b3 : BitVec 8) :
    word32Of4Bytes b0 b1 b2 b3 = BitVec.ofNat 32 (word32NatOf4Bytes b0 b1 b2 b3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold word32Of4Bytes word32NatOf4Bytes
  change ((b3 ++ b2 ++ b1 ++ b0).getLsbD i) =
    (BitVec.ofNat 32 (b0.toNat ||| ((b1.toNat <<< 8) ||| ((b2.toNat <<< 16) ||| (b3.toNat <<< 24))))).getLsbD i
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h8 : i < 8
  · have h0 : ¬(8 ≤ i) := by omega
    have h1 : ¬(16 ≤ i) := by omega
    have h2 : ¬(24 ≤ i) := by omega
    simp only [h8, ↓reduceIte, h0, h1, h2, decide_false, Bool.false_and, Bool.or_false]; rfl
  · by_cases h16 : i < 16
    · have h0 : 8 ≤ i := by omega
      have h1 : ¬(16 ≤ i) := by omega
      have h2 : ¬(24 ≤ i) := by omega
      have hb0 : b0.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) h0))
      have hi8 : i - 8 < 8 := by omega
      simp only [h8, hi8, ↓reduceIte, h0, h1, h2, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.or_false, hb0, Bool.false_or]; rfl
    · by_cases h24 : i < 24
      · have h0 : 8 ≤ i := by omega
        have h1 : 16 ≤ i := by omega
        have h2 : ¬(24 ≤ i) := by omega
        have hb0 : b0.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) h0))
        have hb1 : b1.toNat.testBit (i - 8) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have h16' : ¬(i - 8 < 8) := by omega
        have hi16 : i - 16 < 8 := by omega
        have heq : i - 8 - 8 = i - 16 := by omega
        simp only [h8, h16', heq, hi16, ↓reduceIte, h0, h1, h2, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.or_false, hb0, hb1, Bool.false_or]; rfl
      · have h0 : 8 ≤ i := by omega
        have h1 : 16 ≤ i := by omega
        have h2 : 24 ≤ i := by omega
        have hb0 : b0.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) h0))
        have hb1 : b1.toNat.testBit (i - 8) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hb2 : b2.toNat.testBit (i - 16) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b2.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have h16' : ¬(i - 8 < 8) := by omega
        have h24' : ¬(i - 8 - 8 < 8) := by omega
        have heq : i - 8 - 8 - 8 = i - 24 := by omega
        simp only [h8, h16', h24', heq, ↓reduceIte, h0, h1, h2, decide_true,
          Bool.true_and, hb0, hb1, hb2, Bool.false_or]; rfl

/-! ### Per-branch `Arm64.decode` dispatch lemmas (each 3 lines!) -/

private theorem decode_adr_of_mask {w : BitVec 32} (hw : (w &&& 0x1f000000#32) = 0x10000000#32) :
    Arm64.decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubImm_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x11000000#32) :
    Arm64.decode w = some (.addSubImm (RegWidth.ofBool (w.getLsbD 31))
      (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
      (if (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)).setsFlags
       then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
      (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_logicalImm_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x12000000#32) :
    Arm64.decode w =
      if !w.getLsbD 31 && w.getLsbD 22 then none
      else match decodeBitMasks (w.getLsbD 22) (w.extractLsb' 10 6) (w.extractLsb' 16 6) with
      | none => none
      | some mask =>
        some (.logicalImm (RegWidth.ofBool (w.getLsbD 31))
          (LogicalOp.ofBits (w.extractLsb' 29 2) false)
          (if w.extractLsb' 29 2 == 3#2 then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
          (Reg.fromZRBits (w.extractLsb' 5 5)) mask) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_moveWide_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x12800000#32) :
    Arm64.decode w =
      if !w.getLsbD 31 && decide ((w.extractLsb' 21 2).toNat ≥ 2) then none
      else match (w.extractLsb' 29 2).toNat with
      | 0 => some (.moveWide (RegWidth.ofBool (w.getLsbD 31)) .MOVN (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16) ((w.extractLsb' 21 2).toNat * 16))
      | 2 => some (.moveWide (RegWidth.ofBool (w.getLsbD 31)) .MOVZ (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16) ((w.extractLsb' 21 2).toNat * 16))
      | 3 => some (.moveWide (RegWidth.ofBool (w.getLsbD 31)) .MOVK (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16) ((w.extractLsb' 21 2).toNat * 16))
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_bitfield_of_mask {w : BitVec 32} (hw : (w &&& 0x1f800000#32) = 0x13000000#32) :
    Arm64.decode w =
      if w.getLsbD 31 != w.getLsbD 22 then none
      else if !w.getLsbD 31 && (decide ((w.extractLsb' 16 6).toNat ≥ 32) || decide ((w.extractLsb' 10 6).toNat ≥ 32)) then none
      else match (w.extractLsb' 29 2).toNat with
      | 0 => some (.bitfield (RegWidth.ofBool (w.getLsbD 31)) .SBFM (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 6).toNat (w.extractLsb' 10 6).toNat)
      | 1 => some (.bitfield (RegWidth.ofBool (w.getLsbD 31)) .BFM  (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 6).toNat (w.extractLsb' 10 6).toNat)
      | 2 => some (.bitfield (RegWidth.ofBool (w.getLsbD 31)) .UBFM (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 6).toNat (w.extractLsb' 10 6).toNat)
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_extr_of_mask {w : BitVec 32} (hw : (w &&& 0x7f800000#32) = 0x13800000#32) :
    Arm64.decode w =
      if w.getLsbD 31 != w.getLsbD 22 || w.getLsbD 21 || (!w.getLsbD 31 && decide ((w.extractLsb' 10 6).toNat ≥ 32)) then none
      else some (.extr (RegWidth.ofBool (w.getLsbD 31)) (Reg.fromZRBits (w.extractLsb' 0 5))
        (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (w.extractLsb' 10 6).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_branchImm_of_mask {w : BitVec 32} (hw : (w &&& 0x7c000000#32) = 0x14000000#32) :
    Arm64.decode w =
      if w.getLsbD 31 then some (.bl (((w.extractLsb' 0 26).signExtend 64) <<< 2))
      else some (.b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_cbz_of_mask {w : BitVec 32} (hw : (w &&& 0x7e000000#32) = 0x34000000#32) :
    Arm64.decode w = some (.cbz (RegWidth.ofBool (w.getLsbD 31)) (w.getLsbD 24)
      (Reg.fromZRBits (w.extractLsb' 0 5)) (((w.extractLsb' 5 19).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_tbz_of_mask {w : BitVec 32} (hw : (w &&& 0x7e000000#32) = 0x36000000#32) :
    Arm64.decode w = some (.tbz (if w.getLsbD 31 then .W64 else .W32) (w.getLsbD 24)
      (Reg.fromZRBits (w.extractLsb' 0 5)) ((if w.getLsbD 31 then 32 else 0) + (w.extractLsb' 19 5).toNat)
      (((w.extractLsb' 5 14).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_bCond_of_mask {w : BitVec 32} (hw : (w &&& 0xff000010#32) = 0x54000000#32) :
    Arm64.decode w = some (.bCond (CondCode.ofBits (w.extractLsb' 0 4))
      (((w.extractLsb' 5 19).signExtend 64) <<< 2)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_branchReg_of_mask {w : BitVec 32} (hw : (w &&& 0xff9ffc1f#32) = 0xd61f0000#32) :
    Arm64.decode w = match (w.extractLsb' 21 2).toNat with
      | 0 => some (.br (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 1 => some (.blr (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 2 => some (.ret (Reg.fromZRBits (w.extractLsb' 5 5)))
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_logicalShift_of_mask {w : BitVec 32} (hw : (w &&& 0x1f000000#32) = 0x0a000000#32) :
    Arm64.decode w =
      if !w.getLsbD 31 && decide ((w.extractLsb' 10 6).toNat ≥ 32) then none
      else some (.logicalShift (RegWidth.ofBool (w.getLsbD 31))
        (LogicalOp.ofBits (w.extractLsb' 29 2) (w.getLsbD 21))
        (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
        (Reg.fromZRBits (w.extractLsb' 16 5)) (ShiftType.ofBits (w.extractLsb' 22 2))
        (w.extractLsb' 10 6).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubShift_of_mask {w : BitVec 32} (hw : (w &&& 0x1f200000#32) = 0x0b000000#32) :
    Arm64.decode w =
      if w.extractLsb' 22 2 == 3#2 then none
      else if !w.getLsbD 31 && decide ((w.extractLsb' 10 6).toNat ≥ 32) then none
      else some (.addSubShift (RegWidth.ofBool (w.getLsbD 31))
        (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
        (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
        (Reg.fromZRBits (w.extractLsb' 16 5)) (ShiftType.ofBits (w.extractLsb' 22 2))
        (w.extractLsb' 10 6).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubExt_of_mask {w : BitVec 32} (hw : (w &&& 0x1fe00000#32) = 0x0b200000#32) :
    Arm64.decode w =
      if (w.extractLsb' 10 3).toNat > 4 then none
      else some (.addSubExt (RegWidth.ofBool (w.getLsbD 31))
        (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
        (if (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)).setsFlags
         then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
        (ExtendType.ofBits (w.extractLsb' 13 3)) (w.extractLsb' 10 3).toNat) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_addSubCarry_of_mask {w : BitVec 32} (hw : (w &&& 0x1fe0fc00#32) = 0x1a000000#32) :
    Arm64.decode w = some (.addSubCarry (RegWidth.ofBool (w.getLsbD 31))
      (AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
      (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
      (Reg.fromZRBits (w.extractLsb' 16 5))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_condCompare_of_mask {w : BitVec 32} (hw : (w &&& 0x3fe00410#32) = 0x3a400000#32) :
    Arm64.decode w =
      if w.getLsbD 11 then
        some (.condCompareImm (RegWidth.ofBool (w.getLsbD 31)) (w.getLsbD 30)
          (Reg.fromZRBits (w.extractLsb' 5 5)) (w.extractLsb' 16 5) (w.extractLsb' 0 4)
          (CondCode.ofBits (w.extractLsb' 12 4)))
      else
        some (.condCompareReg (RegWidth.ofBool (w.getLsbD 31)) (w.getLsbD 30)
          (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (w.extractLsb' 0 4)
          (CondCode.ofBits (w.extractLsb' 12 4))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_condSelect_of_mask {w : BitVec 32} (hw : (w &&& 0x3fe00800#32) = 0x1a800000#32) :
    Arm64.decode w = some (.condSelect (RegWidth.ofBool (w.getLsbD 31))
      (CondSelectOp.ofBits (w.getLsbD 30) (w.getLsbD 10))
      (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
      (Reg.fromZRBits (w.extractLsb' 16 5)) (CondCode.ofBits (w.extractLsb' 12 4))) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dataProc1_of_mask {w : BitVec 32} (hw : (w &&& 0x7fff0000#32) = 0x5ac00000#32) :
    Arm64.decode w = match (w.extractLsb' 10 6).toNat with
      | 0 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .RBIT (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 1 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .REV16 (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 2 => if w.getLsbD 31 then some (.dataProc1 .W64 .REV32 (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
             else some (.dataProc1 .W32 .REV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 3 => if w.getLsbD 31 then some (.dataProc1 .W64 .REV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))) else none
      | 4 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .CLZ (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | 5 => some (.dataProc1 (RegWidth.ofBool (w.getLsbD 31)) .CLS (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)))
      | _ => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dataProc2_of_mask {w : BitVec 32} (hw : (w &&& 0x7fe04000#32) = 0x1ac00000#32) :
    Arm64.decode w = match (w.extractLsb' 10 6).toNat with
      | 2  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .UDIV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 3  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .SDIV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 8  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .LSLV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 9  => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .LSRV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 10 => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .ASRV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | 11 => some (.dataProc2 (RegWidth.ofBool (w.getLsbD 31)) .RORV (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)))
      | _  => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_dataProc3_of_mask {w : BitVec 32} (hw : (w &&& 0x7f000000#32) = 0x1b000000#32) :
    Arm64.decode w =
      let raBits := w.extractLsb' 10 5
      match w.getLsbD 31, (w.extractLsb' 21 3).toNat, w.getLsbD 15 with
      | _, 0, false    => some (.dataProc3 (RegWidth.ofBool (w.getLsbD 31)) .MADD (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | _, 0, true     => some (.dataProc3 (RegWidth.ofBool (w.getLsbD 31)) .MSUB (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 1, false => some (.dataProc3 .W64 .SMADDL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 1, true  => some (.dataProc3 .W64 .SMSUBL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 2, false => if raBits == 0b11111#5 then some (.dataProc3 .W64 .SMULH (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .xzr) else none
      | true, 5, false => some (.dataProc3 .W64 .UMADDL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 5, true  => some (.dataProc3 .W64 .UMSUBL (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits raBits))
      | true, 6, false => if raBits == 0b11111#5 then some (.dataProc3 .W64 .UMULH (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .xzr) else none
      | _, _, _        => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_pair_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3e000000#32) = 0x28000000#32)
    (hnotNp : ((w &&& 0x7f800000#32) == 0x28000000#32) = false) :
    Arm64.decode w =
      let opc := (w.extractLsb' 30 2).toNat
      let modeBits := (w.extractLsb' 23 2).toNat
      let isLoad := w.getLsbD 22
      let imm7 : BitVec 7 := w.extractLsb' 15 7
      let rt2Bits := w.extractLsb' 10 5
      let rnBits := w.extractLsb' 5 5
      let rt1Bits := w.extractLsb' 0 5
      let scale : Nat := if opc == 2 then 3 else 2
      let offset : BitVec 64 := (imm7.signExtend 64) <<< scale
      let rn := Reg.fromSPBits rnBits
      let rt1 := Reg.fromZRBits rt1Bits
      let rt2 := Reg.fromZRBits rt2Bits
      let addr? : Option AddrMode :=
        match modeBits with
        | 1 => some (.PostIndex rn offset)
        | 2 => some (.Offset rn offset)
        | 3 => some (.PreIndex rn offset)
        | _ => none
      let wbOverlap := (modeBits == 1 || modeBits == 3) && rnBits != 31#5 && (rt1Bits == rnBits || rt2Bits == rnBits)
      let loadPairOverlap := isLoad && rt1Bits == rt2Bits
      match addr? with
      | none => none
      | some addr =>
        if wbOverlap || loadPairOverlap then none
        else match opc, isLoad with
        | 0, true  => some (.ldp .W32 false rt1 rt2 addr)
        | 0, false => some (.stp .W32 rt1 rt2 addr)
        | 1, true  => some (.ldp .W64 true  rt1 rt2 addr)
        | 2, true  => some (.ldp .W64 false rt1 rt2 addr)
        | 2, false => some (.stp .W64 rt1 rt2 addr)
        | _, _     => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw, hnotNp,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsImm_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3f000000#32) = 0x39000000#32)
    (hnotPrfm : ((w &&& 0xffc00000#32) == 0xf9800000#32) = false) :
    Arm64.decode w =
      mkLoadStoreInst (w.extractLsb' 30 2).toNat (w.extractLsb' 22 2).toNat
        (Reg.fromZRBits (w.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
          (((w.extractLsb' 10 12).zeroExtend 64) <<< (w.extractLsb' 30 2).toNat)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw, hnotPrfm,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsReg_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3f000000#32) = 0x38000000#32)
    (hnotPrfm1 : ((w &&& 0xffe00c00#32) == 0xf8800000#32) = false)
    (hnotPrfm2 : ((w &&& 0xffe00c00#32) == 0xf8a00800#32) = false)
    (hnotAtom : ((w &&& 0x3f200c00#32) == 0x38200000#32) = false) :
    Arm64.decode w =
      let sizeBits := (w.extractLsb' 30 2).toNat
      let opc := (w.extractLsb' 22 2).toNat
      let rnBits := w.extractLsb' 5 5
      let rtBits := w.extractLsb' 0 5
      let rn := Reg.fromSPBits rnBits
      let rt := Reg.fromZRBits rtBits
      if !(w.getLsbD 21) then
        let imm9 : BitVec 9 := w.extractLsb' 12 9
        let offset : BitVec 64 := imm9.signExtend 64
        let mode2 := (w.extractLsb' 10 2).toNat
        let wbOverlap := (mode2 == 1 || mode2 == 3) && rnBits != 31#5 && rtBits == rnBits
        if wbOverlap then none
        else match mode2 with
        | 0 => mkLoadStoreInst sizeBits opc rt (.UnscaledOffset rn offset)
        | 1 => mkLoadStoreInst sizeBits opc rt (.PostIndex rn offset)
        | 3 => mkLoadStoreInst sizeBits opc rt (.PreIndex rn offset)
        | _ => none
      else if (w.extractLsb' 10 2) == 2#2 then
        let rm := Reg.fromZRBits (w.extractLsb' 16 5)
        let extBits := w.extractLsb' 13 3
        let ext := ExtendType.ofBits extBits
        let sBit := w.getLsbD 12
        if !extBits.getLsbD 1 || (sizeBits == 0 && sBit) then none
        else mkLoadStoreInst sizeBits opc rt (.RegOffset rn rm ext (if sBit then sizeBits else 0))
      else none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    hnotPrfm1, hnotPrfm2, hnotAtom, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_pairSimd_of_mask {w : BitVec 32}
    (hw : (w &&& 0x3e000000#32) = 0x2c000000#32)
    (hnotNp : ((w &&& 0x3f800000#32) == 0x2c000000#32) = false) :
    Arm64.decode w =
      let opc := (w.extractLsb' 30 2).toNat
      let modeBits := (w.extractLsb' 23 2).toNat
      let isLoad := w.getLsbD 22
      let sz? : Option (SimdMemSize × Nat) :=
        match opc with | 0 => some (.S32, 2) | 1 => some (.D64, 3) | 2 => some (.Q128, 4) | _ => none
      match sz? with
      | none => none
      | some (sz, scale) =>
        let offset : BitVec 64 := ((w.extractLsb' 15 7).signExtend 64) <<< scale
        let vt2 := w.extractLsb' 10 5
        let rn := Reg.fromSPBits (w.extractLsb' 5 5)
        let vt1 := w.extractLsb' 0 5
        let addr? : Option AddrMode :=
          match modeBits with
          | 1 => some (.PostIndex rn offset) | 2 => some (.Offset rn offset)
          | 3 => some (.PreIndex rn offset) | _ => none
        match addr? with
        | some addr => if isLoad then (if vt1 == vt2 then none else some (.ldpSimd sz vt1 vt2 addr))
                       else some (.stpSimd sz vt1 vt2 addr)
        | none => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw, hnotNp,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsSimdImm_of_mask {w : BitVec 32} (hw : (w &&& 0x3f000000#32) = 0x3d000000#32) :
    Arm64.decode w =
      match decodeSimdLoadStoreType (w.extractLsb' 30 2).toNat (w.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let addr := AddrMode.Offset (Reg.fromSPBits (w.extractLsb' 5 5)) (((w.extractLsb' 10 12).zeroExtend 64) <<< scale)
        if isLoad then some (.ldrSimd sz (w.extractLsb' 0 5) addr)
        else some (.strSimd sz (w.extractLsb' 0 5) addr)
      | none => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_lsSimdReg_of_mask {w : BitVec 32} (hw : (w &&& 0x3f000000#32) = 0x3c000000#32) :
    Arm64.decode w =
      match decodeSimdLoadStoreType (w.extractLsb' 30 2).toNat (w.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let rn := Reg.fromSPBits (w.extractLsb' 5 5)
        let vt := w.extractLsb' 0 5
        let addr? : Option AddrMode :=
          if !(w.getLsbD 21) then
            let offset : BitVec 64 := (w.extractLsb' 12 9).signExtend 64
            match (w.extractLsb' 10 2).toNat with
            | 0 => some (.UnscaledOffset rn offset)
            | 1 => some (.PostIndex rn offset)
            | 3 => some (.PreIndex rn offset)
            | _ => none
          else if (w.extractLsb' 10 2) == 2#2 then
            let extBits := w.extractLsb' 13 3
            let sBit := w.getLsbD 12
            if !extBits.getLsbD 1 || (scale == 0 && sBit) then none
            else some (.RegOffset rn (Reg.fromZRBits (w.extractLsb' 16 5)) (ExtendType.ofBits extBits) (if sBit then scale else 0))
          else none
        match addr? with
        | some addr => if isLoad then some (.ldrSimd sz vt addr) else some (.strSimd sz vt addr)
        | none => none
      | none => none := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_fmovGprVec_of_mask {w : BitVec 32} (hw : (w &&& 0x7f20fc00#32) = 0x1e200000#32) :
    Arm64.decode w = some (.fmovGprVec (w.getLsbD 31) (w.extractLsb' 22 2) (w.extractLsb' 19 2)
      (w.extractLsb' 16 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdImmShift_of_mask {w : BitVec 32} (hw : (w &&& 0x9f800400#32) = 0x0f000400#32) :
    Arm64.decode w = some (.simdImmShift (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 19 4)
      (w.extractLsb' 16 3) (w.extractLsb' 11 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdInsDup_of_mask {w : BitVec 32} (hw : (w &&& 0x9fe08400#32) = 0x0e000400#32) :
    Arm64.decode w = some (.simdInsDup (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 16 5)
      (w.extractLsb' 11 4) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdThreeSame_of_mask {w : BitVec 32} (hw : (w &&& 0x9f200400#32) = 0x0e200400#32) :
    Arm64.decode w = some (.simdThreeSame (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 16 5) (w.extractLsb' 11 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdTwoRegMisc_of_mask {w : BitVec 32} (hw : (w &&& 0x9f3e0c00#32) = 0x0e200800#32) :
    Arm64.decode w = some (.simdTwoRegMisc (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 12 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdPermute_of_mask {w : BitVec 32} (hw : (w &&& 0xbf208c00#32) = 0x0e000800#32) :
    Arm64.decode w = some (.simdPermute (w.getLsbD 30) (w.extractLsb' 22 2) (w.extractLsb' 16 5)
      (w.extractLsb' 12 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl

private theorem decode_simdExt_of_mask {w : BitVec 32} (hw : (w &&& 0xbfe08400#32) = 0x2e000000#32) :
    Arm64.decode w = some (.simdExt (w.getLsbD 30) (w.extractLsb' 16 5) (w.extractLsb' 11 4)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  unfold Arm64.decode
  simp (discharger := decide) only [bv32_eq_ne hw, bv32_mask_ne hw, bv32_mask_eq hw,
    Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; try rfl


private theorem bv32_extract_const_zero {c lo len : Nat}
    (h : (BitVec.ofNat 32 c).extractLsb' lo len = 0#len) :
    (BitVec.ofNat 32 c).extractLsb' lo len = 0#len := h

private theorem bv32_getLsbD_const_false {c k : Nat}
    (h : (BitVec.ofNat 32 c).getLsbD k = false) :
    (BitVec.ofNat 32 c).getLsbD k = false := h

private theorem bv32_getLsbD_const_true {c k : Nat}
    (h : (BitVec.ofNat 32 c).getLsbD k = true) :
    (BitVec.ofNat 32 c).getLsbD k = true := h

private theorem encodeLoadStoreImm9_sound {sz opc mode2 imm9 rnN rtN : Nat}
    {base rt : Reg} {off : BitVec 64} {addr : AddrMode} {inst : Instr}
    (hsz : sz < 2 ^ 2) (hopc : opc < 2 ^ 2) (hnotPrfm : !(sz == 3 && opc == 2) = true)
    (hm2 : mode2 = 0 ∨ mode2 = 1 ∨ mode2 = 3)
    (himm_lt : imm9 < 2 ^ 9) (himm_eq : (BitVec.ofNat 9 imm9).signExtend 64 = off)
    (hrn_lt : rnN < 2 ^ 5) (hrn_eq : Reg.fromSPBits (BitVec.ofNat 5 rnN) = base)
    (hrt : rtN < 2 ^ 5) (hfrt : Reg.fromZRBits (BitVec.ofNat 5 rtN) = rt)
    (hwb : mode2 = 0 ∨ (Nat.beq rnN 31 || !Nat.beq rtN rnN) = true)
    (haddr : addr = match mode2 with | 0 => .UnscaledOffset base off | 1 => .PostIndex base off | _ => .PreIndex base off)
    (hmk : mkLoadStoreInst sz opc rt addr = some inst) :
    Arm64.decode (BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN)) = some inst := by
  have hm2_lt : mode2 < 2 ^ 2 := by omega
  have hw : (BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200000#32) = 0x38000000#32 := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
      bv32_and_shift_zero hm2_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrt, BitVec.or_zero]; rfl
  have hw38 : (BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f000000#32) = 0x38000000#32 := by
    have := congrArg (· &&& 0x3f000000#32) hw; simpa [BitVec.and_assoc] using this
  have he30 : ((BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 30 2).toNat = sz := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm2_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
      BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hsz
  have he22 : ((BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 22 2).toNat = opc := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hsz, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm2_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
      BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hopc
  have hnp1 := bv32_ne_of_extract 0xffe00c00#32 0xf8800000#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
  have hnp2 := bv32_ne_of_extract 0xffe00c00#32 0xf8a00800#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
  have hna : ((BitVec.ofNat 32 (0x38000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
      (imm9 <<< 12) ||| (mode2 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) == 0x38200000#32) = false :=
    bv32_mask_ne hw (by decide)
  rw [decode_lsReg_of_mask hw38 hnp1 hnp2 hna]; dsimp only []; rw [he30, he22]
  simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
    bv32_extract_shift_self, bv32_extract_self0 hrt, bv32_extract_const_zero,
    bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
    bv32_extract_shift_zero hm2_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
    bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
    bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm2_lt, bv32_getLsbD_shift_zero hrn_lt,
    bv32_getLsbD_zero' hrt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
    Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2_lt,
    hfrt, hrn_eq, himm_eq]
  rcases hm2 with rfl | rfl | rfl
  · subst haddr; simpa using hmk
  · subst haddr
    rcases hwb with h0 | hwb; · omega
    have hwbF : (BitVec.ofNat 5 rnN != 31#5 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false := by
      have h1 := bv5_bne_of_nat (a := rnN) (b := 31) hrn_lt (by decide)
      have h2 := bv5_beq_of_nat hrt hrn_lt
      change (BitVec.ofNat 5 rnN != BitVec.ofNat 5 31 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false
      rw [h1, h2]
      cases hb1 : Nat.beq rnN 31 <;> cases hb2 : Nat.beq rtN rnN <;> simp_all
    simpa [hwbF] using hmk
  · subst haddr
    rcases hwb with h0 | hwb; · omega
    have hwbF : (BitVec.ofNat 5 rnN != 31#5 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false := by
      have h1 := bv5_bne_of_nat (a := rnN) (b := 31) hrn_lt (by decide)
      have h2 := bv5_beq_of_nat hrt hrn_lt
      change (BitVec.ofNat 5 rnN != BitVec.ofNat 5 31 && (BitVec.ofNat 5 rtN == BitVec.ofNat 5 rnN)) = false
      rw [h1, h2]
      cases hb1 : Nat.beq rnN 31 <;> cases hb2 : Nat.beq rtN rnN <;> simp_all
    simpa [hwbF] using hmk

private theorem encodeLoadStoreAddr_sound {sz opc rtN : Nat} {rt : Reg} {addr : AddrMode} {n : Nat}
    {inst : Instr}
    (hsz : sz < 2 ^ 2) (hopc : opc < 2 ^ 2) (hnotPrfm : !(sz == 3 && opc == 2) = true)
    (hrt : rtN < 2 ^ 5) (hfrt : Reg.fromZRBits (BitVec.ofNat 5 rtN) = rt)
    (hmk : mkLoadStoreInst sz opc rt addr = some inst)
    (henc : encodeLoadStoreAddr sz opc rtN addr = some n) :
    Arm64.decode (BitVec.ofNat 32 n) = some inst := by
  cases addr with
  | Offset base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : unsignedImm12? sz off with | none => simp [hrn, himm] at henc | some imm12 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases unsignedImm12_sound (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x39000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| rtN) &&& 0x3f000000#32) = 0x39000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc,
        bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrt, BitVec.or_zero]; rfl
    have he30 : ((BitVec.ofNat 32 (0x39000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 30 2).toNat = sz := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
        bv32_extract_const_zero, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hsz
    have he22 : ((BitVec.ofNat 32 (0x39000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| rtN)).extractLsb' 22 2).toNat = opc := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
        bv32_extract_const_zero, bv32_extract_shift_zero hsz, bv32_extract_shift_zero himm_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hopc
    have hnp := bv32_ne_of_extract 0xffc00000#32 0xf9800000#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
    rw [decode_lsImm_of_mask hw hnp, he30, he22]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_self0 hrt, bv32_extract_const_zero, bv32_extract_shift_zero hsz,
      bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, hfrt, hrn_eq, himm_eq, hmk]
  | UnscaledOffset base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    exact encodeLoadStoreImm9_sound hsz hopc hnotPrfm (Or.inl rfl) himm_lt (by simpa using himm_eq)
      hrn_lt hrn_eq hrt hfrt (Or.inl rfl) rfl hmk
  | PostIndex base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc
    cases hwb : (Nat.beq rnN 31 || !Nat.beq rtN rnN) with | false => simp [hwb] at henc | true =>
    simp only [hwb] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    exact encodeLoadStoreImm9_sound hsz hopc hnotPrfm (Or.inr (Or.inl rfl)) himm_lt (by simpa using himm_eq)
      hrn_lt hrn_eq hrt hfrt (Or.inr hwb) rfl hmk
  | PreIndex base off =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc
    cases hwb : (Nat.beq rnN 31 || !Nat.beq rtN rnN) with | false => simp [hwb] at henc | true =>
    simp only [hwb] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    exact encodeLoadStoreImm9_sound hsz hopc hnotPrfm (Or.inr (Or.inr rfl)) himm_lt (by simpa using himm_eq)
      hrn_lt hrn_eq hrt hfrt (Or.inr hwb) rfl hmk
  | RegOffset base index ext amount =>
    dsimp only [encodeLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases hrm : regZR? index with | none => simp [hrn, hrm] at henc | some rmN =>
    simp only [hrn, hrm] at henc
    cases hext : Nat.beq (Nat.land (extendTypeNat ext) 2) 2 with
    | false => rw [hext] at henc; cases henc
    | true =>
    simp only [hext] at henc
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hext_bit : (BitVec.ofNat 3 (extendTypeNat ext)).getLsbD 1 = true := by
      cases ext <;> simp [extendTypeNat] at hext ⊢
    have hbody : ∀ (sBit : Nat), sBit < 2 ^ 1 → (sBit = 0 → amount = 0) →
        (sBit = 1 → sz ≠ 0 ∧ amount = sz) →
        Arm64.decode (BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) |||
          (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN)) = some inst := by
      intro sBit hs_lt hs0 hs1
      have hw : (BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) = 0x38200800#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero (extendTypeNat_lt ext), bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrt, BitVec.or_zero]; rfl
      have hw38 : (BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN) &&& 0x3f000000#32) = 0x38000000#32 := by
        have := congrArg (· &&& 0x3f000000#32) hw; simpa [BitVec.and_assoc] using this
      have he30 : ((BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN)).extractLsb' 30 2).toNat = sz := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
          bv32_extract_const_zero, bv32_extract_shift_zero hopc, bv32_extract_shift_zero hrm_lt,
          bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
          bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hsz
      have he22 : ((BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN)).extractLsb' 22 2).toNat = opc := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
          bv32_extract_const_zero, bv32_extract_shift_zero hsz, bv32_extract_shift_zero hrm_lt,
          bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
          bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hopc
      have hnp1 := bv32_ne_of_extract 0xffe00c00#32 0xf8800000#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
      have hnp2 := bv32_ne_of_extract 0xffe00c00#32 0xf8a00800#32 he30 he22 (by decide) (by decide) (by decide) (by decide) hnotPrfm
      have hna : ((BitVec.ofNat 32 (0x38200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| rtN) &&& 0x3f200c00#32) == 0x38200000#32) = false :=
        bv32_mask_ne hw (by decide)
      rw [decode_lsReg_of_mask hw38 hnp1 hnp2 hna]; dsimp only []; rw [he30, he22]
      have hc10 : (BitVec.ofNat 32 0x38200800).extractLsb' 10 2 = 2#2 := by decide
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrt, bv32_extract_const_zero, hc10,
        bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrt,
        bv32_getLsbD_const_false, bv32_getLsbD_const_true,
        bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc, bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero (extendTypeNat_lt ext), bv32_getLsbD_shift_zero hs_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hext_bit, extendType_ofBits_eq,
        hfrt, hrn_eq, hrm_eq]
      rcases (by omega : sBit = 0 ∨ sBit = 1) with rfl | rfl
      · have ha := hs0 rfl; subst ha
        have hb0 : (BitVec.ofNat 32 (0 <<< 12)).getLsbD 12 = false := by decide
        simpa [hb0] using hmk
      · rcases hs1 rfl with ⟨hsz_ne, ha⟩; subst amount
        have hb1 : (BitVec.ofNat 32 (1 <<< 12)).getLsbD 12 = true := by decide
        have hszb : (sz == 0) = false := beq_false_of_ne hsz_ne
        simpa [hb1, hszb] using hmk
    cases ha0 : Nat.beq amount 0 with
    | true =>
      simp only [ha0] at henc; injection henc with hn; subst hn
      exact hbody 0 (by decide) (fun _ => Nat.eq_of_beq_eq_true ha0) (fun h => by omega)
    | false =>
      simp only [ha0] at henc
      cases has : (!Nat.beq sz 0 && Nat.beq amount sz) with | false => simp [has] at henc | true =>
      simp only [has] at henc; injection henc with hn; subst hn
      refine hbody 1 (by decide) (fun h => by omega) (fun _ => ?_)
      constructor
      · cases h0 : Nat.beq sz 0 with | true => simp [h0] at has | false => exact Nat.ne_of_beq_eq_false h0
      · cases h1 : Nat.beq amount sz with | false => simp [h1] at has | true => exact Nat.eq_of_beq_eq_true h1

private theorem encodeSimdLoadStoreAddr_sound {sz opc scale : Nat} {isLoad : Bool}
    {msz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode} {n : Nat}
    (hsz : sz < 2 ^ 2) (hopc : opc < 2 ^ 2) (hscale : scale ≤ 4)
    (hdecTy : decodeSimdLoadStoreType sz opc = some (isLoad, msz, scale))
    (henc : encodeSimdLoadStoreAddr sz opc scale vt.toFin.val addr = some n) :
    Arm64.decode (BitVec.ofNat 32 n) =
      some (if isLoad then .ldrSimd msz vt addr else .strSimd msz vt addr) := by
  have hvt : vt.toFin.val < 2 ^ 5 := vt.isLt
  have hfvt : BitVec.ofNat 5 vt.toFin.val = vt := bv_ofNat_toFin vt
  cases addr with
  | Offset base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : unsignedImm12? scale off with | none => simp [hrn, himm] at henc | some imm12 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases unsignedImm12_sound hscale himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x3d000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm12 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3d000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc,
        bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_self0 hvt, bv32_extract_const_zero, bv32_extract_shift_zero hsz,
      bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero hvt, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc, hdecTy, hrn_eq, himm_eq, hfvt]
    cases isLoad <;> rfl
  | UnscaledOffset base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hm0 : (0 : Nat) < 2 ^ 2 := by decide
    have hw : (BitVec.ofNat 32 (0x3c000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm9 <<< 12) ||| (0 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
        bv32_and_shift_zero hm0, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero,
      bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm0, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
      bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm0, bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hvt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
      Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc,
      hdecTy, hrn_eq, hfvt]
    have himm_eq' : (BitVec.ofNat 9 imm9).signExtend 64 = off := by simpa using himm_eq
    rw [himm_eq']; cases isLoad <;> rfl
  | PostIndex base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hm1 : (1 : Nat) < 2 ^ 2 := by decide
    have hw : (BitVec.ofNat 32 (0x3c000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm9 <<< 12) ||| (1 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
        bv32_and_shift_zero hm1, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero,
      bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm1, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
      bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm1, bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hvt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
      Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc,
      hdecTy, hrn_eq, hfvt]
    have himm_eq' : (BitVec.ofNat 9 imm9).signExtend 64 = off := by simpa using himm_eq
    rw [himm_eq']; cases isLoad <;> rfl
  | PreIndex base off =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases himm : signedImm? 9 0 off with | none => simp [hrn, himm] at henc | some imm9 =>
    simp only [hrn, himm] at henc; injection henc with hn; subst hn
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hm3 : (3 : Nat) < 2 ^ 2 := by decide
    have hw : (BitVec.ofNat 32 (0x3c000000 ||| (sz <<< 30) ||| (opc <<< 22) |||
        (imm9 <<< 12) ||| (3 <<< 10) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero himm_lt,
        bv32_and_shift_zero hm3, bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
    rw [decode_lsSimdReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero,
      bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero himm_lt,
      bv32_extract_shift_zero hm3, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
      bv32_getLsbD_const_false, bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc,
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hm3, bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hvt, BitVec.or_zero, BitVec.zero_or, Bool.or_false,
      Bool.not_false, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc,
      hdecTy, hrn_eq, hfvt]
    have himm_eq' : (BitVec.ofNat 9 imm9).signExtend 64 = off := by simpa using himm_eq
    rw [himm_eq']; cases isLoad <;> rfl
  | RegOffset base index ext amount =>
    dsimp only [encodeSimdLoadStoreAddr] at henc
    cases hrn : regSP? base with | none => simp [hrn] at henc | some rnN =>
    cases hrm : regZR? index with | none => simp [hrn, hrm] at henc | some rmN =>
    simp only [hrn, hrm] at henc
    cases hext : Nat.beq (Nat.land (extendTypeNat ext) 2) 2 with
    | false => rw [hext] at henc; cases henc
    | true =>
    simp only [hext] at henc
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hext_bit : (BitVec.ofNat 3 (extendTypeNat ext)).getLsbD 1 = true := by
      cases ext <;> simp [extendTypeNat] at hext ⊢
    have hbody : ∀ (sBit : Nat), sBit < 2 ^ 1 → (sBit = 0 → amount = 0) →
        (sBit = 1 → scale ≠ 0 ∧ amount = scale) →
        Arm64.decode (BitVec.ofNat 32 (0x3c200800 ||| (sz <<< 30) ||| (opc <<< 22) |||
          (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| vt.toFin.val)) =
        some (if isLoad then .ldrSimd msz vt (.RegOffset base index ext amount)
              else .strSimd msz vt (.RegOffset base index ext amount)) := by
      intro sBit hs_lt hs0 hs1
      have hw : (BitVec.ofNat 32 (0x3c200800 ||| (sz <<< 30) ||| (opc <<< 22) ||| (rmN <<< 16) |||
          (extendTypeNat ext <<< 13) ||| (sBit <<< 12) ||| (rnN <<< 5) ||| vt.toFin.val) &&& 0x3f000000#32) = 0x3c000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hsz, bv32_and_shift_zero hopc, bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero (extendTypeNat_lt ext), bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hvt, BitVec.or_zero]; rfl
      rw [decode_lsSimdReg_of_mask hw]
      have hc10 : (BitVec.ofNat 32 0x3c200800).extractLsb' 10 2 = 2#2 := by decide
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hvt, bv32_extract_const_zero, hc10,
        bv32_extract_shift_zero hsz, bv32_extract_shift_zero hopc, bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero (extendTypeNat_lt ext), bv32_extract_shift_zero hs_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hvt,
        bv32_getLsbD_const_false, bv32_getLsbD_const_true,
        bv32_getLsbD_shift_zero hsz, bv32_getLsbD_shift_zero hopc, bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero (extendTypeNat_lt ext), bv32_getLsbD_shift_zero hs_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hvt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hext_bit, extendType_ofBits_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hopc, hdecTy, hrn_eq, hrm_eq, hfvt]
      rcases (by omega : sBit = 0 ∨ sBit = 1) with rfl | rfl
      · have ha := hs0 rfl; subst ha
        have hb0 : (BitVec.ofNat 32 (0 <<< 12)).getLsbD 12 = false := by decide
        simp only [hb0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        cases isLoad <;> rfl
      · rcases hs1 rfl with ⟨hsc_ne, ha⟩; subst amount
        have hb1 : (BitVec.ofNat 32 (1 <<< 12)).getLsbD 12 = true := by decide
        have hscb : (scale == 0) = false := beq_false_of_ne hsc_ne
        simp only [hb1, hscb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases isLoad <;> rfl
    cases ha0 : Nat.beq amount 0 with
    | true =>
      simp only [ha0] at henc; injection henc with hn; subst hn
      exact hbody 0 (by decide) (fun _ => Nat.eq_of_beq_eq_true ha0) (fun h => by omega)
    | false =>
      simp only [ha0] at henc
      cases has : (!Nat.beq scale 0 && Nat.beq amount scale) with | false => simp [has] at henc | true =>
      simp only [has] at henc; injection henc with hn; subst hn
      refine hbody 1 (by decide) (fun h => by omega) (fun _ => ?_)
      constructor
      · cases h0 : Nat.beq scale 0 with | true => simp [h0] at has | false => exact Nat.ne_of_beq_eq_false h0
      · cases h1 : Nat.beq amount scale with | false => simp [h1] at has | true => exact Nat.eq_of_beq_eq_true h1

private theorem checkLogicalImmOpc_sound {wNat : Nat} {width : RegWidth} {opc : Nat} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64}
    (hopc : opc < 4) (hop_eq : LogicalOp.ofBits (BitVec.ofNat 2 opc) false = op)
    (hmatch : checkLogicalImmOpc wNat width opc rd rn mask = true) :
    Arm64.decode (BitVec.ofNat 32 wNat) = some (.logicalImm width op rd rn mask) := by
  dsimp only [checkLogicalImmOpc] at hmatch
  cases hrd : (match Nat.beq opc 3 with | true => regZR? rd | false => regSP? rd) with
  | none => simp [hrd] at hmatch
  | some rdN =>
  cases hrn : regZR? rn with
  | none => simp [hrd, hrn] at hmatch
  | some rnN =>
  simp only [hrd, hrn] at hmatch
  cases hfix : Nat.beq (Nat.land wNat 0xff8003ff)
      (0x12000000 ||| (sfBit width <<< 31) ||| (opc <<< 29) ||| (rnN <<< 5) ||| rdN) with
  | false => rw [hfix] at hmatch; cases hmatch
  | true =>
  rw [hfix] at hmatch
  have hfixEq : (BitVec.ofNat 32 wNat &&& 0xff8003ff#32) =
      BitVec.ofNat 32 (0x12000000 ||| (sfBit width <<< 31) ||| (opc <<< 29) ||| (rnN <<< 5) ||| rdN) := by
    have hn := Nat.eq_of_beq_eq_true hfix
    change (wNat &&& 0xff8003ff) = _ at hn
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, ← hn]
  rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
  have hrd_lt : rdN < 2 ^ 5 := by
    cases h3 : Nat.beq opc 3 <;> simp only [h3] at hrd
    · exact (regSP_sound hrd).1
    · exact (regZR_sound hrd).1
  have hw12 : (BitVec.ofNat 32 wNat &&& 0x1f800000#32) = 0x12000000#32 := by
    have hsub : (0x1f800000#32 : BitVec 32) = 0xff8003ff#32 &&& 0x1f800000#32 := by decide
    rw [hsub, ← BitVec.and_assoc, hfixEq]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (by omega : opc < 2 ^ 2),
      bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
  have hsf : (BitVec.ofNat 32 wNat).getLsbD 31 = width.toBool := by
    have := congrArg (fun v => v.getLsbD 31) hfixEq
    simp (discharger := decide) only [BitVec.getLsbD_and, bv32_ofNat_lor, BitVec.getLsbD_or,
      bv32_getLsbD_const_false, bv32_getLsbD_const_true, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (by omega : opc < 2 ^ 2), bv32_getLsbD_shift_zero hrn_lt,
      bv32_getLsbD_zero' hrd_lt, Bool.and_true, Bool.or_false, Bool.false_or] at this
    exact this
  have hopcE : (BitVec.ofNat 32 wNat).extractLsb' 29 2 = BitVec.ofNat 2 opc := by
    have := congrArg (fun v => v.extractLsb' 29 2) hfixEq
    have hm : (0xff8003ff#32 : BitVec 32).extractLsb' 29 2 = BitVec.allOnes 2 := by decide
    rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes] at this
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hrn_lt,
      bv32_extract_zero hrd_lt, BitVec.or_zero, BitVec.zero_or] at this
    exact this
  have hrnE : (BitVec.ofNat 32 wNat).extractLsb' 5 5 = BitVec.ofNat 5 rnN := by
    have := congrArg (fun v => v.extractLsb' 5 5) hfixEq
    have hm : (0xff8003ff#32 : BitVec 32).extractLsb' 5 5 = BitVec.allOnes 5 := by decide
    rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes] at this
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (by omega : opc < 2 ^ 2),
      bv32_extract_zero hrd_lt, BitVec.or_zero, BitVec.zero_or] at this
    exact this
  have hrdE : (BitVec.ofNat 32 wNat).extractLsb' 0 5 = BitVec.ofNat 5 rdN := by
    have := congrArg (fun v => v.extractLsb' 0 5) hfixEq
    have hm : (0xff8003ff#32 : BitVec 32).extractLsb' 0 5 = BitVec.allOnes 5 := by decide
    rw [BitVec.extractLsb'_and, hm, BitVec.and_allOnes] at this
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (by omega : opc < 2 ^ 2),
      bv32_extract_shift_zero hrn_lt, BitVec.or_zero, BitVec.zero_or] at this
    exact this
  have himmN : Nat.beq (Nat.land (Nat.shiftRight wNat 22) 1) 1 = (BitVec.ofNat 32 wNat).getLsbD 22 := by
    simp only [BitVec.getLsbD_ofNat, (by decide : 22 < 32), decide_true, Bool.true_and, Nat.testBit]
    change Nat.beq ((wNat >>> 22) &&& 1) 1 = ((1 &&& (wNat >>> 22)) != 0)
    rw [Nat.and_comm 1 (wNat >>> 22)]
    have hlt2 : (wNat >>> 22) &&& 1 < 2 := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rcases (by omega : ((wNat >>> 22) &&& 1) = 0 ∨ ((wNat >>> 22) &&& 1) = 1) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  have himmr : BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 16) 63) = (BitVec.ofNat 32 wNat).extractLsb' 16 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      (by omega : 16 + i < 32)]
    change ((wNat >>> 16) &&& 63).testBit i = wNat.testBit (16 + i)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]; simp [hi]
  have himms : BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 10) 63) = (BitVec.ofNat 32 wNat).extractLsb' 10 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      (by omega : 10 + i < 32)]
    change ((wNat >>> 10) &&& 63).testBit i = wNat.testBit (10 + i)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]; simp [hi]
  rw [decode_logicalImm_of_mask hw12, hsf, hopcE, hrnE, hrdE, regWidth_ofBool_toBool, hop_eq, hrn_eq]
  rw [← himmN, ← himmr, ← himms]
  have hrd_eq : (if BitVec.ofNat 2 opc == 3#2 then Reg.fromZRBits (BitVec.ofNat 5 rdN) else Reg.fromSPBits (BitVec.ofNat 5 rdN)) = rd := by
    rcases (by omega : opc = 0 ∨ opc = 1 ∨ opc = 2 ∨ opc = 3) with rfl | rfl | rfl | rfl
    · exact (regSP_sound hrd).2
    · exact (regSP_sound hrd).2
    · exact (regSP_sound hrd).2
    · exact (regZR_sound hrd).2
  generalize hNval : Nat.beq (Nat.land (Nat.shiftRight wNat 22) 1) 1 = immN at hmatch ⊢
  generalize hdmVal : decodeBitMasks immN
      (BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 10) 63))
      (BitVec.ofNat 6 (Nat.land (Nat.shiftRight wNat 16) 63)) = dm at hmatch ⊢
  cases width with
  | W64 =>
    dsimp only [] at hmatch ⊢
    cases dm with
    | none => cases hmatch
    | some m =>
      have hm_eq : m = mask := by apply BitVec.eq_of_toNat_eq; exact Nat.eq_of_beq_eq_true hmatch
      subst hm_eq; rw [hrd_eq]; rfl
  | W32 =>
    dsimp only [] at hmatch ⊢
    cases immN with
    | true => cases hmatch
    | false =>
      cases dm with
      | none => cases hmatch
      | some m =>
        have hm_eq : m = mask := by apply BitVec.eq_of_toNat_eq; exact Nat.eq_of_beq_eq_true hmatch
        subst hm_eq; rw [hrd_eq]; rfl

private theorem checkLogicalImmFast_sound {wNat : Nat} {width : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64}
    (h : checkLogicalImmFast wNat width op rd rn mask = true) :
    Arm64.decode (BitVec.ofNat 32 wNat) = some (.logicalImm width op rd rn mask) := by
  cases op with
  | AND  => exact checkLogicalImmOpc_sound (opc := 0) (by decide) rfl h
  | ORR  => exact checkLogicalImmOpc_sound (opc := 1) (by decide) rfl h
  | EOR  => exact checkLogicalImmOpc_sound (opc := 2) (by decide) rfl h
  | ANDS => exact checkLogicalImmOpc_sound (opc := 3) (by decide) rfl h
  | BIC | ORN | EON | BICS => simp [checkLogicalImmFast] at h

private theorem encodePairGpr_sound {opc isLoad scale t1 t2 modeBits imm7 rnN : Nat}
    {rt1 rt2 base : Reg} {off : BitVec 64} {addr : AddrMode} {inst : Instr}
    (hopc : opc = 0 ∨ opc = 1 ∨ opc = 2)
    (hload : isLoad = 0 ∨ isLoad = 1)
    (hscale : scale = if opc == 2 then 3 else 2)
    (hm : modeBits = 1 ∨ modeBits = 2 ∨ modeBits = 3)
    (ht1 : t1 < 2 ^ 5) (hft1 : Reg.fromZRBits (BitVec.ofNat 5 t1) = rt1)
    (ht2 : t2 < 2 ^ 5) (hft2 : Reg.fromZRBits (BitVec.ofNat 5 t2) = rt2)
    (hrn : rnN < 2 ^ 5) (hfrn : Reg.fromSPBits (BitVec.ofNat 5 rnN) = base)
    (himm_lt : imm7 < 2 ^ 7) (himm_eq : ((BitVec.ofNat 7 imm7).signExtend 64) <<< scale = off)
    (hwb : modeBits = 2 ∨ (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) = true)
    (hlp : isLoad = 0 ∨ Nat.beq t1 t2 = false)
    (haddr : addr = match modeBits with | 1 => .PostIndex base off | 2 => .Offset base off | _ => .PreIndex base off)
    (hinst : (match opc, (isLoad == 1) with
      | 0, true  => some (.ldp .W32 false rt1 rt2 addr)
      | 0, false => some (.stp .W32 rt1 rt2 addr)
      | 1, true  => some (.ldp .W64 true  rt1 rt2 addr)
      | 2, true  => some (.ldp .W64 false rt1 rt2 addr)
      | 2, false => some (.stp .W64 rt1 rt2 addr)
      | _, _     => none) = some inst) :
    Arm64.decode (BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1)) = some inst := by
  have hopc_lt : opc < 2 ^ 2 := by omega
  have hm_lt : modeBits < 2 ^ 2 := by omega
  have hl_lt : isLoad < 2 ^ 1 := by omega
  have hw : (BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1) &&& 0x3e000000#32) = 0x28000000#32 := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero hopc_lt, bv32_and_shift_zero hm_lt, bv32_and_shift_zero hl_lt,
      bv32_and_shift_zero himm_lt, bv32_and_shift_zero ht2, bv32_and_shift_zero hrn,
      bv32_and_zero ht1, BitVec.or_zero]; rfl
  have hm_ext : ((BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1)).extractLsb' 23 2).toNat = modeBits := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hl_lt,
      bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
      bv32_extract_zero ht1, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hm_lt
  have hnotNp : ((BitVec.ofNat 32 (0x28000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (t2 <<< 10) ||| (rnN <<< 5) ||| t1) &&& 0x7f800000#32) == 0x28000000#32) = false := by
    cases h : (_ == 0x28000000#32)
    · rfl
    · exfalso
      have heq := beq_iff_eq.mp h
      have hm23 : (0x7f800000#32 : BitVec 32).extractLsb' 23 2 = BitVec.allOnes 2 := by decide
      have hp23 : ((0x28000000#32 : BitVec 32).extractLsb' 23 2).toNat = 0 := by decide
      have := congrArg (fun v => (v.extractLsb' 23 2).toNat) heq
      rw [BitVec.extractLsb'_and, hm23, BitVec.and_allOnes, hm_ext, hp23] at this
      omega
  rw [decode_pair_of_mask hw hnotNp]; dsimp only []; rw [hm_ext]
  simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
    bv32_extract_shift_self, bv32_extract_self0 ht1, bv32_extract_const_zero,
    bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hm_lt, bv32_extract_shift_zero hl_lt,
    bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
    bv32_extract_zero ht1, bv32_getLsbD_const_false,
    bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero hm_lt,
    bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero ht2, bv32_getLsbD_shift_zero hrn,
    bv32_getLsbD_zero' ht1, BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt, ← hscale, himm_eq, hfrn, hft1, hft2]
  have hloadB : (BitVec.ofNat 32 (isLoad <<< 22)).getLsbD 22 = (isLoad == 1) := by
    rcases hload with rfl | rfl <;> decide
  rw [hloadB]
  have hlpF : ((isLoad == 1) && (BitVec.ofNat 5 t1 == BitVec.ofNat 5 t2)) = false := by
    rw [bv5_beq_of_nat ht1 ht2]
    rcases hlp with rfl | hne
    · rfl
    · simp [hne]
  have hwbF : ((modeBits == 1 || modeBits == 3) && BitVec.ofNat 5 rnN != 31#5 &&
      (BitVec.ofNat 5 t1 == BitVec.ofNat 5 rnN || BitVec.ofNat 5 t2 == BitVec.ofNat 5 rnN)) = false := by
    rcases hwb with rfl | hwb'
    · rfl
    · have h1 := bv5_bne_of_nat (a := rnN) (b := 31) hrn (by decide)
      have h2 := bv5_beq_of_nat ht1 hrn
      have h3 := bv5_beq_of_nat ht2 hrn
      change ((modeBits == 1 || modeBits == 3) && (BitVec.ofNat 5 rnN != BitVec.ofNat 5 31) &&
        (BitVec.ofNat 5 t1 == BitVec.ofNat 5 rnN || BitVec.ofNat 5 t2 == BitVec.ofNat 5 rnN)) = false
      rw [h1, h2, h3]
      cases hb1 : Nat.beq rnN 31 <;> cases hb2 : Nat.beq t1 rnN <;> cases hb3 : Nat.beq t2 rnN <;> simp_all
  rw [hwbF, hlpF]
  rcases hm with rfl | rfl | rfl <;> (subst haddr; simpa using hinst)

private theorem encodePairSimd_sound {opc isLoad scale modeBits imm7 rnN : Nat}
    {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {base : Reg} {off : BitVec 64} {addr : AddrMode}
    (hopc : (opc = 0 ∧ sz = .S32 ∧ scale = 2) ∨ (opc = 1 ∧ sz = .D64 ∧ scale = 3) ∨ (opc = 2 ∧ sz = .Q128 ∧ scale = 4))
    (hload : isLoad = 0 ∨ isLoad = 1)
    (hm : modeBits = 1 ∨ modeBits = 2 ∨ modeBits = 3)
    (hrn : rnN < 2 ^ 5) (hfrn : Reg.fromSPBits (BitVec.ofNat 5 rnN) = base)
    (himm_lt : imm7 < 2 ^ 7) (himm_eq : ((BitVec.ofNat 7 imm7).signExtend 64) <<< scale = off)
    (hlp : isLoad = 0 ∨ Nat.beq vt1.toFin.val vt2.toFin.val = false)
    (haddr : addr = match modeBits with | 1 => .PostIndex base off | 2 => .Offset base off | _ => .PreIndex base off) :
    Arm64.decode (BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val)) =
    some (if isLoad == 1 then .ldpSimd sz vt1 vt2 addr else .stpSimd sz vt1 vt2 addr) := by
  have hopc_lt : opc < 2 ^ 2 := by rcases hopc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hm_lt : modeBits < 2 ^ 2 := by omega
  have hl_lt : isLoad < 2 ^ 1 := by omega
  have ht1 : vt1.toFin.val < 2 ^ 5 := vt1.isLt
  have ht2 : vt2.toFin.val < 2 ^ 5 := vt2.isLt
  have hw : (BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val) &&& 0x3e000000#32) = 0x2c000000#32 := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
      bv32_and_shift_zero hopc_lt, bv32_and_shift_zero hm_lt, bv32_and_shift_zero hl_lt,
      bv32_and_shift_zero himm_lt, bv32_and_shift_zero ht2, bv32_and_shift_zero hrn,
      bv32_and_zero ht1, BitVec.or_zero]; rfl
  have hm_ext : ((BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val)).extractLsb' 23 2).toNat = modeBits := by
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, bv32_extract_shift_self,
      bv32_extract_const_zero, bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hl_lt,
      bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
      bv32_extract_zero ht1, BitVec.or_zero, BitVec.zero_or, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hm_lt
  have hnotNp : ((BitVec.ofNat 32 (0x2c000000 ||| (opc <<< 30) ||| (modeBits <<< 23) |||
      (isLoad <<< 22) ||| (imm7 <<< 15) ||| (vt2.toFin.val <<< 10) ||| (rnN <<< 5) ||| vt1.toFin.val) &&& 0x3f800000#32) == 0x2c000000#32) = false := by
    cases h : (_ == 0x2c000000#32)
    · rfl
    · exfalso
      have heq := beq_iff_eq.mp h
      have hm23 : (0x3f800000#32 : BitVec 32).extractLsb' 23 2 = BitVec.allOnes 2 := by decide
      have hp23 : ((0x2c000000#32 : BitVec 32).extractLsb' 23 2).toNat = 0 := by decide
      have := congrArg (fun v => (v.extractLsb' 23 2).toNat) heq
      rw [BitVec.extractLsb'_and, hm23, BitVec.and_allOnes, hm_ext, hp23] at this
      omega
  rw [decode_pairSimd_of_mask hw hnotNp]; dsimp only []; rw [hm_ext]
  simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
    bv32_extract_shift_self, bv32_extract_self0 ht1, bv32_extract_const_zero,
    bv32_extract_shift_zero hopc_lt, bv32_extract_shift_zero hm_lt, bv32_extract_shift_zero hl_lt,
    bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero ht2, bv32_extract_shift_zero hrn,
    bv32_extract_zero ht1, bv32_getLsbD_const_false,
    bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero hm_lt,
    bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero ht2, bv32_getLsbD_shift_zero hrn,
    bv32_getLsbD_zero' ht1, BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt, hfrn, bv_ofNat_toFin]
  have hloadB : (BitVec.ofNat 32 (isLoad <<< 22)).getLsbD 22 = (isLoad == 1) := by
    rcases hload with rfl | rfl <;> decide
  rw [hloadB]
  have hvEq : isLoad = 1 → (vt1 == vt2) = false := by
    intro h1
    rcases hlp with h0 | hne
    · omega
    · have := bv5_beq_of_nat ht1 ht2
      rw [bv_ofNat_toFin, bv_ofNat_toFin] at this; rw [this, hne]
  rcases hopc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hm with rfl | rfl | rfl <;>
  rcases hload with rfl | rfl
  all_goals (subst haddr; first | (simp only [himm_eq]; rfl) | (simp only [himm_eq, hvEq rfl, Bool.false_eq_true, ↓reduceIte]; rfl))

private theorem encodeFastNat_sound_1 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .nop => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .adr _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubImm _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .moveWide _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .bitfield _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .extr _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .b _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | nop => dsimp only [encodeFastNat] at h; injection h with h; subst h; dsimp only []; decide
  | adr page rd offset =>
    cases page with
    | false =>
      dsimp only [encodeFastNat] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases himm : signedImm? 21 0 offset with | none => rw [hrd, himm] at h; cases h | some imm21 =>
      rw [hrd, himm] at h; injection h with h; subst h
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hlo_lt : Nat.land imm21 3 < 2 ^ 2 := by
        change (imm21 &&& (2 ^ 2 - 1)) < 4; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hhi_lt : Nat.shiftRight imm21 2 < 2 ^ 19 := by
        change imm21 >>> 2 < 2 ^ 19; rw [Nat.shiftRight_eq_div_pow]; omega
      have hw : (BitVec.ofNat 32 (0x10000000 ||| (boolNat false <<< 31) |||
          (Nat.land imm21 3 <<< 29) ||| (Nat.shiftRight imm21 2 <<< 5) ||| rdN) &&& 0x1f000000#32) = 0x10000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt false), bv32_and_shift_zero hlo_lt,
          bv32_and_shift_zero hhi_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_adr_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt false), bv32_extract_shift_zero hlo_lt,
        bv32_extract_shift_zero hhi_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false,
        bv32_getLsbD_shift_zero hlo_lt, bv32_getLsbD_shift_zero hhi_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, hrd_eq, adr_imm21_concat]
      simpa using himm_eq
    | true =>
      dsimp only [encodeFastNat] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases himm : signedImm? 21 12 offset with | none => rw [hrd, himm] at h; cases h | some imm21 =>
      rw [hrd, himm] at h; injection h with h; subst h
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hlo_lt : Nat.land imm21 3 < 2 ^ 2 := by
        change (imm21 &&& (2 ^ 2 - 1)) < 4; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hhi_lt : Nat.shiftRight imm21 2 < 2 ^ 19 := by
        change imm21 >>> 2 < 2 ^ 19; rw [Nat.shiftRight_eq_div_pow]; omega
      have hw : (BitVec.ofNat 32 (0x10000000 ||| (boolNat true <<< 31) |||
          (Nat.land imm21 3 <<< 29) ||| (Nat.shiftRight imm21 2 <<< 5) ||| rdN) &&& 0x1f000000#32) = 0x10000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (boolNat_lt true), bv32_and_shift_zero hlo_lt,
          bv32_and_shift_zero hhi_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_adr_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (boolNat_lt true), bv32_extract_shift_zero hlo_lt,
        bv32_extract_shift_zero hhi_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero hlo_lt, bv32_getLsbD_shift_zero hhi_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, hrd_eq, adr_imm21_concat]
      simpa using himm_eq
  | addSubImm width op rd rn imm12 sh =>
    dsimp only [encodeFastNat] at h
    cases hrd : (match op.setsFlags with | true => regZR? rd | false => regSP? rd) with
    | none => simp [hrd] at h
    | some rdN =>
    cases hrn : regSP? rn with | none => simp [hrd, hrn] at h | some rnN =>
    simp only [hrd, hrn] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hrd_lt : rdN < 2 ^ 5 := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd
      · exact (regSP_sound hrd).1
      · exact (regZR_sound hrd).1
    have hrd_eq : (if op.setsFlags then Reg.fromZRBits (BitVec.ofNat 5 rdN) else Reg.fromSPBits (BitVec.ofNat 5 rdN)) = rd := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd ⊢
      · exact (regSP_sound hrd).2
      · exact (regZR_sound hrd).2
    have hw : (BitVec.ofNat 32 (0x11000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
        (boolNat sh <<< 22) ||| (imm12.toFin.val <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1f800000#32) = 0x11000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (addSubOpBits_lt op),
        bv32_and_shift_zero (boolNat_lt sh), bv32_and_shift_zero imm12.toFin.isLt,
        bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_addSubImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (addSubOpBits_lt op),
      bv32_extract_shift_zero (boolNat_lt sh), bv32_extract_shift_zero imm12.toFin.isLt,
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
      bv32_getLsbD_shift_zero (boolNat_lt sh), bv32_getLsbD_shift_zero imm12.toFin.isLt,
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, addSubOp_ofBits_eq, hrd_eq, hrn_eq, bv_ofNat_toFin]
  | moveWide width op rd imm16 hwAmt =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hmod : Nat.beq (hwAmt % 16) 0 with | false => simp [hrd, hmod] at h | true =>
    simp only [hrd, hmod] at h
    cases hok : (match width with | .W64 => Nat.blt (hwAmt / 16) 4 | .W32 => Nat.blt (hwAmt / 16) 2) with
    | false => simp [hok] at h
    | true =>
      simp only [hok] at h; injection h with h; subst h
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      dsimp only []
      generalize hhwDef : hwAmt / 16 = hwBits at hok ⊢
      have hhw_lt : hwBits < 2 ^ 2 := by
        cases width <;> (have := Nat.blt_eq.mp hok; omega)
      have hhw_mul : hwBits * 16 = hwAmt := by
        have hm := Nat.eq_of_beq_eq_true hmod; omega
      have hmw : ∀ (opc : Nat), opc < 2 ^ 2 →
          (match opc with
           | 0 => some (Instr.moveWide width .MOVN rd imm16 hwAmt)
           | 2 => some (Instr.moveWide width .MOVZ rd imm16 hwAmt)
           | 3 => some (Instr.moveWide width .MOVK rd imm16 hwAmt)
           | _ => none) = some (Instr.moveWide width op rd imm16 hwAmt) →
          Arm64.decode (BitVec.ofNat 32 (0x12800000 ||| (sfBit width <<< 31) |||
            (opc <<< 29) ||| (hwBits <<< 21) ||| (imm16.toFin.val <<< 5) ||| rdN)) =
          some (Instr.moveWide width op rd imm16 hwAmt) := by
        intro opc hopc_lt hres
        have hw : (BitVec.ofNat 32 (0x12800000 ||| (sfBit width <<< 31) |||
            (opc <<< 29) ||| (hwBits <<< 21) ||| (imm16.toFin.val <<< 5) ||| rdN) &&& 0x1f800000#32) = 0x12800000#32 := by
          simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
            bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero hopc_lt,
            bv32_and_shift_zero hhw_lt, bv32_and_shift_zero imm16.toFin.isLt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
        rw [decode_moveWide_of_mask hw]
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
          bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
          bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hopc_lt,
          bv32_extract_shift_zero hhw_lt, bv32_extract_shift_zero imm16.toFin.isLt, bv32_extract_zero hrd_lt,
          bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
          bv32_getLsbD_shift_zero hopc_lt, bv32_getLsbD_shift_zero hhw_lt,
          bv32_getLsbD_shift_zero imm16.toFin.isLt, bv32_getLsbD_zero' hrd_lt,
          BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhw_lt, Nat.mod_eq_of_lt hopc_lt,
          regWidth_ofBool_toBool, hrd_eq, bv_ofNat_toFin, hhw_mul]
        have hbad : (!width.toBool && decide (hwBits ≥ 2)) = false := by
          cases width with | W64 => rfl | W32 => have := Nat.blt_eq.mp hok; simp [show ¬(hwBits ≥ 2) by omega]
        rw [hbad]; exact hres
      cases op <;> exact hmw _ (by decide) rfl
  | bitfield width op rd rn immr imms =>
    have hbf : ∀ (w : RegWidth) (opc : Nat), opc < 2 ^ 2 →
        (match opc with | 0 => some (Instr.bitfield w .SBFM rd rn immr imms)
                        | 1 => some (Instr.bitfield w .BFM rd rn immr imms)
                        | 2 => some (Instr.bitfield w .UBFM rd rn immr imms) | _ => none) =
          some (Instr.bitfield w op rd rn immr imms) →
        immr < (match w with | .W64 => 64 | .W32 => 32) →
        imms < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN, regZR? rd = some rdN → regZR? rn = some rnN →
        Arm64.decode (BitVec.ofNat 32 (0x13000000 ||| (sfBit w <<< 31) |||
          (opc <<< 29) ||| (sfBit w <<< 22) ||| (immr <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)) =
        some (Instr.bitfield w op rd rn immr imms) := by
      intro w opc hopc_lt hres hr_lim hs_lim rdN rnN hrd hrn
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      have hr_lt : immr < 2 ^ 6 := by cases w <;> (dsimp only [] at hr_lim; omega)
      have hs_lt : imms < 2 ^ 6 := by cases w <;> (dsimp only [] at hs_lim; omega)
      have hw : (BitVec.ofNat 32 (0x13000000 ||| (sfBit w <<< 31) ||| (opc <<< 29) |||
          (sfBit w <<< 22) ||| (immr <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1f800000#32) = 0x13000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero hopc_lt,
          bv32_and_shift_zero hr_lt, bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_bitfield_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero hopc_lt,
        bv32_extract_shift_zero hr_lt, bv32_extract_shift_zero hs_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_sfBit22_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero hopc_lt,
        bv32_getLsbD_shift_zero hr_lt, bv32_getLsbD_shift_zero hs_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hopc_lt,
        regWidth_ofBool_toBool, hrd_eq, hrn_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hbad : (!w.toBool && (decide (immr ≥ 32) || decide (imms ≥ 32))) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at hr_lim hs_lim; simp [show ¬(immr ≥ 32) by omega, show ¬(imms ≥ 32) by omega]
      rw [hbad]; exact hres
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : (Nat.blt immr 32 && Nat.blt imms 32) with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      simp only [hrd, hrn] at h; injection h with h; subst h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hok
      cases op <;> exact hbf .W32 _ (by decide) rfl hok.1 hok.2 rdN rnN hrd hrn
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : (Nat.blt immr 64 && Nat.blt imms 64) with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      simp only [hrd, hrn] at h; injection h with h; subst h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hok
      cases op <;> exact hbf .W64 _ (by decide) rfl hok.1 hok.2 rdN rnN hrd hrn
  | extr width rd rn rm imms =>
    have hextr : ∀ (w : RegWidth), imms < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN rmN, regZR? rd = some rdN → regZR? rn = some rnN → regZR? rm = some rmN →
        Arm64.decode (BitVec.ofNat 32 (0x13800000 ||| (sfBit w <<< 31) ||| (sfBit w <<< 22) |||
          (rmN <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN)) = some (Instr.extr w rd rn rm imms) := by
      intro w hs_lim rdN rnN rmN hrd hrn hrm
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
      have hs_lt : imms < 2 ^ 6 := by cases w <;> (dsimp only [] at hs_lim; omega)
      have hw : (BitVec.ofNat 32 (0x13800000 ||| (sfBit w <<< 31) ||| (sfBit w <<< 22) |||
          (rmN <<< 16) ||| (imms <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x7f800000#32) = 0x13800000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero hrm_lt, bv32_and_shift_zero hs_lt,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_extr_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero hs_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_sfBit22_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero hs_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt, regWidth_ofBool_toBool,
        hrd_eq, hrn_eq, hrm_eq, bne_self_eq_false]
      have hbad : (!w.toBool && decide (imms ≥ 32)) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at hs_lim; simp [show ¬(imms ≥ 32) by omega]
      rw [hbad]; rfl
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imms 32 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hextr .W32 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imms 64 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hextr .W64 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
  | b offset =>
    dsimp only [encodeFastNat] at h
    cases himm : signedImm? 26 2 offset with | none => simp [himm] at h | some imm26 =>
    simp only [himm] at h; injection h with h; subst h
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x14000000 ||| imm26) &&& 0x7c000000#32) = 0x14000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_zero himm_lt, BitVec.or_zero]; rfl
    rw [decode_branchImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_self0 himm_lt, bv32_extract_const_zero, bv32_getLsbD_const_false,
      bv32_getLsbD_zero' himm_lt, BitVec.zero_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, himm_eq]
  | _ => trivial

private theorem encodeFastNat_sound_2 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .bl _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .cbz _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .tbz _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .bCond _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .br _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .blr _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ret _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | bl offset =>
    dsimp only [encodeFastNat] at h
    cases himm : signedImm? 26 2 offset with | none => simp [himm] at h | some imm26 =>
    simp only [himm] at h; injection h with h; subst h
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x94000000 ||| imm26) &&& 0x7c000000#32) = 0x14000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_zero himm_lt, BitVec.or_zero]; rfl
    rw [decode_branchImm_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_self0 himm_lt, bv32_extract_const_zero, bv32_getLsbD_const_true,
      bv32_getLsbD_zero' himm_lt, BitVec.zero_or, Bool.or_false, ↓reduceIte, himm_eq]
  | cbz width isNonZero rt offset =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    cases himm : signedImm? 19 2 offset with | none => simp [hrt, himm] at h | some imm19 =>
    simp only [hrt, himm] at h; injection h with h; subst h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x34000000 ||| (sfBit width <<< 31) ||| (boolNat isNonZero <<< 24) |||
        (imm19 <<< 5) ||| rtN) &&& 0x7e000000#32) = 0x34000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (boolNat_lt isNonZero),
        bv32_and_shift_zero himm_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
    rw [decode_cbz_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (boolNat_lt isNonZero),
      bv32_extract_shift_zero himm_lt, bv32_extract_zero hrt_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (boolNat_lt isNonZero),
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_zero' hrt_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, hrt_eq, himm_eq]
  | tbz width isNonZero rt bitPos offset =>
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt bitPos 32 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrt : regZR? rt with | none => rw [hrt] at h; cases h | some rtN =>
      cases himm : signedImm? 14 2 offset with | none => rw [hrt, himm] at h; cases h | some imm14 =>
      simp only [hrt, himm] at h; injection h with h; subst h
      rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hb40_lt : Nat.land bitPos 31 < 2 ^ 5 := by
        change (bitPos &&& (2 ^ 5 - 1)) < 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hw : (BitVec.ofNat 32 (0x36000000 ||| (sfBit .W32 <<< 31) ||| (boolNat isNonZero <<< 24) |||
          (Nat.land bitPos 31 <<< 19) ||| (imm14 <<< 5) ||| rtN) &&& 0x7e000000#32) = 0x36000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt .W32), bv32_and_shift_zero (boolNat_lt isNonZero),
          bv32_and_shift_zero hb40_lt, bv32_and_shift_zero himm_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
      rw [decode_tbz_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt .W32), bv32_extract_shift_zero (boolNat_lt isNonZero),
        bv32_extract_shift_zero hb40_lt, bv32_extract_shift_zero himm_lt, bv32_extract_zero hrt_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero (sfBit_lt .W32), bv32_getLsbD_shift_zero (boolNat_lt isNonZero),
        bv32_getLsbD_shift_zero hb40_lt, bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_zero' hrt_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb40_lt, hrt_eq, himm_eq]
      have hbp : 0 + Nat.land bitPos 31 = bitPos := by
        change 0 + (bitPos &&& (2 ^ 5 - 1)) = bitPos
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.blt_eq.mp hok)
      simpa using congrArg (fun bp => some (Instr.tbz .W32 isNonZero rt bp offset)) hbp
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : (Nat.ble 32 bitPos && Nat.blt bitPos 64) with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrt : regZR? rt with | none => rw [hrt] at h; cases h | some rtN =>
      cases himm : signedImm? 14 2 offset with | none => rw [hrt, himm] at h; cases h | some imm14 =>
      simp only [hrt, himm] at h; injection h with h; subst h
      rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
      rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
      have hb40_lt : Nat.land bitPos 31 < 2 ^ 5 := by
        change (bitPos &&& (2 ^ 5 - 1)) < 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      have hw : (BitVec.ofNat 32 (0x36000000 ||| (sfBit .W64 <<< 31) ||| (boolNat isNonZero <<< 24) |||
          (Nat.land bitPos 31 <<< 19) ||| (imm14 <<< 5) ||| rtN) &&& 0x7e000000#32) = 0x36000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt .W64), bv32_and_shift_zero (boolNat_lt isNonZero),
          bv32_and_shift_zero hb40_lt, bv32_and_shift_zero himm_lt, bv32_and_zero hrt_lt, BitVec.or_zero]; rfl
      rw [decode_tbz_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrt_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt .W64), bv32_extract_shift_zero (boolNat_lt isNonZero),
        bv32_extract_shift_zero hb40_lt, bv32_extract_shift_zero himm_lt, bv32_extract_zero hrt_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
        bv32_getLsbD_shift_zero (sfBit_lt .W64), bv32_getLsbD_shift_zero (boolNat_lt isNonZero),
        bv32_getLsbD_shift_zero hb40_lt, bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_zero' hrt_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb40_lt, hrt_eq, himm_eq]
      have hbp : 32 + Nat.land bitPos 31 = bitPos := by
        change 32 + (bitPos &&& (2 ^ 5 - 1)) = bitPos
        rw [Nat.and_two_pow_sub_one_eq_mod]
        cases h1 : Nat.ble 32 bitPos <;> cases h2 : Nat.blt bitPos 64 <;> simp_all <;> omega
      simp only [RegWidth.toBool, ↓reduceIte]; exact congrArg (fun bp => some (Instr.tbz .W64 isNonZero rt bp offset)) hbp
  | bCond cond offset =>
    dsimp only [encodeFastNat] at h
    cases himm : signedImm? 19 2 offset with | none => simp [himm] at h | some imm19 =>
    simp only [himm] at h; injection h with h; subst h
    rcases signedImm_sound (by omega) (by omega) himm with ⟨himm_lt, himm_eq⟩
    have hw : (BitVec.ofNat 32 (0x54000000 ||| (imm19 <<< 5) ||| condCodeNat cond) &&& 0xff000010#32) = 0x54000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero himm_lt, bv32_and_zero (condCodeNat_lt cond), BitVec.or_zero]; rfl
    rw [decode_bCond_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_self0 (condCodeNat_lt cond), bv32_extract_const_zero,
      bv32_extract_shift_zero himm_lt, bv32_extract_zero (condCodeNat_lt cond),
      BitVec.or_zero, BitVec.zero_or, condCode_ofBits_eq, himm_eq]
  | br rn =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0xd61f0000 ||| (rnN <<< 5)) &&& 0xff9ffc1f#32) = 0xd61f0000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hrn_lt, BitVec.or_zero]; rfl
    rw [decode_branchReg_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero, bv32_extract_shift_zero hrn_lt,
      BitVec.or_zero, BitVec.zero_or, hrn_eq]; rfl
  | blr rn =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0xd63f0000 ||| (rnN <<< 5)) &&& 0xff9ffc1f#32) = 0xd61f0000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hrn_lt, BitVec.or_zero]; rfl
    rw [decode_branchReg_of_mask hw]
    have hc21 : (BitVec.ofNat 32 0xd63f0000).extractLsb' 21 2 = 1#2 := by decide
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero, hc21, bv32_extract_shift_zero hrn_lt,
      BitVec.or_zero, BitVec.zero_or, hrn_eq]; rfl
  | ret rn =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0xd65f0000 ||| (rnN <<< 5)) &&& 0xff9ffc1f#32) = 0xd61f0000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero hrn_lt, BitVec.or_zero]; rfl
    rw [decode_branchReg_of_mask hw]
    have hc21 : (BitVec.ofNat 32 0xd65f0000).extractLsb' 21 2 = 2#2 := by decide
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or,
      bv32_extract_shift_self, bv32_extract_const_zero, hc21, bv32_extract_shift_zero hrn_lt,
      BitVec.or_zero, BitVec.zero_or, hrn_eq]; rfl
  | _ => trivial

private theorem encodeFastNat_sound_3 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .logicalShift _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubShift _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubExt _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .addSubCarry _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .condCompareReg _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .condCompareImm _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .condSelect _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | logicalShift width op rd rn rm shift imm6 =>
    have hls : ∀ (w : RegWidth), imm6 < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN rmN, regZR? rd = some rdN → regZR? rn = some rnN → regZR? rm = some rmN →
        Arm64.decode (BitVec.ofNat 32 (0x0a000000 ||| (sfBit w <<< 31) ||| (logicalOpOpc op <<< 29) |||
          (shiftTypeNat shift <<< 22) ||| (logicalOpN op <<< 21) ||| (rmN <<< 16) ||| (imm6 <<< 10) |||
          (rnN <<< 5) ||| rdN)) = some (Instr.logicalShift w op rd rn rm shift imm6) := by
      intro w himm_lim rdN rnN rmN hrd hrn hrm
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
      have himm_lt : imm6 < 2 ^ 6 := by cases w <;> (dsimp only [] at himm_lim; omega)
      have hw : (BitVec.ofNat 32 (0x0a000000 ||| (sfBit w <<< 31) ||| (logicalOpOpc op <<< 29) |||
          (shiftTypeNat shift <<< 22) ||| (logicalOpN op <<< 21) ||| (rmN <<< 16) ||| (imm6 <<< 10) |||
          (rnN <<< 5) ||| rdN) &&& 0x1f000000#32) = 0x0a000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero (logicalOpOpc_lt op),
          bv32_and_shift_zero (shiftTypeNat_lt shift), bv32_and_shift_zero (logicalOpN_lt op),
          bv32_and_shift_zero hrm_lt, bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_logicalShift_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero (logicalOpOpc_lt op),
        bv32_extract_shift_zero (shiftTypeNat_lt shift), bv32_extract_shift_zero (logicalOpN_lt op),
        bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero himm_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero (logicalOpOpc_lt op),
        bv32_getLsbD_shift_zero (shiftTypeNat_lt shift), bv32_getLsbD_shift_zero (logicalOpN_lt op),
        bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero himm_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm_lt, regWidth_ofBool_toBool,
        logicalOp_ofBits_eq, shiftType_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
      have hbad : (!w.toBool && decide (imm6 ≥ 32)) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at himm_lim; simp [show ¬(imm6 ≥ 32) by omega]
      rw [hbad]; rfl
    cases width with
    | W32 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imm6 32 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hls .W32 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
    | W64 =>
      dsimp only [encodeFastNat] at h
      cases hok : Nat.blt imm6 64 with | false => rw [hok] at h; cases h | true =>
      rw [hok] at h
      cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
      cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
      cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
      simp only [hrd, hrn, hrm] at h; injection h with h; subst h
      exact hls .W64 (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
  | addSubShift width op rd rn rm shift imm6 =>
    have has : ∀ (w : RegWidth) (sh : ShiftType), sh ≠ .ROR → imm6 < (match w with | .W64 => 64 | .W32 => 32) →
        ∀ rdN rnN rmN, regZR? rd = some rdN → regZR? rn = some rnN → regZR? rm = some rmN →
        Arm64.decode (BitVec.ofNat 32 (0x0b000000 ||| (sfBit w <<< 31) ||| (addSubOpBits op <<< 29) |||
          (shiftTypeNat sh <<< 22) ||| (rmN <<< 16) ||| (imm6 <<< 10) ||| (rnN <<< 5) ||| rdN)) =
        some (Instr.addSubShift w op rd rn rm sh imm6) := by
      intro w sh hne himm_lim rdN rnN rmN hrd hrn hrm
      rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
      rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
      rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
      have himm_lt : imm6 < 2 ^ 6 := by cases w <;> (dsimp only [] at himm_lim; omega)
      have hw : (BitVec.ofNat 32 (0x0b000000 ||| (sfBit w <<< 31) ||| (addSubOpBits op <<< 29) |||
          (shiftTypeNat sh <<< 22) ||| (rmN <<< 16) ||| (imm6 <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1f200000#32) = 0x0b000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt w), bv32_and_shift_zero (addSubOpBits_lt op),
          bv32_and_shift_zero (shiftTypeNat_lt sh), bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_addSubShift_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt w), bv32_extract_shift_zero (addSubOpBits_lt op),
        bv32_extract_shift_zero (shiftTypeNat_lt sh), bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero (sfBit_lt w), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
        bv32_getLsbD_shift_zero (shiftTypeNat_lt sh), bv32_getLsbD_shift_zero hrm_lt,
        bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm_lt, regWidth_ofBool_toBool,
        addSubOp_ofBits_eq, shiftType_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
      have hsh : (BitVec.ofNat 2 (shiftTypeNat sh) == 3#2) = false := by
        cases sh <;> simp_all [shiftTypeNat]
      have hbad : (!w.toBool && decide (imm6 ≥ 32)) = false := by
        cases w with | W64 => rfl | W32 => dsimp only [] at himm_lim; simp [show ¬(imm6 ≥ 32) by omega]
      rw [hsh, hbad]; rfl
    cases shift with
    | ROR => cases h
    | LSL | LSR | ASR =>
      cases width with
      | W32 =>
        dsimp only [encodeFastNat] at h
        cases hok : Nat.blt imm6 32 with | false => rw [hok] at h; cases h | true =>
        rw [hok] at h
        cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
        cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
        cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
        simp only [hrd, hrn, hrm] at h; injection h with h; subst h
        exact has .W32 _ (by decide) (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
      | W64 =>
        dsimp only [encodeFastNat] at h
        cases hok : Nat.blt imm6 64 with | false => rw [hok] at h; cases h | true =>
        rw [hok] at h
        cases hrd : regZR? rd with | none => rw [hrd] at h; cases h | some rdN =>
        cases hrn : regZR? rn with | none => rw [hrd, hrn] at h; cases h | some rnN =>
        cases hrm : regZR? rm with | none => rw [hrd, hrn, hrm] at h; cases h | some rmN =>
        simp only [hrd, hrn, hrm] at h; injection h with h; subst h
        exact has .W64 _ (by decide) (Nat.blt_eq.mp hok) rdN rnN rmN hrd hrn hrm
  | addSubExt width op rd rn rm ext imm3 =>
    dsimp only [encodeFastNat] at h
    cases hok : Nat.ble imm3 4 with | false => simp [hok] at h | true =>
    cases hrd : (match op.setsFlags with | true => regZR? rd | false => regSP? rd) with
    | none => simp [hok, hrd] at h | some rdN =>
    cases hrn : regSP? rn with | none => simp [hok, hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hok, hrd, hrn, hrm] at h | some rmN =>
    simp only [hok, hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have himm_le : imm3 ≤ 4 := Nat.ble_eq.mp hok
    have himm_lt : imm3 < 2 ^ 3 := by omega
    have hrd_lt : rdN < 2 ^ 5 := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd
      · exact (regSP_sound hrd).1
      · exact (regZR_sound hrd).1
    have hrd_eq : (if op.setsFlags then Reg.fromZRBits (BitVec.ofNat 5 rdN) else Reg.fromSPBits (BitVec.ofNat 5 rdN)) = rd := by
      cases hf : op.setsFlags <;> simp only [hf] at hrd ⊢
      · exact (regSP_sound hrd).2
      · exact (regZR_sound hrd).2
    have hw : (BitVec.ofNat 32 (0x0b200000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
        (rmN <<< 16) ||| (extendTypeNat ext <<< 13) ||| (imm3 <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x1fe00000#32) = 0x0b200000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (addSubOpBits_lt op),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero (extendTypeNat_lt ext),
        bv32_and_shift_zero himm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_addSubExt_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (addSubOpBits_lt op),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero (extendTypeNat_lt ext),
      bv32_extract_shift_zero himm_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero (extendTypeNat_lt ext),
      bv32_getLsbD_shift_zero himm_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm_lt, show ¬(imm3 > 4) by omega, ↓reduceIte,
      regWidth_ofBool_toBool, addSubOp_ofBits_eq, extendType_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
  | addSubCarry width op rd rn rm =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    simp only [hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hw : (BitVec.ofNat 32 (0x1a000000 ||| (sfBit width <<< 31) ||| (addSubOpBits op <<< 29) |||
        (rmN <<< 16) ||| (rnN <<< 5) ||| rdN) &&& 0x1fe0fc00#32) = 0x1a000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (addSubOpBits_lt op),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_addSubCarry_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (addSubOpBits_lt op),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (addSubOpBits_lt op),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, addSubOp_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
  | condCompareReg width isSub rn rm nzcv cond =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrn, hrm] at h | some rmN =>
    simp only [hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hw : (BitVec.ofNat 32 (0x3a400000 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
        (rmN <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val) &&& 0x3fe00410#32) = 0x3a400000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (boolNat_lt isSub),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero (condCodeNat_lt cond),
        bv32_and_shift_zero hrn_lt, bv32_and_zero nzcv.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_condCompare_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 nzcv.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (boolNat_lt isSub),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero (condCodeNat_lt cond),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero nzcv.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (boolNat_lt isSub),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero (condCodeNat_lt cond),
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' nzcv.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      regWidth_ofBool_toBool, condCode_ofBits_eq, hrn_eq, hrm_eq, bv_ofNat_toFin]
  | condCompareImm width isSub rn imm5 nzcv cond =>
    dsimp only [encodeFastNat] at h
    cases hrn : regZR? rn with | none => simp [hrn] at h | some rnN =>
    simp only [hrn] at h; injection h with h; subst h
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hw : (BitVec.ofNat 32 (0x3a400800 ||| (sfBit width <<< 31) ||| (boolNat isSub <<< 30) |||
        (imm5.toFin.val <<< 16) ||| (condCodeNat cond <<< 12) ||| (rnN <<< 5) ||| nzcv.toFin.val) &&& 0x3fe00410#32) = 0x3a400000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (boolNat_lt isSub),
        bv32_and_shift_zero imm5.toFin.isLt, bv32_and_shift_zero (condCodeNat_lt cond),
        bv32_and_shift_zero hrn_lt, bv32_and_zero nzcv.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_condCompare_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 nzcv.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (boolNat_lt isSub),
      bv32_extract_shift_zero imm5.toFin.isLt, bv32_extract_shift_zero (condCodeNat_lt cond),
      bv32_extract_shift_zero hrn_lt, bv32_extract_zero nzcv.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_const_true, bv32_getLsbD_sfBit_self, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (boolNat_lt isSub),
      bv32_getLsbD_shift_zero imm5.toFin.isLt, bv32_getLsbD_shift_zero (condCodeNat_lt cond),
      bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' nzcv.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, ↓reduceIte,
      regWidth_ofBool_toBool, condCode_ofBits_eq, hrn_eq, bv_ofNat_toFin]
  | condSelect width op rd rn rm cond =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    simp only [hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hw : (BitVec.ofNat 32 (0x1a800000 ||| (sfBit width <<< 31) ||| (condSelectOpBit op <<< 30) |||
        (rmN <<< 16) ||| (condCodeNat cond <<< 12) ||| (condSelectO2Bit op <<< 10) |||
        (rnN <<< 5) ||| rdN) &&& 0x3fe00800#32) = 0x1a800000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero (condSelectOpBit_lt op),
        bv32_and_shift_zero hrm_lt, bv32_and_shift_zero (condCodeNat_lt cond),
        bv32_and_shift_zero (condSelectO2Bit_lt op), bv32_and_shift_zero hrn_lt,
        bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
    rw [decode_condSelect_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
      bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero (condSelectOpBit_lt op),
      bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero (condCodeNat_lt cond),
      bv32_extract_shift_zero (condSelectO2Bit_lt op), bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
      bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
      bv32_getLsbD_shift_zero (sfBit_lt width), bv32_getLsbD_shift_zero (condSelectOpBit_lt op),
      bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero (condCodeNat_lt cond),
      bv32_getLsbD_shift_zero (condSelectO2Bit_lt op), bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
      regWidth_ofBool_toBool, condSelectOp_ofBits_eq, condCode_ofBits_eq, hrd_eq, hrn_eq, hrm_eq]
  | _ => trivial

private theorem encodeFastNat_sound_4 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .dataProc1 _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .dataProc2 _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .dataProc3 _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldp _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .stp _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldr _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .str _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | dataProc1 width op rd rn =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    simp only [hrd, hrn] at h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    have hbody : ∀ opc : Nat, opc < 2 ^ 6 →
        (match opc with
         | 0 => some (Instr.dataProc1 width .RBIT rd rn)
         | 1 => some (Instr.dataProc1 width .REV16 rd rn)
         | 2 => if width.toBool then some (Instr.dataProc1 .W64 .REV32 rd rn) else some (Instr.dataProc1 .W32 .REV rd rn)
         | 3 => if width.toBool then some (Instr.dataProc1 .W64 .REV rd rn) else none
         | 4 => some (Instr.dataProc1 width .CLZ rd rn)
         | 5 => some (Instr.dataProc1 width .CLS rd rn)
         | _ => none) = some (Instr.dataProc1 width op rd rn) →
        Arm64.decode (BitVec.ofNat 32 (0x5ac00000 ||| (sfBit width <<< 31) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN)) =
          some (Instr.dataProc1 width op rd rn) := by
      intro opc hopc hres
      have hw : (BitVec.ofNat 32 (0x5ac00000 ||| (sfBit width <<< 31) ||| (opc <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x7fff0000#32) = 0x5ac00000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero hopc,
          bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_dataProc1_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hopc,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero hopc, bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc, regWidth_ofBool_toBool, hrd_eq, hrn_eq]
      exact hres
    cases width <;> cases op <;> (try cases h) <;>
    exact hbody _ (by decide) rfl
  | dataProc2 width op rd rn rm =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    simp only [hrd, hrn, hrm] at h; injection h with h; subst h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    have hdp2 : ∀ (opc : Nat), opc < 2 ^ 4 →
        (match opc with
         | 2  => some (Instr.dataProc2 width .UDIV rd rn rm)
         | 3  => some (Instr.dataProc2 width .SDIV rd rn rm)
         | 8  => some (Instr.dataProc2 width .LSLV rd rn rm)
         | 9  => some (Instr.dataProc2 width .LSRV rd rn rm)
         | 10 => some (Instr.dataProc2 width .ASRV rd rn rm)
         | 11 => some (Instr.dataProc2 width .RORV rd rn rm)
         | _  => none) = some (Instr.dataProc2 width op rd rn rm) →
        Arm64.decode (BitVec.ofNat 32 (0x1ac00000 ||| (sfBit width <<< 31) ||| (rmN <<< 16) |||
          (opc <<< 10) ||| (rnN <<< 5) ||| rdN)) = some (Instr.dataProc2 width op rd rn rm) := by
      intro opc hopc_lt hres
      have hopc_lt6 : opc < 2 ^ 6 := by omega
      have hw : (BitVec.ofNat 32 (0x1ac00000 ||| (sfBit width <<< 31) ||| (rmN <<< 16) |||
          (opc <<< 10) ||| (rnN <<< 5) ||| rdN) &&& 0x7fe04000#32) = 0x1ac00000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero (sfBit_lt width), bv32_and_shift_zero hrm_lt,
          bv32_and_shift_zero hopc_lt, bv32_and_shift_zero hrn_lt, bv32_and_zero hrd_lt, BitVec.or_zero]; rfl
      rw [decode_dataProc2_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, bv32_extract_const_zero,
        bv32_extract_shift_zero (sfBit_lt width), bv32_extract_shift_zero hrm_lt,
        bv32_extract_shift_zero hopc_lt6, bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_const_false, bv32_getLsbD_sfBit_self,
        bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero hopc_lt6,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopc_lt6, regWidth_ofBool_toBool, hrd_eq, hrn_eq, hrm_eq]
      exact hres
    cases op <;> exact hdp2 _ (by decide) rfl
  | dataProc3 width op rd rn rm ra =>
    dsimp only [encodeFastNat] at h
    cases hrd : regZR? rd with | none => simp [hrd] at h | some rdN =>
    cases hrn : regZR? rn with | none => simp [hrd, hrn] at h | some rnN =>
    cases hrm : regZR? rm with | none => simp [hrd, hrn, hrm] at h | some rmN =>
    cases hra : regZR? ra with | none => simp [hrd, hrn, hrm, hra] at h | some raN =>
    simp only [hrd, hrn, hrm, hra] at h
    rcases regZR_sound hrd with ⟨hrd_lt, hrd_eq⟩
    rcases regZR_sound hrn with ⟨hrn_lt, hrn_eq⟩
    rcases regZR_sound hrm with ⟨hrm_lt, hrm_eq⟩
    rcases regZR_sound hra with ⟨hra_lt, hra_eq⟩
    have hstep : ∀ (base : Nat) (sfVal : Bool) (op31 : Nat) (o0Val : Bool),
        (BitVec.ofNat 32 base &&& 0x7f000000#32) = 0x1b000000#32 →
        (BitVec.ofNat 32 base).getLsbD 31 = sfVal →
        ((BitVec.ofNat 32 base).extractLsb' 21 3).toNat = op31 →
        (BitVec.ofNat 32 base).getLsbD 15 = o0Val →
        (BitVec.ofNat 32 base).extractLsb' 16 5 = 0#5 →
        (BitVec.ofNat 32 base).extractLsb' 10 5 = 0#5 →
        (BitVec.ofNat 32 base).extractLsb' 5 5 = 0#5 →
        (BitVec.ofNat 32 base).extractLsb' 0 5 = 0#5 →
        Arm64.decode (BitVec.ofNat 32 (base ||| ((rmN <<< 16) ||| (raN <<< 10) ||| (rnN <<< 5) ||| rdN))) =
          match sfVal, op31, o0Val with
          | _, 0, false    => some (.dataProc3 (RegWidth.ofBool sfVal) .MADD rd rn rm ra)
          | _, 0, true     => some (.dataProc3 (RegWidth.ofBool sfVal) .MSUB rd rn rm ra)
          | true, 1, false => some (.dataProc3 .W64 .SMADDL rd rn rm ra)
          | true, 1, true  => some (.dataProc3 .W64 .SMSUBL rd rn rm ra)
          | true, 2, false => if BitVec.ofNat 5 raN == 0b11111#5 then some (.dataProc3 .W64 .SMULH rd rn rm .xzr) else none
          | true, 5, false => some (.dataProc3 .W64 .UMADDL rd rn rm ra)
          | true, 5, true  => some (.dataProc3 .W64 .UMSUBL rd rn rm ra)
          | true, 6, false => if BitVec.ofNat 5 raN == 0b11111#5 then some (.dataProc3 .W64 .UMULH rd rn rm .xzr) else none
          | _, _, _        => none := by
      intro base sfVal op31 o0Val hbm hsf hop31 ho0 hb16 hb10 hb5 hb0
      have hw : (BitVec.ofNat 32 (base ||| ((rmN <<< 16) ||| (raN <<< 10) ||| (rnN <<< 5) ||| rdN)) &&& 0x7f000000#32) = 0x1b000000#32 := by
        simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
          bv32_and_shift_zero hrm_lt, bv32_and_shift_zero hra_lt, bv32_and_shift_zero hrn_lt,
          bv32_and_zero hrd_lt, BitVec.or_zero, hbm]
      rw [decode_dataProc3_of_mask hw]
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
        bv32_extract_shift_self, bv32_extract_self0 hrd_lt, hb16, hb10, hb5, hb0,
        bv32_extract_shift_zero hrm_lt, bv32_extract_shift_zero hra_lt,
        bv32_extract_shift_zero hrn_lt, bv32_extract_zero hrd_lt,
        bv32_getLsbD_shift_zero hrm_lt, bv32_getLsbD_shift_zero hra_lt,
        bv32_getLsbD_shift_zero hrn_lt, bv32_getLsbD_zero' hrd_lt,
        BitVec.or_zero, BitVec.zero_or, Bool.or_false, hsf, hop31, ho0, hrd_eq, hrn_eq, hrm_eq, hra_eq]
    cases width <;> cases op <;> (try cases h)
    · exact hstep _ false 0 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ false 0 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  0 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  0 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  1 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  1 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  5 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep _ true  5 true  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [] at h
      cases h31 : Nat.beq raN 31 with | false => simp [h31] at h | true =>
      simp only [h31] at h; injection h with h; subst h
      have h31' : raN = 31 := Nat.eq_of_beq_eq_true h31; subst h31'
      have hra_xzr : ra = .xzr := by rw [← hra_eq]; rfl
      subst hra_xzr
      exact hstep _ true 2 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [] at h
      cases h31 : Nat.beq raN 31 with | false => simp [h31] at h | true =>
      simp only [h31] at h; injection h with h; subst h
      have h31' : raN = 31 := Nat.eq_of_beq_eq_true h31; subst h31'
      have hra_xzr : ra = .xzr := by rw [← hra_eq]; rfl
      subst hra_xzr
      exact hstep _ true 6 false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | ldp width signed rt1 rt2 addr =>
    dsimp only [encodeFastNat] at h
    cases ht1 : regZR? rt1 with | none => simp [ht1] at h | some t1 =>
    cases ht2 : regZR? rt2 with | none => simp [ht1, ht2] at h | some t2 =>
    simp only [ht1, ht2] at h
    cases hne : Nat.beq t1 t2 with | true => simp [hne] at h | false =>
    simp only [hne] at h
    rcases regZR_sound ht1 with ⟨ht1_lt, ht1_eq⟩
    rcases regZR_sound ht2 with ⟨ht2_lt, ht2_eq⟩
    have hgo : ∀ opc scale, (opc = 0 ∨ opc = 1 ∨ opc = 2) → scale = (if opc == 2 then 3 else 2) →
        (match opc, (1 == 1) with
         | 0, true  => some (Instr.ldp .W32 false rt1 rt2 addr)
         | 0, false => some (Instr.stp .W32 rt1 rt2 addr)
         | 1, true  => some (Instr.ldp .W64 true  rt1 rt2 addr)
         | 2, true  => some (Instr.ldp .W64 false rt1 rt2 addr)
         | 2, false => some (Instr.stp .W64 rt1 rt2 addr)
         | _, _     => none) = some (Instr.ldp width signed rt1 rt2 addr) →
        (match addr with
         | .PostIndex base _ | .PreIndex base _ =>
             match regSP? base with
             | some rn =>
                 match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                 | true => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
                 | false => none
             | none => none
         | .Offset _ _ => encodePairAddr 0x28000000 opc 1 scale t1 t2 addr
         | _ => none) = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.ldp width signed rt1 rt2 addr) := by
      intro opc scale hopc hsc hres he
      have hfit7 : 7 + scale ≤ 40 := by rcases hopc with rfl | rfl | rfl <;> rw [hsc] <;> decide
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inr rfl) hsc (Or.inr (Or.inl rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) (Or.inr hne) rfl hres
      | PostIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inr rfl) hsc (Or.inl rfl)
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inr hne) rfl hres
      | PreIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inr rfl) hsc (Or.inr (Or.inr rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inr hne) rfl hres
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases width <;> cases signed
    · exact hgo 0 2 (Or.inl rfl) rfl rfl h
    · cases h
    · exact hgo 2 3 (Or.inr (Or.inr rfl)) rfl rfl h
    · exact hgo 1 2 (Or.inr (Or.inl rfl)) rfl rfl h
  | stp width rt1 rt2 addr =>
    dsimp only [encodeFastNat] at h
    cases ht1 : regZR? rt1 with | none => simp [ht1] at h | some t1 =>
    cases ht2 : regZR? rt2 with | none => simp [ht1, ht2] at h | some t2 =>
    simp only [ht1, ht2] at h
    rcases regZR_sound ht1 with ⟨ht1_lt, ht1_eq⟩
    rcases regZR_sound ht2 with ⟨ht2_lt, ht2_eq⟩
    have hgo : ∀ opc scale, (opc = 0 ∨ opc = 1 ∨ opc = 2) → scale = (if opc == 2 then 3 else 2) →
        (match opc, (0 == 1) with
         | 0, true  => some (Instr.ldp .W32 false rt1 rt2 addr)
         | 0, false => some (Instr.stp .W32 rt1 rt2 addr)
         | 1, true  => some (Instr.ldp .W64 true  rt1 rt2 addr)
         | 2, true  => some (Instr.ldp .W64 false rt1 rt2 addr)
         | 2, false => some (Instr.stp .W64 rt1 rt2 addr)
         | _, _     => none) = some (Instr.stp width rt1 rt2 addr) →
        (match addr with
         | .PostIndex base _ | .PreIndex base _ =>
             match regSP? base with
             | some rn =>
                 match Nat.beq rn 31 || (!Nat.beq t1 rn && !Nat.beq t2 rn) with
                 | true => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
                 | false => none
             | none => none
         | .Offset _ _ => encodePairAddr 0x28000000 opc 0 scale t1 t2 addr
         | _ => none) = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.stp width rt1 rt2 addr) := by
      intro opc scale hopc hsc hres he
      have hfit7 : 7 + scale ≤ 40 := by rcases hopc with rfl | rfl | rfl <;> rw [hsc] <;> decide
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inl rfl) hsc (Or.inr (Or.inl rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) (Or.inl rfl) rfl hres
      | PostIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inl rfl) hsc (Or.inl rfl)
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inl rfl) rfl hres
      | PreIndex base off =>
        dsimp only [] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        simp only [hrn] at he
        cases hwb : (Nat.beq rnN 31 || (!Nat.beq t1 rnN && !Nat.beq t2 rnN)) with | false => simp [hwb] at he | true =>
        simp only [hwb, encodePairAddr, hrn] at he
        cases himm : signedImm? 7 scale off with | none => simp [himm] at he | some imm7 =>
        simp only [himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) hfit7 himm with ⟨himm_lt, himm_eq⟩
        exact encodePairGpr_sound hopc (Or.inl rfl) hsc (Or.inr (Or.inr rfl))
          ht1_lt ht1_eq ht2_lt ht2_eq hrn_lt hrn_eq himm_lt himm_eq (Or.inr hwb) (Or.inl rfl) rfl hres
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases width
    · exact hgo 0 2 (Or.inl rfl) rfl rfl h
    · exact hgo 2 3 (Or.inr (Or.inr rfl)) rfl rfl h
  | ldr width memWidth signed rt addr =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    cases width <;> cases memWidth <;> cases signed <;> (try cases h) <;>
    exact encodeLoadStoreAddr_sound (by decide) (by decide) (by decide) hrt_lt hrt_eq rfl h
  | str memWidth rt addr =>
    dsimp only [encodeFastNat] at h
    cases hrt : regZR? rt with | none => simp [hrt] at h | some rtN =>
    simp only [hrt] at h
    rcases regZR_sound hrt with ⟨hrt_lt, hrt_eq⟩
    cases memWidth <;> (dsimp only [] at h; exact encodeLoadStoreAddr_sound (by decide) (by decide) (by decide) hrt_lt hrt_eq rfl h)
  | _ => trivial

private theorem encodeFastNat_sound_5 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .ldpSimd _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .stpSimd _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .ldrSimd _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .strSimd _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .fmovGprVec _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdImmShift _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdInsDup _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [encodeFastNat] at h
    cases hne : Nat.beq vt1.toFin.val vt2.toFin.val with | true => rw [hne] at h; cases h | false =>
    rw [hne] at h
    have hgo : ∀ opc scale,
        ((opc = 0 ∧ sz = .S32 ∧ scale = 2) ∨ (opc = 1 ∧ sz = .D64 ∧ scale = 3) ∨ (opc = 2 ∧ sz = .Q128 ∧ scale = 4)) →
        encodePairAddr 0x2c000000 opc 1 scale vt1.toFin.val vt2.toFin.val addr = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.ldpSimd sz vt1 vt2 addr) := by
      intro opc scale hopc he
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inr rfl) (Or.inr (Or.inl rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inr hne) rfl
      | PostIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inr rfl) (Or.inl rfl) hrn_lt hrn_eq himm_lt himm_eq (Or.inr hne) rfl
      | PreIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inr rfl) (Or.inr (Or.inr rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inr hne) rfl
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases sz with
    | B8 | H16 => cases h
    | S32  => exact hgo 0 2 (Or.inl ⟨rfl, rfl, rfl⟩) h
    | D64  => exact hgo 1 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
    | Q128 => exact hgo 2 4 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [encodeFastNat] at h
    have hgo : ∀ opc scale,
        ((opc = 0 ∧ sz = .S32 ∧ scale = 2) ∨ (opc = 1 ∧ sz = .D64 ∧ scale = 3) ∨ (opc = 2 ∧ sz = .Q128 ∧ scale = 4)) →
        encodePairAddr 0x2c000000 opc 0 scale vt1.toFin.val vt2.toFin.val addr = some n →
        Arm64.decode (BitVec.ofNat 32 n) = some (.stpSimd sz vt1 vt2 addr) := by
      intro opc scale hopc he
      cases addr with
      | Offset base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inl rfl) (Or.inr (Or.inl rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) rfl
      | PostIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inl rfl) (Or.inl rfl) hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) rfl
      | PreIndex base off =>
        dsimp only [encodePairAddr] at he
        cases hrn : regSP? base with | none => simp [hrn] at he | some rnN =>
        cases himm : signedImm? 7 scale off with | none => simp [hrn, himm] at he | some imm7 =>
        simp only [hrn, himm] at he; injection he with hn; subst hn
        rcases regSP_sound hrn with ⟨hrn_lt, hrn_eq⟩
        rcases signedImm_sound (by omega) (by rcases hopc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) himm with ⟨himm_lt, himm_eq⟩
        exact encodePairSimd_sound hopc (Or.inl rfl) (Or.inr (Or.inr rfl)) hrn_lt hrn_eq himm_lt himm_eq (Or.inl rfl) rfl
      | UnscaledOffset _ _ | RegOffset _ _ _ _ => cases he
    cases sz with
    | B8 | H16 => cases h
    | S32  => exact hgo 0 2 (Or.inl ⟨rfl, rfl, rfl⟩) h
    | D64  => exact hgo 1 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
    | Q128 => exact hgo 2 4 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
  | ldrSimd sz vt addr =>
    dsimp only [encodeFastNat] at h
    cases sz <;> exact encodeSimdLoadStoreAddr_sound (by decide) (by decide) (by decide) rfl h
  | strSimd sz vt addr =>
    dsimp only [encodeFastNat] at h
    cases sz <;> exact encodeSimdLoadStoreAddr_sound (by decide) (by decide) (by decide) rfl h
  | fmovGprVec sfBit ftype rmode opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x1e200000 ||| (boolNat sfBit <<< 31) ||| (ftype.toFin.val <<< 22) |||
        (rmode.toFin.val <<< 19) ||| (opcode.toFin.val <<< 16) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x7f20fc00#32) = 0x1e200000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt sfBit), bv32_and_shift_zero ftype.toFin.isLt,
        bv32_and_shift_zero rmode.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_fmovGprVec_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt sfBit), bv32_extract_shift_zero ftype.toFin.isLt,
      bv32_extract_shift_zero rmode.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero ftype.toFin.isLt, bv32_getLsbD_shift_zero rmode.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdImmShift q op immh immb opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0f000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
        (immh.toFin.val <<< 19) ||| (immb.toFin.val <<< 16) ||| (opcode.toFin.val <<< 11) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f800400#32) = 0x0f000400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt op),
        bv32_and_shift_zero immh.toFin.isLt, bv32_and_shift_zero immb.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdImmShift_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt op),
      bv32_extract_shift_zero immh.toFin.isLt, bv32_extract_shift_zero immb.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt op),
      bv32_getLsbD_shift_zero immh.toFin.isLt, bv32_getLsbD_shift_zero immb.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdInsDup q op imm5 imm4 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e000400 ||| (boolNat q <<< 30) ||| (boolNat op <<< 29) |||
        (imm5.toFin.val <<< 16) ||| (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9fe08400#32) = 0x0e000400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt op),
        bv32_and_shift_zero imm5.toFin.isLt, bv32_and_shift_zero imm4.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdInsDup_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt op),
      bv32_extract_shift_zero imm5.toFin.isLt, bv32_extract_shift_zero imm4.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt op),
      bv32_getLsbD_shift_zero imm5.toFin.isLt, bv32_getLsbD_shift_zero imm4.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | _ => trivial

private theorem encodeFastNat_sound_6 {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    match inst with
    | .simdThreeSame _ _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdTwoRegMisc _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdPermute _ _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | .simdExt _ _ _ _ _ => Arm64.decode (BitVec.ofNat 32 n) = some inst
    | _ => True := by
  cases inst with
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e200400 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 11) |||
        (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f200400#32) = 0x0e200400#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt u),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero opcode.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdThreeSame_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt u),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero opcode.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt u),
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdTwoRegMisc q u size opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e200800 ||| (boolNat q <<< 30) ||| (boolNat u <<< 29) |||
        (size.toFin.val <<< 22) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0x9f3e0c00#32) = 0x0e200800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero (boolNat_lt u),
        bv32_and_shift_zero size.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdTwoRegMisc_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero (boolNat_lt u),
      bv32_extract_shift_zero size.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero (boolNat_lt q), bv32_getLsbD_shift_zero (boolNat_lt u),
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero opcode.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdPermute q size rm opcode rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x0e000800 ||| (boolNat q <<< 30) ||| (size.toFin.val <<< 22) |||
        (rm.toFin.val <<< 16) ||| (opcode.toFin.val <<< 12) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbf208c00#32) = 0x0e000800#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero size.toFin.isLt,
        bv32_and_shift_zero rm.toFin.isLt, bv32_and_shift_zero opcode.toFin.isLt,
        bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdPermute_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero size.toFin.isLt,
      bv32_extract_shift_zero rm.toFin.isLt, bv32_extract_shift_zero opcode.toFin.isLt,
      bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero size.toFin.isLt, bv32_getLsbD_shift_zero rm.toFin.isLt,
      bv32_getLsbD_shift_zero opcode.toFin.isLt, bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | simdExt q rm imm4 rn rd =>
    dsimp only [encodeFastNat] at h; injection h with h; subst h
    have hw : (BitVec.ofNat 32 (0x2e000000 ||| (boolNat q <<< 30) ||| (rm.toFin.val <<< 16) |||
        (imm4.toFin.val <<< 11) ||| (rn.toFin.val <<< 5) ||| rd.toFin.val) &&& 0xbfe08400#32) = 0x2e000000#32 := by
      simp (discharger := decide) only [bv32_ofNat_lor, BitVec.and_or_distrib_right,
        bv32_and_shift_zero (boolNat_lt q), bv32_and_shift_zero rm.toFin.isLt,
        bv32_and_shift_zero imm4.toFin.isLt, bv32_and_shift_zero rn.toFin.isLt, bv32_and_zero rd.toFin.isLt, BitVec.or_zero]; rfl
    rw [decode_simdExt_of_mask hw]
    simp (discharger := decide) only [bv32_ofNat_lor, BitVec.extractLsb'_or, BitVec.getLsbD_or,
      bv32_extract_shift_self, bv32_extract_self0 rd.toFin.isLt, bv32_extract_const_zero,
      bv32_extract_shift_zero (boolNat_lt q), bv32_extract_shift_zero rm.toFin.isLt,
      bv32_extract_shift_zero imm4.toFin.isLt, bv32_extract_shift_zero rn.toFin.isLt, bv32_extract_zero rd.toFin.isLt,
      bv32_getLsbD_const_false, bv32_getLsbD_boolNat_self,
      bv32_getLsbD_shift_zero rm.toFin.isLt, bv32_getLsbD_shift_zero imm4.toFin.isLt,
      bv32_getLsbD_shift_zero rn.toFin.isLt, bv32_getLsbD_zero' rd.toFin.isLt,
      BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, bv_ofNat_toFin]
  | _ => trivial

private theorem encodeFastNat_sound {inst : Instr} {n : Nat} (h : encodeFastNat inst = some n) :
    Arm64.decode (BitVec.ofNat 32 n) = some inst := by
  cases inst with
  | nop => exact encodeFastNat_sound_1 h
  | adr _ _ _ => exact encodeFastNat_sound_1 h
  | addSubImm _ _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | moveWide _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | bitfield _ _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | extr _ _ _ _ _ => exact encodeFastNat_sound_1 h
  | b _ => exact encodeFastNat_sound_1 h
  | bl _ => exact encodeFastNat_sound_2 h
  | cbz _ _ _ _ => exact encodeFastNat_sound_2 h
  | tbz _ _ _ _ _ => exact encodeFastNat_sound_2 h
  | bCond _ _ => exact encodeFastNat_sound_2 h
  | br _ => exact encodeFastNat_sound_2 h
  | blr _ => exact encodeFastNat_sound_2 h
  | ret _ => exact encodeFastNat_sound_2 h
  | logicalShift _ _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | addSubShift _ _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | addSubExt _ _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | addSubCarry _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | condCompareReg _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | condCompareImm _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | condSelect _ _ _ _ _ _ => exact encodeFastNat_sound_3 h
  | dataProc1 _ _ _ _ => exact encodeFastNat_sound_4 h
  | dataProc2 _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | dataProc3 _ _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | ldp _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | stp _ _ _ _ => exact encodeFastNat_sound_4 h
  | ldr _ _ _ _ _ => exact encodeFastNat_sound_4 h
  | str _ _ _ => exact encodeFastNat_sound_4 h
  | ldpSimd _ _ _ _ => exact encodeFastNat_sound_5 h
  | stpSimd _ _ _ _ => exact encodeFastNat_sound_5 h
  | ldrSimd _ _ _ => exact encodeFastNat_sound_5 h
  | strSimd _ _ _ => exact encodeFastNat_sound_5 h
  | fmovGprVec _ _ _ _ _ _ => exact encodeFastNat_sound_5 h
  | simdImmShift _ _ _ _ _ _ _ => exact encodeFastNat_sound_5 h
  | simdInsDup _ _ _ _ _ _ => exact encodeFastNat_sound_5 h
  | simdThreeSame _ _ _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | simdTwoRegMisc _ _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | simdPermute _ _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | simdExt _ _ _ _ _ => exact encodeFastNat_sound_6 h
  | _ => cases h

private theorem checkDecodeBytes4Fast_eq (b0 b1 b2 b3 : BitVec 8) (inst : Instr) :
    checkDecodeBytes4Fast b0 b1 b2 b3 inst =
      (Arm64.decode (word32Of4Bytes b0 b1 b2 b3) == some inst) := by
  unfold checkDecodeBytes4Fast; dsimp only []
  split
  · rename_i width op rd rn mask
    cases h : checkLogicalImmFast (word32NatOf4Bytes b0 b1 b2 b3) width op rd rn mask with
    | false => rfl
    | true => rw [word32Of4Bytes_eq_ofNat, checkLogicalImmFast_sound h, beq_self_eq_true]
  · cases henc : encodeFastNat inst with
    | none => rfl
    | some expected =>
        dsimp only []
        cases heq : Nat.beq (word32NatOf4Bytes b0 b1 b2 b3) expected with
        | false => rfl
        | true =>
            have hw := Nat.eq_of_beq_eq_true heq
            rw [word32Of4Bytes_eq_ofNat, hw, encodeFastNat_sound henc, beq_self_eq_true]

end FastDecode

@[expose] def effectiveCallTargetFast (target : TargetRef) (addend : Int) : TargetRef :=
  match target with
  | .atom id secOff =>
      match addend with
      | .ofNat n => .atom id (secOff + n)
      | .negSucc _ => .atom id secOff
  | .sym name weak => .sym name weak

@[expose] def validCallAddendFast (target : TargetRef) (addend : Int) : Bool :=
  match target, addend with
  | .atom _ _, .ofNat _ => true
  | .sym _ _, .ofNat 0 => true
  | _, _ => false

private theorem effectiveCallTargetFast_eq (target : TargetRef) (addend : Int) :
    effectiveCallTargetFast target addend = effectiveCallTarget target addend := by
  cases target with
  | sym _ _ => rfl
  | atom id secOff =>
      cases addend with
      | ofNat n => simp [effectiveCallTargetFast, effectiveCallTarget]
      | negSucc n =>
          have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
          simp [effectiveCallTargetFast, effectiveCallTarget, hneg]

private theorem validCallAddendFast_eq (target : TargetRef) (addend : Int) :
    validCallAddendFast target addend = validCallAddend target addend := by
  cases target with
  | atom _ _ =>
      cases addend with
      | ofNat _ => simp [validCallAddendFast, validCallAddend]
      | negSucc n =>
          have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
          simp [validCallAddendFast, validCallAddend, hneg]
  | sym _ _ =>
      cases addend with
      | ofNat n =>
          cases n with
          | zero => rfl
          | succ k =>
              have hne : Int.ofNat (k + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k)
              have hb : (Int.ofNat (k + 1) == 0) = false := beq_false_of_ne hne
              change false = (Int.ofNat (k + 1) == 0)
              exact hb.symm
      | negSucc n =>
          have hne : Int.negSucc n ≠ 0 := by intro h; cases h
          have hb : (Int.negSucc n == 0) = false := beq_false_of_ne hne
          change false = (Int.negSucc n == 0)
          exact hb.symm

private theorem word32Of4Bytes_getLsbD (b0 b1 b2 b3 : BitVec 8) (i : Nat) :
    (word32Of4Bytes b0 b1 b2 b3).getLsbD i =
      if i < 8 then b0.getLsbD i
      else if i < 16 then b1.getLsbD (i - 8)
      else if i < 24 then b2.getLsbD (i - 16)
      else b3.getLsbD (i - 24) := by
  unfold word32Of4Bytes
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have : i - 8 < 8 := by omega
      simp [h8, h16, this]
    · by_cases h24 : i < 24
      · have h1 : ¬(i - 8 < 8) := by omega
        have h2 : i - 16 < 8 := by omega
        have h3 : i - 8 - 8 = i - 16 := by omega
        simp [h8, h16, h24, h1, h3, h2]
      · have h1 : ¬(i - 8 < 8) := by omega
        have h2 : ¬(i - 8 - 8 < 8) := by omega
        have h3 : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h8, h16, h24, h1, h2, h3]

private theorem word32_mask_hi8_eq (b0 b1 b2 b3 : BitVec 8) (m p : BitVec 8) :
    ((word32Of4Bytes b0 b1 b2 b3 &&& (m ++ 0#24)) == (p ++ 0#24)) =
      Nat.beq (Nat.land b3.toNat m.toNat) p.toNat := by
  have heq : ((word32Of4Bytes b0 b1 b2 b3 &&& (m ++ 0#24)) = (p ++ 0#24)) ↔
      (b3 &&& m = p) := by
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 32 => v.getLsbD (i + 24)) h
      simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, BitVec.getLsbD_append,
        show ¬(i + 24 < 8) by omega, show ¬(i + 24 < 16) by omega, show ¬(i + 24 < 24) by omega,
        ↓reduceIte, Nat.add_sub_cancel] at h'
      simpa [BitVec.getLsbD_and] using h'
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, BitVec.getLsbD_append]
      by_cases h24 : i < 24
      · simp [h24]
      · have h8 : ¬(i < 8) := by omega
        have h16 : ¬(i < 16) := by omega
        have hb := congrArg (fun v : BitVec 8 => v.getLsbD (i - 24)) h
        simp only [BitVec.getLsbD_and] at hb
        simp [h8, h16, h24, hb]
  cases h : Nat.beq (Nat.land b3.toNat m.toNat) p.toNat with
  | true =>
      have hv : b3 &&& m = p := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_and]; exact Nat.eq_of_beq_eq_true h)
      simp [heq.mpr hv]
  | false =>
      have hne : (word32Of4Bytes b0 b1 b2 b3 &&& (m ++ 0#24)) ≠ (p ++ 0#24) := by
        intro hw
        have hv := heq.mp hw
        have := congrArg BitVec.toNat hv
        rw [BitVec.toNat_and] at this
        exact Nat.ne_of_beq_eq_false h this
      exact beq_false_of_ne hne

private theorem call26_mask_bytes (b0 b1 b2 b3 : BitVec 8) :
    Nat.beq (Nat.land b3.toNat 0xfc) 0x94 =
      ((word32Of4Bytes b0 b1 b2 b3 &&& 0xfc000000#32) == 0x94000000#32) :=
  (word32_mask_hi8_eq b0 b1 b2 b3 0xfc#8 0x94#8).symm

private theorem jump26_mask_bytes (b0 b1 b2 b3 : BitVec 8) :
    Nat.beq (Nat.land b3.toNat 0xfc) 0x14 =
      ((word32Of4Bytes b0 b1 b2 b3 &&& 0xfc000000#32) == 0x14000000#32) :=
  (word32_mask_hi8_eq b0 b1 b2 b3 0xfc#8 0x14#8).symm

private theorem adrp_mask_bytes (b0 b1 b2 b3 : BitVec 8) :
    Nat.beq (Nat.land b3.toNat 0x9f) 0x90 =
      isAdrpWord (word32Of4Bytes b0 b1 b2 b3) :=
  (word32_mask_hi8_eq b0 b1 b2 b3 0x9f#8 0x90#8).symm

private theorem word32_mask_hi16_eq (b4 b5 b6 b7 : BitVec 8) (m6 p6 p7 : BitVec 8) :
    ((word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) == (p7 ++ p6 ++ 0#16)) =
      (Nat.beq b7.toNat p7.toNat && Nat.beq (Nat.land b6.toNat m6.toNat) p6.toNat) := by
  have hhi : ∀ (hi lo : BitVec 8) (k : Nat),
      (hi ++ lo ++ 0#16).getLsbD k =
        if k < 16 then false else if k < 24 then lo.getLsbD (k - 16) else hi.getLsbD (k - 24) := by
    intro hi lo k
    simp only [BitVec.getLsbD_append]
    by_cases h16 : k < 16
    · simp [h16]
    · by_cases h24 : k < 24
      · have h1 : k - 16 < 8 := by omega
        simp [h16, h24, h1]
      · have h1 : ¬(k - 16 < 8) := by omega
        have h2 : k - 16 - 8 = k - 24 := by omega
        simp [h16, h24, h1, h2]
  have heq : ((word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) = (p7 ++ p6 ++ 0#16)) ↔
      (b7 = p7 ∧ b6 &&& m6 = p6) := by
    constructor
    · intro h
      refine ⟨BitVec.eq_of_getLsbD_eq (fun i hi => ?_), BitVec.eq_of_getLsbD_eq (fun i hi => ?_)⟩
      · have h' := congrArg (fun v : BitVec 32 => v.getLsbD (i + 24)) h
        have hff : (0xff#8).getLsbD i = true := by
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
          | _ + 8 => omega
        simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, hhi,
          show ¬(i + 24 < 8) by omega, show ¬(i + 24 < 16) by omega, show ¬(i + 24 < 24) by omega,
          ↓reduceIte, Nat.add_sub_cancel, hff, Bool.and_true] at h'
        exact h'
      · have h' := congrArg (fun v : BitVec 32 => v.getLsbD (i + 16)) h
        simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, hhi,
          show ¬(i + 16 < 8) by omega, show ¬(i + 16 < 16) by omega, show i + 16 < 24 by omega,
          ↓reduceIte, Nat.add_sub_cancel] at h'
        simpa [BitVec.getLsbD_and] using h'
    · rintro ⟨h7, h6⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, hhi]
      by_cases h16 : i < 16
      · simp [h16]
      · by_cases h24 : i < 24
        · have h8 : ¬(i < 8) := by omega
          have hb6 := congrArg (fun v : BitVec 8 => v.getLsbD (i - 16)) h6
          simp only [BitVec.getLsbD_and] at hb6
          simp [h8, h16, h24, hb6]
        · have h8 : ¬(i < 8) := by omega
          have hi24 : i - 24 < 8 := by omega
          have hff : (0xff#8).getLsbD (i - 24) = true := by
            generalize i - 24 = k at hi24
            match k with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
            | _ + 8 => omega
          have hb7 := congrArg (fun v : BitVec 8 => v.getLsbD (i - 24)) h7
          simp [h8, h16, h24, hff, hb7]
  cases h7 : Nat.beq b7.toNat p7.toNat with
  | false =>
      have hne : (word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) ≠ (p7 ++ p6 ++ 0#16) := by
        intro hw; exact Nat.ne_of_beq_eq_false h7 (congrArg BitVec.toNat (heq.mp hw).1)
      simp [beq_false_of_ne hne]
  | true =>
      cases h6 : Nat.beq (Nat.land b6.toNat m6.toNat) p6.toNat with
      | false =>
          have hne : (word32Of4Bytes b4 b5 b6 b7 &&& (0xff#8 ++ m6 ++ 0#16)) ≠ (p7 ++ p6 ++ 0#16) := by
            intro hw
            have hv := congrArg BitVec.toNat (heq.mp hw).2
            rw [BitVec.toNat_and] at hv
            exact Nat.ne_of_beq_eq_false h6 hv
          simp [beq_false_of_ne hne]
      | true =>
          have hv7 : b7 = p7 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h7)
          have hv6 : b6 &&& m6 = p6 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and]; exact Nat.eq_of_beq_eq_true h6)
          simp [heq.mpr ⟨hv7, hv6⟩]

private theorem addImm64_mask_bytes (b4 b5 b6 b7 : BitVec 8) :
    (Nat.beq b7.toNat 0x91 && Nat.beq (Nat.land b6.toNat 0xc0) 0) =
      isAddImm64Word (word32Of4Bytes b4 b5 b6 b7) :=
  (word32_mask_hi16_eq b4 b5 b6 b7 0xc0#8 0x00#8 0x91#8).symm

private theorem ldr64Unsigned_mask_bytes (b4 b5 b6 b7 : BitVec 8) :
    (Nat.beq b7.toNat 0xf9 && Nat.beq (Nat.land b6.toNat 0xc0) 0x40) =
      Arm64.Obj.isLdr64UnsignedWord (word32Of4Bytes b4 b5 b6 b7) :=
  (word32_mask_hi16_eq b4 b5 b6 b7 0xc0#8 0x40#8 0xf9#8).symm

private theorem word32_rd_toNat (b0 b1 b2 b3 : BitVec 8) :
    (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat = Nat.land b0.toNat 0x1f := by
  have heq : (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) = BitVec.ofNat 32 (Nat.land b0.toNat 0x1f) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, word32Of4Bytes_getLsbD, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    have htest : (b0.toNat.land 0x1f).testBit i = (b0.toNat.testBit i && (0x1f : Nat).testBit i) :=
      Nat.testBit_and b0.toNat 0x1f i
    rw [htest]
    by_cases h5 : i < 5
    · have h8 : i < 8 := by omega
      simp [h8, BitVec.getLsbD]
    · have ht : (0x1f : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
        have : 32 ≤ 2 ^ i := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      simp [ht]
  rw [heq, BitVec.toNat_ofNat]
  have hlt : b0.toNat &&& 0x1f < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact Nat.mod_eq_of_lt hlt

private theorem word32_rn_toNat (b4 b5 b6 b7 : BitVec 8) :
    ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32).toNat =
      Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3) := by
  have heq : ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32) =
      BitVec.ofNat 32 (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, word32Of4Bytes_getLsbD,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    change ((if 5 + i < 8 then b4.getLsbD (5 + i) else if 5 + i < 16 then b5.getLsbD (5 + i - 8) else _) &&
      (0x1f : Nat).testBit i) = ((b4.toNat >>> 5) ||| ((b5.toNat &&& 3) <<< 3)).testBit i
    have h4 := b4.isLt
    by_cases h3 : i < 3
    · have h5i : 5 + i < 8 := by omega
      have h1f : (0x1f : Nat).testBit i = true := by
        match i with | 0 | 1 | 2 => decide | _ + 3 => omega
      have hsh : ¬(3 ≤ i) := by omega
      simp [h5i, h1f, hsh, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        BitVec.getLsbD]
    · by_cases h5 : i < 5
      · have h5i8 : ¬(5 + i < 8) := by omega
        have h5i16 : 5 + i < 16 := by omega
        have h1f : (0x1f : Nat).testBit i = true := by
          match i with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => omega
        have hb4zero : (b4.toNat >>> 5).testBit i = false := by
          rw [Nat.testBit_shiftRight]
          exact Nat.testBit_lt_two_pow (by
            have : 256 ≤ 2 ^ (5 + i) := Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
            omega)
        have h3le : 3 ≤ i := by omega
        have h3t : (3 : Nat).testBit (i - 3) = true := by
          match i with | 3 | 4 => decide | 0 | 1 | 2 | _ + 5 => omega
        have hidx : 5 + i - 8 = i - 3 := by omega
        simp [h5i8, h5i16, h1f, hb4zero, h3le, h3t, hidx, Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.testBit_and, BitVec.getLsbD]
      · have h1f : (0x1f : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
          have : 32 ≤ 2 ^ i := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
          omega)
        have hb4zero : (b4.toNat >>> 5).testBit i = false := by
          rw [Nat.testBit_shiftRight]
          exact Nat.testBit_lt_two_pow (by
            have : 256 ≤ 2 ^ (5 + i) := Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
            omega)
        have h3zero : (3 : Nat).testBit (i - 3) = false := Nat.testBit_lt_two_pow (by
          have : 4 ≤ 2 ^ (i - 3) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
          omega)
        simp [h1f, hb4zero, h3zero, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
  rw [heq, BitVec.toNat_ofNat]
  have hlt1 : b4.toNat >>> 5 < 32 := by have := b4.isLt; simp [Nat.shiftRight_eq_div_pow]; omega
  have hlt2 : (b5.toNat &&& 3) <<< 3 < 32 := by
    have : b5.toNat &&& 3 ≤ 3 := Nat.and_le_right
    simp [Nat.shiftLeft_eq]; omega
  have hlt : (b4.toNat >>> 5) ||| ((b5.toNat &&& 3) <<< 3) < 2 ^ 32 := by
    have : (b4.toNat >>> 5) ||| ((b5.toNat &&& 3) <<< 3) < 2 ^ 5 :=
      Nat.or_lt_two_pow (by omega) (by omega)
    omega
  exact Nat.mod_eq_of_lt hlt

/-- Byte-level fast checker for `.adrpAdd` (no `word32Of4Bytes`, no `BitVec` ops, no `DecidableEq RelocKind`). -/
@[expose] def checkAdrpAddBytes8Fast (rs : List RelocSite) (off : Nat)
    (b0 _b1 _b2 b3 b4 b5 b6 b7 : BitVec 8) (target : TargetRef) (addend : Int) (rd : Reg) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match peekRelocAt off rs with
      | (r1?, rs1) =>
          match advanceRelocs (off + 4) rs1 with
          | [] => (false, [])
          | r2 :: rest2 =>
              match r1? with
              | none => (false, r2 :: rest2)
              | some r1 =>
                  match Nat.beq r2.offset (off + 4), r1.kind, r2.kind with
                  | true, .adrpHi21, .addLo12 =>
                      let rdNat := Nat.land b0.toNat 0x1f
                      let ok :=
                        match rd with
                        | .gpr r =>
                            Nat.blt rdNat 31 &&
                            Nat.beq r.toNat rdNat &&
                            Nat.beq (Nat.land b3.toNat 0x9f) 0x90 &&
                            Nat.beq b7.toNat 0x91 &&
                            Nat.beq (Nat.land b6.toNat 0xc0) 0 &&
                            Nat.beq rdNat (Nat.land b4.toNat 0x1f) &&
                            Nat.beq rdNat (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) &&
                            fastIntBeq r1.addend addend &&
                            fastIntBeq r2.addend addend &&
                            fastTargetRefBeq r1.target target &&
                            fastTargetRefBeq r2.target target
                        | _ => false
                      (ok, r2 :: rest2)
                  | _, _, _ => (false, r2 :: rest2)

/-- Byte-level fast checker for `.gotPair` (no `word32Of4Bytes`, no `BitVec` ops, no `DecidableEq RelocKind`). -/
@[expose] def checkGotPairBytes8Fast (rs : List RelocSite) (off : Nat)
    (b0 _b1 _b2 b3 b4 b5 b6 b7 : BitVec 8) (target : TargetRef) (rd : Reg) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match peekRelocAt off rs with
      | (r1?, rs1) =>
          match advanceRelocs (off + 4) rs1 with
          | [] => (false, [])
          | r2 :: rest2 =>
              match r1? with
              | none => (false, r2 :: rest2)
              | some r1 =>
                  match Nat.beq r2.offset (off + 4), r1.kind, r2.kind with
                  | true, .adrGotPage, .ld64GotLo12Nc =>
                      let rdNat := Nat.land b0.toNat 0x1f
                      let ok :=
                        match rd with
                        | .gpr r =>
                            Nat.blt rdNat 31 &&
                            Nat.beq r.toNat rdNat &&
                            Nat.beq (Nat.land b3.toNat 0x9f) 0x90 &&
                            Nat.beq b7.toNat 0xf9 &&
                            Nat.beq (Nat.land b6.toNat 0xc0) 0x40 &&
                            Nat.beq rdNat (Nat.land b4.toNat 0x1f) &&
                            Nat.beq rdNat (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) &&
                            fastIntBeq r1.addend 0 &&
                            fastIntBeq r2.addend 0 &&
                            fastTargetRefBeq r1.target target &&
                            fastTargetRefBeq r2.target target
                        | _ => false
                      (ok, r2 :: rest2)
                  | _, _, _ => (false, r2 :: rest2)

/-- Byte-level fast checker for `.call26` / `.call26Sret`. -/
@[expose] def checkCall26Bytes4Fast (rs : List RelocSite) (off : Nat) (b3 : BitVec 8)
    (target : TargetRef) (argCount retCount : Nat) (addend : Int) (vargCount vretCount : Nat) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match advanceRelocs off rs with
      | [] => (false, [])
      | r :: rest =>
          match Nat.beq r.offset off, r.kind with
          | true, .call26 =>
              let ok :=
                Nat.beq (Nat.land b3.toNat 0xfc) 0x94 &&
                Nat.ble argCount 8 &&
                Nat.ble retCount 2 &&
                Nat.ble vargCount 8 &&
                Nat.ble vretCount 8 &&
                fastIntBeq r.addend addend &&
                validCallAddendFast target addend &&
                fastTargetRefBeq r.target target
              (ok, r :: rest)
          | _, _ => (false, r :: rest)

/-- Byte-level fast checker for `.jump26` / `.jump26Sret`. -/
@[expose] def checkJump26Bytes4Fast (rs : List RelocSite) (off : Nat) (b3 : BitVec 8)
    (target : TargetRef) (argCount : Nat) (addend : Int) (vargCount : Nat) :
    Bool × List RelocSite :=
  match Nat.beq (off % 4) 0 with
  | false => (false, rs)
  | true =>
      match advanceRelocs off rs with
      | [] => (false, [])
      | r :: rest =>
          match Nat.beq r.offset off, r.kind with
          | true, .jump26 =>
              let ok :=
                Nat.beq (Nat.land b3.toNat 0xfc) 0x14 &&
                Nat.ble argCount 8 &&
                Nat.ble vargCount 8 &&
                fastIntBeq r.addend addend &&
                validCallAddendFast target addend &&
                fastTargetRefBeq r.target target
              (ok, r :: rest)
          | _, _ => (false, r :: rest)

private theorem nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => simp [Nat.le_of_ble_eq_true h]
  | false =>
      have hgt : b < a := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h)
      simp [Nat.not_le.mpr hgt]

private theorem checkCall26Bytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount retCount : Nat) (cs : BitVec 8)
    (addend : Int) (vargCount vretCount : Nat) :
    checkCall26Bytes4Fast rs off b3 target argCount retCount addend vargCount vretCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .call26 symId target argCount retCount cs addend vargCount vretCount⟩ := by
  unfold checkCall26Bytes4Fast checkFnMachInstWordCursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases advanceRelocs off rs with
      | nil => rfl
      | cons r rest =>
          cases hoff : Nat.beq r.offset off with
          | false =>
              have hne : (r.offset == off) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff)
              simp [hoff, hne]
          | true =>
              have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff)
              simp only [heq, ↓reduceIte]
              cases hkind : r.kind with
              | call26 =>
                  simp only [hoff, beq_self_eq_true, Bool.true_and]
                  rw [call26_mask_bytes b0 b1 b2 b3, nat_ble_eq_decide, nat_ble_eq_decide,
                      nat_ble_eq_decide, nat_ble_eq_decide, fastIntBeq_eq, validCallAddendFast_eq,
                      fastTargetRefBeq_eq]
                  congr 1
                  simp only [Bool.and_assoc]
                  ac_rfl
              | _ => simp [hoff]

private theorem checkCall26SretBytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount retCount : Nat) (cs : BitVec 8)
    (addend : Int) (vargCount vretCount : Nat) :
    checkCall26Bytes4Fast rs off b3 target argCount retCount addend vargCount vretCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .call26Sret symId target argCount retCount cs addend vargCount vretCount⟩ := by
  rw [checkCall26Bytes4Fast_eq rs off b0 b1 b2 b3 inst symId target argCount retCount cs addend vargCount vretCount]
  rfl

private theorem checkJump26Bytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount : Nat) (addend : Int) (vargCount : Nat) :
    checkJump26Bytes4Fast rs off b3 target argCount addend vargCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .jump26 symId target argCount addend vargCount⟩ := by
  unfold checkJump26Bytes4Fast checkFnMachInstWordCursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases advanceRelocs off rs with
      | nil => rfl
      | cons r rest =>
          cases hoff : Nat.beq r.offset off with
          | false =>
              have hne : (r.offset == off) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff)
              simp [hoff, hne]
          | true =>
              have heq : (r.offset == off) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff)
              simp only [heq, ↓reduceIte]
              cases hkind : r.kind with
              | jump26 =>
                  simp only [hoff, beq_self_eq_true, Bool.true_and]
                  rw [jump26_mask_bytes b0 b1 b2 b3, nat_ble_eq_decide, nat_ble_eq_decide,
                      fastIntBeq_eq, validCallAddendFast_eq, fastTargetRefBeq_eq]
                  congr 1
                  simp only [Bool.and_assoc]
                  ac_rfl
              | _ => simp [hoff]

private theorem checkJump26SretBytes4Fast_eq (rs : List RelocSite) (off : Nat) (b0 b1 b2 b3 : BitVec 8)
    (inst : Instr) (symId : SymId) (target : TargetRef) (argCount : Nat) (addend : Int) (vargCount : Nat) :
    checkJump26Bytes4Fast rs off b3 target argCount addend vargCount =
      checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3)
        ⟨inst, .jump26Sret symId target argCount addend vargCount⟩ := by
  rw [checkJump26Bytes4Fast_eq rs off b0 b1 b2 b3 inst symId target argCount addend vargCount]
  rfl

private theorem isAdrpWord_template_rd (w0 : BitVec 32) :
    isAdrpWord (0x90000000#32 ||| (w0 &&& 0x1f#32)) = true := by
  unfold isAdrpWord
  have h3 : (0x90000000#32 ||| (w0 &&& 0x1f#32)) &&& 0x9f000000#32 = 0x90000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) (by decide : (0x90000000#32 &&& 0x9f000000#32) = 0x90000000#32)
    have h2 := congrArg (fun v : BitVec 32 => v.getLsbD i) (by decide : (0x1f#32 &&& 0x9f000000#32) = 0#32)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h1 h2
    cases h90 : (0x90000000#32).getLsbD i <;> cases h9f : (0x9f000000#32).getLsbD i <;>
    cases h1f : (0x1f#32).getLsbD i <;> simp_all
  simp [h3]

private theorem regFromZRBits_setWidth5_iff (b0 b1 b2 b3 : BitVec 8) (rd : Reg) :
    let rdW := word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32
    let rdNat := Nat.land b0.toNat 0x1f
    (rdW != 0x1f#32 && (Reg.fromZRBits (rdW.setWidth 5) == rd)) =
      (match rd with | .gpr r => Nat.blt rdNat 31 && Nat.beq r.toNat rdNat | _ => false) := by
  intro rdW rdNat
  have hrdNat : rdW.toNat = rdNat := word32_rd_toNat b0 b1 b2 b3
  have hrdLt : rdNat < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hsw : (rdW.setWidth 5).toNat = rdNat := by
    rw [BitVec.toNat_setWidth, hrdNat]; exact Nat.mod_eq_of_lt hrdLt
  cases hlt : Nat.blt rdNat 31 with
  | false =>
      have hge : 31 ≤ rdNat := Nat.le_of_not_lt (fun h => by
        have : Nat.blt rdNat 31 = true := by simpa [Nat.blt_eq] using h
        rw [this] at hlt; cases hlt)
      have heq31 : rdNat = 31 := by omega
      have h31 : rdW = 0x1f#32 := BitVec.eq_of_toNat_eq (by rw [hrdNat, heq31]; rfl)
      cases rd <;> simp [h31]
  | true =>
      have hlt31 : rdNat < 31 := by simpa [Nat.blt_eq] using hlt
      have hne31 : rdW ≠ 0x1f#32 := fun h => by
        have h1 := congrArg BitVec.toNat h
        have h2 : (0x1f#32).toNat = 31 := rfl
        rw [hrdNat, h2] at h1; exact absurd h1 (by omega)
      have hne31_5 : rdW.setWidth 5 ≠ 31#5 := fun h => by
        have h1 := congrArg BitVec.toNat h
        have h2 : (31#5).toNat = 31 := rfl
        rw [hsw, h2] at h1; exact absurd h1 (by omega)
      have hfrom : Reg.fromZRBits (rdW.setWidth 5) = Reg.gpr (rdW.setWidth 5) := by
        unfold Reg.fromZRBits
        have hb : (rdW.setWidth 5 == 31#5) = false := beq_false_of_ne hne31_5
        simp [hb]
      have hne31b : (rdW != 0x1f#32) = true := bne_iff_ne.mpr hne31
      cases rd with
      | xzr => rw [hne31b, Bool.true_and, hfrom]; rfl
      | sp => rw [hne31b, Bool.true_and, hfrom]; rfl
      | gpr r =>
          simp only [hne31b, Bool.true_and, hfrom]
          cases heq : Nat.beq r.toNat rdNat with
          | true =>
              have hreq : r = rdW.setWidth 5 :=
                BitVec.eq_of_toNat_eq (by rw [hsw]; exact Nat.eq_of_beq_eq_true heq)
              subst hreq
              change (rdW.setWidth 5 == rdW.setWidth 5) = true
              exact beq_self_eq_true _
          | false =>
              have hrne : rdW.setWidth 5 ≠ r := fun h => by
                have := congrArg BitVec.toNat h; rw [hsw] at this
                exact Nat.ne_of_beq_eq_false heq this.symm
              change (rdW.setWidth 5 == r) = false
              exact beq_false_of_ne hrne

private theorem checkAdrpAddBytes8Fast_eq (rs : List RelocSite) (off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (inst : Instr) (symId : SymId)
    (target : TargetRef) (addend : Int) (rd : Reg) :
    checkAdrpAddBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target addend rd =
      checkFnMachInstWords2Cursor rs off (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
        ⟨inst, .adrpAdd symId target addend rd⟩ := by
  unfold checkAdrpAddBytes8Fast checkFnMachInstWords2Cursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hpk : peekRelocAt off rs with
      | mk r1? rs1 =>
          dsimp only []
          cases hadv : advanceRelocs (off + 4) rs1 with
          | nil => rfl
          | cons r2 rest2 =>
              cases r1? with
              | none => simp [relaxableAdrpAddFromSites]
              | some r1 =>
                  cases hoff2 : Nat.beq r2.offset (off + 4) with
                  | false =>
                      have hne : (r2.offset == off + 4) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff2)
                      simp [hoff2, hne, relaxableAdrpAddFromSites]
                  | true =>
                      have heq2 : (r2.offset == off + 4) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff2)
                      simp only [heq2, ↓reduceIte]
                      cases hk1 : r1.kind with
                      | adrpHi21 =>
                          cases hk2 : r2.kind with
                          | addLo12 =>
                              simp only [hoff2]
                              unfold relaxableAdrpAddFromSites
                              simp only [hk1, hk2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                beq_self_eq_true, Bool.true_and, isAdrpWord_template_rd]
                              have h_adrp := adrp_mask_bytes b0 b1 b2 b3
                              have h_add := addImm64_mask_bytes b4 b5 b6 b7
                              have h_rd := word32_rd_toNat b0 b1 b2 b3
                              have h_rd1 := word32_rd_toNat b4 b5 b6 b7
                              have h_rn1 := word32_rn_toNat b4 b5 b6 b7
                              have h_reg := regFromZRBits_setWidth5_iff b0 b1 b2 b3 rd
                              have heq_rd1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.land b4.toNat 0x1f) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rd1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              have heq_rn1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rn1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              congr 1
                              apply Bool.eq_iff_iff.mpr
                              simp only [fastIntBeq_eq, fastTargetRefBeq_eq]
                              rw [h_adrp]
                              constructor
                              · intro h
                                cases rd with
                                | xzr | sp => simp at h
                                | gpr r =>
                                    simp only [Bool.and_eq_true] at h
                                    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hr⟩, hadrp⟩, h7⟩, h6⟩, hrd1⟩, hrn1⟩, ha1⟩, ha2⟩, ht1⟩, ht2⟩
                                    have hadd : isAddImm64Word (word32Of4Bytes b4 b5 b6 b7) = true := by
                                      rw [← h_add, h7, h6]; rfl
                                    have hreg' : ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32 &&
                                        (Reg.fromZRBits ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).setWidth 5) == .gpr r)) = true := by
                                      dsimp only [] at h_reg
                                      rw [h_reg, hlt, hr]; rfl
                                    simp only [Bool.and_eq_true] at hreg'
                                    have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                    have ht2' : r2.target = target := beq_iff_eq.mp ht2
                                    have ha1' : r1.addend = addend := beq_iff_eq.mp ha1
                                    have ha2' : r2.addend = addend := beq_iff_eq.mp ha2
                                    rw [heq_rd1] at hrd1; rw [heq_rn1] at hrn1
                                    simp only [ht1', ht2', ha1', ha2', hadrp, hadd, hrd1, hrn1, hreg'.1, hreg'.2,
                                      beq_self_eq_true, Bool.and_true, ↓reduceIte]
                              · intro h
                                simp only [Bool.and_true] at h
                                by_cases hcond : ((r1.target == r2.target) && (r1.addend == r2.addend) &&
                                    isAdrpWord (word32Of4Bytes b0 b1 b2 b3) &&
                                    isAddImm64Word (word32Of4Bytes b4 b5 b6 b7) &&
                                    ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) &&
                                    ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) &&
                                    ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32)) = true
                                · simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  rcases hcond with ⟨⟨⟨⟨⟨⟨ht12, ha12⟩, hadrp⟩, hadd⟩, hrd1⟩, hrn1⟩, hne31⟩
                                  rcases h with ⟨⟨hfrom, ht1⟩, ha1⟩
                                  have hreg' := Eq.trans h_reg.symm (show _ = true by rw [hne31, hfrom]; rfl)
                                  cases rd with
                                  | xzr | sp => simp at hreg'
                                  | gpr r =>
                                      simp only [Bool.and_eq_true] at hreg'
                                      have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                      have ht12' : r1.target = r2.target := beq_iff_eq.mp ht12
                                      have ha1' : r1.addend = addend := beq_iff_eq.mp ha1
                                      have ha12' : r1.addend = r2.addend := beq_iff_eq.mp ha12
                                      have hadd' : (Nat.beq b7.toNat 0x91 && Nat.beq (Nat.land b6.toNat 0xc0) 0) = true := by
                                        rw [h_add]; exact hadd
                                      simp only [Bool.and_eq_true] at hadd'
                                      rw [← heq_rd1] at hrd1; rw [← heq_rn1] at hrn1
                                      simp only [hreg'.1, hreg'.2, hadrp, hadd'.1, hadd'.2, hrd1, hrn1,
                                            ← ht12', ht1', ← ha12', ha1', beq_self_eq_true, Bool.and_true]
                                · have hcondf : _ = false := Bool.eq_false_iff.mpr hcond
                                  simp [hcondf] at h
                          | _ => simp [hoff2, relaxableAdrpAddFromSites, hk1, hk2]
                      | _ => simp [hoff2, relaxableAdrpAddFromSites, hk1]

private theorem checkGotPairBytes8Fast_eq (rs : List RelocSite) (off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (inst : Instr) (symId : SymId)
    (target : TargetRef) (rd : Reg) :
    checkGotPairBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target rd =
      checkFnMachInstWords2Cursor rs off (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
        ⟨inst, .gotPair symId target rd⟩ := by
  unfold checkGotPairBytes8Fast checkFnMachInstWords2Cursor
  cases hmod : Nat.beq (off % 4) 0 with
  | false =>
      have hmod' : decide (off % 4 = 0) = false := by simp [Nat.ne_of_beq_eq_false hmod]
      simp [hmod']
  | true =>
      have hmod' : decide (off % 4 = 0) = true := by simp [Nat.eq_of_beq_eq_true hmod]
      simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hpk : peekRelocAt off rs with
      | mk r1? rs1 =>
          dsimp only []
          cases hadv : advanceRelocs (off + 4) rs1 with
          | nil => rfl
          | cons r2 rest2 =>
              cases r1? with
              | none => simp [relaxableGotPairFromSites]
              | some r1 =>
                  cases hoff2 : Nat.beq r2.offset (off + 4) with
                  | false =>
                      have hne : (r2.offset == off + 4) = false := beq_false_of_ne (Nat.ne_of_beq_eq_false hoff2)
                      simp [hoff2, hne, relaxableGotPairFromSites]
                  | true =>
                      have heq2 : (r2.offset == off + 4) = true := beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hoff2)
                      simp only [heq2, ↓reduceIte]
                      cases hk1 : r1.kind with
                      | adrGotPage =>
                          cases hk2 : r2.kind with
                          | ld64GotLo12Nc =>
                              simp only [hoff2]
                              unfold relaxableGotPairFromSites
                              simp only [hk1, hk2, bne_self_eq_false, Bool.false_or, beq_self_eq_true, Bool.true_and]
                              have h_adrp := adrp_mask_bytes b0 b1 b2 b3
                              have h_ldr := ldr64Unsigned_mask_bytes b4 b5 b6 b7
                              have h_rd := word32_rd_toNat b0 b1 b2 b3
                              have h_rd1 := word32_rd_toNat b4 b5 b6 b7
                              have h_rn1 := word32_rn_toNat b4 b5 b6 b7
                              have h_reg := regFromZRBits_setWidth5_iff b0 b1 b2 b3 rd
                              have heq_rd1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.land b4.toNat 0x1f) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rd1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              have heq_rn1 : Nat.beq (Nat.land b0.toNat 0x1f) (Nat.lor (Nat.shiftRight b4.toNat 5) (Nat.shiftLeft (Nat.land b5.toNat 0x3) 3)) =
                                  ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) := by
                                rw [← h_rd, ← h_rn1]
                                cases h : Nat.beq (word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).toNat ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32).toNat with
                                | true => simp [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)]
                                | false => exact (beq_false_of_ne (fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq))).symm
                              congr 1
                              apply Bool.eq_iff_iff.mpr
                              simp only [fastIntBeq_eq, fastTargetRefBeq_eq]
                              rw [h_adrp]
                              constructor
                              · intro h
                                cases rd with
                                | xzr | sp => simp at h
                                | gpr r =>
                                    simp only [Bool.and_eq_true] at h
                                    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hr⟩, hadrp⟩, h7⟩, h6⟩, hrd1⟩, hrn1⟩, ha1⟩, ha2⟩, ht1⟩, ht2⟩
                                    have hldr : Arm64.Obj.isLdr64UnsignedWord (word32Of4Bytes b4 b5 b6 b7) = true := by
                                      rw [← h_ldr, h7, h6]; rfl
                                    have hreg' : ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32 &&
                                        (Reg.fromZRBits ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32).setWidth 5) == .gpr r)) = true := by
                                      dsimp only [] at h_reg
                                      rw [h_reg, hlt, hr]; rfl
                                    simp only [Bool.and_eq_true] at hreg'
                                    have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                    have ht2' : r2.target = target := beq_iff_eq.mp ht2
                                    have ha1' : r1.addend = 0 := beq_iff_eq.mp ha1
                                    have ha2' : r2.addend = 0 := beq_iff_eq.mp ha2
                                    rw [heq_rd1] at hrd1; rw [heq_rn1] at hrn1
                                    have hnezr : (Reg.gpr r != Reg.xzr) = true := rfl
                                    simp only [ha1', ha2', ht1', ht2', hadrp, hldr, hrd1, hrn1, hreg'.1, hreg'.2, hnezr,
                                      bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
                              · intro h
                                by_cases ha1 : (r1.addend != 0) = true
                                · simp [ha1] at h
                                · have ha1f : (r1.addend != 0) = false := Bool.eq_false_iff.mpr ha1
                                  have ha1' : r1.addend = 0 := by simpa [bne] using ha1f
                                  simp only [ha1f, Bool.false_eq_true, ↓reduceIte] at h
                                  by_cases hcond : ((r1.target == r2.target) && (r2.addend == 0) &&
                                      isAdrpWord (word32Of4Bytes b0 b1 b2 b3) &&
                                      Arm64.Obj.isLdr64UnsignedWord (word32Of4Bytes b4 b5 b6 b7) &&
                                      ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == (word32Of4Bytes b4 b5 b6 b7 &&& 0x1f#32)) &&
                                      ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) == ((word32Of4Bytes b4 b5 b6 b7 >>> 5) &&& 0x1f#32)) &&
                                      ((word32Of4Bytes b0 b1 b2 b3 &&& 0x1f#32) != 0x1f#32)) = true
                                  · simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
                                    simp only [Bool.and_eq_true] at hcond
                                    rcases hcond with ⟨⟨⟨⟨⟨⟨ht12, ha2⟩, hadrp⟩, hldr⟩, hrd1⟩, hrn1⟩, hne31⟩
                                    rcases h with ⟨⟨hfrom, ht1⟩, _⟩
                                    have hreg' := Eq.trans h_reg.symm (show _ = true by rw [hne31, hfrom]; rfl)
                                    cases rd with
                                    | xzr | sp => simp at hreg'
                                    | gpr r =>
                                        simp only [Bool.and_eq_true] at hreg'
                                        have ht1' : r1.target = target := beq_iff_eq.mp ht1
                                        have ht12' : r1.target = r2.target := beq_iff_eq.mp ht12
                                        have ha2' : r2.addend = 0 := beq_iff_eq.mp ha2
                                        have hldr' : (Nat.beq b7.toNat 0xf9 && Nat.beq (Nat.land b6.toNat 0xc0) 0x40) = true := by
                                          rw [h_ldr]; exact hldr
                                        simp only [Bool.and_eq_true] at hldr'
                                        rw [← heq_rd1] at hrd1; rw [← heq_rn1] at hrn1
                                        simp only [hreg'.1, hreg'.2, hadrp, hldr'.1, hldr'.2, hrd1, hrn1,
                                              ha1', ha2', ← ht12', ht1', beq_self_eq_true, Bool.and_true]
                                  · have hcondf : _ = false := Bool.eq_false_iff.mpr hcond
                                    simp [hcondf] at h
                          | _ => simp [hoff2, relaxableGotPairFromSites, hk1, hk2]
                      | _ => simp [hoff2, relaxableGotPairFromSites, hk1]

/-- Linear `O(|insts| + |rs|)` single-pass checker of a byte slice against `FnMachInst`s,
    threading a sorted relocation cursor `rs` positioned at `≤ off - 4`. -/
@[expose] def checkFnMachBytesCursor :
    List RelocSite → Nat → List (BitVec 8) → List FnMachInst → Bool
  | _, _, [], [] => true
  | rs, off, bs, mi :: miRest =>
      match mi.reloc with
      | .none =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              match Nat.beq (off % 4) 0 with
              | false => false
              | true =>
                  match advanceRelocs off rs with
                  | [] =>
                      match FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                      | true => checkFnMachBytesCursor [] (off + 4) bsRest miRest
                      | false => false
                  | r :: rest =>
                      match Nat.beq r.offset off with
                      | true => false
                      | false =>
                          match FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                          | true => checkFnMachBytesCursor (r :: rest) (off + 4) bsRest miRest
                          | false => false
          | _ => false
      | .call26 _ target argCount retCount _ addend vargCount vretCount
      | .call26Sret _ target argCount retCount _ addend vargCount vretCount =>
          match bs with
          | _ :: _ :: _ :: b3 :: bsRest =>
              match checkCall26Bytes4Fast rs off b3 target argCount retCount addend vargCount vretCount with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 4) bsRest miRest
              | (false, _) => false
          | _ => false
      | .jump26 _ target argCount addend vargCount
      | .jump26Sret _ target argCount addend vargCount =>
          match bs with
          | _ :: _ :: _ :: b3 :: bsRest =>
              match checkJump26Bytes4Fast rs off b3 target argCount addend vargCount with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 4) bsRest miRest
              | (false, _) => false
          | _ => false
      | .adrpAdd _ target addend rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              match checkAdrpAddBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target addend rd with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 8) bsRest miRest
              | (false, _) => false
          | _ => false
      | .gotPair _ target rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              match checkGotPairBytes8Fast rs off b0 b1 b2 b3 b4 b5 b6 b7 target rd with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 8) bsRest miRest
              | (false, _) => false
          | _ => false
      | .stackProbeLoop _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              match checkFnMachInstWords4Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
                (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 16) bsRest miRest
              | (false, _) => false
          | _ => false
      | _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              match checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | (true, rsNext) => checkFnMachBytesCursor rsNext (off + 4) bsRest miRest
              | (false, _) => false
          | _ => false
  | _, _, _, _ => false

theorem checkFnMachInstWordCursor_eq {orig rs : List RelocSite} {off : Nat} {w : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4)) :
    (checkFnMachInstWordCursor rs off w mi).1 = checkFnMachInstWord orig off w mi := by
  unfold checkFnMachInstWordCursor checkFnMachInstWord
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => rfl
    | none =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | call26 _ target argCount retCount _ addend vargCount vretCount
    | call26Sret _ target argCount retCount _ addend vargCount vretCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | jump26 _ target argCount addend vargCount
    | jump26Sret _ target argCount addend vargCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | adrpPage _ target addend rd =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢
              have hnext : (peekRelocAt (off + 4) rest).1 = relocSiteAt orig (off + 4) :=
                peekRelocAt_fst_eq hcase.2 (by omega)
              simp only [hcase.1, hnext]
              rfl
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | addLo12 _ target addend rd rn =>
        by_cases hlt : decide (off < 4) = true
        · simp only [hlt, ↓reduceIte]
          have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
          cases h : advanceRelocs off rs with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableAddLo12FromPrev, notRelaxableAddLo12At, hlt, ↓reduceIte]
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
        · have hltf : decide (off < 4) = false := Bool.eq_false_iff.mpr hlt
          have hge4 : 4 ≤ off := by
            have : ¬ (off < 4) := by simpa [decide_eq_false_iff_not] using hltf
            omega
          simp only [hltf, Bool.false_eq_true, ↓reduceIte]
          have hprev : (peekRelocAt (off - 4) rs).1 = relocSiteAt orig (off - 4) :=
            peekRelocAt_fst_eq hinv (Nat.le_refl _)
          have hinv1 : RelocCursorInv orig (peekRelocAt (off - 4) rs).2 (off - 4 + 1) :=
            peekRelocAt_snd_inv hinv (Nat.le_refl _)
          have hcase := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off - 4 + 1 ≤ off)
          cases h : advanceRelocs off (peekRelocAt (off - 4) rs).2 with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableAddLo12FromPrev, notRelaxableAddLo12At,
                  hltf, Bool.false_eq_true, ↓reduceIte, hprev]
                rfl
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | adrGotPage _ target rd =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢
              have hnext : (peekRelocAt (off + 4) rest).1 = relocSiteAt orig (off + 4) :=
                peekRelocAt_fst_eq hcase.2 (by omega)
              simp only [hcase.1, hnext]
              rfl
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | ld64GotLo12 _ target rt rn =>
        by_cases hlt : decide (off < 4) = true
        · simp only [hlt, ↓reduceIte]
          have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
          cases h : advanceRelocs off rs with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableGotLdrFromPrev, notRelaxableGotLdrAt, hlt, Bool.or_true, ↓reduceIte]
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
        · have hltf : decide (off < 4) = false := Bool.eq_false_iff.mpr hlt
          have hge4 : 4 ≤ off := by
            have : ¬ (off < 4) := by simpa [decide_eq_false_iff_not] using hltf
            omega
          simp only [hltf, Bool.false_eq_true, ↓reduceIte]
          have hprev : (peekRelocAt (off - 4) rs).1 = relocSiteAt orig (off - 4) :=
            peekRelocAt_fst_eq hinv (Nat.le_refl _)
          have hinv1 : RelocCursorInv orig (peekRelocAt (off - 4) rs).2 (off - 4 + 1) :=
            peekRelocAt_snd_inv hinv (Nat.le_refl _)
          have hcase := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off - 4 + 1 ≤ off)
          cases h : advanceRelocs off (peekRelocAt (off - 4) rs).2 with
          | nil => simp only [h] at hcase; simp [hcase]
          | cons r rest =>
              simp only [h] at hcase
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte] at hcase ⊢
                simp only [hcase.1, notRelaxableGotLdrFromPrev, notRelaxableGotLdrAt,
                  hltf, Bool.or_false, hprev]
                rfl
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | ldstLo12 _ target addend kind =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil =>
            simp only [h] at hcase
            cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢
              cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢
              cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> simp [hcase]
    | blr argCount retCount _ _ vargCount vretCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | tailBr argCount vargCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | adrAnchor anchorOff =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | jumpTable cases =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | selfCall _ argCount retCount _ _ vargCount vretCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
    | selfTailCall _ argCount _ vargCount =>
        have hcase := advanceRelocs_cases_relocSiteAt hinv (Nat.sub_le off 4)
        cases h : advanceRelocs off rs with
        | nil => simp only [h] at hcase; simp [hcase]
        | cons r rest =>
            simp only [h] at hcase
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte] at hcase ⊢; simp [hcase.1]
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase ⊢; simp [hcase]
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf]

theorem checkFnMachInstWordCursor_snd_inv {orig rs : List RelocSite} {off : Nat} {w : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4))
    (hok : (checkFnMachInstWordCursor rs off w mi).1 = true) :
    RelocCursorInv orig (checkFnMachInstWordCursor rs off w mi).2 off := by
  unfold checkFnMachInstWordCursor at hok ⊢
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hadv := hinv.advance (Nat.sub_le off 4)
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => simp at hok
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | adrGotPage _ _ _ | blr _ _ _ _ _ _ | tailBr _ _
    | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
        cases h : advanceRelocs off rs with
        | nil => rw [h] at hadv; exact hadv
        | cons r rest =>
            rw [h] at hadv
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte]; exact hadv
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv
    | ldstLo12 _ _ _ kind =>
        cases h : advanceRelocs off rs with
        | nil => rw [h] at hadv; exact hadv
        | cons r rest =>
            rw [h] at hadv
            by_cases heq : (r.offset == off) = true
            · simp only [heq, ↓reduceIte]
              cases isLdstLo12Kind kind <;> cases AtomSep.lo12RelocScale? kind <;> exact hadv
            · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv
    | addLo12 _ _ _ _ _ | ld64GotLo12 _ _ _ _ =>
        by_cases hlt : decide (off < 4) = true
        · simp only [hlt, ↓reduceIte]
          cases h : advanceRelocs off rs with
          | nil => rw [h] at hadv; exact hadv
          | cons r rest =>
              rw [h] at hadv
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte]; exact hadv
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv
        · have hltf : decide (off < 4) = false := Bool.eq_false_iff.mpr hlt
          have hge4 : 4 ≤ off := by
            have : ¬ (off < 4) := by simpa [decide_eq_false_iff_not] using hltf
            omega
          simp only [hltf, Bool.false_eq_true, ↓reduceIte]
          have hinv1 := peekRelocAt_snd_inv hinv (Nat.le_refl _)
          have hadv1 := hinv1.advance (by omega : off - 4 + 1 ≤ off)
          cases h : advanceRelocs off (peekRelocAt (off - 4) rs).2 with
          | nil => rw [h] at hadv1; exact hadv1
          | cons r rest =>
              rw [h] at hadv1
              by_cases heq : (r.offset == off) = true
              · simp only [heq, ↓reduceIte]; exact hadv1
              · have hf : (r.offset == off) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hadv1
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hok

theorem checkFnMachInstWords2Cursor_eq {orig rs : List RelocSite} {off : Nat} {w0 w1 : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4)) :
    (checkFnMachInstWords2Cursor rs off w0 w1 mi).1 = checkFnMachInstWords2 orig off w0 w1 mi := by
  unfold checkFnMachInstWords2Cursor checkFnMachInstWords2
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ | stackProbeLoop _ _ _ => rfl
    | adrpAdd _ target addend rd =>
        have hr1 : (peekRelocAt off rs).1 = relocSiteAt orig off :=
          peekRelocAt_fst_eq hinv (Nat.sub_le off 4)
        have hinv1 : RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) :=
          peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hcase2 := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off + 1 ≤ off + 4)
        cases h2 : advanceRelocs (off + 4) (peekRelocAt off rs).2 with
        | nil =>
            simp only [h2] at hcase2
            have hrelax : relaxableAdrpAddWords orig off w0 w1 = none := by
              unfold relaxableAdrpAddWords
              cases relocSiteAt orig off with
              | none => rfl
              | some r1 => by_cases hk : (r1.kind != .adrpHi21) = true <;> simp [hk, hcase2]
            simp [hrelax]
        | cons r2 rest2 =>
            simp only [h2] at hcase2
            have hr2 : (if r2.offset == off + 4 then some r2 else none) = relocSiteAt orig (off + 4) := by
              by_cases heq : (r2.offset == off + 4) = true
              · simp only [heq, ↓reduceIte] at hcase2 ⊢; exact hcase2.1.symm
              · have hf : (r2.offset == off + 4) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase2 ⊢; exact hcase2.symm
            dsimp only
            rw [hr1, hr2]
            rfl
    | gotPair _ target rd =>
        have hr1 : (peekRelocAt off rs).1 = relocSiteAt orig off :=
          peekRelocAt_fst_eq hinv (Nat.sub_le off 4)
        have hinv1 : RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) :=
          peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hcase2 := advanceRelocs_cases_relocSiteAt hinv1 (by omega : off + 1 ≤ off + 4)
        cases h2 : advanceRelocs (off + 4) (peekRelocAt off rs).2 with
        | nil =>
            simp only [h2] at hcase2
            have hrelax : relaxableGotPairWords orig off w0 w1 = none := by
              unfold relaxableGotPairWords
              cases relocSiteAt orig off with
              | none => rfl
              | some r1 => by_cases hk : (r1.kind != .adrGotPage || r1.addend != 0) = true <;> simp [hk, hcase2]
            simp [hrelax]
        | cons r2 rest2 =>
            simp only [h2] at hcase2
            have hr2 : (if r2.offset == off + 4 then some r2 else none) = relocSiteAt orig (off + 4) := by
              by_cases heq : (r2.offset == off + 4) = true
              · simp only [heq, ↓reduceIte] at hcase2 ⊢; exact hcase2.1.symm
              · have hf : (r2.offset == off + 4) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase2 ⊢; exact hcase2.symm
            dsimp only
            rw [hr1, hr2]
            rfl
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf]

theorem checkFnMachInstWords2Cursor_snd_inv {orig rs : List RelocSite} {off : Nat} {w0 w1 : BitVec 32}
    {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4))
    (hok : (checkFnMachInstWords2Cursor rs off w0 w1 mi).1 = true) :
    RelocCursorInv orig (checkFnMachInstWords2Cursor rs off w0 w1 mi).2 (off + 4) := by
  unfold checkFnMachInstWords2Cursor at hok ⊢
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ | stackProbeLoop _ _ _ => simp at hok
    | adrpAdd _ target addend rd | gotPair _ target rd =>
        have hinv1 := peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hadv2 := hinv1.advance (by omega : off + 1 ≤ off + 4)
        cases h2 : advanceRelocs (off + 4) (peekRelocAt off rs).2 with
        | nil => rw [h2] at hadv2; exact hadv2
        | cons r2 rest2 => rw [h2] at hadv2; exact hadv2
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hok

theorem checkFnMachInstWords4Cursor_eq {orig rs : List RelocSite} {off : Nat}
    {w0 w1 w2 w3 : BitVec 32} {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4)) :
    (checkFnMachInstWords4Cursor rs off w0 w1 w2 w3 mi).1 =
      checkFnMachInstWords4 orig off w0 w1 w2 w3 mi := by
  unfold checkFnMachInstWords4Cursor checkFnMachInstWords4
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => rfl
    | stackProbeLoop limReg stepPages strBeforeCmp =>
        have hr0 : (peekRelocAt off rs).1 = relocSiteAt orig off :=
          peekRelocAt_fst_eq hinv (Nat.sub_le off 4)
        have hinv0 : RelocCursorInv orig (peekRelocAt off rs).2 (off + 1) :=
          peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hr1 : (peekRelocAt (off + 4) (peekRelocAt off rs).2).1 = relocSiteAt orig (off + 4) :=
          peekRelocAt_fst_eq hinv0 (by omega)
        have hinv1 : RelocCursorInv orig (peekRelocAt (off + 4) (peekRelocAt off rs).2).2 (off + 5) :=
          peekRelocAt_snd_inv hinv0 (by omega)
        have hr2 : (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).1 =
            relocSiteAt orig (off + 8) :=
          peekRelocAt_fst_eq hinv1 (by omega)
        have hinv2 : RelocCursorInv orig
            (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).2 (off + 9) :=
          peekRelocAt_snd_inv hinv1 (by omega)
        have hcase3 := advanceRelocs_cases_relocSiteAt hinv2 (by omega : off + 9 ≤ off + 12)
        cases h3 : advanceRelocs (off + 12)
            (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).2 with
        | nil =>
            simp only [h3] at hcase3
            dsimp only
            rw [hr0, hr1, hr2, hcase3]
            simp
        | cons r3 rest3 =>
            simp only [h3] at hcase3
            have hr3 : (!(r3.offset == off + 12)) = (relocSiteAt orig (off + 12)).isNone := by
              by_cases heq : (r3.offset == off + 12) = true
              · simp only [heq, ↓reduceIte] at hcase3 ⊢; simp [hcase3.1]
              · have hf : (r3.offset == off + 12) = false := Bool.eq_false_iff.mpr heq
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcase3 ⊢; simp [hcase3]
            dsimp only
            rw [hr0, hr1, hr2, hr3]
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf]

theorem checkFnMachInstWords4Cursor_snd_inv {orig rs : List RelocSite} {off : Nat}
    {w0 w1 w2 w3 : BitVec 32} {mi : FnMachInst} (hinv : RelocCursorInv orig rs (off - 4))
    (hok : (checkFnMachInstWords4Cursor rs off w0 w1 w2 w3 mi).1 = true) :
    RelocCursorInv orig (checkFnMachInstWords4Cursor rs off w0 w1 w2 w3 mi).2 (off + 12) := by
  unfold checkFnMachInstWords4Cursor at hok ⊢
  by_cases hmod : decide (off % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => simp at hok
    | stackProbeLoop limReg stepPages strBeforeCmp =>
        have hinv0 := peekRelocAt_snd_inv hinv (Nat.sub_le off 4)
        have hinv1 := peekRelocAt_snd_inv hinv0 (by omega : off + 1 ≤ off + 4)
        have hinv2 := peekRelocAt_snd_inv hinv1 (by omega : off + 5 ≤ off + 8)
        have hadv3 := hinv2.advance (by omega : off + 9 ≤ off + 12)
        cases h3 : advanceRelocs (off + 12)
            (peekRelocAt (off + 8) (peekRelocAt (off + 4) (peekRelocAt off rs).2).2).2 with
        | nil => rw [h3] at hadv3; exact hadv3
        | cons r3 rest3 => rw [h3] at hadv3; exact hadv3
  · have hf : decide (off % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hok

theorem checkFnMachBytesCursor_eq (orig : List RelocSite) :
    ∀ (rs : List RelocSite) (off : Nat) (bs : List (BitVec 8)) (insts : List FnMachInst),
      RelocCursorInv orig rs (off - 4) →
      checkFnMachBytesCursor rs off bs insts = checkFnMachBytes orig off bs insts
  | _, _, [], [], _ => rfl
  | _, _, _ :: _, [], _ => rfl
  | rs, off, bs, mi :: miRest, hinv => by
      cases hrel : mi.reloc with
      | adrpAdd symId target addend rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .adrpAdd symId target addend rd⟩ := by cases mi; simp_all
              rw [checkAdrpAddBytes8Fast_eq rs off b0 b1 b2 b3 b4 b5 b6 b7 mi.inst symId target addend rd, ← hmi]
              have heq := checkFnMachInstWords2Cursor_eq
                (w0 := word32Of4Bytes b0 b1 b2 b3) (w1 := word32Of4Bytes b4 b5 b6 b7)
                (mi := mi) hinv
              cases hres : checkFnMachInstWords2Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext (off + 4) := by
                        have h' := checkFnMachInstWords2Cursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 8) bsRest miRest
                        (by simpa [show off + 8 - 4 = off + 4 by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | gotPair symId target rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .gotPair symId target rd⟩ := by cases mi; simp_all
              rw [checkGotPairBytes8Fast_eq rs off b0 b1 b2 b3 b4 b5 b6 b7 mi.inst symId target rd, ← hmi]
              have heq := checkFnMachInstWords2Cursor_eq
                (w0 := word32Of4Bytes b0 b1 b2 b3) (w1 := word32Of4Bytes b4 b5 b6 b7)
                (mi := mi) hinv
              cases hres : checkFnMachInstWords2Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext (off + 4) := by
                        have h' := checkFnMachInstWords2Cursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 8) bsRest miRest
                        (by simpa [show off + 8 - 4 = off + 4 by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | stackProbeLoop limReg stepPages strBeforeCmp =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have heq := checkFnMachInstWords4Cursor_eq
                (w0 := word32Of4Bytes b0 b1 b2 b3) (w1 := word32Of4Bytes b4 b5 b6 b7)
                (w2 := word32Of4Bytes b8 b9 b10 b11) (w3 := word32Of4Bytes b12 b13 b14 b15)
                (mi := mi) hinv
              cases hres : checkFnMachInstWords4Cursor rs off
                (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
                (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext (off + 12) := by
                        have h' := checkFnMachInstWords4Cursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 16) bsRest miRest
                        (by simpa [show off + 16 - 4 = off + 12 by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | none =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              unfold checkFnMachInstWordCursor at heq
              simp only [hrel] at heq
              cases hmod : Nat.beq (off % 4) 0 with
              | false =>
                  have hmod' : decide (off % 4 = 0) = false := by
                    simp [Nat.ne_of_beq_eq_false hmod]
                  simp only [hmod', Bool.not_false, ↓reduceIte] at heq
                  simp [← heq]
              | true =>
                  have hmod' : decide (off % 4 = 0) = true := by
                    simp [Nat.eq_of_beq_eq_true hmod]
                  simp only [hmod', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
                  have hadvInv : RelocCursorInv orig (advanceRelocs off rs) off :=
                    hinv.advance (by omega)
                  cases hadv : advanceRelocs off rs with
                  | nil =>
                      rw [hadv] at heq hadvInv
                      dsimp only [] at heq
                      rw [← FastDecode.checkDecodeBytes4Fast_eq b0 b1 b2 b3 mi.inst] at heq
                      cases hdec : FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                      | false => rw [hdec] at heq; simp [← heq]
                      | true =>
                          rw [hdec] at heq
                          simp only [← heq, Bool.true_and]
                          exact checkFnMachBytesCursor_eq orig [] (off + 4) bsRest miRest
                            (by simpa [show off + 4 - 4 = off by omega] using hadvInv)
                  | cons r rest =>
                      rw [hadv] at heq hadvInv
                      dsimp only [] at heq ⊢
                      cases hroff : Nat.beq r.offset off with
                      | true =>
                          have hroff' : (r.offset == off) = true := by
                            rw [Nat.eq_of_beq_eq_true hroff, beq_self_eq_true]
                          simp only [hroff', ↓reduceIte] at heq
                          simp [← heq]
                      | false =>
                          have hroff' : (r.offset == off) = false :=
                            beq_false_of_ne (Nat.ne_of_beq_eq_false hroff)
                          simp only [hroff', Bool.false_eq_true, ↓reduceIte] at heq
                          rw [← FastDecode.checkDecodeBytes4Fast_eq b0 b1 b2 b3 mi.inst] at heq
                          dsimp only []
                          cases hdec : FastDecode.checkDecodeBytes4Fast b0 b1 b2 b3 mi.inst with
                          | false => rw [hdec] at heq; simp [← heq]
                          | true =>
                              rw [hdec] at heq
                              simp only [← heq, Bool.true_and]
                              exact checkFnMachBytesCursor_eq orig (r :: rest) (off + 4) bsRest miRest
                                (by simpa [show off + 4 - 4 = off by omega] using hadvInv)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | call26 symId target argCount retCount cs addend vargCount vretCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .call26 symId target argCount retCount cs addend vargCount vretCount⟩ := by
                cases mi; simp_all
              rw [checkCall26Bytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount retCount cs addend vargCount vretCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | call26Sret symId target argCount retCount cs addend vargCount vretCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .call26Sret symId target argCount retCount cs addend vargCount vretCount⟩ := by
                cases mi; simp_all
              rw [checkCall26SretBytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount retCount cs addend vargCount vretCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | jump26 symId target argCount addend vargCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .jump26 symId target argCount addend vargCount⟩ := by
                cases mi; simp_all
              rw [checkJump26Bytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount addend vargCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | jump26Sret symId target argCount addend vargCount =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have hmi : mi = ⟨mi.inst, .jump26Sret symId target argCount addend vargCount⟩ := by
                cases mi; simp_all
              rw [checkJump26SretBytes4Fast_eq rs off b0 b1 b2 b3 mi.inst symId target argCount addend vargCount, ← hmi]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq; dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]
      | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytesCursor checkFnMachBytes
              simp only [hrel]
              have heq := checkFnMachInstWordCursor_eq
                (w := word32Of4Bytes b0 b1 b2 b3) (mi := mi) hinv
              cases hres : checkFnMachInstWordCursor rs off
                (word32Of4Bytes b0 b1 b2 b3) mi with
              | mk ok rsNext =>
                  rw [hres] at heq
                  dsimp only at heq
                  cases ok with
                  | false => simp [← heq]
                  | true =>
                      simp only [← heq, Bool.true_and]
                      have hinvNext : RelocCursorInv orig rsNext off := by
                        have h' := checkFnMachInstWordCursor_snd_inv hinv (by rw [hres])
                        simpa [hres] using h'
                      exact checkFnMachBytesCursor_eq orig rsNext (off + 4) bsRest miRest
                        (by simpa [show off + 4 - 4 = off by omega] using hinvNext)
          | [] | [_] | [_, _] | [_, _, _] =>
              unfold checkFnMachBytesCursor checkFnMachBytes; simp [hrel]

/-- Check a single `FnMachBlock` against its exact byte slice `bs`.
    When `relocs` has strictly increasing `.offset`s, threads a linear `O(|b| + |relocs|)` cursor;
    otherwise falls back to `checkFnMachBytes` so soundness and completeness hold unconditionally. -/
@[expose] def checkFnMachBlockBytes (relocs : List RelocSite) (bs : List (BitVec 8))
    (b : FnMachBlock) : Bool :=
  match relocsStrictlySorted relocs with
  | true =>
      checkFnMachBytesCursor (advanceRelocs (b.startOff - 4) relocs)
        b.startOff bs (b.insts ++ b.term.toList)
  | false =>
      checkFnMachBytes relocs b.startOff bs (b.insts ++ b.term.toList)

theorem checkFnMachBlockBytes_eq (relocs : List RelocSite) (bs : List (BitVec 8))
    (b : FnMachBlock) :
    checkFnMachBlockBytes relocs bs b =
      checkFnMachBytes relocs b.startOff bs (b.insts ++ b.term.toList) := by
  unfold checkFnMachBlockBytes
  cases hsorted : relocsStrictlySorted relocs with
  | true =>
      exact checkFnMachBytesCursor_eq relocs (advanceRelocs (b.startOff - 4) relocs)
        b.startOff bs (b.insts ++ b.term.toList)
        ((RelocCursorInv.of_sorted hsorted).advance (Nat.zero_le _))
  | false => rfl

theorem checkFnMachInst_of_word {atom : CodeAtom} {pre post : List (BitVec 8)}
    {b0 b1 b2 b3 : BitVec 8} {mi : FnMachInst}
    (hbytes : atom.bytes = pre ++ b0 :: b1 :: b2 :: b3 :: post)
    (hchk : checkFnMachInstWord atom.relocs pre.length (word32Of4Bytes b0 b1 b2 b3) mi = true) :
    checkFnMachInst atom pre.length mi true = true := by
  have hlen : pre.length + 4 ≤ atom.bytes.length := by
    rw [hbytes]; simp only [List.length_append, List.length_cons]; omega
  have hw : word32OfBytesLE atom.bytes pre.length = word32Of4Bytes b0 b1 b2 b3 := by
    rw [hbytes]; exact word32OfBytesLE_append_cons4 pre b0 b1 b2 b3 post
  unfold checkFnMachInstWord at hchk
  by_cases hmod : decide (pre.length % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hbase : (decide (pre.length % 4 = 0) && decide (pre.length + mi.byteSize ≤ atom.bytes.length)) = true := by
      rcases mi with ⟨inst, rel⟩
      cases rel with
      | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => simp at hchk
      | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
      | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
        simp [FnMachInst.byteSize, hmod, hlen]
    unfold checkFnMachInst
    dsimp only
    rw [hbase]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | adrpAdd _ _ _ _ | gotPair _ _ _ | stackProbeLoop _ _ _ => simp at hchk
    | none | blr _ _ _ _ _ _ | tailBr _ _ => simpa [hw] using hchk
    | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => rw [hw]; exact hchk
    | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _ =>
      cases hr : relocSiteAt atom.relocs pre.length with
      | none => simp [hr] at hchk
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk ⊢
        simpa [hw] using hchk
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _ =>
      cases hr : relocSiteAt atom.relocs pre.length with
      | none => simp [hr] at hchk
      | some r =>
        simpa [hr, hw] using hchk
    | ldstLo12 _ _ _ kind =>
      cases hk : isLdstLo12Kind kind with
      | false => simp [hk] at hchk
      | true =>
        cases hsc : AtomSep.lo12RelocScale? kind with
        | none => simp [hk, hsc] at hchk
        | some scale =>
          cases hr : relocSiteAt atom.relocs pre.length with
          | none => simp [hk, hsc, hr] at hchk
          | some r =>
            simpa [hk, hsc, hr, hw] using hchk
  · have hf : decide (pre.length % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hchk

theorem checkFnMachInst_of_words2 {atom : CodeAtom} {pre post : List (BitVec 8)}
    {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8} {mi : FnMachInst}
    (hbytes : atom.bytes = pre ++ b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: post)
    (hchk : checkFnMachInstWords2 atom.relocs pre.length
      (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) mi = true) :
    checkFnMachInst atom pre.length mi true = true := by
  have hlen : pre.length + 8 ≤ atom.bytes.length := by
    rw [hbytes]; simp only [List.length_append, List.length_cons]; omega
  have hw0 : word32OfBytesLE atom.bytes pre.length = word32Of4Bytes b0 b1 b2 b3 := by
    rw [hbytes]; exact word32OfBytesLE_append_cons4 pre b0 b1 b2 b3 (b4 :: b5 :: b6 :: b7 :: post)
  have hw1 : word32OfBytesLE atom.bytes (pre.length + 4) = word32Of4Bytes b4 b5 b6 b7 := by
    let pre' := pre ++ [b0, b1, b2, b3]
    have hlen' : pre'.length = pre.length + 4 := by simp [pre']
    have hbytes' : atom.bytes = pre' ++ b4 :: b5 :: b6 :: b7 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b4 b5 b6 b7 post
  have hadrp : relaxableAdrpAddAt atom pre.length =
      relaxableAdrpAddWords atom.relocs pre.length
        (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) := by
    unfold relaxableAdrpAddAt relaxableAdrpAddWords
    rw [hw0, hw1]
  have hgot : relaxableGotPairAt atom pre.length =
      relaxableGotPairWords atom.relocs pre.length
        (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7) := by
    unfold relaxableGotPairAt relaxableGotPairWords
    rw [hw0, hw1]
  unfold checkFnMachInstWords2 at hchk
  by_cases hmod : decide (pre.length % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ | stackProbeLoop _ _ _ => simp at hchk
    | adrpAdd symId target addend rd =>
      have hbase :
          (decide (pre.length % 4 = 0) &&
            decide (pre.length + FnMachInst.byteSize { inst := inst, reloc := .adrpAdd symId target addend rd } ≤ atom.bytes.length)) = true := by
        simp [FnMachInst.byteSize, hmod, hlen]
      unfold checkFnMachInst
      dsimp only
      rw [hbase]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadrp]
      exact hchk
    | gotPair symId target rd =>
      have hbase :
          (decide (pre.length % 4 = 0) &&
            decide (pre.length + FnMachInst.byteSize { inst := inst, reloc := .gotPair symId target rd } ≤ atom.bytes.length)) = true := by
        simp [FnMachInst.byteSize, hmod, hlen]
      unfold checkFnMachInst
      dsimp only
      rw [hbase]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgot]
      exact hchk
  · have hf : decide (pre.length % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hchk

theorem checkFnMachInst_of_words4 {atom : CodeAtom} {pre post : List (BitVec 8)}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8} {mi : FnMachInst}
    (hbytes : atom.bytes =
      pre ++ b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post)
    (hchk : checkFnMachInstWords4 atom.relocs pre.length
      (word32Of4Bytes b0 b1 b2 b3) (word32Of4Bytes b4 b5 b6 b7)
      (word32Of4Bytes b8 b9 b10 b11) (word32Of4Bytes b12 b13 b14 b15) mi = true) :
    checkFnMachInst atom pre.length mi true = true := by
  have hlen : pre.length + 16 ≤ atom.bytes.length := by
    rw [hbytes]; simp only [List.length_append, List.length_cons]; omega
  have hw0 : word32OfBytesLE atom.bytes pre.length = word32Of4Bytes b0 b1 b2 b3 := by
    rw [hbytes]
    exact word32OfBytesLE_append_cons4 pre b0 b1 b2 b3
      (b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post)
  have hw1 : word32OfBytesLE atom.bytes (pre.length + 4) = word32Of4Bytes b4 b5 b6 b7 := by
    let pre' := pre ++ [b0, b1, b2, b3]
    have hlen' : pre'.length = pre.length + 4 := by simp [pre']
    have hbytes' : atom.bytes =
        pre' ++ b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b4 b5 b6 b7
      (b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post)
  have hw2 : word32OfBytesLE atom.bytes (pre.length + 8) = word32Of4Bytes b8 b9 b10 b11 := by
    let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7]
    have hlen' : pre'.length = pre.length + 8 := by simp [pre']
    have hbytes' : atom.bytes =
        pre' ++ b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b8 b9 b10 b11 (b12 :: b13 :: b14 :: b15 :: post)
  have hw3 : word32OfBytesLE atom.bytes (pre.length + 12) = word32Of4Bytes b12 b13 b14 b15 := by
    let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
    have hlen' : pre'.length = pre.length + 12 := by simp [pre']
    have hbytes' : atom.bytes = pre' ++ b12 :: b13 :: b14 :: b15 :: post := by
      simpa [pre', List.append_assoc] using hbytes
    rw [← hlen', hbytes']
    exact word32OfBytesLE_append_cons4 pre' b12 b13 b14 b15 post
  unfold checkFnMachInstWords4 at hchk
  by_cases hmod : decide (pre.length % 4 = 0) = true
  · simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ => simp at hchk
    | stackProbeLoop limReg stepPages strBeforeCmp =>
      have hbase :
          (decide (pre.length % 4 = 0) &&
            decide (pre.length + FnMachInst.byteSize
              { inst := inst, reloc := .stackProbeLoop limReg stepPages strBeforeCmp } ≤ atom.bytes.length)) = true := by
        simp [FnMachInst.byteSize, hmod, hlen]
      unfold checkFnMachInst
      dsimp only
      rw [hbase]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw0, hw1, hw2, hw3]
      exact hchk
  · have hf : decide (pre.length % 4 = 0) = false := Bool.eq_false_iff.mpr hmod
    simp [hf] at hchk

theorem checkFnMachInsts_append {atom : CodeAtom} {allowGot : Bool} :
    ∀ (off : Nat) (xs ys : List FnMachInst),
      checkFnMachInsts atom off (xs ++ ys) allowGot =
        (checkFnMachInsts atom off xs allowGot &&
         checkFnMachInsts atom (off + fnMachInstsByteLen xs) ys allowGot)
  | off, [], ys => by simp [checkFnMachInsts, fnMachInstsByteLen]
  | off, mi :: rest, ys => by
      simp only [List.cons_append, checkFnMachInsts, fnMachInstsByteLen, Bool.and_assoc]
      rw [checkFnMachInsts_append (off + mi.byteSize) rest ys]
      have hoff : off + mi.byteSize + fnMachInstsByteLen rest = off + (mi.byteSize + fnMachInstsByteLen rest) := by
        omega
      rw [hoff]

theorem checkFnMachBytes_sound {atom : CodeAtom} :
    ∀ (pre bs post : List (BitVec 8)) (insts : List FnMachInst),
      atom.bytes = pre ++ bs ++ post →
      checkFnMachBytes atom.relocs pre.length bs insts = true →
      checkFnMachInsts atom pre.length insts true = true
  | _, [], _, [], _, _ => rfl
  | _, _ :: _, _, [], _, hchk => by simp [checkFnMachBytes] at hchk
  | pre, bs, post, mi :: miRest, hbytes, hchk => by
      rcases mi with ⟨inst, rel⟩
      cases rel with
      | adrpAdd symId target addend rd | gotPair symId target rd =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bsRest =>
              unfold checkFnMachBytes at hchk
              dsimp only at hchk
              have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hchk
              unfold checkFnMachInsts
              refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
              · exact checkFnMachInst_of_words2 (by simpa [List.append_assoc] using hbytes) h1
              · let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7]
                have hlen' : pre'.length = pre.length + 8 := by simp [pre']
                have hbytes' : atom.bytes = pre' ++ bsRest ++ post := by
                  simpa [pre', List.append_assoc] using hbytes
                dsimp only [FnMachInst.byteSize]
                rw [← hlen']
                exact checkFnMachBytes_sound pre' bsRest post miRest hbytes' (by rwa [hlen'])
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              simp [checkFnMachBytes] at hchk
      | stackProbeLoop limReg stepPages strBeforeCmp =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bsRest =>
              unfold checkFnMachBytes at hchk
              dsimp only at hchk
              have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hchk
              unfold checkFnMachInsts
              refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
              · exact checkFnMachInst_of_words4 (by simpa [List.append_assoc] using hbytes) h1
              · let pre' := pre ++ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
                have hlen' : pre'.length = pre.length + 16 := by simp [pre']
                have hbytes' : atom.bytes = pre' ++ bsRest ++ post := by
                  simpa [pre', List.append_assoc] using hbytes
                dsimp only [FnMachInst.byteSize]
                rw [← hlen']
                exact checkFnMachBytes_sound pre' bsRest post miRest hbytes' (by rwa [hlen'])
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
              simp [checkFnMachBytes] at hchk
      | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _
      | adrpPage _ _ _ _ | addLo12 _ _ _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | selfTailCall _ _ _ _ =>
          match bs with
          | b0 :: b1 :: b2 :: b3 :: bsRest =>
              unfold checkFnMachBytes at hchk
              dsimp only at hchk
              have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hchk
              unfold checkFnMachInsts
              refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
              · exact checkFnMachInst_of_word (by simpa [List.append_assoc] using hbytes) h1
              · let pre' := pre ++ [b0, b1, b2, b3]
                have hlen' : pre'.length = pre.length + 4 := by simp [pre']
                have hbytes' : atom.bytes = pre' ++ bsRest ++ post := by
                  simpa [pre', List.append_assoc] using hbytes
                dsimp only [FnMachInst.byteSize]
                rw [← hlen']
                exact checkFnMachBytes_sound pre' bsRest post miRest hbytes' (by rwa [hlen'])
          | [] | [_] | [_, _] | [_, _, _] =>
              simp [checkFnMachBytes] at hchk

theorem checkFnMachBlock_of_bytes {atom : CodeAtom} {pre bs post : List (BitVec 8)} {b : FnMachBlock}
    (hbytes : atom.bytes = pre ++ bs ++ post)
    (hoff : b.startOff = pre.length)
    (hchk : checkFnMachBlockBytes atom.relocs bs b = true) :
    checkFnMachBlock atom b true = true := by
  rw [checkFnMachBlockBytes_eq] at hchk
  rw [hoff] at hchk
  have hall := checkFnMachBytes_sound pre bs post (b.insts ++ b.term.toList) hbytes hchk
  rw [checkFnMachInsts_append] at hall
  have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hall
  unfold checkFnMachBlock
  rw [hoff]
  refine Bool.and_eq_true _ _ |>.mpr ⟨h1, ?_⟩
  cases ht : b.term with
  | none => rfl
  | some t =>
      simp only [ht, Option.toList_some, checkFnMachInsts, Bool.and_true] at h2
      exact h2

theorem checkFnMachBlocks_of_gapped {atom : CodeAtom}
    (pre : List (BitVec 8))
    (chunks : List (List (BitVec 8) × List (BitVec 8)))
    (tail : List (BitVec 8)) (blocks : List FnMachBlock)
    (hbytes : atom.bytes = pre ++ (chunks.flatMap fun p => p.1 ++ p.2) ++ tail)
    (hoffs : chunksMatchStartOffs pre.length chunks blocks = true)
    (hfor : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks blocks) :
    checkFnMachBlocks atom blocks true = true := by
  induction hfor generalizing pre with
  | nil => rfl
  | @cons p b chs blks hblk hrest ih =>
      rcases p with ⟨gap, bs⟩
      unfold chunksMatchStartOffs at hoffs
      have ⟨hboff, hoffs'⟩ := Bool.and_eq_true _ _ |>.mp hoffs
      have hboff_eq : b.startOff = (pre ++ gap).length := by
        rw [List.length_append]; exact beq_iff_eq.mp hboff
      have hbytes1 : atom.bytes = (pre ++ gap) ++ bs ++ ((chs.flatMap fun p => p.1 ++ p.2) ++ tail) := by
        rw [List.flatMap_cons] at hbytes
        simp only [List.append_assoc] at hbytes ⊢
        exact hbytes
      have hb_ok := checkFnMachBlock_of_bytes hbytes1 hboff_eq hblk
      unfold checkFnMachBlocks
      refine Bool.and_eq_true _ _ |>.mpr ⟨hb_ok, ?_⟩
      let pre' := pre ++ gap ++ bs
      have hlen' : pre'.length = pre.length + gap.length + bs.length := by
        simp only [pre', List.length_append, Nat.add_assoc]
      have hbytes' : atom.bytes = pre' ++ (chs.flatMap fun p => p.1 ++ p.2) ++ tail := by
        rw [List.flatMap_cons] at hbytes
        simp only [pre', List.append_assoc] at hbytes ⊢
        exact hbytes
      exact ih pre' hbytes' (by rw [hlen']; exact hoffs')

/-! ## 3. Per-Block `liftFnBlockFast` & `List.Forall₂` Composer -/

/-- Find the `BlockId` in a compact `offs : List Nat` whose entry equals `targetOff`.
    Uses 1-step `List.rec` (no `List.brecOn`) and primitive `Nat.beq`. -/
@[expose] def findBlockIdxByOffAux (targetOff : Nat) : Nat → List Nat → Option Nat
  | _, [] => none
  | idx, o :: rest =>
      match Nat.beq o targetOff with
      | true => some idx
      | false => findBlockIdxByOffAux targetOff (idx + 1) rest

@[expose] def findBlockIdxByOff (offs : List Nat) (targetOff : Nat) : Option Nat :=
  findBlockIdxByOffAux targetOff 0 offs

private theorem findBlockIdxByOffAux_map_helper (a b : Nat) :
    (a == b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · exact beq_false_of_ne (fun he => by rw [he, Nat.beq_refl] at h; cases h)
  · exact beq_iff_eq.mpr (Nat.eq_of_beq_eq_true h)

theorem findBlockIdxByOffAux_map (targetOff : Nat) :
    ∀ (idx : Nat) (bs : List FnMachBlock),
      findBlockIdxByOffAux targetOff idx (bs.map (·.startOff)) = findFnBlockByOffAux targetOff idx bs
  | _, [] => rfl
  | idx, b :: rest => by
      simp only [List.map_cons, findBlockIdxByOffAux, findFnBlockByOffAux, findBlockIdxByOffAux_map_helper]
      cases Nat.beq b.startOff targetOff
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact findBlockIdxByOffAux_map targetOff (idx + 1) rest
      · simp only [↓reduceIte]

theorem findBlockIdxByOff_map (m : FnMachCFG) (targetOff : Nat) :
    findBlockIdxByOff (m.blocks.map (·.startOff)) targetOff = m.findBlockByOff targetOff :=
  findBlockIdxByOffAux_map targetOff 0 m.blocks

@[expose] def listGetJoinFast {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetJoinFast xs n

@[expose] def listSetIfNoneFast {α : Type} (v : α) : List (Option α) → Nat → Option (List (Option α))
  | [], _ => none
  | none :: xs, 0 => some (some v :: xs)
  | some _ :: _, 0 => none
  | x :: xs, n + 1 =>
      match listSetIfNoneFast v xs n with
      | some xs' => some (x :: xs')
      | none => none

private theorem listGetJoinFast_eq {α : Type} : ∀ (xs : List (Option α)) (n : Nat),
    listGetJoinFast xs n = (xs[n]?).join
  | [], _ => rfl
  | none :: _, 0 => rfl
  | some _ :: _, 0 => rfl
  | _ :: xs, n + 1 => listGetJoinFast_eq xs n

private theorem listSetIfNoneFast_eq {α : Type} (v : α) : ∀ (xs : List (Option α)) (n : Nat),
    listSetIfNoneFast v xs n =
      if decide (n < xs.length) && ((xs[n]?).join).isNone then some (xs.set n (some v)) else none
  | [], _ => rfl
  | none :: _, 0 => rfl
  | some _ :: _, 0 => rfl
  | x :: xs, n + 1 => by
      simp only [listSetIfNoneFast, listSetIfNoneFast_eq v xs n,
        List.length_cons, List.getElem?_cons_succ, List.set_cons_succ]
      by_cases h : n < xs.length
      · simp only [h, Nat.add_lt_add_iff_right, decide_true, Bool.true_and,
          List.getElem?_eq_getElem, Option.join_some]
        cases xs[n] <;> rfl
      · simp [h]

/-- Single-traversal check-none-and-set on `RegTree (Option α)` (depth 0..4 unrolled, fallback at depth > 5). -/
@[expose] def rtSetIfNone0 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | t, idx =>
      match t.getRec (Nat.shiftRight idx 5) with
      | none => some (t.setRec (some v) (Nat.shiftRight idx 5))
      | some _ => none

@[expose] def rtSetIfNone1 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 16) 0 with
      | true => match rtSetIfNone0 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone0 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone2 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 8) 0 with
      | true => match rtSetIfNone1 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone1 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone3 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 4) 0 with
      | true => match rtSetIfNone2 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone2 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone4 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 2) 0 with
      | true => match rtSetIfNone3 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone3 v r idx with | some r' => some (.node l r') | none => none

@[expose] def rtSetIfNone5 {α : Type} (v : α) : RegTree (Option α) → Nat → Option (RegTree (Option α))
  | .leaf none, _ => some (.leaf (some v))
  | .leaf (some _), _ => none
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 1) 0 with
      | true => match rtSetIfNone4 v l idx with | some l' => some (.node l' r) | none => none
      | false => match rtSetIfNone4 v r idx with | some r' => some (.node l r') | none => none

private theorem rtSetIfNone0_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone0 v t idx = match t.get0 idx with | none => some (t.set0 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r => rfl

private theorem rtSetIfNone1_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone1 v t idx = match t.get1 idx with | none => some (t.set1 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone1 RegTree.get1 RegTree.set1; dsimp only []
      cases Nat.beq (Nat.land idx 16) 0 <;>
      · dsimp only []; rw [rtSetIfNone0_eq]; cases RegTree.get0 _ idx <;> rfl

private theorem rtSetIfNone2_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone2 v t idx = match t.get2 idx with | none => some (t.set2 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone2 RegTree.get2 RegTree.set2; dsimp only []
      cases Nat.beq (Nat.land idx 8) 0 <;>
      · dsimp only []; rw [rtSetIfNone1_eq]; cases RegTree.get1 _ idx <;> rfl

private theorem rtSetIfNone3_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone3 v t idx = match t.get3 idx with | none => some (t.set3 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone3 RegTree.get3 RegTree.set3; dsimp only []
      cases Nat.beq (Nat.land idx 4) 0 <;>
      · dsimp only []; rw [rtSetIfNone2_eq]; cases RegTree.get2 _ idx <;> rfl

private theorem rtSetIfNone4_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone4 v t idx = match t.get4 idx with | none => some (t.set4 (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone4 RegTree.get4 RegTree.set4; dsimp only []
      cases Nat.beq (Nat.land idx 2) 0 <;>
      · dsimp only []; rw [rtSetIfNone3_eq]; cases RegTree.get3 _ idx <;> rfl

private theorem rtSetIfNone5_eq {α : Type} (v : α) (t : RegTree (Option α)) (idx : Nat) :
    rtSetIfNone5 v t idx = match t.get idx with | none => some (t.set (some v) idx) | some _ => none := by
  cases t with
  | leaf o => cases o <;> rfl
  | node l r =>
      unfold rtSetIfNone5 RegTree.get RegTree.set; dsimp only []
      cases Nat.beq (Nat.land idx 1) 0 <;>
      · dsimp only []; rw [rtSetIfNone4_eq]; cases RegTree.get4 _ idx <;> rfl

private theorem bv5_beq_31_false_iff (r : BitVec 5) :
    Nat.beq r.toFin.val 31 = false ↔ r.toNat < 31 := by
  have hlt : r.toNat < 32 := r.isLt
  change Nat.beq r.toNat 31 = false ↔ r.toNat < 31
  cases h : Nat.beq r.toNat 31 with
  | true =>
      have heq : r.toNat = 31 := Nat.eq_of_beq_eq_true h
      simp [heq]
  | false =>
      have hne : r.toNat ≠ 31 := Nat.ne_of_beq_eq_false h
      simp; omega

/-- Raw `(gpr, slots)` initializer for `bin.symLocs`: avoids rebuilding `FnLiftState` per entry,
    skips `sv.isSymbolic` on `.savedCallee`, and uses 1-level `match loc`. -/
@[expose] def initSymLocsRaw : List (Loc × SymVal) →
    RegTree (Option SymVal) → List (Option SymVal) →
    Option (RegTree (Option SymVal) × List (Option SymVal))
  | [], gpr, slots => some (gpr, slots)
  | (loc, sv) :: rest, gpr, slots =>
      match loc with
      | .slot id =>
          match sv with
          | .savedCallee _ =>
              match listSetIfNoneFast sv slots id with
              | some s' => initSymLocsRaw rest gpr s'
              | none => none
          | _ =>
              match sv.isSymbolic with
              | false => none
              | true =>
                  match listSetIfNoneFast sv slots id with
                  | some s' => initSymLocsRaw rest gpr s'
                  | none => none
      | .gpr r =>
          let i := r.toFin.val
          match Nat.beq i 31 with
          | true => none
          | false =>
              match sv with
              | .savedCallee _ =>
                  match rtSetIfNone5 sv gpr i with
                  | some g' => initSymLocsRaw rest g' slots
                  | none => none
              | _ =>
                  match sv.isSymbolic with
                  | false => none
                  | true =>
                      match rtSetIfNone5 sv gpr i with
                      | some g' => initSymLocsRaw rest g' slots
                      | none => none
      | .vreg _ | .stackArg _ => none

private theorem initSymLocsRaw_eq (spOff : Int) (vreg : RegTree (Option Nat))
    (flags : Option Nat) (nextId : Nat) (revOps : List Op) (dSaved : BitVec 8) :
    ∀ (xs : List (Loc × SymVal)) (gpr : RegTree (Option SymVal)) (slots : List (Option SymVal)),
      (match initSymLocsRaw xs gpr slots with
       | some (g', s') => some ({ spOff, gpr := g', vreg, slots := s', flags, nextId, revOps, dSaved } : FnLiftState)
       | none => none) =
      initFnSymLocs xs { spOff, gpr, vreg, slots, flags, nextId, revOps, dSaved }
  | [], _, _ => rfl
  | (loc, sv) :: rest, gpr, slots => by
      cases loc with
      | slot id =>
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc, listSetIfNoneFast_eq]
          cases sv with
          | savedCallee c =>
              dsimp only [SymVal.isSymbolic]
              by_cases hlt : id < slots.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases slots[id] with
                | some _ => rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    exact initSymLocsRaw_eq spOff vreg flags nextId revOps dSaved rest gpr (slots.set id (some (.savedCallee c)))
              · simp [hlt]
          | ssa _ _ | codeTarget _ _ _ => simp [SymVal.isSymbolic]
          | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
              dsimp only [SymVal.isSymbolic]
              by_cases hlt : id < slots.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases slots[id] with
                | some _ => rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    exact initSymLocsRaw_eq spOff vreg flags nextId revOps dSaved rest gpr (slots.set id (some _))
              · simp [hlt]
      | gpr r =>
          have hto : r.toFin.val = r.toNat := rfl
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc, hto]
          cases h31 : Nat.beq r.toNat 31 with
          | true =>
              have hge : ¬(r.toNat < 31) := fun hlt => by
                have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
              cases sv <;> simp [SymVal.isSymbolic, hge]
          | false =>
              have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
              cases sv with
              | ssa _ _ | codeTarget _ _ _ => simp [SymVal.isSymbolic]
              | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
                  simp only [SymVal.isSymbolic, decide_eq_true hlt, ↓reduceIte, Bool.true_and, rtSetIfNone5_eq]
                  cases gpr.get r.toNat with
                  | some _ => rfl
                  | none =>
                      exact initSymLocsRaw_eq spOff vreg flags nextId revOps dSaved rest (gpr.set (some _) r.toNat) slots
      | vreg vr =>
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc]
          cases sv with
          | ssa _ _ | codeTarget _ _ _ => simp [SymVal.isSymbolic]
          | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
              have hv : vreg.get vr.toNat = none ∨ ∃ x, vreg.get vr.toNat = some x := by
                cases vreg.get vr.toNat <;> simp
              rcases hv with h | ⟨x, h⟩ <;> simp [SymVal.isSymbolic, h]
      | stackArg _ =>
          simp only [initSymLocsRaw, initFnSymLocs, FnLiftState.getLoc, FnLiftState.setLoc]
          cases sv <;> simp [SymVal.isSymbolic]

/-- Raw `(gpr, vreg, slots, sa)` fused initializer for `bin.ssaLocs` + `blockStackArgs`. -/
@[expose] def initSsaAndStackRaw : Nat → List (Loc × Ty) →
    RegTree (Option SymVal) → RegTree (Option Nat) → List (Option SymVal) → List (Option Nat) →
    Option (RegTree (Option SymVal) × RegTree (Option Nat) × List (Option SymVal) × List (Option Nat) × List Ty × Nat)
  | id, [], gpr, vreg, slots, sa => some (gpr, vreg, slots, sa, [], id)
  | id, (loc, ty) :: rest, gpr, vreg, slots, sa =>
      match loc with
      | .gpr r =>
          match ty with
          | .i64 | .i32 =>
              let i := r.toFin.val
              match Nat.beq i 31 with
              | true => none
              | false =>
                  match rtSetIfNone5 (.ssa id ty) gpr i with
                  | none => none
                  | some g' =>
                      match initSsaAndStackRaw (id + 1) rest g' vreg slots sa with
                      | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', ty :: tys, n)
                      | none => none
          | .v128 | .flags => none
      | .slot sid =>
          match ty with
          | .i64 | .i32 =>
              match listSetIfNoneFast (.ssa id ty) slots sid with
              | none => none
              | some s' =>
                  match initSsaAndStackRaw (id + 1) rest gpr vreg s' sa with
                  | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', ty :: tys, n)
                  | none => none
          | .v128 | .flags => none
      | .vreg vr =>
          match ty with
          | .v128 =>
              match rtSetIfNone5 id vreg vr.toFin.val with
              | none => none
              | some v' =>
                  match initSsaAndStackRaw (id + 1) rest gpr v' slots sa with
                  | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', .v128 :: tys, n)
                  | none => none
          | .i64 | .i32 | .flags => none
      | .stackArg idx =>
          match ty with
          | .i64 =>
              match listSetIfNoneFast id sa idx with
              | none => none
              | some sa' =>
                  match initSsaAndStackRaw (id + 1) rest gpr vreg slots sa' with
                  | some (g'', v'', s'', sa'', tys, n) => some (g'', v'', s'', sa'', .i64 :: tys, n)
                  | none => none
          | .i32 | .v128 | .flags => none

private theorem initSsaAndStackRaw_eq (spOff : Int) (flags : Option Nat) (nextId : Nat)
    (revOps : List Op) (dSaved : BitVec 8) :
    ∀ (id : Nat) (xs : List (Loc × Ty))
      (gpr : RegTree (Option SymVal)) (vreg : RegTree (Option Nat))
      (slots : List (Option SymVal)) (sa : List (Option Nat)),
      (match initSsaAndStackRaw id xs gpr vreg slots sa with
       | some (g', v', s', sa', tys, n) =>
           some (({ spOff, gpr := g', vreg := v', slots := s', flags, nextId, revOps, dSaved } : FnLiftState), sa', tys, n)
       | none => none) =
      match blockStackArgsAux xs id sa, initFnSsaLocs id xs { spOff, gpr, vreg, slots, flags, nextId, revOps, dSaved } with
      | some sa', some st' => some (st', sa', xs.map Prod.snd, id + xs.length)
      | _, _ => none
  | id, [], gpr, vreg, slots, sa => by simp [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
  | id, (loc, ty) :: rest, gpr, vreg, slots, sa => by
      cases loc with
      | stackArg idx =>
          cases ty with
          | i64 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, listSetIfNoneFast_eq]
              by_cases hlt : idx < sa.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases sa[idx] with
                | some _ => rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved (id + 1) rest gpr vreg slots (sa.set idx (some id))
                    cases hr : initSsaAndStackRaw (id + 1) rest gpr vreg slots (sa.set idx (some id)) with
                    | none =>
                        rw [hr] at ih; dsimp only [] at ih
                        cases hb : blockStackArgsAux rest (id + 1) (sa.set idx (some id)) <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                    | some p =>
                        rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                        rw [hr] at ih; dsimp only [] at ih
                        cases hb : blockStackArgsAux rest (id + 1) (sa.set idx (some id)) <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                        rcases ih with ⟨rfl, rfl, rfl, hn⟩
                        exact ⟨rfl, rfl, rfl, by omega⟩
              · simp [hlt]
          | i32 | v128 | flags => rfl
      | gpr r =>
          have hto : r.toFin.val = r.toNat := rfl
          cases ty with
          | i64 | i32 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, FnLiftState.getLoc, FnLiftState.setLoc, hto]
              cases h31 : Nat.beq r.toNat 31 with
              | true =>
                  have hge : ¬(r.toNat < 31) := fun hlt => by
                    have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
                  simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Bool.and_true]
                  cases blockStackArgsAux rest (id + 1) sa <;> rfl
              | false =>
                  have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
                  simp only [decide_eq_true hlt, ↓reduceIte, Bool.true_and, rtSetIfNone5_eq]
                  cases gpr.get r.toNat with
                  | some _ => cases blockStackArgsAux rest (id + 1) sa <;> rfl
                  | none =>
                      generalize hgv : (gpr.set _ r.toNat) = g1
                      have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved (id + 1) rest g1 vreg slots sa
                      cases hr : initSsaAndStackRaw (id + 1) rest g1 vreg slots sa with
                      | none =>
                          cases hb : blockStackArgsAux rest (id + 1) sa <;>
                          cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                      | some p =>
                          rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                          cases hb : blockStackArgsAux rest (id + 1) sa <;>
                          cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                          rcases ih with ⟨rfl, rfl, rfl, hn⟩
                          exact ⟨rfl, rfl, rfl, by omega⟩
          | v128 | flags =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
              cases blockStackArgsAux rest (id + 1) sa <;> rfl
      | slot sid =>
          cases ty with
          | i64 | i32 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, FnLiftState.getLoc, FnLiftState.setLoc, listSetIfNoneFast_eq]
              by_cases hlt : sid < slots.length
              · simp only [hlt, decide_true, Bool.true_and, List.getElem?_eq_getElem, Option.join_some]
                cases slots[sid] with
                | some _ => cases blockStackArgsAux rest (id + 1) sa <;> rfl
                | none =>
                    simp only [Option.isNone_none, ↓reduceIte]
                    generalize hsv : (slots.set sid _) = s1
                    have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved (id + 1) rest gpr vreg s1 sa
                    cases hr : initSsaAndStackRaw (id + 1) rest gpr vreg s1 sa with
                    | none =>
                        cases hb : blockStackArgsAux rest (id + 1) sa <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                    | some p =>
                        rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                        cases hb : blockStackArgsAux rest (id + 1) sa <;>
                        cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hr, hb, hs] at ih ⊢
                        rcases ih with ⟨rfl, rfl, rfl, hn⟩
                        exact ⟨rfl, rfl, rfl, by omega⟩
              · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
                  List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.join_none, Option.isNone_none, Bool.and_true]
                cases blockStackArgsAux rest (id + 1) sa <;> rfl
          | v128 | flags =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
              cases blockStackArgsAux rest (id + 1) sa <;> rfl
      | vreg vr =>
          have hto : vr.toFin.val = vr.toNat := rfl
          cases ty with
          | v128 =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs, FnLiftState.getLoc, FnLiftState.setLoc, hto, rtSetIfNone5_eq]
              have hv : vreg.get vr.toNat = none ∨ ∃ x, vreg.get vr.toNat = some x := by
                cases vreg.get vr.toNat <;> simp
              rcases hv with h | ⟨x, h⟩
              · simp only [h, Option.map_none, Option.isNone_none, Bool.and_true, ↓reduceIte]
                have ih := initSsaAndStackRaw_eq spOff flags nextId revOps dSaved (id + 1) rest gpr (vreg.set (some id) vr.toNat) slots sa
                cases hr : initSsaAndStackRaw (id + 1) rest gpr (vreg.set (some id) vr.toNat) slots sa with
                | none =>
                    rw [hr] at ih; dsimp only [] at ih
                    cases hb : blockStackArgsAux rest (id + 1) sa <;>
                    cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                | some p =>
                    rcases p with ⟨g'', v'', s'', sa'', tys, n⟩
                    rw [hr] at ih; dsimp only [] at ih
                    cases hb : blockStackArgsAux rest (id + 1) sa <;>
                    cases hs : initFnSsaLocs (id + 1) rest _ <;> simp [hb, hs] at ih ⊢
                    rcases ih with ⟨rfl, rfl, rfl, hn⟩
                    exact ⟨rfl, rfl, rfl, by omega⟩
              · simp only [h, Option.map_some, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                cases blockStackArgsAux rest (id + 1) sa <;> rfl
          | i64 | i32 | flags =>
              simp only [initSsaAndStackRaw, blockStackArgsAux, initFnSsaLocs]
              cases blockStackArgsAux rest (id + 1) sa <;> rfl

@[expose] def checkSpOffFast (frameSize : Nat) : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_ + 1) => false
  | .negSucc k => Nat.ble (k + 1) frameSize && Nat.beq ((k + 1) % 16) 0

private theorem checkSpOffFast_eq (frameSize : Nat) (spOff : Int) :
    checkSpOffFast frameSize spOff =
      (decide (-(Int.ofNat frameSize) ≤ spOff) && decide (spOff ≤ 0) && (spOff % 16 == 0)) := by
  cases spOff with
  | ofNat n =>
      cases n with
      | zero => simp [checkSpOffFast]
      | succ k =>
          simp only [checkSpOffFast, Int.ofNat_eq_natCast]
          have hgt : ¬(((k + 1 : Nat) : Int) ≤ 0) := by omega
          rw [decide_eq_false hgt, Bool.and_false, Bool.false_and]
  | negSucc k =>
      have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
      simp only [checkSpOffFast, hneg, Int.ofNat_eq_natCast]
      have hle0 : -((k + 1 : Nat) : Int) ≤ 0 := by omega
      have hge : Nat.ble (k + 1) frameSize = decide (-(frameSize : Int) ≤ -((k + 1 : Nat) : Int)) := by
        rw [nat_ble_eq_decide]
        by_cases h : k + 1 ≤ frameSize
        · have h' : -(frameSize : Int) ≤ -((k + 1 : Nat) : Int) := by omega
          rw [decide_eq_true h, decide_eq_true h']
        · have h' : ¬(-(frameSize : Int) ≤ -((k + 1 : Nat) : Int)) := by omega
          rw [decide_eq_false h, decide_eq_false h']
      have hmod : Nat.beq ((k + 1) % 16) 0 = (-((k + 1 : Nat) : Int) % 16 == 0) := by
        cases hm : Nat.beq ((k + 1) % 16) 0 with
        | true =>
            have h0 : (k + 1) % 16 = 0 := Nat.eq_of_beq_eq_true hm
            have hi0 : -((k + 1 : Nat) : Int) % 16 = 0 := by omega
            exact (beq_iff_eq.mpr hi0).symm
        | false =>
            have hne : (k + 1) % 16 ≠ 0 := Nat.ne_of_beq_eq_false hm
            have hine : -((k + 1 : Nat) : Int) % 16 ≠ 0 := by omega
            exact (beq_false_of_ne hine).symm
      rw [hge, hmod, decide_eq_true hle0, Bool.and_true]

/-- Fused single-pass `initFnBlockState` + `blockStackArgs` using raw `(gpr, vreg, slots, sa)`
    state (constructs `FnLiftState` once, eliminates duplicate `blockStackArgs`, double
    `getLoc`/`setLoc` walks, and `Int` `Decidable` proofs). -/
@[expose] def initFnBlockStateFast (lay : FrameLayout) (bin : FnBlockInHint) :
    Option (FnLiftState × List (Option Nat) × List Ty) :=
  match checkSpOffFast lay.frameSize bin.spOff with
  | false => none
  | true =>
      match initSymLocsRaw bin.symLocs (RegTree.mk32 none) (List.replicate lay.numSlots none) with
      | none => none
      | some (g1, s1) =>
          match initSsaAndStackRaw 0 bin.ssaLocs g1 (RegTree.mk32 none) s1 (List.replicate lay.numStackArgs none) with
          | none => none
          | some (g2, v2, s2, sa, regTys, n) =>
              match bin.hasFlags with
              | true =>
                  some ({ spOff := bin.spOff, gpr := g2, vreg := v2, slots := s2,
                          flags := some n, nextId := n + 1, revOps := [], dSaved := bin.dSaved },
                        sa, regTys ++ [.flags])
              | false =>
                  some ({ spOff := bin.spOff, gpr := g2, vreg := v2, slots := s2,
                          flags := none, nextId := n, revOps := [], dSaved := bin.dSaved },
                        sa, regTys)

private theorem initFnBlockStateFast_eq (lay : FrameLayout) (bin : FnBlockInHint) :
    initFnBlockStateFast lay bin =
      (do let (st0, paramTys) ← initFnBlockState lay bin
          let stackArgs ← blockStackArgs lay bin
          some (st0, stackArgs, paramTys)) := by
  simp only [initFnBlockStateFast, initFnBlockState, blockStackArgs, checkSpOffFast_eq,
    Bind.bind, Option.bind]
  cases (decide (-(Int.ofNat lay.frameSize) ≤ bin.spOff) && decide (bin.spOff ≤ 0) && (bin.spOff % 16 == 0)) with
  | false => rfl
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsymEq := initSymLocsRaw_eq bin.spOff (RegTree.mk32 none) none 0 [] bin.dSaved
        bin.symLocs (RegTree.mk32 none) (List.replicate lay.numSlots none)
      rw [← hsymEq]
      cases initSymLocsRaw bin.symLocs (RegTree.mk32 none) (List.replicate lay.numSlots none) with
      | none => cases blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;> rfl
      | some gs =>
          rcases gs with ⟨g1, s1⟩
          dsimp only []
          have hssaEq := initSsaAndStackRaw_eq bin.spOff none 0 [] bin.dSaved 0 bin.ssaLocs
            g1 (RegTree.mk32 none) s1 (List.replicate lay.numStackArgs none)
          cases hr : initSsaAndStackRaw 0 bin.ssaLocs g1 (RegTree.mk32 none) s1 (List.replicate lay.numStackArgs none) with
          | none =>
              rw [hr] at hssaEq; dsimp only [] at hssaEq
              cases hb : blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;>
              cases hs : initFnSsaLocs 0 bin.ssaLocs _ <;> simp [hb, hs] at hssaEq ⊢
          | some p =>
              rcases p with ⟨g2, v2, s2, sa, regTys, n⟩
              rw [hr] at hssaEq; dsimp only [] at hssaEq
              cases hb : blockStackArgsAux bin.ssaLocs 0 (List.replicate lay.numStackArgs none) <;>
              cases hs : initFnSsaLocs 0 bin.ssaLocs _ <;> simp [hb, hs] at hssaEq ⊢
              rcases hssaEq with ⟨hst, hsa, htys, hn⟩
              subst hst hsa htys hn
              cases bin.hasFlags <;> simp

/-- Raw `(gpr, slots)` symbolic location checker: inlines `.savedCallee` matching (skipping
    `FnLiftState.getLoc`, `SymVal.isSymbolic`, and `SymVal.beq` on ~99% of entries). -/
@[expose] def checkSymLocsRaw (gpr : RegTree (Option SymVal)) (slots : List (Option SymVal)) :
    List (Loc × SymVal) → Bool
  | [] => true
  | (loc, sv) :: rest =>
      match loc with
      | .slot id =>
          match listGetJoinFast slots id with
          | none => false
          | some sv' =>
              match sv with
              | .savedCallee c =>
                  match sv' with
                  | .savedCallee c' =>
                      match CalleeReg.beq c' c with
                      | true => checkSymLocsRaw gpr slots rest
                      | false => false
                  | _ => false
              | _ =>
                  match sv.isSymbolic with
                  | true =>
                      match SymVal.beq sv' sv with
                      | true => checkSymLocsRaw gpr slots rest
                      | false => false
                  | false => false
      | .gpr r =>
          let i := r.toFin.val
          match Nat.beq i 31 with
          | true => false
          | false =>
              match gpr.get i with
              | none => false
              | some sv' =>
                  match sv with
                  | .savedCallee c =>
                      match sv' with
                      | .savedCallee c' =>
                          match CalleeReg.beq c' c with
                          | true => checkSymLocsRaw gpr slots rest
                          | false => false
                      | _ => false
                  | _ =>
                      match sv.isSymbolic with
                      | true =>
                          match SymVal.beq sv' sv with
                          | true => checkSymLocsRaw gpr slots rest
                          | false => false
                      | false => false
      | .vreg _ | .stackArg _ => false

private theorem checkSymLocsRaw_eq (st : FnLiftState) : ∀ xs : List (Loc × SymVal),
    checkSymLocsRaw st.gpr st.slots xs = checkSymLocs st xs
  | [] => rfl
  | (loc, sv) :: rest => by
      cases loc with
      | slot id =>
          unfold checkSymLocsRaw checkSymLocs
          dsimp only [FnLiftState.getLoc]
          rw [listGetJoinFast_eq]
          cases (st.slots[id]?).join with
          | none => cases sv.isSymbolic <;> rfl
          | some sv' =>
              cases sv with
              | savedCallee c =>
                  cases sv' with
                  | savedCallee c' =>
                      change (match CalleeReg.beq c' c with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                        (true && CalleeReg.beq c' c && checkSymLocs st rest)
                      cases CalleeReg.beq c' c with
                      | false => rfl
                      | true => simpa using checkSymLocsRaw_eq st rest
                  | ssa _ _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => rfl
              | ssa _ _ | codeTarget _ _ _ => rfl
              | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
                  dsimp only [SymVal.isSymbolic]
                  change (match SymVal.beq sv' _ with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                    (true && SymVal.beq sv' _ && checkSymLocs st rest)
                  cases SymVal.beq sv' _ with
                  | false => rfl
                  | true => simpa using checkSymLocsRaw_eq st rest
      | gpr r =>
          have hto : r.toFin.val = r.toNat := rfl
          unfold checkSymLocsRaw checkSymLocs
          simp only [FnLiftState.getLoc, hto]
          cases h31 : Nat.beq r.toNat 31 with
          | true =>
              have hge : ¬(r.toNat < 31) := fun hlt => by
                have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
              simp [hge]
          | false =>
              have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
              simp only [decide_eq_true hlt, ↓reduceIte]
              cases st.gpr.get r.toNat with
              | none => cases sv.isSymbolic <;> rfl
              | some sv' =>
                  cases sv with
                  | savedCallee c =>
                      cases sv' with
                      | savedCallee c' =>
                          change (match CalleeReg.beq c' c with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                            (true && CalleeReg.beq c' c && checkSymLocs st rest)
                          cases CalleeReg.beq c' c with
                          | false => rfl
                          | true => simpa using checkSymLocsRaw_eq st rest
                      | ssa _ _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => rfl
                  | ssa _ _ | codeTarget _ _ _ => rfl
                  | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ =>
                      dsimp only [SymVal.isSymbolic]
                      change (match SymVal.beq sv' _ with | true => checkSymLocsRaw st.gpr st.slots rest | false => false) =
                        (true && SymVal.beq sv' _ && checkSymLocs st rest)
                      cases SymVal.beq sv' _ with
                      | false => rfl
                      | true => simpa using checkSymLocsRaw_eq st rest
      | vreg vr =>
          unfold checkSymLocsRaw checkSymLocs
          dsimp only [FnLiftState.getLoc]
          cases st.vreg.get vr.toNat with
          | none => cases sv.isSymbolic <;> rfl
          | some id => cases sv <;> rfl
      | stackArg _ =>
          unfold checkSymLocsRaw checkSymLocs
          cases sv.isSymbolic <;> rfl

@[expose] def liftReadLocListFast (lay : FrameLayout) (st : FnLiftState) :
    List (Loc × Ty) → List (Option Nat) → Option (List Nat × FnLiftState)
  | [], _ => some ([], st)
  | (loc, ty) :: rest, sa =>
      match loc with
      | .gpr r =>
          let i := r.toFin.val
          match Nat.beq i 31 with
          | true => none
          | false =>
              match ty with
              | .i64 =>
                  match st.gpr.get i with
                  | some (.ssa id .i64) =>
                      match liftReadLocListFast lay st rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | some sv =>
                      match materialize64 lay st sv with
                      | some (id, st1) =>
                          match liftReadLocListFast lay st1 rest sa with
                          | some (restIds, st2) => some (id :: restIds, st2)
                          | none => none
                      | none => none
                  | none =>
                      let (id, st1) := st.pushOp .undef64
                      match liftReadLocListFast lay st1 rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
              | .i32 =>
                  match st.gpr.get i with
                  | some (.ssa id .i32) =>
                      match liftReadLocListFast lay st rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | some sv =>
                      match materialize32 st sv with
                      | some (id, st1) =>
                          match liftReadLocListFast lay st1 rest sa with
                          | some (restIds, st2) => some (id :: restIds, st2)
                          | none => none
                      | none => none
                  | none => none
              | .v128 =>
                  match st.gpr.get i with
                  | some (.ssa id .v128) =>
                      match liftReadLocListFast lay st rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | _ => none
              | .flags => none
      | .slot sid =>
          match ty with
          | .i64 =>
              match listGetJoinFast st.slots sid with
              | some (.ssa id .i64) =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | some (.ssa _ .i32) => none
              | some sv =>
                  match materialize64 lay st sv with
                  | some (id, st1) =>
                      match liftReadLocListFast lay st1 rest sa with
                      | some (restIds, st2) => some (id :: restIds, st2)
                      | none => none
                  | none => none
              | none => none
          | .i32 =>
              match listGetJoinFast st.slots sid with
              | some (.ssa id .i32) =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | _ => none
          | .v128 =>
              match listGetJoinFast st.slots sid with
              | some (.ssa id .v128) =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | _ => none
          | .flags => none
      | .vreg vr =>
          match ty with
          | .v128 =>
              match st.vreg.get vr.toFin.val with
              | some id =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
              | none =>
                  let (lo, st1) := st.pushOp .undef64
                  let (hi, st2) := st1.pushOp .undef64
                  let (v0, st3) := st2.emit1 .fmovDFrom64 lo
                  let (id, st4) := st3.emit2 .fmovHiDFrom64 v0 hi
                  match liftReadLocListFast lay st4 rest sa with
                  | some (restIds, st5) => some (id :: restIds, st5)
                  | none => none
          | .i64 | .i32 | .flags => none
      | .stackArg idx =>
          match ty with
          | .i64 =>
              match listGetJoinFast sa idx with
              | none => none
              | some id =>
                  match liftReadLocListFast lay st rest sa with
                  | some (restIds, st2) => some (id :: restIds, st2)
                  | none => none
          | .i32 | .v128 | .flags => none

private theorem liftReadLocListFast_eq (lay : FrameLayout) :
    ∀ (st : FnLiftState) (xs : List (Loc × Ty)) (sa : List (Option Nat)),
      liftReadLocListFast lay st xs sa = liftReadLocList lay st xs sa
  | _, [], _ => rfl
  | st, (.stackArg idx, ty) :: rest, sa => by
      cases ty with
      | i64 =>
          simp only [liftReadLocListFast, liftReadLocList, listGetJoinFast_eq, Bind.bind, Option.bind]
          cases (sa[idx]?).join with
          | none => rfl
          | some id =>
              simp only [liftReadLocListFast_eq lay st rest sa]
              cases liftReadLocList lay st rest sa <;> rfl
      | i32 | v128 | flags => rfl
  | st, (.gpr r, ty) :: rest, sa => by
      have hto : r.toFin.val = r.toNat := rfl
      simp only [liftReadLocListFast, liftReadLocList, FnLiftState.getLoc, hto, Bind.bind, Option.bind]
      cases h31 : Nat.beq r.toNat 31 with
      | true =>
          have hge : ¬(r.toNat < 31) := fun hlt => by
            have := (bv5_beq_31_false_iff r).mpr hlt; rw [hto] at this; rw [this] at h31; cases h31
          cases ty <;> simp [hge]
      | false =>
          have hlt : r.toNat < 31 := (bv5_beq_31_false_iff r).mp (by rwa [hto])
          simp only [decide_eq_true hlt, ↓reduceIte]
          cases ty with
          | i64 =>
              cases st.gpr.get r.toNat with
              | none =>
                  simp only [hlt, ↓reduceIte, liftReadLocListFast_eq]
                  cases liftReadLocList lay (st.pushOp .undef64).2 rest sa <;> rfl
              | some sv =>
                  cases sv with
                  | ssa id t =>
                      cases t with
                      | i64 =>
                          simp only [materialize64, liftReadLocListFast_eq]
                          cases liftReadLocList lay st rest sa <;> rfl
                      | i32 | v128 | flags =>
                          dsimp only []
                          cases materialize64 lay st _ with
                          | none => rfl
                          | some p =>
                              rcases p with ⟨id', st1⟩
                              simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
                  | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
                      dsimp only []
                      cases materialize64 lay st _ with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨id', st1⟩
                          simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
          | i32 =>
              cases st.gpr.get r.toNat with
              | none => rfl
              | some sv =>
                  cases sv with
                  | ssa id t =>
                      cases t with
                      | i32 =>
                          simp only [materialize32, liftReadLocListFast_eq]
                          cases liftReadLocList lay st rest sa <;> rfl
                      | i64 | v128 | flags =>
                          dsimp only []
                          cases materialize32 st _ with
                          | none => rfl
                          | some p =>
                              rcases p with ⟨id', st1⟩
                              simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
                  | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
                      dsimp only []
                      cases materialize32 st _ with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨id', st1⟩
                          simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
          | v128 =>
              cases st.gpr.get r.toNat with
              | none => rfl
              | some sv =>
                  cases sv with
                  | ssa _ t =>
                      cases t with
                      | v128 => simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st rest sa <;> rfl
                      | _ => rfl
                  | _ => rfl
          | flags => cases st.gpr.get r.toNat <;> rfl
  | st, (.slot sid, ty) :: rest, sa => by
      simp only [liftReadLocListFast, liftReadLocList, FnLiftState.getLoc, listGetJoinFast_eq, Bind.bind, Option.bind]
      cases ty with
      | i64 =>
          cases (st.slots[sid]?).join with
          | none => rfl
          | some sv =>
              cases sv with
              | ssa _ t =>
                  cases t with
                  | i64 =>
                      simp only [materialize64, liftReadLocListFast_eq]
                      cases liftReadLocList lay st rest sa <;> rfl
                  | i32 => rfl
                  | v128 | flags =>
                      dsimp only []
                      cases materialize64 lay st _ with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨id', st1⟩
                          simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
              | savedCallee _ | savedD _ | entrySp _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
                  dsimp only []
                  cases materialize64 lay st _ with
                  | none => rfl
                  | some p =>
                      rcases p with ⟨id', st1⟩
                      simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st1 rest sa <;> rfl
      | i32 =>
          cases (st.slots[sid]?).join with
          | none => rfl
          | some sv =>
              cases sv with
              | ssa _ t =>
                  cases t with
                  | i32 => simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st rest sa <;> rfl
                  | _ => rfl
              | _ => rfl
      | v128 =>
          cases (st.slots[sid]?).join with
          | none => rfl
          | some sv =>
              cases sv with
              | ssa _ t =>
                  cases t with
                  | v128 => simp only [liftReadLocListFast_eq]; cases liftReadLocList lay st rest sa <;> rfl
                  | _ => rfl
              | _ => rfl
      | flags => cases (st.slots[sid]?).join <;> rfl
  | st, (.vreg vr, ty) :: rest, sa => by
      have hto : vr.toFin.val = vr.toNat := rfl
      simp only [liftReadLocListFast, liftReadLocList, FnLiftState.getLoc, hto, Bind.bind, Option.bind]
      cases ty with
      | v128 =>
          cases st.vreg.get vr.toNat with
          | none =>
              simp only [liftReadLocListFast_eq]
              cases liftReadLocList lay _ rest sa <;> rfl
          | some id =>
              simp only [Option.map_some, liftReadLocListFast_eq]
              cases liftReadLocList lay st rest sa <;> rfl
      | i64 => cases st.vreg.get vr.toNat <;> rfl
      | i32 => cases st.vreg.get vr.toNat <;> rfl
      | flags => cases st.vreg.get vr.toNat <;> rfl

@[expose] def mapToDeBruijn (nextId : Nat) : List Nat → List Nat
  | [] => []
  | id :: rest => (nextId - 1 - id) :: mapToDeBruijn nextId rest

@[expose] def mapToDeBruijnSnoc (nextId fId : Nat) : List Nat → List Nat
  | [] => [nextId - 1 - fId]
  | id :: rest => (nextId - 1 - id) :: mapToDeBruijnSnoc nextId fId rest

private theorem mapToDeBruijn_eq (nextId : Nat) : ∀ xs : List Nat,
    mapToDeBruijn nextId xs = xs.map (toDeBruijn nextId)
  | [] => rfl
  | id :: rest => by unfold mapToDeBruijn toDeBruijn; rw [mapToDeBruijn_eq nextId rest]; rfl

private theorem mapToDeBruijnSnoc_eq (nextId fId : Nat) : ∀ xs : List Nat,
    mapToDeBruijnSnoc nextId fId xs = (xs ++ [fId]).map (toDeBruijn nextId)
  | [] => rfl
  | id :: rest => by unfold mapToDeBruijnSnoc toDeBruijn; rw [mapToDeBruijnSnoc_eq nextId fId rest]; rfl

/-- Fast `liftFnJumpArgs` using `listGetFast`, `fastIntBeq`, `Nat.land`, `checkSymLocsFast`,
    `liftReadLocListFast`, and direct `match` (zero `do`/`Bind.bind` dispatch). -/
@[expose] def liftFnJumpArgsFast (hints : FnHints) (st : FnLiftState) (bid : Nat)
    (stackArgs : List (Option Nat) := []) : Option (List Nat × FnLiftState) :=
  match listGetFast hints.blockIns bid with
  | none => none
  | some bin =>
      match fastIntBeq st.spOff bin.spOff with
      | false => none
      | true =>
          match Nat.beq (Nat.land st.dSaved.toNat bin.dSaved.toNat) bin.dSaved.toNat with
          | false => none
          | true =>
              match checkSymLocsRaw st.gpr st.slots bin.symLocs with
              | false => none
              | true =>
                  match liftReadLocListFast hints.layout st bin.ssaLocs stackArgs with
                  | none => none
                  | some (ssaIds, st1) =>
                      match bin.hasFlags with
                      | true =>
                          match st1.flags with
                          | none => none
                          | some fId => some (mapToDeBruijnSnoc st1.nextId fId ssaIds, st1)
                      | false => some (mapToDeBruijn st1.nextId ssaIds, st1)

private theorem dSaved_mask_eq (a b : BitVec 8) :
    Nat.beq (Nat.land a.toNat b.toNat) b.toNat = ((a &&& b) == b) := by
  cases h : Nat.beq (Nat.land a.toNat b.toNat) b.toNat with
  | true =>
      have heq : a &&& b = b := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and]; exact Nat.eq_of_beq_eq_true h)
      simp [heq]
  | false =>
      have hne : a &&& b ≠ b := fun heq => by
        have := congrArg BitVec.toNat heq; rw [BitVec.toNat_and] at this
        exact Nat.ne_of_beq_eq_false h this
      exact (beq_false_of_ne hne).symm

private theorem liftFnJumpArgsFast_eq (hints : FnHints) (st : FnLiftState) (bid : Nat)
    (stackArgs : List (Option Nat)) :
    liftFnJumpArgsFast hints st bid stackArgs = liftFnJumpArgs hints st bid stackArgs := by
  simp only [liftFnJumpArgsFast, liftFnJumpArgs, listGetFast_eq, Bind.bind, Option.bind]
  cases hints.blockIns[bid]? with
  | none => rfl
  | some bin =>
      simp only [fastIntBeq_eq, dSaved_mask_eq, checkSymLocsRaw_eq, liftReadLocListFast_eq, bne]
      by_cases hsp : (st.spOff == bin.spOff) = true
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : ((st.dSaved &&& bin.dSaved) == bin.dSaved) = true
        · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : checkSymLocs st bin.symLocs = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases liftReadLocList hints.layout st bin.ssaLocs stackArgs with
            | none => rfl
            | some p =>
                rcases p with ⟨ssaIds, st1⟩
                dsimp only []
                cases bin.hasFlags with
                | false => simp only [mapToDeBruijn_eq]; rfl
                | true =>
                    dsimp only []
                    cases st1.flags with
                    | none => rfl
                    | some fId => simp only [mapToDeBruijnSnoc_eq]; rfl
          · have hcf : checkSymLocs st bin.symLocs = false := Bool.eq_false_iff.mpr hc
            simp [hcf]
        · have hdf : ((st.dSaved &&& bin.dSaved) == bin.dSaved) = false := Bool.eq_false_iff.mpr hd
          simp [hdf]
      · have hspf : (st.spOff == bin.spOff) = false := Bool.eq_false_iff.mpr hsp
        simp [hspf]

@[expose] def checkCalleeListFast (gpr : RegTree (Option SymVal)) : List CalleeReg → Bool
  | [] => true
  | c :: rest =>
      match gpr.get c.toIdx.toNat with
      | some (.savedCallee c') =>
          match CalleeReg.beq c' c with
          | true => checkCalleeListFast gpr rest
          | false => false
      | _ => false

@[expose] def checkAllCalleeRestoredFast (st : FnLiftState) (flavor : AtomSep.AbiFlavor) : Bool :=
  match Nat.beq st.dSaved.toNat 0xff with
  | false => false
  | true => checkCalleeListFast st.gpr (CalleeReg.allFor flavor)

private theorem checkCalleeListFast_eq (gpr : RegTree (Option SymVal)) : ∀ cs : List CalleeReg,
    checkCalleeListFast gpr cs = cs.all (fun c => gpr.get c.toIdx.toNat == some (.savedCallee c))
  | [] => rfl
  | c :: rest => by
      simp only [checkCalleeListFast, List.all_cons]
      cases gpr.get c.toIdx.toNat with
      | none => rfl
      | some sv =>
          cases sv with
          | savedCallee c' =>
              change (match CalleeReg.beq c' c with | true => checkCalleeListFast gpr rest | false => false) =
                (CalleeReg.beq c' c && rest.all _)
              cases CalleeReg.beq c' c with
              | false => rfl
              | true => simpa using checkCalleeListFast_eq gpr rest
          | _ => rfl

private theorem checkAllCalleeRestoredFast_eq (st : FnLiftState) (flavor : AtomSep.AbiFlavor) :
    checkAllCalleeRestoredFast st flavor = checkAllCalleeRestored st flavor := by
  unfold checkAllCalleeRestoredFast checkAllCalleeRestored
  rw [checkCalleeListFast_eq]
  cases h : Nat.beq st.dSaved.toNat 0xff with
  | true =>
      have heq : st.dSaved = 0xff#8 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)
      simp [heq]
  | false =>
      have hne : st.dSaved ≠ 0xff#8 := fun heq => Nat.ne_of_beq_eq_false h (congrArg BitVec.toNat heq)
      simp [beq_false_of_ne hne]

@[expose] def shiftNatList (shift : Nat) : List Nat → List Nat
  | [] => []
  | d :: rest => (d + shift) :: shiftNatList shift rest

private theorem shiftNatList_eq (shift : Nat) : ∀ xs : List Nat,
    shiftNatList shift xs = xs.map (fun d => d + shift)
  | [] => rfl
  | d :: rest => by unfold shiftNatList; rw [shiftNatList_eq shift rest]; rfl

@[expose] def resolveFnBranchTargetFast (offs : List Nat) (pcOff : Nat) (imm : BitVec 64) : Option Nat :=
  findBlockIdxByOff offs (Nat.land (pcOff + imm.toNat) 0xffffffffffffffff)

private theorem resolveFnBranchTargetFast_toNat (pcOff : Nat) (imm : BitVec 64) :
    Nat.land (pcOff + imm.toNat) 0xffffffffffffffff = (BitVec.ofNat 64 pcOff + imm).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (pcOff + imm.toNat) &&& (2 ^ 64 - 1) = (pcOff % 2 ^ 64 + imm.toNat) % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod, Nat.mod_eq_of_lt imm.isLt]

/-- Closed-branch helpers for `liftFnTermFast` so `Instr.casesOn` does not substitute
    `(offs, hints, st, termOff, flavor, stackArgs)` into unused branches during kernel reduction. -/
@[expose] def liftTermNone (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match findBlockIdxByOff offs termOff with
  | none => none
  | some tgt =>
      match liftFnJumpArgsFast hints st tgt stackArgs with
      | some (args, st1) => some (.jump tgt args, st1)
      | none => none

@[expose] def liftTermRet (r : Reg) (offs : List Nat) (hints : FnHints) (st : FnLiftState)
    (_termOff : Nat) (flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option (Term × FnLiftState) :=
  let _ := offs
  match r with
  | .gpr 30#5 =>
      match fastIntBeq st.spOff 0 with
      | false => none
      | true =>
          match checkAllCalleeRestoredFast st flavor with
          | false => none
          | true =>
              match liftFnReadRetRegs hints.layout st hints.retRegs with
              | none => none
              | some (retIds, st1) =>
                  match hints.retVRegs with
                  | [] => some (.ret (mapToDeBruijn st1.nextId retIds), st1)
                  | vrs =>
                      match liftFnReadRetVRegs st1 vrs with
                      | none => none
                      | some retVIds => some (.ret (mapToDeBruijn st1.nextId (retIds ++ retVIds)), st1)
  | _ => none

@[expose] def liftTermB (imm : BitVec 64) (offs : List Nat) (hints : FnHints) (st : FnLiftState)
    (termOff : Nat) (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option (Term × FnLiftState) :=
  match resolveFnBranchTargetFast offs termOff imm with
  | none => none
  | some tgt =>
      match liftFnJumpArgsFast hints st tgt stackArgs with
      | some (args, st1) => some (.jump tgt args, st1)
      | none => none

@[expose] def liftTermBCond (cond : CondCode) (imm : BitVec 64) (offs : List Nat) (hints : FnHints)
    (st : FnLiftState) (termOff : Nat) (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option (Term × FnLiftState) :=
  match st.flags with
  | none => none
  | some fId =>
      match resolveFnBranchTargetFast offs termOff imm with
      | none => none
      | some tBid =>
          match findBlockIdxByOff offs (termOff + 4) with
          | none => none
          | some fBid =>
              match liftFnJumpArgsFast hints st tBid stackArgs with
              | none => none
              | some (tArgs, st1) =>
                  match liftFnJumpArgsFast hints st1 fBid stackArgs with
                  | none => none
                  | some (fArgs, st2) =>
                      let shift := st2.nextId - st1.nextId
                      let tArgsShifted := match Nat.beq shift 0 with | true => tArgs | false => shiftNatList shift tArgs
                      some (.condBr (.flags cond (st2.nextId - 1 - fId)) tBid tArgsShifted fBid fArgs, st2)

@[expose] def liftTermCbz (w : RegWidth) (isNonZero : Bool) (rt : Reg) (imm : BitVec 64)
    (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match st.readRegW hints.layout w rt with
  | none => none
  | some (vId, st0) =>
      match resolveFnBranchTargetFast offs termOff imm with
      | none => none
      | some tBid =>
          match findBlockIdxByOff offs (termOff + 4) with
          | none => none
          | some fBid =>
              match liftFnJumpArgsFast hints st0 tBid stackArgs with
              | none => none
              | some (tArgs, st1) =>
                  match liftFnJumpArgsFast hints st1 fBid stackArgs with
                  | none => none
                  | some (fArgs, st2) =>
                      let shift := st2.nextId - st1.nextId
                      let tArgsShifted := match Nat.beq shift 0 with | true => tArgs | false => shiftNatList shift tArgs
                      let db := st2.nextId - 1 - vId
                      let c : Cond := match w, isNonZero with
                        | .W64, false => .eqZero64 db
                        | .W64, true  => .neZero64 db
                        | .W32, false => .eqZero32 db
                        | .W32, true  => .neZero32 db
                      some (.condBr c tBid tArgsShifted fBid fArgs, st2)

@[expose] def liftTermTbz (isNonZero : Bool) (rt : Reg) (bit : Nat) (imm : BitVec 64)
    (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match st.readReg64 hints.layout rt with
  | none => none
  | some (vId, st0) =>
      match resolveFnBranchTargetFast offs termOff imm with
      | none => none
      | some tBid =>
          match findBlockIdxByOff offs (termOff + 4) with
          | none => none
          | some fBid =>
              match liftFnJumpArgsFast hints st0 tBid stackArgs with
              | none => none
              | some (tArgs, st1) =>
                  match liftFnJumpArgsFast hints st1 fBid stackArgs with
                  | none => none
                  | some (fArgs, st2) =>
                      let shift := st2.nextId - st1.nextId
                      let tArgsShifted := match Nat.beq shift 0 with | true => tArgs | false => shiftNatList shift tArgs
                      let db := st2.nextId - 1 - vId
                      let c : Cond := match isNonZero with
                        | false => .bitZero64 db bit
                        | true  => .bitOne64 db bit
                      some (.condBr c tBid tArgsShifted fBid fArgs, st2)

@[expose] def liftTermReject : List Nat → FnHints → FnLiftState → Nat → AtomSep.AbiFlavor →
    List (Option Nat) → Option (Term × FnLiftState) :=
  fun _ _ _ _ _ _ => none

@[expose] def liftTermNoneInst : Instr → List Nat → FnHints → FnLiftState → Nat →
    AtomSep.AbiFlavor → List (Option Nat) → Option (Term × FnLiftState)
  | .ret r => liftTermRet r
  | .b imm => liftTermB imm
  | .bCond cond imm => liftTermBCond cond imm
  | .cbz w isNonZero rt imm => liftTermCbz w isNonZero rt imm
  | .tbz _ isNonZero rt bit imm => liftTermTbz isNonZero rt bit imm
  | _ => liftTermReject

@[expose] def liftTermReloc (mi : FnMachInst) (offs : List Nat) (hints : FnHints) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option (Term × FnLiftState) :=
  match mi.reloc with
  | .tailBr argCount vargCount =>
      match mi.inst with
      | .br rn => do
          if rn == .sp then none
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (targetId, st1) ← st.readReg64 hints.layout rn
          let (argIds, st2) ← liftCallAllArgs hints.layout false argCount vargCount st1
          let dbTarget := toDeBruijn st2.nextId targetId
          let dbArgs := argIds.map (toDeBruijn st2.nextId)
          some (.tailCallIndirect dbTarget dbArgs vargCount hints.retVRegs.length, st2)
      | _ => none
  | .jump26 symId _ argCount _ vargCount =>
      match mi.inst with
      | .b imm => do
          if imm != 0#64 then none
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (argIds, st1) ← liftCallAllArgs hints.layout false argCount vargCount st
          some (.tailCall symId (argIds.map (toDeBruijn st1.nextId)), st1)
      | _ => none
  | .jump26Sret symId _ argCount _ vargCount =>
      match mi.inst with
      | .b imm => do
          if imm != 0#64 then none
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (argIds, st1) ← liftCallAllArgs hints.layout true argCount vargCount st
          some (.tailCall symId (argIds.map (toDeBruijn st1.nextId)), st1)
      | _ => none
  | .selfTailCall symId argCount isSret vargCount =>
      match mi.inst with
      | .b _ => do
          if st.spOff != 0 then none
          if !checkAllCalleeRestored st flavor then none
          if !decide (argCount ≤ 8) || !decide (vargCount ≤ 8) then none
          if !isStandardRetLocs hints.retRegs hints.retVRegs then none
          let (argIds, st1) ← liftCallAllArgs hints.layout isSret argCount vargCount st
          some (.tailCall symId (argIds.map (toDeBruijn st1.nextId)), st1)
      | _ => none
  | .call26 symId _ argCount retCount _ _ vargCount vretCount => do
      if st.spOff != -(Int.ofNat hints.layout.frameSize) then none
      if !decide (argCount ≤ 8) || !decide (retCount ≤ 2) ||
         !decide (vargCount ≤ 8) || !decide (vretCount ≤ 8) then none
      let (argIds, st1) ← liftCallAllArgs hints.layout false argCount vargCount st
      some (.callNoRet symId (argIds.map (toDeBruijn st1.nextId)), st1)
  | .call26Sret symId _ argCount retCount _ _ vargCount vretCount => do
      if st.spOff != -(Int.ofNat hints.layout.frameSize) then none
      if !decide (argCount ≤ 8) || !decide (retCount ≤ 2) ||
         !decide (vargCount ≤ 8) || !decide (vretCount ≤ 8) then none
      let (argIds, st1) ← liftCallAllArgs hints.layout true argCount vargCount st
      some (.callNoRet symId (argIds.map (toDeBruijn st1.nextId)), st1)
  | .jumpTable cases =>
      match mi.inst with
      | .br rn => do
          if rn == .sp || rn == .xzr then none
          if cases.isEmpty then none
          match st.readGpr rn with
          | some (.codeTarget anchorOff offId shift) => do
              let (rawArms, stEnd) ← liftFnSwitchArmsAux (findBlockIdxByOff offs) hints anchorOff shift st cases stackArgs
              let arms := shiftSwitchArms stEnd.nextId rawArms
              some (.switch (toDeBruijn stEnd.nextId offId) arms, stEnd)
          | _ => none
      | _ => none
  | _ => none

/-- Lightweight terminator lifter taking only `offs : List Nat` instead of the full `FnMachCFG`. -/
@[expose] def liftFnTermFast (offs : List Nat) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (term? : Option FnMachInst) (flavor : AtomSep.AbiFlavor := .sysv)
    (stackArgs : List (Option Nat) := []) : Option (Term × FnLiftState) :=
  match term? with
  | none => liftTermNone offs hints st termOff stackArgs
  | some mi =>
      match mi.reloc with
      | .none => liftTermNoneInst mi.inst offs hints st termOff flavor stackArgs
      | _ => liftTermReloc mi offs hints st flavor stackArgs

/-- Check that a terminator's `.jump26` / `.jump26Sret` / `.selfTailCall` symbol signature matches the caller's `(retCount, vretCount)`. -/
@[expose] def checkFnTermJump26Sig (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (term? : Option FnMachInst)
    (symSimdSigs : List (SymId × Nat × Nat) := []) (vretCount : Nat := 0) : Bool :=
  match term? with
  | some { reloc := .jump26 symId target argCount addend vargCount, .. }
  | some { reloc := .jump26Sret symId target argCount addend vargCount, .. } =>
      (symSigs[symId]? == some (effectiveCallTarget target addend, argCount, retCount)) &&
      (symSimdSigOf symSimdSigs symId == (vargCount, vretCount))
  | some { reloc := .selfTailCall symId argCount _ vargCount, .. } =>
      (symSimdSigOf symSimdSigs symId == (vargCount, vretCount)) &&
      match symSigs[symId]? with
      | some (_, ac, rc) => (ac == argCount) && (rc == retCount)
      | none => false
  | _ => true

/-- Check all block terminators' `.jump26` symbol signatures match `(retCount, vretCount)`. -/
@[expose] def checkFnBlocksJump26Sigs (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (bs : List FnMachBlock)
    (symSimdSigs : List (SymId × Nat × Nat) := []) (vretCount : Nat := 0) : Bool :=
  match bs with
  | [] => true
  | b :: rest =>
      checkFnTermJump26Sig symSigs retCount b.term symSimdSigs vretCount &&
      checkFnBlocksJump26Sigs symSigs retCount rest symSimdSigs vretCount

/-- Lightweight single-block lifter taking `offs : List Nat` instead of the full `FnMachCFG`. -/
@[expose] def liftFnBlockFast (offs : List Nat) (hints : FnHints) (bid : Nat) (b : FnMachBlock)
    (flavor : AtomSep.AbiFlavor := .sysv) :
    Option BasicBlock :=
  match listGetFast hints.blockIns bid with
  | none => none
  | some bin =>
      match initFnBlockStateFast hints.layout bin with
      | none => none
      | some (st0, stackArgs, paramTys) =>
          match b.isUnreachable with
          | true => some { params := paramTys, ops := [], term := .unreachable }
          | false =>
              match liftFnInsts hints.layout st0 b.insts flavor stackArgs with
              | none => none
              | some st1 =>
                  let termOff := b.startOff + fnMachInstsByteLen b.insts
                  match liftFnTermFast offs hints st1 termOff b.term flavor stackArgs with
                  | none => none
                  | some (irTerm, st2) =>
                      some { params := paramTys, ops := st2.revOps.reverse, term := irTerm }

private theorem shiftNatList_opt_eq (shift : Nat) (xs : List Nat) :
    (match Nat.beq shift 0 with | true => xs | false => shiftNatList shift xs) =
      xs.map (fun d => d + shift) := by
  cases h : Nat.beq shift 0 with
  | true =>
      have hs : shift = 0 := Nat.eq_of_beq_eq_true h
      subst hs; simp
  | false => exact shiftNatList_eq shift xs

theorem liftFnTermFast_eq (m : FnMachCFG) (hints : FnHints) (st : FnLiftState) (termOff : Nat)
    (term? : Option FnMachInst) (flavor : AtomSep.AbiFlavor := .sysv)
    (stackArgs : List (Option Nat) := [])
    (hjump : checkFnTermJump26Sig m.symSigs hints.retRegs.length term? m.symSimdSigs hints.retVRegs.length = true) :
    liftFnTermFast (m.blocks.map (·.startOff)) hints st termOff term? flavor stackArgs =
      liftFnTerm m hints st termOff term? flavor stackArgs := by
  have hfn : findBlockIdxByOff (m.blocks.map (·.startOff)) = m.findBlockByOff :=
    funext (findBlockIdxByOff_map m)
  have hres : ∀ pc imm, resolveFnBranchTargetFast (m.blocks.map (·.startOff)) pc imm =
      resolveFnBranchTarget m pc imm := fun pc imm => by
    unfold resolveFnBranchTargetFast resolveFnBranchTarget
    rw [resolveFnBranchTargetFast_toNat, hfn]
  simp only [liftFnTermFast, liftFnTerm, Bind.bind, Option.bind]
  cases term? with
  | none =>
      simp only [liftTermNone, hfn]
      cases m.findBlockByOff termOff with
      | none => rfl
      | some tgt =>
          simp only [liftFnJumpArgsFast_eq]
          cases liftFnJumpArgs hints st tgt stackArgs <;> rfl
  | some mi =>
    rcases mi with ⟨inst, reloc⟩
    cases reloc with
    | none =>
      cases inst with
      | ret r =>
        simp only [liftTermNoneInst, liftTermRet]
        cases r with
        | gpr idx =>
          by_cases h30 : idx = 30#5
          · subst h30
            simp only [fastIntBeq_eq, checkAllCalleeRestoredFast_eq, bne]
            by_cases hsp : (st.spOff == 0) = true
            · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hc : checkAllCalleeRestored st flavor = true
              · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases liftFnReadRetRegs hints.layout st hints.retRegs with
                | none => rfl
                | some p =>
                    rcases p with ⟨retIds, st1⟩
                    dsimp only []
                    cases hints.retVRegs with
                    | nil => simp only [mapToDeBruijn_eq]
                    | cons v vs =>
                        dsimp only []
                        cases liftFnReadRetVRegs st1 (v :: vs) with
                        | none => rfl
                        | some retVIds => simp only [mapToDeBruijn_eq]
              · have hcf : checkAllCalleeRestored st flavor = false := Bool.eq_false_iff.mpr hc
                simp [hcf]
            · have hspf : (st.spOff == 0) = false := Bool.eq_false_iff.mpr hsp
              simp [hspf]
          · simp [h30]
        | sp | xzr => rfl
      | b imm =>
        simp only [liftTermNoneInst, liftTermB, hres]
        cases resolveFnBranchTarget m termOff imm with
        | none => rfl
        | some tgt =>
            simp only [liftFnJumpArgsFast_eq]
            cases liftFnJumpArgs hints st tgt stackArgs <;> rfl
      | bCond cond imm =>
        simp only [liftTermNoneInst, liftTermBCond]
        cases st.flags with
        | none => rfl
        | some fId =>
            simp only [hres, hfn]
            cases resolveFnBranchTarget m termOff imm with
            | none => rfl
            | some tBid =>
                cases m.findBlockByOff (termOff + 4) with
                | none => rfl
                | some fBid =>
                    simp only [liftFnJumpArgsFast_eq]
                    cases liftFnJumpArgs hints st tBid stackArgs with
                    | none => rfl
                    | some p1 =>
                        rcases p1 with ⟨tArgs, st1⟩
                        dsimp only []
                        cases liftFnJumpArgs hints st1 fBid stackArgs with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨fArgs, st2⟩
                            dsimp only []
                            simp only [shiftNatList_opt_eq]; rfl
      | cbz w isNonZero rt imm =>
        simp only [liftTermNoneInst, liftTermCbz]
        cases FnLiftState.readRegW hints.layout st w rt with
        | none => rfl
        | some p0 =>
            rcases p0 with ⟨vId, st0⟩
            dsimp only []
            simp only [hres, hfn]
            cases resolveFnBranchTarget m termOff imm with
            | none => rfl
            | some tBid =>
                cases m.findBlockByOff (termOff + 4) with
                | none => rfl
                | some fBid =>
                    simp only [liftFnJumpArgsFast_eq]
                    cases liftFnJumpArgs hints st0 tBid stackArgs with
                    | none => rfl
                    | some p1 =>
                        rcases p1 with ⟨tArgs, st1⟩
                        dsimp only []
                        cases liftFnJumpArgs hints st1 fBid stackArgs with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨fArgs, st2⟩
                            dsimp only []
                            simp only [shiftNatList_opt_eq]; cases w <;> cases isNonZero <;> rfl
      | tbz w isNonZero rt bit imm =>
        simp only [liftTermNoneInst, liftTermTbz]
        cases FnLiftState.readReg64 hints.layout st rt with
        | none => rfl
        | some p0 =>
            rcases p0 with ⟨vId, st0⟩
            dsimp only []
            simp only [hres, hfn]
            cases resolveFnBranchTarget m termOff imm with
            | none => rfl
            | some tBid =>
                cases m.findBlockByOff (termOff + 4) with
                | none => rfl
                | some fBid =>
                    simp only [liftFnJumpArgsFast_eq]
                    cases liftFnJumpArgs hints st0 tBid stackArgs with
                    | none => rfl
                    | some p1 =>
                        rcases p1 with ⟨tArgs, st1⟩
                        dsimp only []
                        cases liftFnJumpArgs hints st1 fBid stackArgs with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨fArgs, st2⟩
                            dsimp only []
                            simp only [shiftNatList_opt_eq]; cases isNonZero <;> rfl
      | _ => rfl
    | jump26 symId target argCount addend vargCount
    | jump26Sret symId target argCount addend vargCount =>
      simp only [liftTermReloc, Bind.bind, Option.bind]
      simp only [checkFnTermJump26Sig, Bool.and_eq_true, beq_iff_eq] at hjump
      have hsig : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = false := by
        simp [hjump.1]
      have hsimd : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = false := by
        simp [hjump.2]
      cases inst <;> simp [hsig, hsimd]
    | selfTailCall symId argCount isSret vargCount =>
      simp only [liftTermReloc, Bind.bind, Option.bind]
      simp only [checkFnTermJump26Sig, Bool.and_eq_true, beq_iff_eq] at hjump
      have hsimd : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = false := by
        simp [hjump.1]
      cases hget : m.symSigs[symId]? with
      | none => simp [hget] at hjump
      | some s =>
        rcases s with ⟨t, ac, rc⟩
        have h2 := hjump.2
        simp only [hget, Bool.and_eq_true, beq_iff_eq] at h2
        cases inst <;> simp [hsimd, h2.1, h2.2]
    | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _ | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ =>
      simp only [liftTermReloc, Bind.bind, Option.bind]
      try (cases inst <;> (try simp only [hfn]) <;> rfl)

theorem liftFnBlockFast_eq (m : FnMachCFG) (hints : FnHints) (bid : Nat) (b : FnMachBlock)
    (flavor : AtomSep.AbiFlavor := .sysv)
    (hjump : checkFnTermJump26Sig m.symSigs hints.retRegs.length b.term m.symSimdSigs hints.retVRegs.length = true) :
    liftFnBlockFast (m.blocks.map (·.startOff)) hints bid b flavor =
      liftFnBlock m hints bid b flavor := by
  simp only [liftFnBlockFast, liftFnBlock, listGetFast_eq, Bind.bind, Option.bind]
  cases hints.blockIns[bid]? with
  | none => rfl
  | some bin =>
      simp only [initFnBlockStateFast_eq, Bind.bind, Option.bind]
      cases initFnBlockState hints.layout bin with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨st0, paramTys⟩
          cases blockStackArgs hints.layout bin with
          | none => rfl
          | some stackArgs =>
              cases b.isUnreachable with
              | true => rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases liftFnInsts hints.layout st0 b.insts flavor stackArgs with
                  | none => rfl
                  | some st1 =>
                      simp only [liftFnTermFast_eq m hints st1 _ b.term flavor stackArgs hjump]
                      cases liftFnTerm m hints st1 _ b.term flavor stackArgs <;> rfl

theorem liftFnBlocks_of_forall2 {m : FnMachCFG} {hints : FnHints} {offs : List Nat}
    {flavor : AtomSep.AbiFlavor}
    (hoffs : offs = m.blocks.map (·.startOff)) :
    ∀ {idx : Nat} {bs : List FnMachBlock} {irs : List BasicBlock},
      checkFnBlocksJump26Sigs m.symSigs hints.retRegs.length bs m.symSimdSigs hints.retVRegs.length = true →
      ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
        (bs.zipIdx idx) irs →
      liftFnBlocks m hints idx bs flavor = some irs
  | _, [], [], _, .nil => rfl
  | idx, b :: bs, ir :: irs, hjs, .cons h1 hrest => by
      simp only [checkFnBlocksJump26Sigs, Bool.and_eq_true] at hjs
      have h1' : liftFnBlock m hints idx b flavor = some ir := by
        rw [← liftFnBlockFast_eq m hints idx b flavor hjs.1, ← hoffs]
        exact beq_iff_eq.mp h1
      unfold liftFnBlocks
      rw [h1', liftFnBlocks_of_forall2 hoffs hjs.2 hrest]
      rfl

/-! ## 4. Master Per-Block Certificate Composer -/

/-- Single-pass check that `offs = blocks.map (·.startOff)` without allocating `List.map`. -/
@[expose] def offsMatchBlocks : List Nat → List FnMachBlock → Bool
  | [], [] => true
  | o :: os, b :: bs => Nat.beq o b.startOff && offsMatchBlocks os bs
  | _, _ => false

private theorem offsMatchBlocks_eq : ∀ {offs : List Nat} {bs : List FnMachBlock},
    offsMatchBlocks offs bs = true → offs = bs.map (·.startOff)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | o :: os, b :: bs, h => by
      unfold offsMatchBlocks at h
      simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, offsMatchBlocks_eq h.2]; rfl

@[expose] def listNatContainsFast (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => listNatContainsFast x ys

private theorem listNatContainsFast_eq (x : Nat) : ∀ (ys : List Nat),
    listNatContainsFast x ys = ys.contains x
  | [] => rfl
  | y :: ys => by
      unfold listNatContainsFast
      simp only [List.contains_cons, findBlockIdxByOffAux_map_helper]
      cases Nat.beq x y with
      | true => simp
      | false => simpa using listNatContainsFast_eq x ys

@[expose] def symSimdSigOfFast : List (SymId × Nat × Nat) → SymId → Nat × Nat
  | [], _ => (0, 0)
  | (sid, va, vr) :: rest, symId =>
      match Nat.beq sid symId with
      | true => (va, vr)
      | false => symSimdSigOfFast rest symId

private theorem symSimdSigOfFast_eq : ∀ (sigs : List (SymId × Nat × Nat)) (symId : SymId),
    symSimdSigOfFast sigs symId = symSimdSigOf sigs symId
  | [], _ => rfl
  | (sid, va, vr) :: rest, symId => by
      unfold symSimdSigOfFast symSimdSigOf
      rw [← findBlockIdxByOffAux_map_helper]
      cases (sid == symId) with
      | true => rfl
      | false => exact symSimdSigOfFast_eq rest symId

@[expose] def checkFnMachInstSymFast (symSigs : List (TargetRef × Nat × Nat)) (mi : FnMachInst)
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) : Bool :=
  match mi.reloc with
  | .none => true
  | .call26 symId target argCount retCount _ addend vargCount vretCount =>
      match listNatContainsFast symId sretSyms with
      | true => false
      | false =>
          match listGetFast symSigs symId with
          | some (t, a, r) =>
              Nat.beq a argCount && Nat.beq r retCount &&
              (match symSimdSigOfFast symSimdSigs symId with
               | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
              fastTargetRefBeq t (effectiveCallTargetFast target addend)
          | none => false
  | .call26Sret symId target argCount retCount _ addend vargCount vretCount =>
      match listNatContainsFast symId sretSyms with
      | false => false
      | true =>
          match listGetFast symSigs symId with
          | some (t, a, r) =>
              Nat.beq a argCount && Nat.beq r retCount &&
              (match symSimdSigOfFast symSimdSigs symId with
               | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
              fastTargetRefBeq t (effectiveCallTargetFast target addend)
          | none => false
  | .jump26 symId target argCount addend vargCount =>
      match listNatContainsFast symId sretSyms with
      | true => false
      | false =>
          match symSimdSigOfFast symSimdSigs symId with
          | (vac, vrc) =>
              Nat.beq vac vargCount && Nat.ble vrc 8 &&
              match listGetFast symSigs symId with
              | some (t, a, r) =>
                  Nat.beq a argCount && Nat.ble r 2 &&
                  fastTargetRefBeq t (effectiveCallTargetFast target addend)
              | none => false
  | .jump26Sret symId target argCount addend vargCount =>
      match listNatContainsFast symId sretSyms with
      | false => false
      | true =>
          match symSimdSigOfFast symSimdSigs symId with
          | (vac, vrc) =>
              Nat.beq vac vargCount && Nat.ble vrc 8 &&
              match listGetFast symSigs symId with
              | some (t, a, r) =>
                  Nat.beq a argCount && Nat.ble r 2 &&
                  fastTargetRefBeq t (effectiveCallTargetFast target addend)
              | none => false
  | .adrpAdd symId target _ _
  | .adrpPage symId target _ _
  | .addLo12 symId target _ _ _
  | .ldstLo12 symId target _ _ =>
      match listGetFast symSigs symId with
      | some (t, 0, 0) => fastTargetRefBeq t target
      | _ => false
  | .gotPair symId target _
  | .adrGotPage symId target _
  | .ld64GotLo12 symId target _ _ =>
      match listGetFast symSigs symId with
      | some (t, _, _) => fastTargetRefBeq t target
      | none => false
  | .blr _ _ _ _ _ _ | .tailBr _ _ | .adrAnchor _ | .jumpTable _ | .stackProbeLoop _ _ _ => true
  | .selfCall symId argCount retCount isSret _ vargCount vretCount =>
      fastBoolBeq (listNatContainsFast symId sretSyms) isSret &&
      (match symSimdSigOfFast symSimdSigs symId with
       | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
      match selfAtomId? with
      | some atomId =>
          match listGetFast symSigs symId with
          | some (t, a, r) => Nat.beq a argCount && Nat.beq r retCount && fastTargetRefBeq t (.atom atomId 0)
          | none => false
      | none => false
  | .selfTailCall symId argCount isSret vargCount =>
      fastBoolBeq (listNatContainsFast symId sretSyms) isSret &&
      (match symSimdSigOfFast symSimdSigs symId with
       | (vac, vrc) => Nat.beq vac vargCount && Nat.ble vrc 8) &&
      match selfAtomId? with
      | some atomId =>
          match listGetFast symSigs symId with
          | some (t, a, r) => Nat.beq a argCount && Nat.ble r 2 && fastTargetRefBeq t (.atom atomId 0)
          | none => false
      | none => false

@[expose] def checkFnMachInstsSymFast (symSigs : List (TargetRef × Nat × Nat))
    (insts : List FnMachInst) (sretSyms : List SymId)
    (selfAtomId? : Option AtomId) (symSimdSigs : List (SymId × Nat × Nat)) : Bool :=
  match insts with
  | [] => true
  | mi :: rest =>
      match checkFnMachInstSymFast symSigs mi sretSyms selfAtomId? symSimdSigs with
      | false => false
      | true => checkFnMachInstsSymFast symSigs rest sretSyms selfAtomId? symSimdSigs

@[expose] def checkFnMachBlocksSymFast (symSigs : List (TargetRef × Nat × Nat))
    (blocks : List FnMachBlock) (sretSyms : List SymId)
    (selfAtomId? : Option AtomId) (symSimdSigs : List (SymId × Nat × Nat)) : Bool :=
  match blocks with
  | [] => true
  | b :: rest =>
      match checkFnMachInstsSymFast symSigs b.insts sretSyms selfAtomId? symSimdSigs with
      | false => false
      | true =>
          match b.term with
          | none => checkFnMachBlocksSymFast symSigs rest sretSyms selfAtomId? symSimdSigs
          | some t =>
              match checkFnMachInstSymFast symSigs t sretSyms selfAtomId? symSimdSigs with
              | false => false
              | true => checkFnMachBlocksSymFast symSigs rest sretSyms selfAtomId? symSimdSigs

private theorem checkFnMachInstSymFast_eq (symSigs : List (TargetRef × Nat × Nat)) (mi : FnMachInst)
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) :
    checkFnMachInstSymFast symSigs mi sretSyms selfAtomId? symSimdSigs =
      checkFnMachInstSym symSigs mi sretSyms selfAtomId? symSimdSigs := by
  unfold checkFnMachInstSymFast checkFnMachInstSym
  rcases mi with ⟨inst, rel⟩
  cases rel with
  | none | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ | stackProbeLoop _ _ _ => rfl
  | call26 symId target argCount retCount _ addend vargCount vretCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | true => simp
      | false =>
          cases symSigs[symId]? with
          | none => simp
          | some p =>
              rcases p with ⟨t, a, r⟩
              cases symSimdSigOf symSimdSigs symId with
              | mk va vr =>
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, Bool.not_false,
                    Bool.true_and]
                  change (a == argCount && r == retCount && (va == vargCount && vr == vretCount) &&
                    t == effectiveCallTarget target addend) =
                    (t == effectiveCallTarget target addend && (a == argCount && r == retCount) &&
                    (va == vargCount && vr == vretCount))
                  simp only [Bool.and_assoc]; ac_rfl
  | call26Sret symId target argCount retCount _ addend vargCount vretCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | false => simp
      | true =>
          cases symSigs[symId]? with
          | none => simp
          | some p =>
              rcases p with ⟨t, a, r⟩
              cases symSimdSigOf symSimdSigs symId with
              | mk va vr =>
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper,
                    Bool.true_and]
                  change (a == argCount && r == retCount && (va == vargCount && vr == vretCount) &&
                    t == effectiveCallTarget target addend) =
                    (t == effectiveCallTarget target addend && (a == argCount && r == retCount) &&
                    (va == vargCount && vr == vretCount))
                  simp only [Bool.and_assoc]; ac_rfl
  | jump26 symId target argCount addend vargCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | true => simp
      | false =>
          cases symSimdSigOf symSimdSigs symId with
          | mk vac vrc =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, nat_ble_eq_decide,
                    Bool.not_false, Bool.true_and]
                  cases (vac == vargCount) <;> cases decide (vrc ≤ 8) <;>
                  cases (a == argCount) <;> cases decide (r ≤ 2) <;>
                  cases (t == effectiveCallTarget target addend) <;> rfl
  | jump26Sret symId target argCount addend vargCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
      cases sretSyms.contains symId with
      | false => simp
      | true =>
          cases symSimdSigOf symSimdSigs symId with
          | mk vac vrc =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, nat_ble_eq_decide,
                    Bool.true_and]
                  cases (vac == vargCount) <;> cases decide (vrc ≤ 8) <;>
                  cases (a == argCount) <;> cases decide (r ≤ 2) <;>
                  cases (t == effectiveCallTarget target addend) <;> rfl
  | adrpAdd symId target _ _ | adrpPage symId target _ _
  | addLo12 symId target _ _ _ | ldstLo12 symId target _ _ =>
      dsimp only []
      rw [listGetFast_eq]
      cases symSigs[symId]? with
      | none => rfl
      | some p =>
          rcases p with ⟨t, a, r⟩
          cases a with
          | zero =>
              cases r with
              | zero =>
                  change fastTargetRefBeq t target = (t == target && (0 == 0 && 0 == 0))
                  rw [fastTargetRefBeq_eq]; simp
              | succ r' =>
                  have hr : (Nat.succ r' == 0) = false := beq_false_of_ne (Nat.succ_ne_zero r')
                  change false = (t == target && (0 == 0 && Nat.succ r' == 0))
                  simp [hr]
          | succ a' =>
              have ha : (Nat.succ a' == 0) = false := beq_false_of_ne (Nat.succ_ne_zero a')
              change false = (t == target && (Nat.succ a' == 0 && r == 0))
              simp [ha]
  | gotPair symId target _ | adrGotPage symId target _ | ld64GotLo12 symId target _ _ =>
      dsimp only []
      rw [listGetFast_eq]
      cases symSigs[symId]? with
      | none => rfl
      | some p => rcases p with ⟨t, _, _⟩; exact fastTargetRefBeq_eq t target
  | selfCall symId argCount retCount isSret _ vargCount vretCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, fastBoolBeq_eq]
      cases symSimdSigOf symSimdSigs symId with
      | mk va vr =>
          cases selfAtomId? with
          | none => simp
          | some atomId =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper]
                  change (sretSyms.contains symId == isSret && (va == vargCount && vr == vretCount) &&
                    (a == argCount && r == retCount && t == .atom atomId 0)) =
                    (sretSyms.contains symId == isSret && (va == vargCount && vr == vretCount) &&
                    (t == .atom atomId 0 && (a == argCount && r == retCount)))
                  simp only [Bool.and_assoc]; ac_rfl
  | selfTailCall symId argCount isSret vargCount =>
      dsimp only []
      rw [listNatContainsFast_eq, listGetFast_eq, symSimdSigOfFast_eq, fastBoolBeq_eq]
      cases symSimdSigOf symSimdSigs symId with
      | mk vac vrc =>
          cases selfAtomId? with
          | none => simp
          | some atomId =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper, nat_ble_eq_decide]
                  cases (sretSyms.contains symId == isSret) <;>
                  cases (vac == vargCount) <;> cases decide (vrc ≤ 8) <;>
                  cases (a == argCount) <;> cases decide (r ≤ 2) <;>
                  cases (t == .atom atomId 0) <;> rfl

private theorem checkFnMachInstsSymFast_eq (symSigs : List (TargetRef × Nat × Nat))
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) :
    ∀ insts : List FnMachInst,
      checkFnMachInstsSymFast symSigs insts sretSyms selfAtomId? symSimdSigs =
        checkFnMachInstsSym symSigs insts sretSyms selfAtomId? symSimdSigs
  | [] => rfl
  | mi :: rest => by
      unfold checkFnMachInstsSymFast checkFnMachInstsSym
      rw [checkFnMachInstSymFast_eq]
      cases checkFnMachInstSym symSigs mi sretSyms selfAtomId? symSimdSigs with
      | false => rfl
      | true => simpa using checkFnMachInstsSymFast_eq symSigs sretSyms selfAtomId? symSimdSigs rest

private theorem checkFnMachBlocksSymFast_eq (symSigs : List (TargetRef × Nat × Nat))
    (sretSyms : List SymId) (selfAtomId? : Option AtomId)
    (symSimdSigs : List (SymId × Nat × Nat)) :
    ∀ blocks : List FnMachBlock,
      checkFnMachBlocksSymFast symSigs blocks sretSyms selfAtomId? symSimdSigs =
        checkFnMachBlocksSym symSigs blocks sretSyms selfAtomId? symSimdSigs
  | [] => rfl
  | b :: rest => by
      unfold checkFnMachBlocksSymFast checkFnMachBlocksSym
      rw [checkFnMachInstsSymFast_eq]
      cases checkFnMachInstsSym symSigs b.insts sretSyms selfAtomId? symSimdSigs with
      | false => rfl
      | true =>
          cases b.term with
          | none => simpa using checkFnMachBlocksSymFast_eq symSigs sretSyms selfAtomId? symSimdSigs rest
          | some t =>
              dsimp only []
              rw [checkFnMachInstSymFast_eq]
              cases checkFnMachInstSym symSigs t sretSyms selfAtomId? symSimdSigs with
              | false => simp
              | true => simpa using checkFnMachBlocksSymFast_eq symSigs sretSyms selfAtomId? symSimdSigs rest

/-- Fast `checkFnTermJump26Sig` using `listGetFast`, `symSimdSigOfFast`, `fastTargetRefBeq`, and `Nat.beq`. -/
@[expose] def checkFnTermJump26SigFast (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (term? : Option FnMachInst)
    (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) : Bool :=
  match term? with
  | some { reloc := .jump26 symId target argCount addend vargCount, .. }
  | some { reloc := .jump26Sret symId target argCount addend vargCount, .. } =>
      (match symSimdSigOfFast symSimdSigs symId with
       | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
      match listGetFast symSigs symId with
      | some (t, a, r) =>
          Nat.beq a argCount && Nat.beq r retCount &&
          fastTargetRefBeq t (effectiveCallTargetFast target addend)
      | none => false
  | some { reloc := .selfTailCall symId argCount _ vargCount, .. } =>
      (match symSimdSigOfFast symSimdSigs symId with
       | (va, vr) => Nat.beq va vargCount && Nat.beq vr vretCount) &&
      match listGetFast symSigs symId with
      | some (_, ac, rc) => Nat.beq ac argCount && Nat.beq rc retCount
      | none => false
  | _ => true

@[expose] def checkFnBlocksJump26SigsFast (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (bs : List FnMachBlock) (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) : Bool :=
  match bs with
  | [] => true
  | b :: rest =>
      match checkFnTermJump26SigFast symSigs retCount b.term symSimdSigs vretCount with
      | false => false
      | true => checkFnBlocksJump26SigsFast symSigs retCount rest symSimdSigs vretCount

private theorem checkFnTermJump26SigFast_eq (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (term? : Option FnMachInst) (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) :
    checkFnTermJump26SigFast symSigs retCount term? symSimdSigs vretCount =
      checkFnTermJump26Sig symSigs retCount term? symSimdSigs vretCount := by
  unfold checkFnTermJump26SigFast checkFnTermJump26Sig
  cases term? with
  | none => rfl
  | some mi =>
      rcases mi with ⟨inst, rel⟩
      cases rel with
      | jump26 symId target argCount addend vargCount
      | jump26Sret symId target argCount addend vargCount =>
          dsimp only []
          rw [listGetFast_eq, symSimdSigOfFast_eq, effectiveCallTargetFast_eq]
          cases symSimdSigOf symSimdSigs symId with
          | mk va vr =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨t, a, r⟩
                  simp only [fastTargetRefBeq_eq, ← findBlockIdxByOffAux_map_helper]
                  change ((va == vargCount && vr == vretCount) &&
                    (a == argCount && r == retCount && t == effectiveCallTarget target addend)) =
                    ((t == effectiveCallTarget target addend && (a == argCount && r == retCount)) &&
                    (va == vargCount && vr == vretCount))
                  simp only [Bool.and_assoc]; ac_rfl
      | selfTailCall symId argCount _ vargCount =>
          dsimp only []
          rw [listGetFast_eq, symSimdSigOfFast_eq]
          cases symSimdSigOf symSimdSigs symId with
          | mk va vr =>
              cases symSigs[symId]? with
              | none => simp
              | some p =>
                  rcases p with ⟨_, ac, rc⟩
                  simp only [← findBlockIdxByOffAux_map_helper]
                  rfl
      | none | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _
      | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
      | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
      | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _
      | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ => rfl

private theorem checkFnBlocksJump26SigsFast_eq (symSigs : List (TargetRef × Nat × Nat)) (retCount : Nat)
    (symSimdSigs : List (SymId × Nat × Nat)) (vretCount : Nat) :
    ∀ bs : List FnMachBlock,
      checkFnBlocksJump26SigsFast symSigs retCount bs symSimdSigs vretCount =
        checkFnBlocksJump26Sigs symSigs retCount bs symSimdSigs vretCount
  | [] => rfl
  | b :: rest => by
      unfold checkFnBlocksJump26SigsFast checkFnBlocksJump26Sigs
      rw [checkFnTermJump26SigFast_eq]
      cases checkFnTermJump26Sig symSigs retCount b.term symSimdSigs vretCount with
      | false => rfl
      | true => simpa using checkFnBlocksJump26SigsFast_eq symSigs retCount symSimdSigs vretCount rest

/-- Cheap linear metadata check accompanying per-block `decide +kernel` certificates. -/
@[expose] def checkFnCertMeta (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat) : Bool :=
  Nat.beq (Nat.max atom.align 4 % 4) 0 &&
  eqBytesGappedWithOffs 0 atom.bytes chunks tail m.blocks &&
  checkFnMachBlocksSymFast m.symSigs m.blocks m.sretSyms (some atom.id) m.symSimdSigs &&
  checkFnBlocksJump26SigsFast m.symSigs hints.retRegs.length m.blocks m.symSimdSigs hints.retVRegs.length &&
  hints.layout.checkValid &&
  Nat.beq hints.blockIns.length m.blocks.length &&
  offsMatchBlocks offs m.blocks &&
  (match listGetFast hints.blockIns m.entry, listGetFast m.blocks m.entry with
   | some entryBin, some entryMb =>
       Nat.beq entryMb.startOff m.entryOff &&
       checkEntryBin entryBin hints.layout.numStackArgs &&
       fastStrBeq fn.name "" &&
       Nat.beq fn.entry m.entry &&
       listBeq Ty.beq fn.params (entryBin.ssaLocs.map Prod.snd) &&
       listBeq Ty.beq fn.retTys (retTysOfHints hints) &&
       listNatBeq fn.allocas hints.layout.allocaSizes
   | _, _ => false)

/-- Assemble a full `checkFnDecompiledGotAt atom m hints fn flavor = true` certificate (allowing
    GOT-slot relocations and arbitrary `m.entryOff`) from:
    1. One linear `O(N)` metadata + byte-chunk equality check (`checkFnCertMeta`),
    2. Independent per-block `O(|b|)` machine-code certificates (`checkFnMachBlockBytes`), and
    3. Independent per-block `O(|b|)` lifting certificates (`liftFnBlockFast`). -/
theorem checkFnDecompiledGotAtFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks) :
    checkFnDecompiledGotAt atom m hints fn flavor = true := by
  unfold checkFnCertMeta at hmeta
  simp only [Bool.and_eq_true, listGetFast_eq, fastStrBeq_eq,
    checkFnMachBlocksSymFast_eq, checkFnBlocksJump26SigsFast_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨halign, hbytesOffs⟩, hsym⟩, hjump26⟩, hlay⟩, hblen⟩, hoffs_eq⟩, hentry⟩ := hmeta
  obtain ⟨hbytesRaw, hoffs_chk⟩ := eqBytesGappedWithOffs_eq hbytesOffs
  have halign' : Nat.max atom.align 4 % 4 = 0 := Nat.eq_of_beq_eq_true halign
  have hblen' : hints.blockIns.length = m.blocks.length := Nat.eq_of_beq_eq_true hblen
  have hoffs_eq' : offs = m.blocks.map (·.startOff) := offsMatchBlocks_eq hoffs_eq
  cases hbin : hints.blockIns[m.entry]? with
  | none => simp [hbin] at hentry
  | some entryBin =>
      cases hmb : m.blocks[m.entry]? with
      | none => simp [hbin, hmb] at hentry
      | some entryMb =>
          simp only [hbin, hmb, Bool.and_eq_true] at hentry
          obtain ⟨⟨⟨⟨⟨⟨hstart0, hchkEntry⟩, hname⟩, hent⟩, hparams⟩, hret⟩, halloc⟩ := hentry
          have hstart0' : entryMb.startOff = m.entryOff := Nat.eq_of_beq_eq_true hstart0
          have hname' : fn.name = "" := beq_iff_eq.mp hname
          have hent' : fn.entry = m.entry := Nat.eq_of_beq_eq_true hent
          have hparams' : fn.params = entryBin.ssaLocs.map Prod.snd := by
            have := eq_of_beq (α := BasicBlock) (a := { params := fn.params, ops := [], term := .unreachable })
              (b := { params := entryBin.ssaLocs.map Prod.snd, ops := [], term := .unreachable })
              (by simp [BEq.beq, BasicBlock.beq, hparams, listBeq, Term.beq, TermBeqAux.eqUnreachable])
            exact congrArg BasicBlock.params this
          have hret' : fn.retTys = retTysOfHints hints := by
            have := eq_of_beq (α := BasicBlock) (a := { params := fn.retTys, ops := [], term := .unreachable })
              (b := { params := retTysOfHints hints, ops := [], term := .unreachable })
              (by simp [BEq.beq, BasicBlock.beq, hret, listBeq, Term.beq, TermBeqAux.eqUnreachable])
            exact congrArg BasicBlock.params this
          have halloc' : fn.allocas = hints.layout.allocaSizes := by
            have := eq_of_beq (α := Term) (a := .ret fn.allocas) (b := .ret hints.layout.allocaSizes)
              (by simpa [BEq.beq, Term.beq, TermBeqAux.eqRet] using halloc)
            exact Term.ret.inj this
          have hbytes_eq : atom.bytes = [] ++ (chunks.flatMap fun p => p.1 ++ p.2) ++ tail := by
            simpa using hbytesRaw
          have hblks_ok : checkFnMachBlocks atom m.blocks true = true :=
            checkFnMachBlocks_of_gapped [] chunks tail m.blocks hbytes_eq hoffs_chk hmach
          have hmach_ok : checkFnMachAtom atom m true = true := by
            unfold checkFnMachAtom
            simp [halign', hblks_ok, hsym]
          have hlift_blks : liftFnBlocks m hints 0 m.blocks flavor = some fn.blocks :=
            liftFnBlocks_of_forall2 hoffs_eq' hjump26 hlift
          have hfn_eq : IRFn.mk "" m.entry (entryBin.ssaLocs.map Prod.snd)
              (retTysOfHints hints) hints.layout.allocaSizes fn.blocks = fn := by
            cases fn
            simp only [IRFn.mk.injEq] at *
            exact ⟨hname'.symm, hent'.symm, hparams'.symm, hret'.symm, halloc'.symm, trivial⟩
          have hlift_ok : liftFnAt m hints flavor = some fn := by
            unfold liftFnAt
            simp [hlay, hblen', hbin, hmb, hstart0', hchkEntry, hlift_blks, hfn_eq]
          unfold checkFnDecompiledGotAt
          simp [hmach_ok, hlift_ok]

/-- Assemble a full `checkFnDecompiledAt atom m hints fn flavor = true` certificate (arbitrary
    `m.entryOff`, no GOT-slot relocations). -/
theorem checkFnDecompiledAtFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide) :
    checkFnDecompiledAt atom m hints fn flavor = true := by
  have hgot := checkFnDecompiledGotAtFor_of_perBlock flavor chunks tail offs hmeta hmach hlift
  unfold checkFnDecompiledGotAt at hgot
  obtain ⟨hmachGot, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hgot
  unfold checkFnDecompiledAt
  exact Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_of_got_noGot hmachGot hnoGot, hliftEq⟩

/-- Standard SysV wrapper for `checkFnDecompiledAtFor_of_perBlock` (arbitrary `m.entryOff`). -/
theorem checkFnDecompiledAt_of_perBlock {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide) :
    checkFnDecompiledAt atom m hints fn = true :=
  checkFnDecompiledAtFor_of_perBlock .sysv chunks tail offs hmeta hmach hlift hnoGot

/-- Assemble a full `checkFnDecompiledGot atom m hints fn flavor = true` certificate (entry offset `0`,
    allowing GOT-slot relocations). -/
theorem checkFnDecompiledGotFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiledGot atom m hints fn flavor = true := by
  have hAt := checkFnDecompiledGotAtFor_of_perBlock flavor chunks tail offs hmeta hmach hlift
  unfold checkFnDecompiledGotAt at hAt
  obtain ⟨hmach, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hAt
  have hlift_eq : liftFn m hints flavor = liftFnAt m hints flavor := by
    simp only [liftFn, liftFnAt, hentryOff]
  unfold checkFnDecompiledGot
  rw [hlift_eq]
  simp [hmach, hliftEq]

/-- Standard SysV wrapper for `checkFnDecompiledGotFor_of_perBlock` returning
    `checkFnDecompiledGot atom m hints fn = true` directly without metavariable unification. -/
theorem checkFnDecompiledGot_of_perBlock {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiledGot atom m hints fn = true :=
  checkFnDecompiledGotFor_of_perBlock .sysv chunks tail offs hmeta hmach hlift hentryOff

/-- Assemble a full `checkFnDecompiled atom m hints fn flavor = true` certificate (entry offset `0`,
    no GOT-slot relocations). -/
theorem checkFnDecompiledFor_of_perBlock (flavor : AtomSep.AbiFlavor)
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 flavor == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiled atom m hints fn flavor = true := by
  have hAt := checkFnDecompiledAtFor_of_perBlock flavor chunks tail offs hmeta hmach hlift hnoGot
  unfold checkFnDecompiledAt at hAt
  obtain ⟨hmach, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hAt
  have hlift_eq : liftFn m hints flavor = liftFnAt m hints flavor := by
    simp only [liftFn, liftFnAt, hentryOff]
  unfold checkFnDecompiled
  rw [hlift_eq]
  simp [hmach, hliftEq]

/-- Standard SysV wrapper for `checkFnDecompiledFor_of_perBlock` returning
    `checkFnDecompiled atom m hints fn = true` directly without metavariable unification. -/
theorem checkFnDecompiled_of_perBlock {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    (chunks : List (List (BitVec 8) × List (BitVec 8))) (tail : List (BitVec 8))
    (offs : List Nat)
    (hmeta : checkFnCertMeta atom m hints fn chunks tail offs = true)
    (hmach : ListForall2 (fun p b => checkFnMachBlockBytes atom.relocs p.2 b = true) chunks m.blocks)
    (hlift : ListForall2 (fun p ir => (liftFnBlockFast offs hints p.2 p.1 == some ir) = true)
      (m.blocks.zipIdx 0) fn.blocks)
    (hnoGot : m.hasGotRelocs = false := by decide)
    (hentryOff : m.entryOff = 0 := by rfl) :
    checkFnDecompiled atom m hints fn = true :=
  checkFnDecompiledFor_of_perBlock .sysv chunks tail offs hmeta hmach hlift hnoGot hentryOff

end VDec.Lift
