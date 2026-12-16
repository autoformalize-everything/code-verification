/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.FastElf
public import BugInjection.Proofs.Spec.CliExec.FastElfSymtab
public meta import Lean
public meta import Arm64.Trusted.Process.Loader
public meta import Arm64.Trusted.Surface.IncludeBytes

/-!
# Descriptor-Based `ElfImage.parse` Fast Checker, `elf_image%`, and `elab_mutant_parse_certs`

Verifies `ElfImage.parse bytes = .ok img` via `AtomSep.Process.fastCheckElfDesc` (header, program
headers, well-formedness, and `.symtab`/`.strtab` bounds without materializing symbol strings)
paired with chunked zero-allocation monomorphic `BitVec 8` segment-byte matchers so Lean's kernel
destroys its `m_whnf` cache between independent 256 KiB certificate theorems (keeping peak RSS near
the single-pass import + drop floor, well below CI's `-M 16384` ceiling). Also provides the
untrusted `elf_image% "<relpath>"` term elaborator and `elab_mutant_parse_certs` command elaborator.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastElfFull

open Arm64 Arm64.Process AtomSep.Process
open CryptoVerification.SignalSession (CliElfAddrs resolveCliElfAddrs)
open Symbolic.BugInjection.Proofs.CliExec.FastElfSymtab
  (parse_symbols_eq_of_parse fastCheckCliElfAddrsSymtab fastCheckCliElfAddrsSymtabAt
   resolveCliElfAddrs_of_fastCheck resolveCliElfAddrs_of_fastCheckAt)

/-! ## 1. Symbolic `.symtab` Projection (`parseSymbolsOrEmpty`) -/

/-- Extract the parsed `.symtab` symbol list of `bytes` (or `[]` on parse error).
Uses `Classical.choose` so Lean's kernel WHNF stops immediately at `Classical.choice` instead of
unfolding `parseSymtab` / `List.length` on `bytes` during definitional-equality checks (`rfl`). -/
def parseSymbolsOrEmpty (bytes : List (BitVec 8)) : List (String × BitVec 64) :=
  letI := Classical.propDecidable
  if h : ∃ syms : List (String × BitVec 64),
      parseSymtab bytes bytes.length (listReadU64LE bytes 40)
        (listReadU16LE bytes 58) (listReadU16LE bytes 60) = .ok syms then
    Classical.choose h
  else
    []

private theorem parseSymbolsOrEmpty_eq_of_ok {bytes : List (BitVec 8)}
    {syms : List (String × BitVec 64)}
    (h : parseSymtab bytes bytes.length (listReadU64LE bytes 40)
      (listReadU16LE bytes 58) (listReadU16LE bytes 60) = .ok syms) :
    parseSymbolsOrEmpty bytes = syms := by
  unfold parseSymbolsOrEmpty
  have hex : ∃ s : List (String × BitVec 64),
      parseSymtab bytes bytes.length (listReadU64LE bytes 40)
        (listReadU16LE bytes 58) (listReadU16LE bytes 60) = .ok s := ⟨syms, h⟩
  simp only [hex, ↓reduceDIte]
  exact Except.ok.inj ((Classical.choose_spec hex).symm.trans h)

/-! ## 2. Closed-Lambda Monomorphic `BitVec 8` Prefix & Zero-Padding Matchers -/

/-- Continuation-passing lockstep comparator on two `List (BitVec 8)` streams (`k` first so
`pairEqB step := fun k => step (step k)` allocates zero intermediate lambdas). -/
abbrev EqBytesStep :=
  (List (BitVec 8) → List (BitVec 8) → Bool) → List (BitVec 8) → List (BitVec 8) → Bool

/-- Continuation-passing zero-byte comparator on one `List (BitVec 8)` stream. -/
abbrev ZeroBytesStep :=
  (List (BitVec 8) → Bool) → List (BitVec 8) → Bool

/-- Closed-lambda 1-byte lockstep comparator (`has_loose_bvars() == false` in every `List.rec`). -/
def eq1B : EqBytesStep :=
  fun k rs fs =>
    @List.rec (BitVec 8)
      (fun _ => List (BitVec 8) → (List (BitVec 8) → List (BitVec 8) → Bool) → Bool)
      (fun _ _ => false)
      (fun b rs' _ fs k =>
        @List.rec (BitVec 8)
          (fun _ => BitVec 8 → List (BitVec 8) → (List (BitVec 8) → List (BitVec 8) → Bool) → Bool)
          (fun _ _ _ => false)
          (fun x fs' _ b rs' k =>
            @Bool.rec (fun _ => Bool) false (k rs' fs') (Nat.beq b.toFin.val x.toFin.val))
          fs b rs' k)
      rs fs k

def pairEqB (step : EqBytesStep) : EqBytesStep :=
  fun k => step (step k)

def eq2B     : EqBytesStep := pairEqB eq1B
def eq4B     : EqBytesStep := pairEqB eq2B
def eq8B     : EqBytesStep := pairEqB eq4B
def eq16B    : EqBytesStep := pairEqB eq8B
def eq32B    : EqBytesStep := pairEqB eq16B
def eq64B    : EqBytesStep := pairEqB eq32B
def eq128B   : EqBytesStep := pairEqB eq64B
def eq256B   : EqBytesStep := pairEqB eq128B
def eq512B   : EqBytesStep := pairEqB eq256B
def eq1024B  : EqBytesStep := pairEqB eq512B
def eq2048B  : EqBytesStep := pairEqB eq1024B
def eq4096B  : EqBytesStep := pairEqB eq2048B
def eq8192B  : EqBytesStep := pairEqB eq4096B
def eq16384B : EqBytesStep := pairEqB eq8192B
def eq32768B : EqBytesStep := pairEqB eq16384B
def eq65536B : EqBytesStep := pairEqB eq32768B

def iterEqB (step : EqBytesStep) : Nat → EqBytesStep :=
  @Nat.rec (fun _ => EqBytesStep)
    (fun k => k)
    (fun _ ih k => step (ih k))

/-- Closed-lambda 1-byte zero check (`has_loose_bvars() == false` in `List.rec`). -/
def zero1B : ZeroBytesStep :=
  fun k rs =>
    @List.rec (BitVec 8)
      (fun _ => (List (BitVec 8) → Bool) → Bool)
      (fun _ => false)
      (fun b rs' _ k =>
        @Bool.rec (fun _ => Bool) false (k rs') (Nat.beq b.toFin.val 0))
      rs k

def pairZeroB (step : ZeroBytesStep) : ZeroBytesStep :=
  fun k => step (step k)

def zero2B    : ZeroBytesStep := pairZeroB zero1B
def zero4B    : ZeroBytesStep := pairZeroB zero2B
def zero8B    : ZeroBytesStep := pairZeroB zero4B
def zero16B   : ZeroBytesStep := pairZeroB zero8B
def zero32B   : ZeroBytesStep := pairZeroB zero16B
def zero64B   : ZeroBytesStep := pairZeroB zero32B
def zero128B  : ZeroBytesStep := pairZeroB zero64B
def zero256B  : ZeroBytesStep := pairZeroB zero128B
def zero512B  : ZeroBytesStep := pairZeroB zero256B
def zero1024B : ZeroBytesStep := pairZeroB zero512B
def zero2048B : ZeroBytesStep := pairZeroB zero1024B
def zero4096B : ZeroBytesStep := pairZeroB zero2048B

def iterZeroB (step : ZeroBytesStep) : Nat → ZeroBytesStep :=
  @Nat.rec (fun _ => ZeroBytesStep)
    (fun k => k)
    (fun _ ih k => step (ih k))

def isNilBytes (xs : List (BitVec 8)) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool) true (fun _ _ _ => false) xs

/-- Verify `rs = List.replicate n 0#8` without allocating `List.replicate`. -/
def fastMatchZerosExact (n : Nat) (rs : List (BitVec 8)) : Bool :=
  iterZeroB zero4096B (n / 4096)
    (iterZeroB zero256B ((n % 4096) / 256)
      (iterZeroB zero16B (((n % 4096) % 256) / 16)
        (iterZeroB zero1B (((n % 4096) % 256) % 16) isNilBytes))) rs

/-- Verify `rBytes.take len = fileRem.take len` and invoke `k` on the tails. -/
def fastEqPrefixCont (len : Nat) (k : List (BitVec 8) → List (BitVec 8) → Bool)
    (rBytes fileRem : List (BitVec 8)) : Bool :=
  iterEqB eq65536B (len / 65536)
    (iterEqB eq4096B ((len % 65536) / 4096)
      (iterEqB eq256B (((len % 65536) % 4096) / 256)
        (iterEqB eq16B ((((len % 65536) % 4096) % 256) / 16)
          (iterEqB eq1B ((((len % 65536) % 4096) % 256) % 16) k)))) rBytes fileRem

/-- Verify `rBytes = fileRem.take fileLen ++ List.replicate padLen 0#8` in one lockstep pass. -/
def fastMatchSegBytes (fileRem rBytes : List (BitVec 8)) (fileLen padLen : Nat) : Bool :=
  fastEqPrefixCont fileLen (fun rTail _ => fastMatchZerosExact padLen rTail) rBytes fileRem

/-- Verify one slice `[segOff, segOff + len)` of `rBytes` equals `[fileOff, fileOff + len)` of
`bytes` (used by independent chunk theorems so Lean frees `m_whnf` between 256 KiB slices). -/
def fastMatchSliceAt (bytes rBytes : List (BitVec 8)) (fileOff segOff len : Nat) : Bool :=
  withList (fastDropBytes fileOff bytes) fun fRem =>
  withList (fastDropBytes segOff rBytes) fun rRem =>
  fastEqPrefixCont len (fun _ _ => true) rRem fRem

/-- Verify the final slice `[segOff, segOff + len)` of `rBytes` equals `[fileOff, fileOff + len)`
of `bytes` followed by `padLen` trailing zero bytes and end-of-list. -/
def fastMatchSliceAndPadAt (bytes rBytes : List (BitVec 8))
    (fileOff segOff len padLen : Nat) : Bool :=
  withList (fastDropBytes fileOff bytes) fun fRem =>
  withList (fastDropBytes segOff rBytes) fun rRem =>
  fastMatchSegBytes fRem rRem len padLen

/-- Project the byte list of the `i`-th region in `rs` (reduces in `i + 2` steps without touching
other segments). -/
def segBytesAt : Nat → List Snapshot.Region → List (BitVec 8)
  | 0, r :: _ => r.bytes
  | n + 1, _ :: rs => segBytesAt n rs
  | _, [] => []

/-- Check scalar metadata (`start`, `perm`, `nonAnonLen`) of the `i`-th region against `d`. -/
def segMetaEqAt (i : Nat) (rs : List Snapshot.Region) (d : FastSegDesc) : Bool :=
  match rs.drop i with
  | r :: _ => r.start == d.start && r.perm == d.perm && r.nonAnonLen == d.nonAnonLen
  | [] => false

/-- Check scalar header fields of `img` against `desc` (never inspects `img.segments` or `img.symbols`). -/
def headerMetaEq (img : ElfImage) (desc : FastElfDesc) : Bool :=
  img.entry == desc.entry &&
  img.phdrVaddr == desc.phdrVaddr &&
  img.phent == desc.phent &&
  img.phnum == desc.phnum &&
  img.brkStart == desc.brkStart

/-! ## 3. Soundness Proofs for Prefix Matchers, Chunk Combinators & Descriptor Parse -/

private theorem take_add_eq {α : Type} {xs ys : List α} {a b : Nat}
    (h1 : xs.take a = ys.take a) (h2 : (xs.drop a).take b = (ys.drop a).take b) :
    xs.take (a + b) = ys.take (a + b) := by
  rw [← List.take_append_drop a (xs.take (a + b)),
      ← List.take_append_drop a (ys.take (a + b)),
      List.take_take, List.take_take,
      Nat.min_eq_left (Nat.le_add_right a b),
      List.drop_take, List.drop_take,
      Nat.add_sub_cancel_left, h1, h2]

private theorem take_add_replicate {α : Type} {xs : List α} {a b : Nat} {v : α}
    (h1 : xs.take a = List.replicate a v) (h2 : (xs.drop a).take b = List.replicate b v) :
    xs.take (a + b) = List.replicate (a + b) v := by
  rw [← List.take_append_drop a (xs.take (a + b)),
      List.take_take, Nat.min_eq_left (Nat.le_add_right a b),
      List.drop_take, Nat.add_sub_cancel_left, h1, h2, List.replicate_add]

private def EqStepSound (m : Nat) (step : EqBytesStep) : Prop :=
  ∀ (k : List (BitVec 8) → List (BitVec 8) → Bool) (rs fs : List (BitVec 8)),
    step k rs fs = true →
    m ≤ rs.length ∧ m ≤ fs.length ∧ rs.take m = fs.take m ∧ k (rs.drop m) (fs.drop m) = true

private theorem eqStep_compose {m n : Nat} {s1 s2 : EqBytesStep}
    (h1 : EqStepSound m s1) (h2 : EqStepSound n s2) :
    EqStepSound (m + n) (fun k => s1 (s2 k)) := by
  intro k rs fs h
  rcases h1 (s2 k) rs fs h with ⟨hr1, hf1, ht1, hk1⟩
  rcases h2 k (rs.drop m) (fs.drop m) hk1 with ⟨hr2, hf2, ht2, hk2⟩
  rw [List.length_drop] at hr2 hf2
  rw [List.drop_drop, List.drop_drop] at hk2
  exact ⟨by omega, by omega, take_add_eq ht1 ht2, hk2⟩

private theorem eq1B_sound : EqStepSound 1 eq1B := by
  intro k rs fs h
  cases rs with
  | nil => cases h
  | cons b rs' =>
    cases fs with
    | nil => cases h
    | cons x fs' =>
      dsimp only [eq1B] at h
      cases hbeq : Nat.beq b.toFin.val x.toFin.val
      · rw [hbeq] at h; cases h
      · rw [hbeq] at h
        have hbx : b = x := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true hbeq))
        subst hbx
        exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), rfl, h⟩

private theorem pairEqB_sound {m : Nat} {step : EqBytesStep} (h : EqStepSound m step) :
    EqStepSound (2 * m) (pairEqB step) := by
  intro k rs fs h'
  rw [Nat.two_mul]
  exact eqStep_compose h h k rs fs h'

private theorem eq2B_sound     : EqStepSound 2     eq2B     := pairEqB_sound eq1B_sound
private theorem eq4B_sound     : EqStepSound 4     eq4B     := pairEqB_sound eq2B_sound
private theorem eq8B_sound     : EqStepSound 8     eq8B     := pairEqB_sound eq4B_sound
private theorem eq16B_sound    : EqStepSound 16    eq16B    := pairEqB_sound eq8B_sound
private theorem eq32B_sound    : EqStepSound 32    eq32B    := pairEqB_sound eq16B_sound
private theorem eq64B_sound    : EqStepSound 64    eq64B    := pairEqB_sound eq32B_sound
private theorem eq128B_sound   : EqStepSound 128   eq128B   := pairEqB_sound eq64B_sound
private theorem eq256B_sound   : EqStepSound 256   eq256B   := pairEqB_sound eq128B_sound
private theorem eq512B_sound   : EqStepSound 512   eq512B   := pairEqB_sound eq256B_sound
private theorem eq1024B_sound  : EqStepSound 1024  eq1024B  := pairEqB_sound eq512B_sound
private theorem eq2048B_sound  : EqStepSound 2048  eq2048B  := pairEqB_sound eq1024B_sound
private theorem eq4096B_sound  : EqStepSound 4096  eq4096B  := pairEqB_sound eq2048B_sound
private theorem eq8192B_sound  : EqStepSound 8192  eq8192B  := pairEqB_sound eq4096B_sound
private theorem eq16384B_sound : EqStepSound 16384 eq16384B := pairEqB_sound eq8192B_sound
private theorem eq32768B_sound : EqStepSound 32768 eq32768B := pairEqB_sound eq16384B_sound
private theorem eq65536B_sound : EqStepSound 65536 eq65536B := pairEqB_sound eq32768B_sound

private theorem iterEqB_sound {m : Nat} {step : EqBytesStep} (hstep : EqStepSound m step) :
    ∀ q : Nat, EqStepSound (q * m) (iterEqB step q)
  | 0 => by
    intro k rs fs h
    rw [Nat.zero_mul]
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, h⟩
  | q + 1 => by
    intro k rs fs h
    rw [Nat.succ_mul, Nat.add_comm]
    exact eqStep_compose hstep (iterEqB_sound hstep q) k rs fs h

private def ZeroStepSound (m : Nat) (step : ZeroBytesStep) : Prop :=
  ∀ (k : List (BitVec 8) → Bool) (rs : List (BitVec 8)),
    step k rs = true →
    m ≤ rs.length ∧ rs.take m = List.replicate m 0#8 ∧ k (rs.drop m) = true

private theorem zeroStep_compose {m n : Nat} {s1 s2 : ZeroBytesStep}
    (h1 : ZeroStepSound m s1) (h2 : ZeroStepSound n s2) :
    ZeroStepSound (m + n) (fun k => s1 (s2 k)) := by
  intro k rs h
  rcases h1 (s2 k) rs h with ⟨hr1, ht1, hk1⟩
  rcases h2 k (rs.drop m) hk1 with ⟨hr2, ht2, hk2⟩
  rw [List.length_drop] at hr2
  rw [List.drop_drop] at hk2
  exact ⟨by omega, take_add_replicate ht1 ht2, hk2⟩

private theorem zero1B_sound : ZeroStepSound 1 zero1B := by
  intro k rs h
  cases rs with
  | nil => cases h
  | cons b rs' =>
    dsimp only [zero1B] at h
    cases hbeq : Nat.beq b.toFin.val 0
    · rw [hbeq] at h; cases h
    · rw [hbeq] at h
      have hb0 : b = 0#8 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true hbeq))
      subst hb0
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), rfl, h⟩

private theorem pairZeroB_sound {m : Nat} {step : ZeroBytesStep} (h : ZeroStepSound m step) :
    ZeroStepSound (2 * m) (pairZeroB step) := by
  intro k rs h'
  rw [Nat.two_mul]
  exact zeroStep_compose h h k rs h'

private theorem zero2B_sound    : ZeroStepSound 2    zero2B    := pairZeroB_sound zero1B_sound
private theorem zero4B_sound    : ZeroStepSound 4    zero4B    := pairZeroB_sound zero2B_sound
private theorem zero8B_sound    : ZeroStepSound 8    zero8B    := pairZeroB_sound zero4B_sound
private theorem zero16B_sound   : ZeroStepSound 16   zero16B   := pairZeroB_sound zero8B_sound
private theorem zero32B_sound   : ZeroStepSound 32   zero32B   := pairZeroB_sound zero16B_sound
private theorem zero64B_sound   : ZeroStepSound 64   zero64B   := pairZeroB_sound zero32B_sound
private theorem zero128B_sound  : ZeroStepSound 128  zero128B  := pairZeroB_sound zero64B_sound
private theorem zero256B_sound  : ZeroStepSound 256  zero256B  := pairZeroB_sound zero128B_sound
private theorem zero512B_sound  : ZeroStepSound 512  zero512B  := pairZeroB_sound zero256B_sound
private theorem zero1024B_sound : ZeroStepSound 1024 zero1024B := pairZeroB_sound zero512B_sound
private theorem zero2048B_sound : ZeroStepSound 2048 zero2048B := pairZeroB_sound zero1024B_sound
private theorem zero4096B_sound : ZeroStepSound 4096 zero4096B := pairZeroB_sound zero2048B_sound

private theorem iterZeroB_sound {m : Nat} {step : ZeroBytesStep} (hstep : ZeroStepSound m step) :
    ∀ q : Nat, ZeroStepSound (q * m) (iterZeroB step q)
  | 0 => by
    intro k rs h
    rw [Nat.zero_mul]
    exact ⟨Nat.zero_le _, rfl, h⟩
  | q + 1 => by
    intro k rs h
    rw [Nat.succ_mul, Nat.add_comm]
    exact zeroStep_compose hstep (iterZeroB_sound hstep q) k rs h

theorem fastMatchZerosExact_sound {n : Nat} {rs : List (BitVec 8)}
    (h : fastMatchZerosExact n rs = true) :
    rs = List.replicate n 0#8 := by
  have hcomp :=
    zeroStep_compose (iterZeroB_sound zero4096B_sound (n / 4096))
      (zeroStep_compose (iterZeroB_sound zero256B_sound ((n % 4096) / 256))
        (zeroStep_compose (iterZeroB_sound zero16B_sound (((n % 4096) % 256) / 16))
          (iterZeroB_sound zero1B_sound (((n % 4096) % 256) % 16))))
  have hsum : n / 4096 * 4096 + (n % 4096 / 256 * 256 +
      (n % 4096 % 256 / 16 * 16 + n % 4096 % 256 % 16 * 1)) = n := by omega
  rcases hcomp isNilBytes rs h with ⟨_, htake, hend⟩
  rw [hsum] at htake hend
  have hdrop : rs.drop n = [] := by
    cases hd : rs.drop n with
    | nil => rfl
    | cons _ _ => rw [hd] at hend; cases hend
  rw [← List.take_append_drop n rs, htake, hdrop, List.append_nil]

private theorem fastEqPrefixCont_sound {len : Nat}
    {k : List (BitVec 8) → List (BitVec 8) → Bool} {rBytes fileRem : List (BitVec 8)}
    (h : fastEqPrefixCont len k rBytes fileRem = true) :
    len ≤ rBytes.length ∧ len ≤ fileRem.length ∧
      rBytes.take len = fileRem.take len ∧ k (rBytes.drop len) (fileRem.drop len) = true := by
  have hcomp :=
    eqStep_compose (iterEqB_sound eq65536B_sound (len / 65536))
      (eqStep_compose (iterEqB_sound eq4096B_sound ((len % 65536) / 4096))
        (eqStep_compose (iterEqB_sound eq256B_sound (((len % 65536) % 4096) / 256))
          (eqStep_compose (iterEqB_sound eq16B_sound ((((len % 65536) % 4096) % 256) / 16))
            (iterEqB_sound eq1B_sound ((((len % 65536) % 4096) % 256) % 16)))))
  have hsum : len / 65536 * 65536 + (len % 65536 / 4096 * 4096 +
      (len % 65536 % 4096 / 256 * 256 +
        (len % 65536 % 4096 % 256 / 16 * 16 +
          len % 65536 % 4096 % 256 % 16 * 1))) = len := by omega
  rcases hcomp k rBytes fileRem h with ⟨hr, hf, htake, hk⟩
  rw [hsum] at hr hf htake hk
  exact ⟨hr, hf, htake, hk⟩

private theorem fastMatchSegBytes_sound {fileRem rBytes : List (BitVec 8)} {fileLen padLen : Nat}
    (h : fastMatchSegBytes fileRem rBytes fileLen padLen = true) :
    rBytes = fileRem.take fileLen ++ List.replicate padLen 0#8 := by
  rcases fastEqPrefixCont_sound h with ⟨_, _, htake, hpad⟩
  have hzeros := fastMatchZerosExact_sound hpad
  rw [← List.take_append_drop fileLen rBytes, htake, hzeros]

/-- Extend a verified segment prefix `rBytes.take off = (bytes.drop fileStart).take off` by one
independent chunk `fastMatchSliceAt bytes rBytes (fileStart + off) off len = true`. -/
theorem take_append_slice_of_match {bytes rBytes : List (BitVec 8)} {fileStart off len : Nat}
    (hprev : rBytes.take off = (bytes.drop fileStart).take off)
    (hchunk : fastMatchSliceAt bytes rBytes (fileStart + off) off len = true) :
    rBytes.take (off + len) = (bytes.drop fileStart).take (off + len) := by
  unfold fastMatchSliceAt at hchunk
  simp only [withList_eq, fastDropBytes_eq_drop] at hchunk
  rcases fastEqPrefixCont_sound hchunk with ⟨_, _, htake, _⟩
  rw [← List.drop_drop] at htake
  exact take_add_eq hprev htake

/-- Finish a segment equality `rBytes = d.toBytes bytes` from a verified prefix `[0, off)` and a
verified final chunk + zero padding `[off, d.fileLen)` (with `off + len = d.fileLen`). -/
theorem segBytes_eq_of_take_and_tail {bytes rBytes : List (BitVec 8)} {d : FastSegDesc}
    {off len : Nat}
    (hlen : off + len = d.fileLen)
    (hprev : rBytes.take off = (bytes.drop d.fileStart).take off)
    (htail : fastMatchSliceAndPadAt bytes rBytes (d.fileStart + off) off len d.padLen = true) :
    rBytes = d.toBytes bytes := by
  unfold fastMatchSliceAndPadAt fastMatchSegBytes at htail
  simp only [withList_eq, fastDropBytes_eq_drop] at htail
  rcases fastEqPrefixCont_sound htail with ⟨_, _, htake, hpad⟩
  rw [← List.drop_drop] at htake
  have hfull_take : rBytes.take d.fileLen = (bytes.drop d.fileStart).take d.fileLen := by
    rw [← hlen]
    exact take_add_eq hprev htake
  have hfull_drop : rBytes.drop d.fileLen = List.replicate d.padLen 0#8 := by
    rw [← hlen, ← List.drop_drop]
    exact fastMatchZerosExact_sound hpad
  rw [FastSegDesc.toBytes_eq_append, ← List.take_append_drop d.fileLen rBytes, hfull_take, hfull_drop]

/-- Pure-BSS (`d.fileLen = 0`) segment equality from `fastMatchZerosExact`. -/
theorem segBytes_eq_of_zeros {bytes rBytes : List (BitVec 8)} {d : FastSegDesc}
    (hfl0 : d.fileLen = 0)
    (hz : fastMatchZerosExact d.padLen rBytes = true) :
    rBytes = d.toBytes bytes := by
  rw [FastSegDesc.toBytes_eq_append, hfl0, List.take_zero, List.nil_append]
  exact fastMatchZerosExact_sound hz

private theorem segBytesAt_eq_head {i : Nat} {rs : List Snapshot.Region} {r : Snapshot.Region}
    {rest : List Snapshot.Region} (h : rs.drop i = r :: rest) :
    segBytesAt i rs = r.bytes := by
  induction i generalizing rs with
  | zero =>
    simp only [List.drop_zero] at h
    subst h
    rfl
  | succ n ih =>
    cases rs with
    | nil => simp at h
    | cons _ tl =>
      simp only [List.drop_succ_cons] at h
      exact ih h

theorem segs_eq_nil_at {bytes : List (BitVec 8)} {rs : List Snapshot.Region} {i : Nat}
    (h : (rs.drop i).isEmpty = true) :
    ([] : List FastSegDesc).map (FastSegDesc.toRegion bytes) = rs.drop i := by
  cases hd : rs.drop i with
  | nil => rfl
  | cons _ _ => rw [hd] at h; cases h

theorem segs_eq_cons_at {bytes : List (BitVec 8)} {d : FastSegDesc} {ds : List FastSegDesc}
    {rs : List Snapshot.Region} {i : Nat}
    (hmeta : segMetaEqAt i rs d = true)
    (hbytes : segBytesAt i rs = d.toBytes bytes)
    (htail : ds.map (FastSegDesc.toRegion bytes) = rs.drop (i + 1)) :
    (d :: ds).map (FastSegDesc.toRegion bytes) = rs.drop i := by
  unfold segMetaEqAt at hmeta
  cases hd : rs.drop i with
  | nil => rw [hd] at hmeta; cases hmeta
  | cons r rest =>
    rw [hd] at hmeta
    simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
    rcases hmeta with ⟨⟨hstart, hperm⟩, hna⟩
    have hb : r.bytes = d.toBytes bytes := (segBytesAt_eq_head hd).symm.trans hbytes
    have hr : d.toRegion bytes = r := by
      cases r
      simp only [FastSegDesc.toRegion] at *
      subst hstart hperm hna hb
      rfl
    have hrest : rs.drop (i + 1) = rest := by
      have h1 : (rs.drop i).drop 1 = rs.drop (i + 1) := by rw [List.drop_drop]
      rw [hd] at h1
      exact h1.symm
    rw [hrest] at htail
    simp [hr, htail]

/-- Assemble `ElfImage.parse bytes = .ok img` from a verified descriptor `fastCheckElfDesc`,
scalar header metadata match, symbolic `.symtab` match, and verified segment list equality. -/
theorem parse_of_desc_and_segs {bytes : List (BitVec 8)} {desc : FastElfDesc} {img : ElfImage}
    (hdesc : fastCheckElfDesc bytes desc = true)
    (hmeta : headerMetaEq img desc = true)
    (hsyms : img.symbols = parseSymbolsOrEmpty bytes)
    (hsegs : desc.segments.map (FastSegDesc.toRegion bytes) = img.segments) :
    ElfImage.parse bytes = .ok img := by
  unfold headerMetaEq at hmeta
  simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨he, hph⟩, hphent⟩, hphnum⟩, hbrk⟩
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc hdesc
  have hps := parse_symbols_eq_of_parse hparse
  have hsyms_eq : parseSymbolsOrEmpty bytes = syms := parseSymbolsOrEmpty_eq_of_ok hps
  cases img
  simp only [FastElfDesc.toElfImage] at *
  subst he hph hphent hphnum hbrk hsegs
  rw [hsyms, hsyms_eq]
  exact hparse

end Symbolic.BugInjection.Proofs.CliExec.FastElfFull

public meta section

namespace Symbolic.BugInjection.Proofs.CliExec.FastElfFull

open Lean Elab Term Command
open Symbolic.BugInjection.Proofs.CliExec.FastElfSymtab
  (fastCheckCliElfAddrsSymtab fastCheckCliElfAddrsSymtabAt
   resolveCliElfAddrs_of_fastCheck resolveCliElfAddrs_of_fastCheckAt)

def permToExpr (p : Arm64.Perm) : Expr :=
  mkAppN (Lean.mkConst ``AsmCore.Perm.mk)
    #[toExpr p.r, toExpr p.w, toExpr p.x]

def regionToExpr (r : Arm64.Snapshot.Region) : TermElabM Expr := do
  let ba := Id.run do
    let mut acc := ByteArray.emptyWithCapacity r.bytes.length
    for b in r.bytes do
      acc := acc.push (UInt8.ofNat b.toNat)
    return acc
  let bytesExpr ← Arm64.IncludeBytes.elabBytes ba
  return mkAppN (Lean.mkConst ``AsmCore.Snapshot.Region.mk)
    #[Arm64.IncludeBytes.bv64Expr r.start.toNat,
      permToExpr r.perm,
      bytesExpr,
      mkNatLit r.nonAnonLen]

def symPairToExpr (p : String × BitVec 64) : Expr :=
  let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
  mkAppN (Lean.mkConst ``Prod.mk [Level.zero, Level.zero])
    #[Lean.mkConst ``String, bv64Ty, toExpr p.1, Arm64.IncludeBytes.bv64Expr p.2.toNat]

def elfImageToExpr (img : Arm64.Process.ElfImage)
    (symsExprOverride : Option Expr := none) : TermElabM Expr := do
  let regTy := Lean.mkConst ``Arm64.Snapshot.Region
  let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
  let symTy := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``String) bv64Ty
  let segExprs ← img.segments.mapM regionToExpr
  let segsExpr := Arm64.IncludeBytes.listExpr regTy segExprs
  let symsExpr := match symsExprOverride with
    | some e => e
    | none => Arm64.IncludeBytes.listExpr symTy (img.symbols.map symPairToExpr)
  return mkAppN (Lean.mkConst ``AsmCore.Process.ElfImage.mk)
    #[Arm64.IncludeBytes.bv64Expr img.entry.toNat,
      Arm64.IncludeBytes.bv64Expr img.phdrVaddr.toNat,
      mkNatLit img.phent,
      mkNatLit img.phnum,
      segsExpr,
      Arm64.IncludeBytes.bv64Expr img.brkStart.toNat,
      symsExpr]

/-- Unpack `len` little-endian bytes of `v : Nat` onto `acc` using divide-and-conquer shifts
(`O(len log len)`), inverting `AsmCore.Process.FileBytes.encodeNatLE`. -/
partial def pushNatLE (v len : Nat) (acc : ByteArray) : ByteArray :=
  if len ≤ 8 then Id.run do
    let mut out := acc
    let mut x := v
    for _ in [0:len] do
      out := out.push (UInt8.ofNat (x &&& 0xff))
      x := x >>> 8
    return out
  else
    let half := len / 2
    let shift := half * 8
    let hi := v >>> shift
    let lo := v - (hi <<< shift)
    let out := pushNatLE lo half acc
    pushNatLE hi (len - half) out

/-- Extract a raw `ByteArray` from a `List (BitVec 8)` definition expression iteratively
(handles `file_bytes%` compact `FileBytes.{concat,unpack*}` trees, flat `List.cons`,
`IncludeBytes.cons16`, and chunked `_includeBytes` defs). -/
def extractByteArrayFromExpr (env : Environment) (e0 : Expr) : Except String ByteArray := do
  let mut cur := e0
  let mut acc := ByteArray.emptyWithCapacity (1536 * 1024)
  let parseNatLit (arg : Expr) : Except String Nat :=
    match arg with
    | .lit (.natVal n) => .ok n
    | _ =>
      if arg.isAppOfArity ``OfNat.ofNat 3 then
        match arg.appFn!.appArg! with
        | .lit (.natVal n) => .ok n
        | _ => .error s!"extractByteArrayFromExpr: non-literal OfNat nat {arg}"
      else
        .error s!"extractByteArrayFromExpr: non-literal nat {arg}"
  let parseBv8 (be : Expr) : Except String UInt8 :=
    if be.isAppOfArity ``BitVec.ofNat 2 then
      match parseNatLit be.appArg! with
      | .ok n => .ok (UInt8.ofNat n)
      | .error err => .error err
    else
      .error s!"extractByteArrayFromExpr: unexpected byte expr {be}"
  let unpackSize? (nm : Name) : Option Nat :=
    match nm with
    | `AsmCore.Process.FileBytes.unpack8 => some 8
    | `AsmCore.Process.FileBytes.unpack16 => some 16
    | `AsmCore.Process.FileBytes.unpack32 => some 32
    | `AsmCore.Process.FileBytes.unpack64 => some 64
    | `AsmCore.Process.FileBytes.unpack128 => some 128
    | `AsmCore.Process.FileBytes.unpack256 => some 256
    | `AsmCore.Process.FileBytes.unpack512 => some 512
    | `AsmCore.Process.FileBytes.unpack1024 => some 1024
    | `AsmCore.Process.FileBytes.unpack2048 => some 2048
    | `AsmCore.Process.FileBytes.unpack4096 => some 4096
    | _ => none
  let decodeBuilders (initStack : Array Expr) (a0 : ByteArray) : Except String ByteArray := do
    let mut stack := initStack
    let mut out := a0
    let mut bsteps : Nat := 0
    while !stack.isEmpty do
      bsteps := bsteps + 1
      if bsteps ≥ 2000000 then
        throw "extractByteArrayFromExpr: exceeded FileBytes builder step bound"
      let b := stack.back!
      stack := stack.pop
      match b with
      | .const nm _ =>
        match env.find? nm with
        | some (.defnInfo val) => stack := stack.push val.value
        | _ => throw s!"extractByteArrayFromExpr: cannot unfold FileBytes builder {nm}"
      | _ =>
        if b.isAppOfArity `AsmCore.Process.FileBytes.concat 2 then
          let args := b.getAppArgs
          stack := stack.push args[1]!
          stack := stack.push args[0]!
        else
          match b.getAppFn with
          | .const nm _ =>
            match unpackSize? nm with
            | some sz =>
              let args := b.getAppArgs
              if args.size == 1 then
                let v ← parseNatLit args[0]!
                out := pushNatLE v sz out
              else
                throw s!"extractByteArrayFromExpr: unexpected unpack arity {args.size} for {nm}"
            | none => throw s!"extractByteArrayFromExpr: unexpected FileBytes builder {nm}"
          | fn => throw s!"extractByteArrayFromExpr: unexpected FileBytes builder fn {fn}"
    return out
  let mut steps : Nat := 0
  while steps < 20000000 do
    steps := steps + 1
    match cur with
    | .const nm _ =>
      match env.find? nm with
      | some (.defnInfo val) => cur := val.value
      | _ => throw s!"extractByteArrayFromExpr: cannot unfold constant {nm}"
    | _ =>
      if cur.isAppOfArity ``List.nil 1 then
        return acc
      else if cur.isAppOfArity ``List.cons 3 then
        let b ← parseBv8 cur.appFn!.appArg!
        acc := acc.push b
        cur := cur.appArg!
      else if cur.isAppOfArity ``Arm64.IncludeBytes.cons16 17 then
        let args := cur.getAppArgs
        for i in [0:16] do
          let b ← parseBv8 args[i]!
          acc := acc.push b
        cur := args[16]!
      else if cur.isAppOfArity `AsmCore.Process.FileBytes.concat 3 then
        let args := cur.getAppArgs
        acc ← decodeBuilders #[args[1]!, args[0]!] acc
        cur := args[2]!
      else
        match cur.getAppFn with
        | .const nm _ =>
          match unpackSize? nm with
          | some sz =>
            let args := cur.getAppArgs
            if args.size == 2 then
              let v ← parseNatLit args[0]!
              acc := pushNatLE v sz acc
              cur := args[1]!
            else
              throw s!"extractByteArrayFromExpr: unexpected list node {cur.getAppFn}"
          | none =>
            throw s!"extractByteArrayFromExpr: unexpected list node {cur.getAppFn}"
        | _ =>
          throw s!"extractByteArrayFromExpr: unexpected list node {cur.getAppFn}"
  throw "extractByteArrayFromExpr: exceeded step bound"

/-- If `CryptoVerification.BugInjection.mutantCliElfBytes` is already in the environment and its
raw bytes match `ba` byte-for-byte, emit `parseSymbolsOrEmpty mutantCliElfBytes` for the `symbols`
field instead of materializing hundreds of `String` literals. -/
def matchingMutantSymbolsExpr? (ba : ByteArray) : TermElabM (Option Expr) := do
  let mutantBytesName : Name := `CryptoVerification.BugInjection.mutantCliElfBytes
  let env ← getEnv
  match env.find? mutantBytesName with
  | some (.defnInfo val) =>
    match extractByteArrayFromExpr env val.value with
    | .ok mutantBa =>
      if ba.data == mutantBa.data then
        return some (mkApp (Lean.mkConst ``parseSymbolsOrEmpty) (Lean.mkConst mutantBytesName))
      else
        return none
    | .error err => throwError "elf_image%: failed to decode {mutantBytesName}: {err}"
  | _ => return none

syntax (name := bugInjectionElfImageTerm) "elf_image% " str : term

@[term_elab bugInjectionElfImageTerm]
def elabBugInjectionElfImage : TermElab := fun stx _ => do
  match stx with
  | `(elf_image% $relStx:str) =>
    let fileName ← getFileName
    let baseDir := (System.FilePath.mk fileName).parent.getD (System.FilePath.mk ".")
    let targetPath := baseDir / relStx.getString
    let (ba : ByteArray) ← IO.FS.readBinFile targetPath
    let mut bytesRev : List (BitVec 8) := []
    for i in [0:ba.size] do
      bytesRev := BitVec.ofNat 8 (ba.get! i).toNat :: bytesRev
    let bytes := bytesRev.reverse
    match Arm64.Process.ElfImage.parse bytes with
    | .error err => throwError s!"elf_image%: failed to parse {targetPath}: {err}"
    | .ok img =>
      let symsOverride ← matchingMutantSymbolsExpr? ba
      elfImageToExpr img symsOverride
  | _ => throwUnsupportedSyntax

/-! ## 4. Chunked Certificate Command Elaborator (`elab_mutant_parse_certs`) -/

structure MetaSegDesc where
  start      : Nat
  permR      : Bool
  permW      : Bool
  permX      : Bool
  regionSize : Nat
  fileStart  : Nat
  fileLen    : Nat
  padLen     : Nat
  nonAnonLen : Nat
  deriving Inhabited

structure MetaElfSummary where
  fileSize  : Nat
  entry     : Nat
  phdrVaddr : Nat
  phent     : Nat
  phnum     : Nat
  segments  : List MetaSegDesc
  brkStart  : Nat
  eShoff    : Nat
  symStart? : Option Nat

def baGetByte (ba : ByteArray) (off : Nat) : Nat :=
  if h : off < ba.size then (ba.get off h).toNat else 0

def baReadU16LE (ba : ByteArray) (off : Nat) : Nat :=
  baGetByte ba off ||| (baGetByte ba (off + 1) <<< 8)

def baReadU32LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU16LE ba off ||| (baReadU16LE ba (off + 2) <<< 16)

def baReadU64LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU32LE ba off ||| (baReadU32LE ba (off + 4) <<< 32)

def metaPageAlignDown (x : Nat) : Nat := (x / 4096) * 4096

def metaPageAlignUp (x : Nat) : Nat := ((x + 4095) / 4096) * 4096

def insertMetaSegSorted (s : MetaSegDesc) : List MetaSegDesc → List MetaSegDesc
  | [] => [s]
  | q :: qs => if s.start ≤ q.start then s :: q :: qs else q :: insertMetaSegSorted s qs

/-- Parse ELF64 header, `PT_LOAD` descriptors, and `SHT_SYMTAB` global start offset from `ba`. -/
def parseMetaElfSummary (ba : ByteArray) : Except String MetaElfSummary := do
  let fileSize := ba.size
  if fileSize < 64 then
    throw "parseMetaElfSummary: file shorter than 64 bytes"
  let eEntry     := baReadU64LE ba 24
  let ePhoff     := baReadU64LE ba 32
  let eShoff     := baReadU64LE ba 40
  let ePhentsize := baReadU16LE ba 54
  let ePhnum     := baReadU16LE ba 56
  let eShentsize := baReadU16LE ba 58
  let eShnum     := baReadU16LE ba 60
  let ePhBytes   := ePhnum * 56
  if ePhentsize != 56 || ePhnum == 0 || ePhoff + ePhBytes > fileSize then
    throw "parseMetaElfSummary: invalid program header table"
  let mut segs : List MetaSegDesc := []
  let mut phdrVaddr : Nat := 0
  let mut maxEnd : Nat := 0
  for i in [0:ePhnum] do
    let phOff   := ePhoff + i * 56
    let pType   := baReadU32LE ba phOff
    let pFlags  := baReadU32LE ba (phOff + 4)
    let pOffset := baReadU64LE ba (phOff + 8)
    let pVaddr  := baReadU64LE ba (phOff + 16)
    let pFilesz := baReadU64LE ba (phOff + 32)
    let pMemsz  := baReadU64LE ba (phOff + 40)
    if pType == 6 then
      phdrVaddr := pVaddr
    else if pType == 1 && pMemsz > 0 then
      let pageStart  := metaPageAlignDown pVaddr
      let lead       := pVaddr - pageStart
      let pageEnd    := metaPageAlignUp (pVaddr + pMemsz)
      let regionSize := pageEnd - pageStart
      let (fileStart, fileLen, padLen) :=
        if pFilesz == pMemsz then
          let fs := pOffset - lead
          let avail := Nat.min regionSize (fileSize - fs)
          (fs, avail, regionSize - avail)
        else if pFilesz > 0 then
          let fs := pOffset - lead
          let fl := (pOffset + pFilesz) - fs
          (fs, fl, pageEnd - (pVaddr + pFilesz))
        else
          (0, 0, regionSize)
      let nonAnonLen := if pFilesz > 0 then metaPageAlignUp (pVaddr + pFilesz) - pageStart else 0
      let seg : MetaSegDesc :=
        { start      := pageStart
          permR      := (pFlags &&& 4) != 0
          permW      := (pFlags &&& 2) != 0
          permX      := (pFlags &&& 1) != 0
          regionSize := regionSize
          fileStart  := fileStart
          fileLen    := fileLen
          padLen     := padLen
          nonAnonLen := nonAnonLen }
      segs := insertMetaSegSorted seg segs
      let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
      let fileMapEnd   := pOffset + pFilesz
      if phdrVaddr == 0 && fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
        phdrVaddr := pageStart + (ePhoff - fileMapStart) +
          (if fileMapStart == pOffset then lead else 0)
      maxEnd := Nat.max maxEnd pageEnd
  let mut symStart? : Option Nat := none
  if eShnum > 0 && eShentsize == 64 && eShoff + eShnum * 64 ≤ fileSize then
    for i in [0:eShnum] do
      if symStart?.isNone then
        let shOff := eShoff + i * 64
        if baReadU32LE ba (shOff + 4) == 2 then
          let shOffset := baReadU64LE ba (shOff + 24)
          symStart? := some shOffset
  return {
    fileSize  := fileSize
    entry     := eEntry
    phdrVaddr := phdrVaddr
    phent     := 56
    phnum     := ePhnum
    segments  := segs
    brkStart  := maxEnd
    eShoff    := eShoff
    symStart? := symStart?
  }

def metaSegToExpr (s : MetaSegDesc) : Expr :=
  let permE := mkAppN (Lean.mkConst ``AsmCore.Perm.mk)
    #[toExpr s.permR, toExpr s.permW, toExpr s.permX]
  mkAppN (Lean.mkConst ``AtomSep.Process.FastSegDesc.mk)
    #[Arm64.IncludeBytes.bv64Expr s.start,
      permE,
      mkNatLit s.regionSize,
      mkNatLit s.fileStart,
      mkNatLit s.fileLen,
      mkNatLit s.padLen,
      mkNatLit s.nonAnonLen]

def metaSummaryToDescExpr (s : MetaElfSummary) : Expr :=
  let segTy := Lean.mkConst ``AtomSep.Process.FastSegDesc
  let segsE := Arm64.IncludeBytes.listExpr segTy (s.segments.map metaSegToExpr)
  mkAppN (Lean.mkConst ``AtomSep.Process.FastElfDesc.mk)
    #[Arm64.IncludeBytes.bv64Expr s.entry,
      Arm64.IncludeBytes.bv64Expr s.phdrVaddr,
      mkNatLit s.phent,
      mkNatLit s.phnum,
      segsE,
      Arm64.IncludeBytes.bv64Expr s.brkStart]

def mkBoolEqTrue (lhs : Expr) : Expr :=
  mkApp3 (Lean.mkConst ``Eq [Level.one]) (Lean.mkConst ``Bool) lhs (Lean.mkConst ``Bool.true)

def mkEqReflTrue : Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)

def mkNatEqRefl (n : Nat) : Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Nat) (mkNatLit n)

/-- `elab_mutant_parse_certs <stem> from <bytesId> <imgId> <addrsId>`:
Synthesizes the public compiled ELF descriptor `<stem>_desc : FastElfCore.FastElfDesc` together
with independent kernel-checked certificate theorems (`<stem>_desc_ok`, per-256-KiB segment-chunk
theorems, `<stem>_parse`, and `<stem>_resolveAddrs`) so Lean's kernel destroys its `m_whnf` cache
between certificates and peak RSS stays near the single-pass floor. -/
syntax (name := elabMutantParseCertsCmd)
  "elab_mutant_parse_certs " ident " from " ident ident ident : command

@[command_elab elabMutantParseCertsCmd]
def elabMutantParseCerts : CommandElab := fun stx => do
  match stx with
  | `(elab_mutant_parse_certs $stemStx:ident from $bytesId:ident $imgId:ident $addrsId:ident) =>
    let stem := stemStx.getId
    let currNs ← getCurrNamespace
    let mkDeclName (suffix : String) : Name :=
      currNs ++ Name.mkSimple s!"{stem}_{suffix}"
    let (bytesName, imgName, addrsName) ← liftTermElabM do
      let b ← resolveGlobalConstNoOverload bytesId
      let i ← resolveGlobalConstNoOverload imgId
      let a ← resolveGlobalConstNoOverload addrsId
      return (b, i, a)
    let env ← getEnv
    let bytesVal ← match env.find? bytesName with
      | some (.defnInfo val) => pure val.value
      | _ => throwError "elab_mutant_parse_certs: {bytesName} is not a definition"
    let ba ← match extractByteArrayFromExpr env bytesVal with
      | .ok ba => pure ba
      | .error err => throwError "elab_mutant_parse_certs: {err}"
    let summary ← match parseMetaElfSummary ba with
      | .ok s => pure s
      | .error err => throwError "elab_mutant_parse_certs: {err}"
    let bytesE := Lean.mkConst bytesName
    let imgE := Lean.mkConst imgName
    let addrsE := Lean.mkConst addrsName
    let imgSegsE := mkApp (Lean.mkConst ``AsmCore.Process.ElfImage.segments) imgE
    let descE := metaSummaryToDescExpr summary
    let eqTrue := mkEqReflTrue
    let bv8ListTy := mkApp (Lean.mkConst ``List [Level.zero]) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8))
    let symListTy :=
      mkApp (Lean.mkConst ``List [Level.zero])
        (mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero])
          (Lean.mkConst ``String) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)))

    -- 1. Public descriptor (`<stem>_desc : FastElfCore.FastElfDesc`) and parse certificate
    --    (`fastCheckElfDesc bytes <stem>_desc = true`)
    let descName := mkDeclName "desc"
    let descTy := Lean.mkConst ``AtomSep.Process.FastElfDesc
    liftTermElabM <| Lean.withExporting (isExporting := true) do
      Lean.addAndCompile (.defnDecl (Lean.mkDefinitionValEx descName [] descTy descE
        (.regular 0) .safe [descName]))
    let descRef := Lean.mkConst descName
    let descOkName := mkDeclName "desc_ok"
    let descOkTy := mkBoolEqTrue (mkApp2 (Lean.mkConst ``AtomSep.Process.fastCheckElfDesc) bytesE descRef)
    liftTermElabM <| addDecl (.thmDecl {
      name := descOkName
      levelParams := []
      type := descOkTy
      value := eqTrue
    })

    -- 2. Independent 256 KiB chunk certificates per segment
    let chunkSize : Nat := 262144
    let segsArr := summary.segments.toArray
    let mut segBytesPrfs : Array (Expr × Expr) := #[]
    for segIdx in [0:segsArr.size] do
      let seg := segsArr[segIdx]!
      let segDescE := metaSegToExpr seg
      let rBytesE := mkApp2 (Lean.mkConst ``segBytesAt) (mkNatLit segIdx) imgSegsE
      let segBytesOkName := mkDeclName s!"seg{segIdx}_bytes_eq"
      let segBytesEqTy :=
        mkApp3 (Lean.mkConst ``Eq [Level.one]) bv8ListTy rBytesE
          (mkApp2 (Lean.mkConst ``AtomSep.Process.FastSegDesc.toBytes) bytesE segDescE)
      let segBytesPrf : Expr ← do
        if seg.fileLen == 0 then
          let zName := mkDeclName s!"seg{segIdx}_zeros_ok"
          let zTy := mkBoolEqTrue (mkApp2 (Lean.mkConst ``fastMatchZerosExact) (mkNatLit seg.padLen) rBytesE)
          liftTermElabM <| addDecl (.thmDecl {
            name := zName
            levelParams := []
            type := zTy
            value := eqTrue
          })
          pure <| mkAppN (Lean.mkConst ``segBytes_eq_of_zeros)
            #[bytesE, rBytesE, segDescE, mkNatEqRefl 0, Lean.mkConst zName]
        else
          let mut off : Nat := 0
          let mut chunkIdx : Nat := 0
          let mut prevTakePrf : Expr :=
            mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) bv8ListTy
              (mkApp (Lean.mkConst ``List.nil [Level.zero]) (mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)))
          while off + chunkSize < seg.fileLen do
            let cName := mkDeclName s!"seg{segIdx}_c{chunkIdx}_ok"
            let cTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``fastMatchSliceAt)
              #[bytesE, rBytesE, mkNatLit (seg.fileStart + off), mkNatLit off, mkNatLit chunkSize]
            liftTermElabM <| addDecl (.thmDecl {
              name := cName
              levelParams := []
              type := cTy
              value := eqTrue
            })
            prevTakePrf := mkAppN (Lean.mkConst ``take_append_slice_of_match)
              #[bytesE, rBytesE, mkNatLit seg.fileStart, mkNatLit off, mkNatLit chunkSize,
                prevTakePrf, Lean.mkConst cName]
            off := off + chunkSize
            chunkIdx := chunkIdx + 1
          let remLen := seg.fileLen - off
          let tailName := mkDeclName s!"seg{segIdx}_c{chunkIdx}_ok"
          let tailTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``fastMatchSliceAndPadAt)
            #[bytesE, rBytesE, mkNatLit (seg.fileStart + off), mkNatLit off,
              mkNatLit remLen, mkNatLit seg.padLen]
          liftTermElabM <| addDecl (.thmDecl {
            name := tailName
            levelParams := []
            type := tailTy
            value := eqTrue
          })
          pure <| mkAppN (Lean.mkConst ``segBytes_eq_of_take_and_tail)
            #[bytesE, rBytesE, segDescE, mkNatLit off, mkNatLit remLen,
              mkNatEqRefl seg.fileLen, prevTakePrf, Lean.mkConst tailName]
      liftTermElabM <| addDecl (.thmDecl {
        name := segBytesOkName
        levelParams := []
        type := segBytesEqTy
        value := segBytesPrf
      })
      segBytesPrfs := segBytesPrfs.push (segDescE, Lean.mkConst segBytesOkName)

    -- 3. Assemble `desc.segments.map (FastSegDesc.toRegion bytes) = img.segments`
    let segTy := Lean.mkConst ``AtomSep.Process.FastSegDesc
    let mut dsTailE := mkApp (Lean.mkConst ``List.nil [Level.zero]) segTy
    let mut segsEqPrf : Expr :=
      mkAppN (Lean.mkConst ``segs_eq_nil_at) #[bytesE, imgSegsE, mkNatLit segsArr.size, eqTrue]
    for revIdx in [0:segsArr.size] do
      let segIdx := segsArr.size - 1 - revIdx
      let (segDescE, hBytesE) := segBytesPrfs[segIdx]!
      segsEqPrf := mkAppN (Lean.mkConst ``segs_eq_cons_at)
        #[bytesE, segDescE, dsTailE, imgSegsE, mkNatLit segIdx, eqTrue, hBytesE, segsEqPrf]
      dsTailE := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) segTy segDescE dsTailE

    -- 4. Assemble `<stem>_parse : ElfImage.parse bytes = .ok img`
    let parseName := mkDeclName "parse"
    let parseTy :=
      mkApp3 (Lean.mkConst ``Eq [Level.one])
        (mkApp2 (Lean.mkConst ``Except [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``Arm64.Process.ElfImage))
        (mkApp (Lean.mkConst ``Arm64.Process.ElfImage.parse) bytesE)
        (mkApp3 (Lean.mkConst ``Except.ok [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``Arm64.Process.ElfImage) imgE)
    let hSymsRefl :=
      mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) symListTy
        (mkApp (Lean.mkConst ``parseSymbolsOrEmpty) bytesE)
    let parsePrf := mkAppN (Lean.mkConst ``parse_of_desc_and_segs)
      #[bytesE, descRef, imgE, Lean.mkConst descOkName, eqTrue, hSymsRefl, segsEqPrf]
    liftTermElabM <| addDecl (.thmDecl {
      name := parseName
      levelParams := []
      type := parseTy
      value := parsePrf
    })

    -- 5. Single-pass `.symtab` + `.strtab` certificate & `<stem>_resolveAddrs`
    let symtabOkName := mkDeclName "symtab_ok"
    let resolveName := mkDeclName "resolveAddrs"
    let resolveTy :=
      mkApp3 (Lean.mkConst ``Eq [Level.one])
        (mkApp2 (Lean.mkConst ``Except [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``CryptoVerification.SignalSession.CliElfAddrs))
        (mkApp2 (Lean.mkConst ``CryptoVerification.SignalSession.resolveCliElfAddrs) bytesE imgE)
        (mkApp3 (Lean.mkConst ``Except.ok [Level.zero, Level.zero])
          (Lean.mkConst ``String) (Lean.mkConst ``CryptoVerification.SignalSession.CliElfAddrs) addrsE)
    let resolvePrf ← match summary.symStart? with
      | some symStart =>
        if symStart ≤ summary.eShoff then
          let symTy := mkBoolEqTrue <| mkAppN (Lean.mkConst ``fastCheckCliElfAddrsSymtabAt)
            #[bytesE, mkNatLit summary.fileSize, mkNatLit symStart, addrsE]
          liftTermElabM <| addDecl (.thmDecl {
            name := symtabOkName
            levelParams := []
            type := symTy
            value := eqTrue
          })
          pure <| mkAppN (Lean.mkConst ``resolveCliElfAddrs_of_fastCheckAt)
            #[bytesE, imgE, mkNatLit summary.fileSize, mkNatLit symStart, addrsE,
              Lean.mkConst parseName, Lean.mkConst symtabOkName]
        else
          let symTy := mkBoolEqTrue <| mkApp2 (Lean.mkConst ``fastCheckCliElfAddrsSymtab) bytesE addrsE
          liftTermElabM <| addDecl (.thmDecl {
            name := symtabOkName
            levelParams := []
            type := symTy
            value := eqTrue
          })
          pure <| mkAppN (Lean.mkConst ``resolveCliElfAddrs_of_fastCheck)
            #[bytesE, imgE, addrsE, Lean.mkConst parseName, Lean.mkConst symtabOkName]
      | none =>
        let symTy := mkBoolEqTrue <| mkApp2 (Lean.mkConst ``fastCheckCliElfAddrsSymtab) bytesE addrsE
        liftTermElabM <| addDecl (.thmDecl {
          name := symtabOkName
          levelParams := []
          type := symTy
          value := eqTrue
        })
        pure <| mkAppN (Lean.mkConst ``resolveCliElfAddrs_of_fastCheck)
          #[bytesE, imgE, addrsE, Lean.mkConst parseName, Lean.mkConst symtabOkName]
    liftTermElabM <| addDecl (.thmDecl {
      name := resolveName
      levelParams := []
      type := resolveTy
      value := resolvePrf
    })
  | _ => throwUnsupportedSyntax

end Symbolic.BugInjection.Proofs.CliExec.FastElfFull
end
