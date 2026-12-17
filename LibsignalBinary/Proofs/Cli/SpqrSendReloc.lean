/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import

/-!
# Relocatable Struct Ownership & NEON Splitters (`LibsignalBinary.Proofs.Cli.SpqrSendReloc`)

Compositional separation-logic relocation combinators (`Relocatable sz P`), core SPQR `Relocatable`
instances, and 16-byte / 8-byte `ptsTo` splitting lemmas for Rust by-value stack moves (`memcpy` and
NEON `ldp q, q` / `stp q, q`) inside `spqr::send::<Coins>` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendReloc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails Dfrac Reaches ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit emp
  sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open CryptoVerification.LibsignalSpqrV1 (
  Poly Point SortedSetPt PolyEncoder PolyDecoder Authenticator
  ChainParamsPB ChainPB VersionNegotiationPB Chain EpochSecret
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrFlatVecOwn SpqrByteVecOwn AuthenticatorOwn
  gf16ListLeBytes ptListLeBytes PolySliceOwn PointSliceOwn SortedSetSliceOwn
  PolyEncoderOwn PolyDecoderOwn VecDequeChainEpochOwn
  OptChainParamsPBOwn ChainOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn EpochSecretOwn
)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  AutoCliEngine.pure_intro_left hφ

/-! ## 1. `Relocatable` Combinator & Structural Closure Laws -/

abbrev Relocatable := AutoCliEngine.Relocatable

theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 :=
  Common.AtomSepHoareBase.add_ofNat_bound hbnd

theorem relocatable_emp : Relocatable 0 (fun _ => emp) := AutoCliEngine.relocatable_emp
theorem relocatable_ptsTo {sz : Nat} (bs : List (BitVec 8)) (hlen : bs.length = sz) :
    Relocatable sz (fun p => ptsTo p .full bs) := AutoCliEngine.relocatable_ptsTo bs hlen
theorem relocatable_ptsToU8 (v : BitVec 8) : Relocatable 1 (fun p => ptsToU8 p .full v) :=
  AutoCliEngine.relocatable_ptsToU8 v
theorem relocatable_ptsToU16 (v : BitVec 16) : Relocatable 2 (fun p => ptsToU16 p .full v) :=
  AutoCliEngine.relocatable_ptsToU16 v
theorem relocatable_ptsToU32 (v : BitVec 32) : Relocatable 4 (fun p => ptsToU32 p .full v) :=
  AutoCliEngine.relocatable_ptsToU32 v
theorem relocatable_ptsToU64 (v : BitVec 64) : Relocatable 8 (fun p => ptsToU64 p .full v) :=
  AutoCliEngine.relocatable_ptsToU64 v
theorem Relocatable.congr {sz : Nat} {P Q : BitVec 64 → SepProp}
    (hPQ : ∀ p, p.toNat + sz ≤ 2 ^ 64 → (P p ⊢ Q p) ∧ (Q p ⊢ P p)) (hP : Relocatable sz P) :
    Relocatable sz Q := AutoCliEngine.Relocatable.congr hPQ hP
theorem Relocatable.frame_const {sz : Nat} {P : BitVec 64 → SepProp} (R : SepProp)
    (hP : Relocatable sz P) : Relocatable sz (fun p => P p ∗ R) :=
  AutoCliEngine.Relocatable.frame_const R hP
theorem Relocatable.pure_left {sz : Nat} {P : BitVec 64 → SepProp} (φ : Prop)
    (hP : φ → Relocatable sz P) : Relocatable sz (fun p => ⌜φ⌝ ∗ P p) :=
  AutoCliEngine.Relocatable.pure_left φ hP
theorem Relocatable.bound_left {sz : Nat} {P : BitVec 64 → SepProp} (hP : Relocatable sz P) :
    Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ P p) :=
  AutoCliEngine.Relocatable.bound_left hP
theorem Relocatable.sepExists {α : Type} {sz : Nat} {P : α → BitVec 64 → SepProp}
    (hP : ∀ x, Relocatable sz (P x)) : Relocatable sz (fun p => ∃ₛ x : α, P x p) :=
  AutoCliEngine.Relocatable.sepExists hP
theorem Relocatable.seq {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) :
    Relocatable (n1 + n2) (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) :=
  AutoCliEngine.Relocatable.seq h1 h2
theorem relocatable_pad (n : Nat) :
    Relocatable n (fun p => ∃ₛ pad : List (BitVec 8), ⌜pad.length = n⌝ ∗ ptsTo p .full pad) :=
  AutoCliEngine.relocatable_pad n
theorem relocatable_vecHdr24 (w0 w1 w2 : BitVec 64) :
    Relocatable 24 (fun p =>
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) :=
  AutoCliEngine.relocatable_vecHdr24 w0 w1 w2

/-- Combines `bound_left`, `pure_left`, `frame_const`, and right-associated sep-conj rearrangement. -/
theorem relocatable_bound_pure_frame {sz : Nat} {φ : Prop} {P Q : BitVec 64 → SepProp} {R : SepProp}
    (hP : φ → Relocatable sz P)
    (heq : ∀ p, (P p ∗ R ⊢ Q p) ∧ (Q p ⊢ P p ∗ R)) :
    Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64 ∧ φ⌝ ∗ Q p) := by
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.bound_left (Relocatable.pure_left φ fun hφ => Relocatable.frame_const R (hP hφ)))
  · apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; intro hφ
    exact pure_sepConj_intro_left ⟨hb, hφ⟩ (heq p).1
  · apply pure_sepConj_elim_left; rintro ⟨hb, hφ⟩
    exact pure_sepConj_intro_left hb (pure_sepConj_intro_left hφ (heq p).2)

/-- Right-padded relocatable struct with existentially quantified padding tail of length `tlen`. -/
theorem relocatable_padded {isz tlen : Nat} {P : BitVec 64 → SepProp} (hP : Relocatable isz P) :
    Relocatable (isz + tlen) (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + (isz + tlen) ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        P p ∗ ptsTo (p + BitVec.ofNat 64 isz) .full tail) := by
  refine Relocatable.sepExists fun tail =>
    relocatable_bound_pure_frame (R := emp)
      (fun ht => Relocatable.seq hP (relocatable_ptsTo tail ht))
      (fun p => ⟨by sep_perm, by sep_perm⟩)

/-- Niche `None` variant: 8-byte tag followed by `tlen` existential padding bytes. -/
theorem relocatable_niche_none (tag : BitVec 64) (tlen : Nat) :
    Relocatable (8 + tlen) (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + (8 + tlen) ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        ptsToU64 p .full tag ∗ ptsTo (p + 8#64) .full tail) :=
  relocatable_padded (relocatable_ptsToU64 tag)

/-- 3-field sequential `Relocatable` with leading bound guard. -/
theorem relocatable_seq3 {n1 n2 n3 : Nat} {P1 P2 P3 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3) :
    Relocatable (n1 + n2 + n3) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3) ≤ 2 ^ 64⌝ ∗
      P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗ P3 (p + BitVec.ofNat 64 (n1 + n2))) := by
  refine Relocatable.bound_left (Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.seq (Relocatable.seq h1 h2) h3)) <;> sep_perm

/-- 4-field sequential `Relocatable` with leading bound guard. -/
theorem relocatable_seq4 {n1 n2 n3 n4 : Nat} {P1 P2 P3 P4 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (h4 : Relocatable n4 P4) :
    Relocatable (n1 + n2 + n3 + n4) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3 + n4) ≤ 2 ^ 64⌝ ∗
      P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗
      P3 (p + BitVec.ofNat 64 (n1 + n2)) ∗ P4 (p + BitVec.ofNat 64 (n1 + n2 + n3))) := by
  refine Relocatable.bound_left (Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.seq (Relocatable.seq (Relocatable.seq h1 h2) h3) h4)) <;> sep_perm

/-- 5-field sequential `Relocatable` with leading bound guard. -/
theorem relocatable_seq5 {n1 n2 n3 n4 n5 : Nat} {P1 P2 P3 P4 P5 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3)
    (h4 : Relocatable n4 P4) (h5 : Relocatable n5 P5) :
    Relocatable (n1 + n2 + n3 + n4 + n5) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3 + n4 + n5) ≤ 2 ^ 64⌝ ∗
      P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗
      P3 (p + BitVec.ofNat 64 (n1 + n2)) ∗ P4 (p + BitVec.ofNat 64 (n1 + n2 + n3)) ∗
      P5 (p + BitVec.ofNat 64 (n1 + n2 + n3 + n4))) := by
  refine Relocatable.bound_left (Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq h1 h2) h3) h4) h5)) <;>
    sep_perm

/-- Padded 2-field sequence (avoids repeated `Relocatable.congr` boilerplate). -/
theorem relocatable_padded_seq2 {n1 n2 tlen : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) :
    Relocatable (n1 + n2 + tlen) (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + (n1 + n2 + tlen) ≤ 2 ^ 64 ∧ tail.length = tlen⌝ ∗
        P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗ ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full tail) := by
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) (relocatable_padded (tlen := tlen) (Relocatable.seq h1 h2)) <;> {
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro h
    apply Entails.trans _ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left h (by sep_perm) }

/-! ## 2. Core SPQR Representation `Relocatable` Instances -/

theorem relocatable_vecHdr24_framed {φ : Prop} (w0 w1 w2 : BitVec 64) (R : SepProp) :
    Relocatable 24 (fun p =>
      ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ R) :=
  relocatable_bound_pure_frame (R := R) (fun _ => relocatable_vecHdr24 w0 w1 w2)
    (fun _ => ⟨by sep_perm, by sep_perm⟩)

theorem relocatable_spqrFlatVecOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (elemBytes : List (BitVec 8)) :
    Relocatable 24 (fun p => SpqrFlatVecOwn block elemSize elemAlign p .full elemBytes) := by
  unfold SpqrFlatVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  exact relocatable_vecHdr24_framed _ _ _ _

theorem relocatable_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    Relocatable 24 (fun p => SpqrByteVecOwn block p .full bs) := by
  unfold SpqrByteVecOwn RustVecU8Own
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  exact relocatable_vecHdr24_framed _ _ _ _

theorem relocatable_authenticatorOwn (block : BitVec 64 → Nat → SepProp) (auth : Authenticator) :
    Relocatable 48 (fun p => AuthenticatorOwn block p .full auth) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_spqrByteVecOwn block auth.rootKey)
      (relocatable_spqrByteVecOwn block auth.macKey))

theorem relocatable_epochSecretOwn (block : BitVec 64 → Nat → SepProp) (es : EpochSecret) :
    Relocatable 32 (fun p => EpochSecretOwn block p .full es) :=
  Relocatable.bound_left
    (Relocatable.seq (relocatable_spqrByteVecOwn block es.secret) (relocatable_ptsToU64 es.epoch))

private theorem relocatable_slice24_cons {n : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable 24 P1) (h2 : Relocatable (24 * n) P2) :
    Relocatable (24 * (n + 1)) (fun p => P1 p ∗ P2 (p + 24#64)) := by
  have hseq := Relocatable.seq h1 h2
  rwa [show 24 + 24 * n = 24 * (n + 1) by omega] at hseq

theorem relocatable_polySliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ps : List Poly, Relocatable (24 * ps.length) (fun p => PolySliceOwn block p .full ps)
  | [] => relocatable_emp
  | p0 :: ps => relocatable_slice24_cons
      (relocatable_spqrFlatVecOwn block 2 2 (gf16ListLeBytes p0.coefficients))
      (relocatable_polySliceOwn block ps)

theorem relocatable_pointSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ps : List Point, Relocatable (24 * ps.length) (fun p => PointSliceOwn block p .full ps)
  | [] => relocatable_emp
  | p0 :: ps => relocatable_slice24_cons
      (relocatable_spqrFlatVecOwn block 2 2 (gf16ListLeBytes p0.value))
      (relocatable_pointSliceOwn block ps)

theorem relocatable_sortedSetSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ss : List SortedSetPt,
      Relocatable (24 * ss.length) (fun p => SortedSetSliceOwn block p .full ss)
  | [] => relocatable_emp
  | s0 :: ss => relocatable_slice24_cons
      (relocatable_spqrFlatVecOwn block 4 2 (ptListLeBytes s0.vec))
      (relocatable_sortedSetSliceOwn block ss)

private theorem relocatable_polyEncoder_arm (tag : BitVec 32) (idx : BitVec 32) (len : Nat)
    (SliceOwn : BitVec 64 → SepProp) (hsl : len = 16 → Relocatable 384 SliceOwn) :
    Relocatable 0x190 (fun p =>
      ∃ₛ (pad0 pad1 : List (BitVec 8)),
        ⌜p.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4⌝ ∗
        ptsTo (p + 4#64) .full pad0 ∗
        ptsToU32 (p + 0x188#64) .full idx ∗
        ptsTo (p + 0x18c#64) .full pad1 ∗
        (⌜len = 16⌝ ∗ ptsToU32 p .full tag ∗ SliceOwn (p + 8#64))) := by
  apply Relocatable.sepExists; intro pad0
  apply Relocatable.sepExists; intro pad1
  have hcore := Relocatable.bound_left (Relocatable.pure_left
    (pad0.length = 4 ∧ pad1.length = 4 ∧ len = 16) fun ⟨hp0, hp1, hlen⟩ =>
      Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (relocatable_ptsToU32 tag) (relocatable_ptsTo pad0 hp0)) (hsl hlen))
        (relocatable_ptsToU32 idx)) (relocatable_ptsTo pad1 hp1))
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; rintro ⟨hp0, hp1, hlen⟩
    refine pure_sepConj_intro_left ⟨hb, hp0, hp1⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (p + 4#64) .full pad0 ∗ ptsToU32 (p + 0x188#64) .full idx ∗
      ptsTo (p + 0x18c#64) .full pad1 ∗ (ptsToU32 p .full tag ∗ SliceOwn (p + 8#64))) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (pure_intro_left hlen)))
  · apply pure_sepConj_elim_left; rintro ⟨hb, hp0, hp1⟩
    refine Entails.trans (by sep_perm : _ ⊢ ⌜len = 16⌝ ∗
      ((((ptsToU32 p .full tag ∗ ptsTo (p + 4#64) .full pad0) ∗ SliceOwn (p + 8#64)) ∗
        ptsToU32 (p + 0x188#64) .full idx) ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
    apply pure_sepConj_elim_left; intro hlen
    exact pure_sepConj_intro_left hb (pure_sepConj_intro_left ⟨hp0, hp1, hlen⟩ Entails.rfl)

theorem relocatable_polyEncoderOwn (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x190 (fun p => PolyEncoderOwn block p .full enc) := by
  unfold PolyEncoderOwn
  cases hs : enc.s with
  | points pts =>
    exact relocatable_polyEncoder_arm 0#32 enc.idx pts.length
      (fun p => PointSliceOwn block p .full pts)
      (fun h => by simpa [h] using relocatable_pointSliceOwn block pts)
  | polys polys =>
    exact relocatable_polyEncoder_arm 1#32 enc.idx polys.length
      (fun p => PolySliceOwn block p .full polys)
      (fun h => by simpa [h] using relocatable_polySliceOwn block polys)

theorem relocatable_polyDecoderOwn (block : BitVec 64 → Nat → SepProp) (dec : PolyDecoder) :
    Relocatable 0x190 (fun p => PolyDecoderOwn block p .full dec) := by
  unfold PolyDecoderOwn
  apply Relocatable.sepExists; intro pad
  exact relocatable_bound_pure_frame (R := emp)
    (fun ⟨hpts, _, hpad⟩ =>
      Relocatable.seq (Relocatable.seq (Relocatable.seq
        (by simpa [hpts] using relocatable_sortedSetSliceOwn block dec.pts)
        (relocatable_ptsToU64 (BitVec.ofNat 64 dec.ptsNeeded)))
        (relocatable_ptsToU8 (if dec.isComplete then 1#8 else 0#8)))
        (relocatable_ptsTo pad hpad))
    (fun _ => ⟨by sep_perm, by sep_perm⟩)

/-! ## 3. `OptVersionNegotiationPBOwn`, `OptChainPBOwn`, & `ChainOwn` Relocation -/

theorem relocatable_optChainParamsPBOwn (opt : Option ChainParamsPB) :
    Relocatable 12 (fun p => OptChainParamsPBOwn p .full opt) := by
  cases opt with
  | none => exact relocatable_padded (tlen := 8) (relocatable_ptsToU32 0#32)
  | some cp =>
    exact relocatable_seq3 (relocatable_ptsToU32 1#32)
      (relocatable_ptsToU32 cp.maxJump) (relocatable_ptsToU32 cp.maxOooKeys)

theorem relocatable_optVersionNegotiationPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option VersionNegotiationPB) :
    Relocatable 0x30 (fun p => OptVersionNegotiationPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 40
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn
    apply Relocatable.sepExists; intro pad
    exact relocatable_bound_pure_frame (R := emp)
      (fun hp => Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (relocatable_spqrByteVecOwn block vn.authKey)
        (relocatable_optChainParamsPBOwn vn.chainParams))
        (relocatable_ptsToU32 vn.direction))
        (relocatable_ptsToU32 vn.minVersion))
        (relocatable_ptsTo pad hp))
      (fun _ => ⟨by sep_perm, by sep_perm⟩)

private theorem relocatable_chainPB_framed {φ : Prop} (w0 w1 w2 : BitVec 64) (R : SepProp)
    {P4 P5 P6 P7 P8 : BitVec 64 → SepProp}
    (h4 : Relocatable 24 P4) (h5 : Relocatable 8 P5) (h6 : Relocatable 8 P6)
    (h7 : Relocatable 12 P7) (h8 : Relocatable 4 P8) :
    Relocatable 0x50 (fun p =>
      ⌜p.toNat + 0x50 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      R ∗ P4 (p + 24#64) ∗ P5 (p + 48#64) ∗ P6 (p + 56#64) ∗ P7 (p + 64#64) ∗ P8 (p + 76#64)) :=
  relocatable_bound_pure_frame (R := R)
    (fun _ => Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (relocatable_vecHdr24 w0 w1 w2) h4) h5) h6) h7) h8)
    (fun _ => ⟨by sep_perm, by sep_perm⟩)

theorem relocatable_optChainPBOwn (block : BitVec 64 → Nat → SepProp) (opt : Option ChainPB) :
    Relocatable 0x50 (fun p => OptChainPBOwn block p .full opt) := by
  cases opt with
  | none => exact relocatable_niche_none vecNoneNicheWord 72
  | some pb =>
    unfold OptChainPBOwn ChainPBOwn
    apply Relocatable.sepExists; intro cap
    apply Relocatable.sepExists; intro bufPtr
    exact relocatable_chainPB_framed _ _ _ _
      (relocatable_spqrByteVecOwn block pb.nextRoot) (relocatable_ptsToU64 pb.currentEpoch)
      (relocatable_ptsToU64 pb.sendEpoch) (relocatable_optChainParamsPBOwn pb.params)
      (relocatable_ptsToU32 pb.direction)

private theorem relocatable_vecHdr32_framed {φ : Prop} (w0 w1 w2 w3 : BitVec 64) (R : SepProp) :
    Relocatable 0x20 (fun p =>
      ⌜p.toNat + 0x20 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full w3 ∗ R) :=
  relocatable_bound_pure_frame (R := R)
    (fun _ => Relocatable.seq (relocatable_vecHdr24 w0 w1 w2) (relocatable_ptsToU64 w3))
    (fun _ => ⟨by sep_perm, by sep_perm⟩)

theorem relocatable_vecDequeChainEpochOwn (block : BitVec 64 → Nat → SepProp)
    (links : List CryptoVerification.LibsignalSpqrV1.ChainEpoch) :
    Relocatable 0x20 (fun p => VecDequeChainEpochOwn block p .full links) := by
  unfold VecDequeChainEpochOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro head
  apply Relocatable.sepExists; intro bufPtr
  exact relocatable_vecHdr32_framed _ _ _ _ _

theorem relocatable_chainOwn (block : BitVec 64 → Nat → SepProp) (ch : Chain) :
    Relocatable 0x58 (fun p => ChainOwn block p .full ch) := by
  unfold ChainOwn
  apply Relocatable.sepExists; intro pad
  exact relocatable_bound_pure_frame (R := emp)
    (fun hp => Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (relocatable_vecDequeChainEpochOwn block ch.links)
        (relocatable_spqrByteVecOwn block ch.nextRoot))
        (relocatable_ptsToU64 ch.currentEpoch))
        (relocatable_ptsToU64 ch.sendEpoch))
        (relocatable_ptsToU32 ch.params.maxJump))
        (relocatable_ptsToU32 ch.params.maxOooKeys))
        (relocatable_ptsToU32 ch.dir.toI32))
        (relocatable_ptsTo pad hp))
    (fun _ => ⟨by sep_perm, by sep_perm⟩)

/-! ## 4. 16-Byte NEON & 8-Byte Word Splitting Helpers (re-exported from `AutoCliEngine`) -/

theorem bytes_split_16 {bs : List (BitVec 8)} (h16 : 16 ≤ bs.length) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ bs.drop 16 := AutoCliEngine.bytes_split_16 h16

theorem bytes_eq_leBytes64 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := (AutoCliEngine.leBytes64_word64_exact h8).symm

theorem ptsTo_split_16 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : 16 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) dq (bs.drop 16)) := AutoCliEngine.ptsTo_split_16 addr dq bs h16 hbnd

theorem ptsTo_split_8 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h8 : 8 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (leBytes64 (word64OfBytesLE bs 0)) ∗
        ptsTo (addr + 8#64) dq (bs.drop 8)) := AutoCliEngine.ptsTo_split_8 addr dq bs h8 hbnd

theorem ptsToUninit_split2 (base : BitVec 64) (n1 n2 : Nat) (h64 : n1 + n2 ≤ 2 ^ 64) :
    ptsToUninit base (n1 + n2) =
      (ptsToUninit base n1 ∗ ptsToUninit (base + BitVec.ofNat 64 n1) n2) :=
  AtomSep.ptsToUninit_add h64

end LibsignalBinary.Proofs.Cli.SpqrSendReloc
