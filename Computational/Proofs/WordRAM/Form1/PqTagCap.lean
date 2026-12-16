/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMinEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueryTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqDynSites  -- proof-setup: allow-public-import

/-!
# Per-tag answer caps (`fsWordAg`, `pqECTg`, `pqSDg`) (`PqTagCap`)

Untrusted, proofs only. Provides `fsWordAg`, `gsuppFiniteAll_fsWordAg`, `pqQueryTagOKTight_wireG`,
`pqECTg`, and `pqSDg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCap

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros Fits)
open _root_.ReductionDsl (Sig SigCodec Iface pqAtomicSig pqAtomicOps atomicBaseSamplers
  wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA wfin GsuppFiniteAll
  fsWordA_ansFinite gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.QueryTight (QueryTagCodeTight QueryTagOKTight AGuardTagOK)
open Computational.Proofs.WordRAM.Compile.PqQueryTight (pqQueryTagCodeT pqQueryTagOKTight_wire)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz pqQW)
open Computational.Proofs.WordRAM.Compile.UnifSamp (atomicSampCode)
open Computational.Proofs.WordRAM.Compile.PqOpCode (pqSampId)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)

section Generic

variable {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}

/-- Per-tag word-length answer predicate: `Ty.wordCodec w` encoding has at most `Bg g` bits. -/
@[expose] def fsWordAg (w : Nat) (I : Iface S T) (Bg : I.Tag → Nat) : AnsPred I :=
  fun g _ y => (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ Bg g

/-- `fsWordAg` guards have finite guarded supports. -/
theorem gsuppFiniteAll_fsWordAg
    (hS : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (w : Nat) (I : Iface S T) (Bg : I.Tag → Nat) (hI : ∀ g, wfin (I.cod g)) :
    GsuppFiniteAll I (fsWordAg w I Bg) :=
  gsupp_finite_of_ansFinite _ (fun g x => fsWordA_ansFinite hS w (Bg g) I hI g x)

omit [SigCodec S] in
private theorem queryTagOKTight_ofTag {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A A' : AnsPred I}
    {g : I.Tag} {q : QueryTagCodeTight I g} (hAA : A g = A' g)
    (hq : QueryTagOKTight w M enc A g q) : QueryTagOKTight w M enc A' g q := by
  obtain ⟨hlS, hlG, hlD, hS, hG, ⟨KeepD, In, hKD, hD, hsplit⟩, hhL, hqL, hL, hmG, hmD⟩ := hq
  refine ⟨hlS, hlG, hlD, hS, fun p o hb => ?_, ⟨KeepD, In, hKD, hD, ?_⟩, hhL, hqL, ?_, hmG, hmD⟩
  · have h := hG p o hb; unfold AGuardTagOK at h ⊢; rwa [hAA] at h
  · intro x y hy; rw [← hAA] at hy; exact hsplit x y hy
  · intro x y hy; rw [← hAA] at hy; exact hL x y hy

/-- Per-tag `QueryTagOKTight` for `fsWordAg` at the tag's own cap `Bg g`. -/
theorem pqQueryTagOKTight_wireG {I : Iface S T} {w : Nat} {Bg : I.Tag → Nat} {M : RAMMacros}
    (hw : 0 < w) (hS_law : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (hdec : tagDec (tagEnc g) = some g)
    (hsmall : tagEnc g ≤ Computational.Proofs.WordRAM.Compile.UnifSamp.wordCap w)
    (hdomFlat : Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat (I.dom g))
    (hdomNo : Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl (I.dom g))
    (hcodFlat : Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat (I.cod g))
    (hcodNo : Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl (I.cod g))
    (hB : Fits w (Bg g)) :
    @QueryTagOKTight S ι T I
      (wordSigmaCodec w I.dom tagEnc tagDec) (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      w M sEnc (fsWordAg w I Bg) g (pqQueryTagCodeT I w (Bg g) tagEnc g) :=
  @queryTagOKTight_ofTag S ι T I (wordSigmaCodec w I.dom tagEnc tagDec)
    (wordAnsCodec w I.dom I.cod tagEnc tagDec) w M sEnc (fsWordA w (Bg g) I) (fsWordAg w I Bg) g _ rfl
    (pqQueryTagOKTight_wire hw hS_law tagEnc tagDec g hdec hsmall hdomFlat hdomNo hcodFlat hcodNo hB)

end Generic

variable {ι : Type} {T : OracleSpec ι}

/-- Per-tag tight PQ control-hole `ExtCodeC`: guard cap `Bg g` at tag `g`. -/
@[expose] def pqECTg (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (w : Nat) (Bg : I.Tag → Nat) : ExtCodeC pqAtomicOps I :=
  concreteExtCodeC (atomicSampCode w pqSampId hI)
    (Computational.Proofs.WordRAM.Compile.QueryTight.QueryCode.ofTagCodeTight w
      (fun g => pqQueryTagCodeT I w (Bg g) tc.enc g))

/-- Per-tag PQ run-local site weights. -/
@[expose] def pqSDg (I : Iface pqAtomicSig T) (w : Nat) (Bg : I.Tag → Nat) : SiteD pqAtomicOps I :=
  SiteD.ofSize 1377 1377 (pqSz w) (fun _ _ => 6) (fun g x => pqQW I w (Bg g) g x)

end Computational.Proofs.WordRAM.Form1.PqTagCap
