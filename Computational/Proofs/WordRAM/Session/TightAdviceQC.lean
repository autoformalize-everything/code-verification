/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import fsTbl / sessTbl appear in exported TblPost theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode appears in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import fsPadIface appears in exported fsSmallAdvTag / QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsaeadPubQC / slotOtccaQC / saltPrfQC / wireOtccaQC / fsCoinQC appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import fsCoinPadIfaceR appears in exported fsSmallCoinTag / QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import spkPureRestQueryCode appears in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceCore  -- proof-setup: allow-public-import QueryLBy / TblPostLen6 / TblPostOpW0 / TblPostLitW0 appear in exported theorems
import Computational.Proofs.WordRAM.Session.SessCapTagEntry

/-!
# Tight Per-Tag `QueryLBy` and `OpQTbl` Post-Expression Lemmas (`TightAdviceQC`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Supplies `QueryLBy` bounds for all 5 FS query codes and `spkPureRestQueryCode`, challenger tag
length tables (`f8ChalTagLen`, `dfChalTagLen`), `encode_nat_len_le`/`encode_pair_le` helpers,
and `TblPost*` instances for `fsTbl` and `sessTbl`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec natToBits)
open ReductionDsl (AtomicSymOp Iface PtT SMTag SMTagDF atomicFsOps atomicSessionOps atomicSig)
open SessionPrim (sessPrimSpec symOpList)

namespace Computational.Proofs.WordRAM.Session.TightAdviceQC

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl sessTbl)
open Computational.Proofs.WordRAM.Native.SessQuerySer (extractPtPrfChalSer fsaeadChalPrefix
  fsaeadPubChalSer otccaChalPrefix regQ_ge13 saltPrfChalSer sessDomSer sessOpTagBits
  sessOpTagBits_eq slotOtccaChalSer)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  flatSer_len_eq navLen navStepsLen prefixedFlatSer_len_eq sLayPtCapLen sLayPtDesLenCap_eq
  sLayPtDesLen_eq sLayPtPlainLen)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsPadIface)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCovPrimCode fsaeadPubQC saltPrfQC
  slotOtccaQC wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinPadIfaceR)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (sessOpTagBits_len_le_of_small)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (QueryLBy TblPostLen6 TblPostLitW0
  TblPostOpW0)

private theorem flatMap_two_length : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
        flatMap_two_length bs]; omega

private theorem natToBits_len_le : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, n + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      exact Nat.succ_le_succ (natToBits_len_le k ((n + 1) / 2) (by rw [Nat.pow_succ] at h; omega))

theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_length]
  have := natToBits_len_le k n h
  simp only [List.length_cons, List.length_nil]; omega

theorem encode_pair_le {a ka b kb m : ℕ}
    (ha : a < 2 ^ ka) (hb : b < 2 ^ kb) (hm : 2 * ka + 2 * kb + 4 ≤ m) :
    (BitCodec.encode a ++ BitCodec.encode b).length ≤ m := by
  rw [List.length_append]
  have := encode_nat_len_le ha; have := encode_nat_len_le hb; omega

private theorem findIdx_go_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length
  | [], acc => by simp [List.findIdx.go]
  | _ :: l, acc => by
      simp only [List.findIdx.go, List.length_cons]; split
      · omega
      · have := findIdx_go_le p l (acc + 1); omega

private theorem sessOpTagBits_sym_le (o : AtomicSymOp) (hne : ∀ w, o ≠ .hmacSha256Op w) :
    (sessOpTagBits (.sym o)).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by
    have := findIdx_go_le (· == o) symOpList 0
    have hL : symOpList.length = 10 := rfl
    change List.findIdx.go (· == o) symOpList 0 + 1 < 2 ^ 4; omega
  cases o with
  | hmacSha256Op w => exact absurd rfl (hne w)
  | _ => exact encode_pair_le (ka := 3) (kb := 4) (by decide) hidx (by decide)

private theorem sessOpTagBits_ptEnc_le : (sessOpTagBits .ptEnc).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  exact (encode_nat_len_le (n := 3) (k := 3) (by decide)).trans (by omega)

/-! ## §1. `TblPostLen6`, `TblPostOpW0`, `TblPostLitW0` for `fsTbl` and `sessTbl` -/

section TblPost
variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
  {ι' : Type} {T' : OracleSpec ι'}

theorem fsTbl_postLen6 (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opL : (atomicFsOps ℓ Pt C encT).Op → ℕ) : TblPostLen6 (fsTbl ℓ Pt pe C encT) opL := by
  rintro (p | (⟨⟩ | o)) h
  · exact nomatch h
  · exact le_rfl
  · cases o <;> exact le_rfl

theorem fsTbl_postOpW0 (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opW : (atomicFsOps ℓ Pt C encT).Op → ℕ) : TblPostOpW0 (fsTbl ℓ Pt pe C encT) opW := by
  rintro (p | (⟨⟩ | o)) h
  · exact nomatch h
  · rfl
  · cases o <;> rfl

theorem fsTbl_postLitW0 (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    TblPostLitW0 (fsTbl ℓ Pt pe C encT) := by
  rintro (p | (⟨⟩ | o)) h
  · exact nomatch h
  · rfl
  · cases o <;> rfl

variable [DecidableEq Pt] [Zero Pt] {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {decT : PublicKey → Option Pt} {lam : Pt}

theorem sessTbl_postLen6 (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opL : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ) :
    TblPostLen6 (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) opL := by
  rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) h
  · exact nomatch h
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem sessTbl_postOpW0 (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opW : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ) :
    TblPostOpW0 (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) opW := by
  rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) h
  · exact nomatch h
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl

end TblPost

/-! ## §2. Tight `QueryLBy (fun _ => 1100)` for All 5 FS Query Codes (`S2`) -/

section FsQueryLBy
variable {ℓ w n : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

/-- Public tag predicate on `fsPadIface` bounding `.hmacSha256Op w` tags to `w.1 < 2 ^ 32`. -/
@[expose] def fsSmallAdvTag {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} : (fsPadIface ℓ Pt C encT W I).Tag → Bool
  | .inl (.inl ⟨.inr (.inr (.hmacSha256Op w_tag)), _⟩) => decide (w_tag.1 < 2 ^ 32)
  | _ => true

/-- Public tag predicate on `fsCoinPadIfaceR` bounding `.hmacSha256Op w` tags to `w.1 < 2 ^ 32`. -/
@[expose] def fsSmallCoinTag [BitCodec Pt] {hw0 : 0 < w} :
    (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag → Bool
  | .inl (.inl ⟨.inr (.inr (.hmacSha256Op w_tag)), _⟩) => decide (w_tag.1 < 2 ^ 32)
  | _ => true

variable [BitCodec Pt] [Zero Pt]

private theorem len_fsCovPrimCode_le_1100 {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw0 : 0 < w) (pre : List Bool) (hpre : pre.length ≤ 1)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true })
    (hs : ∀ w_tag, o.1 = .inr (.inr (.hmacSha256Op w_tag)) → decide (w_tag.1 < 2 ^ 32) = true) :
    (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 + 6 ≤ 1100 := by
  rcases o with ⟨p | (⟨⟩ | symOp), h⟩
  · exact nomatch h
  · have htag := sessOpTagBits_ptEnc_le
    unfold fsCovPrimCode sessDomSer; dsimp only
    erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]; rw [List.length_append]
    dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega
  · by_cases hH : ∃ w_tag, symOp = .hmacSha256Op w_tag
    · rcases hH with ⟨w_tag, rfl⟩
      have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) (hs w_tag rfl)
      unfold fsCovPrimCode sessDomSer; dsimp only
      erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]; rw [List.length_append]
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]; omega
    · have htag := sessOpTagBits_sym_le symOp (fun w hw => hH ⟨w, hw⟩)
      cases symOp with
      | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
      | _ =>
        unfold fsCovPrimCode sessDomSer; dsimp only
        erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]; rw [List.length_append]
        dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega

private theorem fsPad_prim_le_1100 {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op //
      (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true })
    (hs : fsSmallAdvTag (I := I) (.inl (.inl o)) = true) :
    (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 + 6 ≤ 1100 :=
  len_fsCovPrimCode_le_1100 hw0 [false] (by decide) o fun w_tag hw => by
    rcases o with ⟨o1, ho⟩; dsimp only at hw; subst hw; exact hs

local macro "fs_adv_qc_pf" hw0:term "," ds:ident "," ser:ident "," des:ident "," lay:ident : tactic =>
  `(tactic| (
    exact QueryLBy.clampQueryCode fsSmallAdvTag (fun g hs => by
      rcases g with (o | (s | g₀)) | _
      · exact fsPad_prim_le_1100 $hw0 o hs
      · exact nomatch s.2
      · cases g₀ <;>
          (dsimp only [$ds:ident, fsaeadPubChalSer, fsaeadChalPrefix, slotOtccaChalSer,
             otccaChalPrefix, saltPrfChalSer, wireOtccaChalSerLen]
           erw [$ser:ident, $des:ident]
           dsimp only [$lay:ident, aSortDesLen, flatSerLen, navLen, navStepsLen,
             HAppend.hAppend, Append.append, List.append, List.length]
           omega)
      · show 0 + 6 ≤ 1100; omega) (fun _ => by omega)))

theorem fsaeadPubQC_clamp_queryLBy {q : ℕ} (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (fsaeadPubQC ℓ Pt C encT w hw0 n q)) := by
  fs_adv_qc_pf hw0, fsaeadPubQC, prefixedFlatSer_len_eq, sLayPtDesLenCap_eq, sLayPtCapLen

theorem slotOtccaQC_clamp_queryLBy (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (slotOtccaQC ℓ Pt C encT w hw0 n)) := by
  fs_adv_qc_pf hw0, slotOtccaQC, prefixedFlatSer_len_eq, sLayPtDesLen_eq, sLayPtPlainLen

theorem saltPrfQC_clamp_queryLBy (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (saltPrfQC ℓ Pt C encT w hw0 n)) := by
  fs_adv_qc_pf hw0, saltPrfQC, prefixedFlatSer_len_eq, sLayPtDesLen_eq, sLayPtPlainLen

theorem wireOtccaQC_clamp_queryLBy (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (wireOtccaQC ℓ Pt C encT w hw0 n)) := by
  fs_adv_qc_pf hw0, wireOtccaQC, flatSer_len_eq, sLayPtDesLen_eq, sLayPtPlainLen

theorem fsCoinQC_clamp_queryLBy (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n)) :=
  QueryLBy.clampQueryCode fsSmallCoinTag (fun g hs => by
    rcases g with (o | (s | g₀)) | _
    · exact len_fsCovPrimCode_le_1100 hw0 [] (by decide) o fun w_tag hw => by
        rcases o with ⟨o1, ho⟩; dsimp only at hw; subst hw; exact hs
    · exact nomatch s.2
    · exact nomatch g₀
    · show 0 + 6 ≤ 1100; omega) (fun _ => by omega)

end FsQueryLBy

/-! ## §3. Challenger Tag Lengths & `spkPureRestQueryCode` (`S1`) -/

section ChalAndS1

/-- Per-tag challenger length bound for `Fig8G` (`1700` on `.cr`, `1100` on all others). -/
@[expose] def f8ChalTagLen : SMTag → ℕ
  | .cr => 1700
  | _ => 1100

/-- Per-tag challenger length bound for `Fig8DFG` (`1700` on `.cr`, `1250` on `.df`, `1100` on all others). -/
@[expose] def dfChalTagLen : SMTagDF → ℕ
  | .cr => 1700
  | .df => 1250
  | _ => 1100

/-- Sharp `QueryLBy (fun _ => 120)` for `spkPureRestQueryCode`. -/
theorem spkPureRestQueryCode_queryLBy {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w) :
    QueryLBy (fun _ => 120)
      (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap) where
  len_le g := by
    by_cases hg : g = .inl (.inr (.inr ()))
    · subst hg
      have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
          12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
        prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
      dsimp only [spkPureRestQueryCode]; erw [sLayPtDesLen_eq, hdom]
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, List.length]; omega
    · have hl0 : (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap).lQ g = 0 := by
        dsimp only [spkPureRestQueryCode]; split
        · exact absurd rfl hg
        · rfl
      rw [hl0]; omega

end ChalAndS1

end Computational.Proofs.WordRAM.Session.TightAdviceQC
