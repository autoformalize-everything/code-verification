/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkSessQuery  -- proof-setup: allow-public-import mkCapTagEntry, NSerI, and WireBij appear in exported PrimW / length lemmas
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import sLayPtPlainLen and PrimW appear in exported lemma statements
import Computational.Proofs.WordRAM.Session.KSerSmall

/-!
# `mkCapTagEntry` caps (`Session/SessCapTagEntry`)

**Not trusted.** Proof-side only. Generic `PrimW` / `lQ` / `rQ` facts for `mkCapTagEntry` and
length bounds for `sessOpTagBits`, `sessDomSer`, and `spqrChainAddEpochDomSer`.
-/

public section

set_option autoImplicit false

open OracleSpec
open MainSecurity (BitCodec natToBits)
open ReductionDsl (B BV256 Iface U32 U64 atomicSig spqrParamsT spqrPrevEntryT)
open SessionPrim (SessOp curveOpList grpOpList spqrOpList symOpList)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)

namespace Computational.Proofs.WordRAM.Session.SessCapTagEntry

open Compile.CodeSizeCompHoles (PrimW)
open Compile.CodeSizeCompile (SmallP)
open Compile.QueryG (regQ)
open Compile.Phase (regX)
open Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Native.PqLay (aEnc)
open Native.PqQuerySer (sp_nwSerCode)
open Native.SerI (NSerI nwSerCode_length)
open Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Native.SessQuerySer (regQ_ge13 sessDomSer sessDomTy sessOpFlat sessOpTagBits
  sessOpTagBits_eq)
open Session.Fig8PhaseCodecs (aSortDesLen flatSerLen prefixedFlatSer_len_eq sLayPtDesLen_eq
  sLayPtPlainLen sessSmallOp sp_sLayPtDesCode)
open Session.OuterDFNativeKitSpqr (KSerI kFlatSer kserBase kserListGen kserListInner kserListOuter
  kserOpt kserPrefixed kserProd navCodeK navStepK spqrChainAddEpochDomSer spqrChainKSer
  spqrDirKSer spqrEpochLinkKSer)
open Session.SpkSessQuery (mkCapTagEntry)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
  {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}

/-- **`PrimW N` for `mkCapTagEntry`**, given a small domain serializer and `cap ≤ N`. -/
theorem primW_mkCapTagEntry (B : WireBij T J) {w N : ℕ} (hw0 : 0 < w) (hwN : w ≤ N)
    (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) {g : J.Tag} {cap : ℕ}
    (hcap : cap ≤ N) (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) [])
    (hS0 : ∀ o, o + S0.len ≤ N → SmallP N (S0.code o)) (hcod : (J.cod g).NoTbl) :
    PrimW N (mkCapTagEntry B w hw0 cap S0 hcod).1 (mkCapTagEntry B w hw0 cap S0 hcod).2.1
      (mkCapTagEntry B w hw0 cap S0 hcod).2.2.1 :=
  Native.PqQuerySer.primW_codeQueryN
    (fun o ho => ⟨nwSerCode_length _ regX o,
      sp_nwSerCode _ regX o (by omega) hwN ho (hS0 (o + 5) (by omega))⟩)
    (fun _ ho => sp_pqLenGuardBlk hcap ho)
    (fun o ho => ⟨sLayPtDesCode_length w hw0 _ hcod o,
      sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hcod o ho⟩)

/-- Closed `lQ` of `mkCapTagEntry`. -/
theorem mkCapTagEntry_lQ (B : WireBij T J) {w : ℕ} (hw0 : 0 < w) {g : J.Tag} (cap : ℕ)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl) :
    (mkCapTagEntry B w hw0 cap S0 hcod).2.1 =
      (5 + S0.len + 5) + 5 + (8 + sLayPtPlainLen (J.cod g) + 1) + 12 := by
  dsimp only [mkCapTagEntry]; rw [sLayPtDesLen_eq]

/-- `rQ` of `mkCapTagEntry` is `1`. -/
theorem mkCapTagEntry_rQ (B : WireBij T J) {w : ℕ} (hw0 : 0 < w) {g : J.Tag} (cap : ℕ)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl) :
    (mkCapTagEntry B w hw0 cap S0 hcod).2.2.1 = 1 := rfl

private theorem flatMap_two_length : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, flatMap_two_length bs]; omega

private theorem natToBits_len_le : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      exact Nat.succ_le_succ (natToBits_len_le k ((n + 1) / 2) (by rw [Nat.pow_succ] at h; omega))

private theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_length]
  have := natToBits_len_le k n h; simp only [List.length_cons, List.length_nil]; omega

private theorem idxOf_le_length {α : Type} [BEq α] (a : α) (l : List α) :
    l.idxOf a ≤ l.length := by
  let rec go : ∀ (l : List α) (acc : ℕ), List.findIdx.go (· == a) l acc ≤ acc + l.length
    | [], acc => by simp [List.findIdx.go]
    | _ :: l, acc => by
        simp only [List.findIdx.go, List.length_cons]; split
        · omega
        · have := go l (acc + 1); omega
  simpa [List.idxOf, List.findIdx] using go l 0

/-- Tag-bit length bound (`≤ 76`) for every `sessSmallOp` op. -/
theorem sessOpTagBits_len_le_of_small (o : SessOp) (hs : sessSmallOp o = true) :
    (sessOpTagBits o).length ≤ 76 := by
  have hPair : ∀ {a b : ℕ}, a < 8 → b < 16 →
      (BitCodec.encode a ++ BitCodec.encode b).length ≤ 76 := fun ha hb => by
    rw [List.length_append]
    have := encode_nat_len_le (k := 3) ha; have := encode_nat_len_le (k := 4) hb; omega
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · have hIdx := idxOf_le_length o symOpList
    have hL : symOpList.length = 10 := rfl
    cases o with
    | hmacSha256Op w =>
        have h0 := encode_nat_len_le (n := 0) (k := 3) (by decide)
        have hz := encode_nat_len_le (n := 0) (k := 0) (by decide)
        have hwB : (BitCodec.encode (w : Nat)).length ≤ 66 :=
          encode_nat_len_le (k := 32) (of_decide_eq_true hs)
        change (BitCodec.encode (0 : Nat) ++
          (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w : Nat))).length ≤ 76
        rw [List.length_append, List.length_append]; omega
    | _ => exact hPair (by decide) (by omega)
  · have := idxOf_le_length o grpOpList; have hL : grpOpList.length = 8 := rfl
    exact hPair (by decide) (by omega)
  · have := idxOf_le_length o spqrOpList; have hL : spqrOpList.length = 12 := rfl
    exact hPair (by decide) (by omega)
  · exact (encode_nat_len_le (n := 3) (k := 3) (by decide)).trans (by omega)
  · exact (encode_nat_len_le (n := 4) (k := 3) (by decide)).trans (by omega)
  · have := idxOf_le_length o curveOpList; have hL : curveOpList.length = 2 := rfl
    exact hPair (by decide) (by omega)
  · exact (encode_nat_len_le (n := 6) (k := 3) (by decide)).trans (by omega)

omit [Zero Pt] in
/-- Code length of a flat `sessDomSer` (any prefix). -/
theorem sessDomSer_len_eq' (w : ℕ) (pre : List Bool) (o : SessOp) (ho : sessOpFlat o = true) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).len =
      12 * (pre ++ sessOpTagBits o).length + flatSerLen (sessDomTy ℓ Pt o) [] :=
  prefixedFlatSer_len_eq regQ_ge13 (pre ++ sessOpTagBits o) _ _

omit [Zero Pt] in
/-- Code length of the `.spqrChainAddEpoch` domain serializer (any prefix). -/
theorem spqrChainAddEpochDomSer_len_eq (w : ℕ) (pre : List Bool) :
    (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).len =
      20 * (pre.length + (sessOpTagBits (.spqr .spqrChainAddEpoch)).length) + 1252 := by
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, kserOpt,
    KSerI.liftLvl, kserListOuter, kserListInner, kserListGen, spqrChainKSer, spqrEpochLinkKSer,
    spqrDirKSer, U32, U64, B, BV256, spqrPrevEntryT, spqrParamsT, kFlatSer, kserBase,
    navCodeK, List.length_append, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, navStepK]

omit [BitCodec Pt] [Zero Pt] in
/-- Plain layout length of the `.spqrChainAddEpoch` codomain. -/
theorem spqrChainAddEpoch_cod_plainLen :
    sLayPtPlainLen (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt .spqrChainAddEpoch) = 1205 := by
  dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
    ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
    ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64,
    ReductionDsl.BV256, sLayPtPlainLen, aSortDesLen]

end Computational.Proofs.WordRAM.Session.SessCapTagEntry
