/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode
public import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps  -- proof-setup: allow-public-import ptSmallTag
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight
import Computational.Proofs.WordRAM.Session.KSerSmall
import Computational.Proofs.WordRAM.Session.SessCapTagEntry

/-!
# Tight `sessBasePtPrfQueryCodeTight` `QueryW` / `QueryL` caps (`Session/SessPtPrfQueryCaps`)

**Not trusted.** Proof-side only. `QueryW N` and `QueryL C_L` (`4225 ≤ C_L`) bounds for
`clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight …)`.
-/

public section

set_option autoImplicit false

open OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Iface PtT Sig atomicSig extractPtPrfBaseIface)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)

namespace Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps

open Compile.CodeSizeCompile (SmallP)
open Compile.ExtAssembleC (QueryCode QueryL QueryW)
open Native.SessLayPt (ptBitsOf)
open Native.SessQuerySer (curveOpDomSer extractPtPrfChalSer grpOpDomSer ptDecDomSer ptEncDomSer
  regQ_ge13 samplePtDomSer sessDomSer spqrFlatOpDomSer symOpDomSer sessOpFlat sessDomTy
  sessOpTagBits)
open Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen navLen navStepsLen
  prefixedFlatSer_len_eq sLayPtPlainLen sessSmallOp sp_prefixedFlatSer)
open Session.KSerSmall (sp_spqrChainAddEpochDomSer)
open Session.LiftCompileSessPt (sessBaseIface)
open Session.SessCapTagEntry (primW_mkCapTagEntry sessDomSer_len_eq' sessOpTagBits_len_le_of_small
  spqrChainAddEpochDomSer_len_eq mkCapTagEntry_lQ)
open Session.SessCoinQueryCaps (ptSmallTag)
open Session.SpkSessOKLib (sessBasePtPrfQueryCodeTight spkOpCapTight_le_outer)
open Session.SpkSessQuery (mkCapTagEntry)
open Compile.QueryG (regQ)
open Native.PqLay (aEnc)
open Native.SerI (NSerI)

/-- Unrelativized `QueryW N` preservation under `clampQueryCode`. -/
theorem clampQueryCode_queryW_unrel {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {N : ℕ} (U : I.Tag → Bool) {qc : QueryCode I} (h : QueryW N qc) :
    QueryW N (clampQueryCode U qc) where
  primW g := by
    dsimp only [clampQueryCode]; split_ifs
    · exact h.primW g
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩

/-- `SmallP N` for the `extractPtPrfChalSer` challenger domain serializer. -/
theorem sp_extractPtPrfChalSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (pre : List Bool) (o : ℕ)
    (ho : o + (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).len ≤ N) :
    SmallP N ((extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).code o) :=
  sp_prefixedFlatSer regQ_ge13 pre (PtT (ℓ := ℓ) (Pt := Pt)) rfl o ho

local macro "pt_capW" hw0:ident hwN:ident h512:ident hPtN:ident hℓN:ident hcap:ident : tactic =>
  `(tactic| (
  dsimp only [sessBasePtPrfQueryCodeTight]
  try split_ifs with hf
  all_goals try exact absurd rfl hf
  all_goals try exact Bool.noConfusion hf
  all_goals refine primW_mkCapTagEntry _ $hw0 $hwN $h512 $hPtN $hℓN ?_ _ ?_ _
  all_goals first
    | omega
    | exact (spkOpCapTight_le_outer _ _).trans $hcap
    | (intro o' ho'
       first
         | (dsimp only [ptEncDomSer, symOpDomSer, grpOpDomSer, ptDecDomSer, curveOpDomSer,
             spqrFlatOpDomSer, samplePtDomSer, sessDomSer] at ho' ⊢
            exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho')
         | exact sp_spqrChainAddEpochDomSer $hwN (by omega) regQ_ge13 [false] o' ho'
         | exact sp_extractPtPrfChalSer [true] o' ho')))

/-- **Unclamped, unrelativized `QueryW N`** for `sessBasePtPrfQueryCodeTight`. -/
theorem sessBasePtPrfQueryCodeTight_queryW {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : 18 * ℓ + 2 ^ 23 ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  primW g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
    · exact nomatch h
    case inr.inl =>
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        first | exact Bool.noConfusion h | pt_capW hw0 hwN h512 hPtN hℓN hcap
    case inl.inl.inl.inl.inr.inr => cases o <;> pt_capW hw0 hwN h512 hPtN hℓN hcap
    case inl.inl.inl.inr => cases o <;> pt_capW hw0 hwN h512 hPtN hℓN hcap
    case inl.inl.inr.inr => cases o <;> pt_capW hw0 hwN h512 hPtN hℓN hcap
    case inl.inr => cases o <;> pt_capW hw0 hwN h512 hPtN hℓN hcap
    all_goals pt_capW hw0 hwN h512 hPtN hℓN hcap

/-- **Unrelativized `QueryW N`** for `clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight …)`. -/
theorem sessBasePtPrfQueryCodeTight_clamp_queryW {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : 18 * ℓ + 2 ^ 23 ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  clampQueryCode_queryW_unrel ptSmallTag
    (sessBasePtPrfQueryCodeTight_queryW hw0 hwN h512 hPtN hℓN hcap)

private theorem sessBasePtPrf_cod_plainLen_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag) :
    sLayPtPlainLen ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).cod g) ≤ 1300 := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
  · exact nomatch h
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · rw [show ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt)).cod (.inl ⟨.inr o, h⟩)) =
        ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o by cases o <;> rfl]
    cases o <;>
      (dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
         ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
         ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64,
         ReductionDsl.BV256, sLayPtPlainLen, aSortDesLen]; omega)
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first | exact Bool.noConfusion h | exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl

private theorem pt_mkCapTagEntry_lQ_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T)} (B : WireBij T J) {w : ℕ} (hw0 : 0 < w)
    {g : J.Tag} (cap : ℕ) (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl)
    (hS : S0.len ≤ 2883) (hP : sLayPtPlainLen (J.cod g) ≤ 1300) :
    (mkCapTagEntry B w hw0 cap S0 hcod).2.1 + 6 ≤ 4225 := by
  rw [mkCapTagEntry_lQ]; omega

private theorem pt_flatDomSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (o : SessionPrim.SessOp)
    (ho : sessOpFlat o = true) (hs : sessSmallOp o = true)
    (hF : flatSerLen (sessDomTy ℓ Pt o) [] ≤ 1959) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).len ≤ 2883 := by
  rw [sessDomSer_len_eq']
  have := sessOpTagBits_len_le_of_small o hs
  simp only [List.length_cons, List.length_append, List.length_nil] at *; omega

local macro "pt_capL" hw0:ident hC:ident : tactic => `(tactic| (
  dsimp only [clampQueryCode]
  split_ifs with hs
  case neg => omega
  refine le_trans ?_ $hC
  dsimp only [sessBasePtPrfQueryCodeTight]
  try split_ifs with hf
  all_goals try exact absurd rfl hf
  all_goals try exact Bool.noConfusion hf
  all_goals refine pt_mkCapTagEntry_lQ_le _ $hw0 _ _ _ ?_ (sessBasePtPrf_cod_plainLen_le _)
  all_goals first
    | (rw [spqrChainAddEpochDomSer_len_eq]
       have htag := sessOpTagBits_len_le_of_small (.spqr .spqrChainAddEpoch) rfl
       simp only [List.length_cons, List.length_nil]
       generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = n at htag ⊢; omega)
    | (dsimp only [ptEncDomSer, symOpDomSer, grpOpDomSer, ptDecDomSer, curveOpDomSer,
         spqrFlatOpDomSer, samplePtDomSer]
       refine pt_flatDomSer_len_le _ _ ?_ ?_
       · first | rfl | simpa [sessSmallOp, ptSmallTag] using hs
       · dsimp only [sessDomTy, flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
           List.append, List.length]; omega)))

/-- **Unrelativized `QueryL C_L`** (`4225 ≤ C_L`) for
`clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight …)`. -/
theorem sessBasePtPrfQueryCodeTight_clamp_queryL {ℓ w C_L : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) where
  len_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
    · exact nomatch h
    case inr.inl =>
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        first | exact Bool.noConfusion h | pt_capL hw0 hC
    case inl.inl.inl.inl.inr.inr => cases o <;> pt_capL hw0 hC
    case inl.inl.inl.inr => cases o <;> pt_capL hw0 hC
    case inl.inl.inr.inr => cases o <;> pt_capL hw0 hC
    case inl.inr => cases o <;> pt_capL hw0 hC
    case inr.inr =>
      dsimp only [clampQueryCode]; split_ifs
      · refine le_trans ?_ hC
        have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
            12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
          prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
        dsimp only [sessBasePtPrfQueryCodeTight]
        refine pt_mkCapTagEntry_lQ_le _ hw0 _ _ _ ?_ (sessBasePtPrf_cod_plainLen_le _)
        rw [hdom]
        dsimp only [PtT, flatSerLen, navLen, navStepsLen, List.length_cons, List.length_nil]; omega
      · omega
    all_goals pt_capL hw0 hC

/-- Specialized `QueryL 4225` for `clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight …)`. -/
theorem sessBasePtPrfQueryCodeTight_clamp_queryL_4225 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL 4225 (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  sessBasePtPrfQueryCodeTight_clamp_queryL hw0 le_rfl

end Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
