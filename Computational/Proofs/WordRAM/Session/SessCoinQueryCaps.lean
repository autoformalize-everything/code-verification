/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt  -- proof-setup: allow-public-import sessCoinBaseIface / sessBaseIface appear in the exported coinSmallTag / ptSmallTag signatures
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import sessCoinBaseQueryCodeTight appears in the exported QueryW / QueryL / QueryR statements
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode appears in the exported QueryW / QueryL / QueryR statements
import Computational.Proofs.WordRAM.Session.SessCapTagEntry
import Computational.Proofs.WordRAM.Session.KSerSmall

/-!
# Coin-interface small-tag predicate & clamped caps (`Session/SessCoinQueryCaps`)

**Not trusted.** Proof-side only. `coinSmallTag`, `ptSmallTag`, and `QueryW N` / `QueryL C_L` caps
for `clampQueryCode coinSmallTag (sessCoinBaseQueryCodeTight …)`.
-/

public section

set_option autoImplicit false

open OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Iface atomicSig)
open SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)

namespace Computational.Proofs.WordRAM.Session.SessCoinQueryCaps

open Session.LiftCompileSessPt (sessBaseIface sessCoinBaseIface)
open Compile.ExtAssembleC (QueryL QueryW)
open Native.SessLayPt (ptBitsOf)
open Native.SessQuerySer (curveOpDomSer grpOpDomSer ptDecDomSer ptEncDomSer regQ_ge13
  samplePtDomSer sessDomSer spqrFlatOpDomSer symOpDomSer sessDomTy sessOpFlat sessOpTagBits)
open Session.Fig8PhaseCodecs (clampQueryCode sp_prefixedFlatSer aSortDesLen flatSerLen navLen
  navStepsLen sLayPtPlainLen sessSmallOp)
open Session.KSerSmall (sp_spqrChainAddEpochDomSer)
open Session.SessCapTagEntry (mkCapTagEntry_lQ primW_mkCapTagEntry sessDomSer_len_eq'
  sessOpTagBits_len_le_of_small spqrChainAddEpochDomSer_len_eq)
open Session.SpkSessQuery (mkCapTagEntry)
open Compile.QueryG (regQ)
open Native.PqLay (aEnc)
open Native.SerI (NSerI)
open Session.SpkSessOKLib (sessCoinBaseQueryCodeTight spkOpCapTight_le_outer)

/-- Tag predicate on `sessCoinBaseIface` bounding `.hmacSha256Op w` to `w.1 < 2 ^ 32`. -/
@[expose] def coinSmallTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag → Bool
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op w))))), _⟩ => decide (w.1 < 2 ^ 32)
  | _ => true

/-- Tag predicate on `LiftCompileSessPt.sessBaseIface` bounding `.hmacSha256Op w` to `< 2 ^ 32`. -/
@[expose] def ptSmallTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Bool
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op w))))), _⟩ => decide (w.1 < 2 ^ 32)
  | _ => true

set_option hygiene false in
local macro "coin_capW" : tactic => `(tactic| (
  dsimp only [clampQueryCode]
  split_ifs with hU
  case neg => exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  dsimp only [sessCoinBaseQueryCodeTight]
  try split_ifs with hf
  all_goals try exact absurd rfl hf
  all_goals try exact Bool.noConfusion hf
  all_goals refine primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN ?_ _ ?_ _
  all_goals first
    | omega
    | exact (spkOpCapTight_le_outer _ _).trans hcapN
    | (intro o' ho'
       first
         | (dsimp only [ptEncDomSer, symOpDomSer, grpOpDomSer, ptDecDomSer, curveOpDomSer,
             spqrFlatOpDomSer, samplePtDomSer, sessDomSer] at ho' ⊢
            exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho')
         | exact sp_spqrChainAddEpochDomSer hwN (by omega) regQ_ge13 [] o' ho')))

/-- **Unrelativized `QueryW N`** for the clamped tight coin query code. -/
theorem sessCoinBaseQueryCodeTight_clamp_queryW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w N : ℕ} (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N)
    (hℓN : 8 * ℓ ≤ N) (hcapN : 18 * ℓ + 2 ^ 23 ≤ N) :
    QueryW N (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) where
  primW g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    case inr.inr => exact nomatch g₀
    case inr.inl => rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion h | coin_capW
    case inl.inl.inl.inl.inr.inr => cases o <;> coin_capW
    case inl.inl.inl.inr => cases o <;> coin_capW
    case inl.inl.inr.inr => cases o <;> coin_capW
    case inl.inr => cases o <;> coin_capW
    all_goals coin_capW

private theorem mkCapTagEntry_lQ_le' {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T)} (B : WireBij T J) {w : ℕ} (hw0 : 0 < w)
    {g : J.Tag} (cap : ℕ) (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl)
    (hS : S0.len ≤ 2883) (hP : sLayPtPlainLen (J.cod g) ≤ 1300) :
    (mkCapTagEntry B w hw0 cap S0 hcod).2.1 + 6 ≤ 4225 := by
  rw [mkCapTagEntry_lQ]; omega

private theorem flatDomSer_len_le' {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (o : SessOp)
    (ho : sessOpFlat o = true) (hs : sessSmallOp o = true)
    (hF : flatSerLen (sessDomTy ℓ Pt o) [] ≤ 1971) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho).len ≤ 2883 := by
  rw [sessDomSer_len_eq']
  have := sessOpTagBits_len_le_of_small o hs; simp only [List.nil_append]; omega

private theorem coinCod_plainLen_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) :
    sLayPtPlainLen ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g) ≤ 1300 := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · rw [show ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod (.inl ⟨.inr o, h⟩)) =
        ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o by cases o <;> rfl]
    cases o <;>
      (dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
         ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
         ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64,
         ReductionDsl.BV256, sLayPtPlainLen, aSortDesLen]; omega)
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first | exact Bool.noConfusion h | exact Nat.le_of_ble_eq_true rfl
  · exact nomatch g₀

set_option hygiene false in
local macro "coin_capL" : tactic => `(tactic| (
  dsimp only [clampQueryCode]
  split_ifs with hU
  case neg => omega
  refine le_trans ?_ hC
  dsimp only [sessCoinBaseQueryCodeTight]
  try split_ifs with hf
  all_goals try exact absurd rfl hf
  all_goals try exact Bool.noConfusion hf
  all_goals refine mkCapTagEntry_lQ_le' _ hw0 _ _ _ ?_ (coinCod_plainLen_le _)
  all_goals first
    | (rw [spqrChainAddEpochDomSer_len_eq]
       have htag := sessOpTagBits_len_le_of_small (.spqr .spqrChainAddEpoch) rfl
       simp only [List.length_nil]
       generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = n at htag ⊢; omega)
    | (dsimp only [ptEncDomSer, symOpDomSer, grpOpDomSer, ptDecDomSer, curveOpDomSer,
         spqrFlatOpDomSer, samplePtDomSer]
       refine flatDomSer_len_le' _ _ ?_ ?_
       · first | rfl | simpa [sessSmallOp, coinSmallTag] using hU
       · dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
           List.append, List.length]; omega)))

/-- **Unrelativized `QueryL C_L`** (`4225 ≤ C_L`) for the clamped tight coin query code. -/
theorem sessCoinBaseQueryCodeTight_clamp_queryL {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {w C_L : ℕ} (hw0 : 0 < w) (hC : 4225 ≤ C_L) :
    QueryL C_L (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) where
  len_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    case inr.inr => exact nomatch g₀
    case inr.inl => rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion h | coin_capL
    case inl.inl.inl.inl.inr.inr => cases o <;> coin_capL
    case inl.inl.inl.inr => cases o <;> coin_capL
    case inl.inl.inr.inr => cases o <;> coin_capL
    case inl.inr => cases o <;> coin_capL
    all_goals coin_capL

end Computational.Proofs.WordRAM.Session.SessCoinQueryCaps
