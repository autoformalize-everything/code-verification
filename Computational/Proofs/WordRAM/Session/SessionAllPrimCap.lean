/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessRestRegimeTouchedS1  -- proof-setup: allow-public-import sessBankedPrimCap and ShortAnsNonemptyAt appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import spkOpCapTight appears in sessAllPrimCap
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsPrimAnsCap appears in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Unified Primitive Answer Cap (`sessAllPrimCap`) Across Slices `s1`–`s4`

**Not trusted.** Defines `sessAllPrimCap ℓ : SessOp → ℕ`, tightening `.sym .aes256CbcDec` to
`9 * ℓ + 2 ^ 12` (matching `FsCodeDefs.fsPrimAnsCap ℓ n (.sym .aes256CbcDec)`), tightening
`.spqr` to `1024` on `.spqrChainNextKey` and `spkOpCapTight ℓ (.spqr o)` on all other `.spqr` ops,
and matching `sessOpAnsCap ℓ` on all remaining operations, so a single primitive answer budget
`fun pq => sessAllPrimCap ℓ pq.1` satisfies `ShortAnsNonemptyAt`, bounds every `sessPrimImpl`
answer, and fits inside `sessBankedPrimCap`, `sessOpAnsCap`, `spkOpCapTight`, `spkOpCap`, and
`fsPrimAnsCap` simultaneously across all 34 Session transducers (`s1` + `s2` + `s3` + `s4`).
-/

public section

set_option autoImplicit false

open OracleComp
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_len_le encode_plain_len)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsAt ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsPrimAnsCap)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessPrimDefault_ans_bits_le)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap sessPrimImpl_ans_bits_le_opCap)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessPrimImpl_encode_le_spkOpCapTight
  spkOpCapTight spkOpCapTight_le_spkOpCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkOpCap)
open Computational.Proofs.WordRAM.Session.SessRestRegimeTouchedS1 (sessBankedPrimCap
  sessBankedPrimCap_le_opCap)

namespace Computational.Proofs.WordRAM.Session.SessionAllPrimCap

/-- Unified per-`SessOp` primitive answer bit-length cap fitting simultaneously inside
`sessBankedPrimCap ℓ`, `sessOpAnsCap ℓ`, `spkOpCapTight ℓ`, `spkOpCap ℓ`, and
`fsPrimAnsCap ℓ n` (on `fsCov`), while bounding every `sessPrimImpl` answer and every `default`
fallback (`≥ 1024`). -/
@[expose] def sessAllPrimCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcDec => 9 * ℓ + 2 ^ 12
  | .spqr .spqrChainNextKey => 1024
  | .spqr o => spkOpCapTight ℓ (.spqr o)
  | o => sessOpAnsCap ℓ o

theorem sessAllPrimCap_ge_1024 (ℓ : ℕ) (o : SessOp) : 1024 ≤ sessAllPrimCap ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> dsimp only [sessAllPrimCap, sessOpAnsCap] <;> omega
  · cases grpOp <;> dsimp only [sessAllPrimCap, sessOpAnsCap] <;> omega
  · cases spqrOp <;> dsimp only [sessAllPrimCap, spkOpCapTight] <;> omega
  all_goals dsimp only [sessAllPrimCap, sessOpAnsCap]; omega

theorem sessAllPrimCap_le_bankedCap (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ sessBankedPrimCap ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> dsimp only [sessAllPrimCap, sessBankedPrimCap, sessOpAnsCap] <;> omega
  · cases grpOp <;> dsimp only [sessAllPrimCap, sessBankedPrimCap, sessOpAnsCap] <;> omega
  · cases spqrOp <;>
      dsimp only [sessAllPrimCap, spkOpCapTight, sessBankedPrimCap, sessOpAnsCap] <;> omega
  all_goals dsimp only [sessAllPrimCap, sessBankedPrimCap, sessOpAnsCap]; omega

theorem sessAllPrimCap_le_opCap (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ sessOpAnsCap ℓ o :=
  (sessAllPrimCap_le_bankedCap ℓ o).trans (sessBankedPrimCap_le_opCap ℓ o)

theorem sessAllPrimCap_le_spkOpCapTight (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ spkOpCapTight ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> dsimp only [sessAllPrimCap, sessOpAnsCap, spkOpCapTight] <;> omega
  · cases grpOp <;> dsimp only [sessAllPrimCap, sessOpAnsCap, spkOpCapTight] <;> omega
  · cases spqrOp <;> dsimp only [sessAllPrimCap, spkOpCapTight] <;> omega
  all_goals dsimp only [sessAllPrimCap, sessOpAnsCap, spkOpCapTight]; omega

theorem sessAllPrimCap_le_spkOpCap (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ spkOpCap ℓ o :=
  (sessAllPrimCap_le_spkOpCapTight ℓ o).trans (spkOpCapTight_le_spkOpCap ℓ o)

theorem sessAllPrimCap_le_fsPrimAnsCap_of_fsCov (ℓ n : ℕ) (o : SessOp)
    (ho : fsCov o = true) :
    sessAllPrimCap ℓ o ≤ fsPrimAnsCap ℓ n o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;>
      dsimp only [sessAllPrimCap, sessOpAnsCap, fsPrimAnsCap] <;> omega
  · cases grpOp <;> exact Bool.noConfusion ho
  · exact Bool.noConfusion ho
  all_goals
    first
    | exact Bool.noConfusion ho
    | (dsimp only [sessAllPrimCap, sessOpAnsCap, fsPrimAnsCap]; omega)

/-- **Unconditional `ShortAnsNonemptyAt` on `sessPrimSpec ℓ Pt` at `sessAllPrimCap ℓ`**
(witnessed directly by `default`). -/
theorem shortAnsNonemptyAt_sessAllPrimCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hb : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim := by
  rintro ⟨o, x⟩
  refine ⟨default, ?_⟩
  unfold ShortAnsAt
  have hEq : BitCodec.encode (⟨⟨o, x⟩, (default : (sessPrimSpec ℓ Pt).Range ⟨o, x⟩)⟩ :
      Σ q' : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q') =
      BitCodec.encode (⟨o, x⟩ : (sessPrimSpec ℓ Pt).Domain) ++
        (instBitCodecSessCod ℓ Pt o).encode default := rfl
  rw [hEq, List.length_append]
  have hdef := (sessPrimDefault_ans_bits_le ℓ Pt hPt o).trans (sessAllPrimCap_ge_1024 ℓ o)
  have hle := hb ⟨o, x⟩
  dsimp only [BitCodec.encode] at hdef hle ⊢
  omega

/-- Every answer in `support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)` encodes in
`≤ sessAllPrimCap ℓ q.1` bits. -/
theorem sessPrimImpl_ans_bits_le_allCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : (sessPrimSpec ℓ Pt).Range q)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ sessAllPrimCap ℓ q.1 := by
  have hop := sessPrimImpl_ans_bits_le_opCap ℓ Pt hPt C K Dh encPt encT decT lam q a ha
  have htight := sessPrimImpl_encode_le_spkOpCapTight hPt C K Dh encPt encT decT lam q a ha
  rcases q with ⟨o, x⟩
  rcases o with symOp | _ | spqrOp | _ | _ | _ | _
  · cases symOp with
    | aes256CbcDec =>
        change (BitCodec.encode (a : Option (Plain ℓ))).length ≤ 9 * ℓ + 2 ^ 12
        refine (encode_option_len_le a (8 * ℓ) fun p _ => ?_).trans (by omega)
        rw [encode_plain_len]
    | _ => exact hop
  · exact hop
  · cases spqrOp with
    | spqrChainNextKey => exact hop
    | _ => exact htight
  all_goals exact hop

end Computational.Proofs.WordRAM.Session.SessionAllPrimCap
