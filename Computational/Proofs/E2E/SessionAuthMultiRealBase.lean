/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow -- proof-setup: allow-public-import

/-!
# Real Multi-Session Hop-3 Coupling Base (`localAuthDF* ≤ multiSessRealWinProb`)

Shared outer-assembly helpers re-exporting `LeAdd`, `sampleVec`, and `multiFsEager_le_real`
from `BucketFSAuthBridgeHopShallow` plus `localAuthDFPaperBucketRaw` and
`le_multiSessRealWinProb_of_perKey`. -/

set_option autoImplicit false

namespace Computational.Proofs.E2E.SessionAuthMultiReal

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.SM (authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoGames.SM.Construction.DeliverForge (SchemeAdversaryDF
  bucketAuthCfg engRunDFPaperBucket hooksLocalBucket initLocalBucket)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift multiSessSpec sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow

export Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
  (LeAdd leAdd_of_lhs_zero leAdd_of_le_main leAdd_of_la_one leAdd_bind leAdd_bind_dummy_loc
   sampleVec multiFsEager_le_real)

/-- Post-PRNG `(tL, par)`-bucket local game under `corrAllowedPaper` (`engRunDFPaperBucket`)
evaluated with `authOutBucket` (without `&& (s.tL == tL)`). -/
@[expose] def localAuthDFPaperBucketRaw
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let r ← simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
    (engRunDFPaperBucket (hooksLocalBucket cka prng fs Δcka qep tL par)
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
      (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A)
  return match r with
    | none => false
    | some (_, st) =>
      match st.2 with
      | none => false
      | some tWin =>
        !st.1.abort && st.1.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin st.1.g

def bucketRawOut {VP M C HS : Type} (Δ : ℕ) (tL : Option ℕ) :
    Option (Bool × (_root_.CryptoGames.SM.Engine.EState VP M C HS × Option ℕ)) → Bool
  | none => false
  | some (_, st) =>
    match st.2 with
    | none => false
    | some tWin => !st.1.abort && st.1.g.win && authLosingConditionsAvoided Δ tL tWin st.1.g

theorem localAuthDFPaperBucketRaw_eq_map
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    localAuthDFPaperBucketRaw cka prng fs lam Δcka qep tL par A =
      bucketRawOut (2 + Δcka) tL <$>
        simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          (engRunDFPaperBucket (hooksLocalBucket cka prng fs Δcka qep tL par)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
            (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A) := by
  unfold localAuthDFPaperBucketRaw bucketRawOut
  rw [map_eq_bind_pure_comp]
  congr 1; funext r; rcases r with _ | ⟨_, _⟩ <;> rfl

/-- Generic outer assembly (`G1`) bounding `𝒟[LOCAL] {true}` by the `la = false` + `la = true`
`multiSessRealWinProb` sum from eager key reduction (`hH1`), off-range `0`-query bound (`hH3`),
and per-`(ks, bs)` `LeAdd` coupling (`hK`). -/
theorem le_multiSessRealWinProb_of_perKey {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Adv : Bool → Computational.Proofs.E2E.SessionAuthBridge.MultiSessFsAdv Pt ℓ)
    (LOCAL : ProbComp Bool) (LOCALks : (ℕ → BitVec 256) → ProbComp Bool)
    (M : ℕ) (k0 : BitVec 256)
    (hH1 : 𝒟[LOCAL] {true} ≤
      𝒟[sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) k0 M >>= LOCALks] {true})
    (hH3 : ∀ la, (Adv la).IsQueryBoundP (fun t => sessOffRange M t = true) 0)
    (hK : ∀ (ks : ℕ → BitVec 256) (bs : ℕ → Bool), LeAdd (LOCALks ks)
      (Prod.fst <$> (simulateQ (sessLift (fsImpl
          (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal C protoSignalCodec ℓ encT)
          (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR C protoSignalCodec ℓ encT idOf)
          (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F)
          maxForwardJumps (_root_.CryptoGames.FSAEAD.Thm5.hp 0 0 false)))
          (Adv false)).run (fun i => _root_.CryptoGames.FSAEAD.Thm5.hInit (bs i) (.seed (ks i))))
      (Prod.fst <$> (simulateQ (sessLift (fsImpl
          (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal C protoSignalCodec ℓ encT)
          (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR C protoSignalCodec ℓ encT idOf)
          (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F)
          maxForwardJumps (_root_.CryptoGames.FSAEAD.Thm5.hp 0 0 true)))
          (Adv true)).run (fun i => _root_.CryptoGames.FSAEAD.Thm5.hInit (bs i) (.seed (ks i))))) :
    𝒟[LOCAL] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  refine hH1.trans ?_
  have hStep := leAdd_bind (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) k0 M) fun ks _ =>
    leAdd_bind_dummy_loc (sampleVec ($ᵗ Bool : ProbComp Bool) false M) fun bs _ => hK ks bs
  exact hStep.trans (add_le_add
    (multiFsEager_le_real
      (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal C protoSignalCodec ℓ encT)
      (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR C protoSignalCodec ℓ encT idOf)
      (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F)
      maxForwardJumps M k0 false (Adv false) (hH3 false))
    (multiFsEager_le_real
      (_root_.CryptoGames.Ratchet.LibsignalInst.lIdeal C protoSignalCodec ℓ encT)
      (_root_.CryptoGames.Ratchet.LibsignalInst.lAeadR C protoSignalCodec ℓ encT idOf)
      (_root_.CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F)
      maxForwardJumps M k0 true (Adv true) (hH3 true)))

end

end Computational.Proofs.E2E.SessionAuthMultiReal
