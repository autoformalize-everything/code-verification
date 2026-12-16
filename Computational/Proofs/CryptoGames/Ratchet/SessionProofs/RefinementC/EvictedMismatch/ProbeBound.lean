/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
import Computational.Proofs.CryptoGames.AEAD.HKDFProofDefs

/-!
# Evicted salt-mismatch probe: bound and reduction

**Checked by Lean.** Connects the evicted salt-mismatch probe branch (`DeliverProbe`) to the
`DeliverForge` event and `spurBadSingle`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

local macro "BV256" : term => `(BitVec 256)
local macro "Bytes" : term => `(List (BitVec 8))

/-- Steered Fig. 8 record evaluated by `fwdEvictCPure` at `sC.base.mir.epoch Q + 1`. -/
@[expose] def evictedProbeRecord {Pt PQ : Type} {ℓ : ℕ}
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (Dh : DHFun BV256 Pt)
    (epExp : ℕ → BV256) (c : Fig8C Pt) (w : Bytes)
    (h : SignalHeader) (salt : Salt) : Fig8C Pt :=
  ((sC.base.mir.epoch Q + 1, some (Dh.dh (epExp c.1.1) Dh.base)),
    (h.counter.toNat + 1,
      ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))

@[expose] def evictedEpochSeed {Pt PQ : Type} {ℓ : ℕ}
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (Q : Party) (Dh : DHFun BV256 Pt) (epExp : ℕ → BV256)
    (c : Fig8C Pt) : Ratchet.RootKey × Pt :=
  ((s_fig8.st Q).root,
    Dh.dh (epExp (sC.base.mir.epoch Q)) (Dh.dh (epExp c.1.1) Dh.base))

@[expose] def evictedEpochStep {Pt PQ PQC : Type} {ℓ : ℕ}
    (P : Params PQ PQC) (encPt : Pt → Bytes)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (Q : Party) (Dh : DHFun BV256 Pt) (epExp : ℕ → BV256)
    (c : Fig8C Pt) : Ratchet.RootKey × BV256 :=
  let seed := evictedEpochSeed sC s_fig8 Q Dh epExp c
  (rootPRNG P.C.F encPt).up seed.1 seed.2

@[expose] def evictedMessageKey {Pt PQ PQC : Type} {ℓ : ℕ}
    (P : Params PQ PQC) (encPt : Pt → Bytes)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (Q : Party) (Dh : DHFun BV256 Pt) (epExp : ℕ → BV256)
    (c : Fig8C Pt) (h : SignalHeader) : BV256 :=
  let p₁ := evictedEpochStep P encPt sC s_fig8 Q Dh epExp c
  let step := FSAEAD.skipKeys (lChainPRG P.C.F) h.counter.toNat p₁.2 0 []
  ((lChainPRG P.C.F h.counter.toNat).gen step.1).2

/-- Acceptance of `(ser, tag)` with steered salt `effectiveHkdfSalt32 salt` under
`evictedMessageKey` at `sC.base.mir.epoch Q + 1`. -/
@[expose] def EvictedDeliverForgeEvent {Pt PQ PQC : Type} [DecidableEq Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (Q : Party) (epExp : ℕ → BV256)
    (c : Fig8C Pt) (w : Bytes) (h : SignalHeader) (salt : Salt) : Bool :=
  let t := sC.base.mir.epoch Q + 1
  let i := h.counter.toNat + 1
  let T := Dh.dh (epExp c.1.1) Dh.base
  let ser := w.take (w.length - 8)
  let tag := bytesToWord64LE (w.drop (w.length - 8))
  let key := evictedMessageKey P encPt sC s_fig8 Q Dh epExp c h
  (((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).dec
    key (i, (t, some T)) ((ser, tag), effectiveHkdfSalt32 salt)).isSome

private theorem skipKeys_lChainPRG_fst (F : ShaCompress) :
    ∀ (k : ℕ) (w : BV256) (p : ℕ) (dict : List (ℕ × BV256)),
      (FSAEAD.skipKeys (lChainPRG F) k w p dict).1 =
        (List.range k).foldl (fun key _ => (hmacPRF F).tag key Ratchet.chainKeySeed) w
  | 0, _, _, _ => rfl
  | k + 1, w, p, dict => by
    dsimp only [FSAEAD.skipKeys, lChainPRG]
    rw [skipKeys_lChainPRG_fst F k, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]

/-- Outside `inReceiveOnlyEpoch` with `(s_fig8.st Q).root` from `Q`'s eager step,
`EvictedDeliverForgeEvent` implies `spurBadSingle`. -/
theorem evictedDeliverForgeEvent_implies_spurBadSingle
    {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [DecidableEq PQ]
    [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (Q : Party) (epExp : ℕ → BV256)
    (c : Fig8C Pt) (w : Bytes) (h : SignalHeader) (body : Bytes)
    (salt : Salt) (rk_base : Ratchet.RootKey) (T_base : Pt)
    (hinw : inReceiveOnlyEpoch sC.base.mir Q = false)
    (hrk : (s_fig8.st Q).root =
      (rootKdf P.C.F rk_base (encPt (Dh.dh (epExp (sC.base.mir.epoch Q)) T_base))).1)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hw32 : w.length < 2 ^ 32)
    (hevent : EvictedDeliverForgeEvent P Dh encPt encT idOf sC s_fig8 Q epExp c w h salt = true) :
    spurBadSingle P encPt Dh Q rk_base T_base w salt (epExp c.1.1)
      (epExp (sC.base.mir.epoch Q)) = true := by
  have hlids : lIds idOf (sC.base.mir.epoch Q + 1) = macIds (idOfP P Q.other) (idOfP P Q) :=
    lIds_eq_macIds_of_not_sendsIn P idOf hid Q _ (sendsIn_succ_false_of_inWin_false sC.base.mir Q hinw)
  have hstep : evictedEpochStep P encPt sC s_fig8 Q Dh epExp c =
      (evictedKeySpuriousStepPrg P.C.F encPt Dh rk_base T_base (epExp c.1.1)).gen
        (epExp (sC.base.mir.epoch Q)) := by
    unfold evictedEpochStep evictedEpochSeed evictedKeySpuriousStepPrg Ratchet.rootPRNG
    dsimp only; rw [hrk]
  have hkey : keyToBytes32 (evictedMessageKey P encPt sC s_fig8 Q Dh epExp c h) =
      Ratchet.chainHmac P.C.F
        ((List.range h.counter.toNat).foldl
          (fun k _ => (hmacPRF P.C.F).tag k Ratchet.chainKeySeed)
          ((evictedKeySpuriousStepPrg P.C.F encPt Dh rk_base T_base (epExp c.1.1)).gen
            (epExp (sC.base.mir.epoch Q))).2)
        Ratchet.messageKeySeed := by
    unfold evictedMessageKey; dsimp only [lChainPRG]
    rw [hstep, skipKeys_lChainPRG_fst]; exact keyToBytes32_hmacPRF_tag P.C.F _ Ratchet.messageKeySeed
  unfold EvictedDeliverForgeEvent AEADScheme.movePubPartToAD lPubOf lAead lAeadK lWire
    libsignalWireAead libsignalReceiveWire at hevent
  simp only [hparse, Option.map_some, ne_eq, not_true_eq_false, ↓reduceIte] at hevent
  unfold spurBadSingle spurBadSinglePt
  simp only [hparse, hw32, ↓reduceIte]
  change ((hmacScheme P.C.F).tag
      (deriveMessageKeys P.C.F salt
          (chainHmac P.C.F
            (List.foldl (fun k _ => (hmacPRF P.C.F).tag k chainKeySeed)
              ((evictedKeySpuriousStepPrg P.C.F encPt Dh rk_base T_base (epExp c.1.1)).gen
                  (epExp (sC.base.mir.epoch Q))).2
              (List.range h.counter.toNat))
            messageKeySeed)).2
      (List.Vector.toList (macIds (idOfP P Q.other) (idOfP P Q)) ++ List.take (w.length - 8) w) ==
    bytesToWord64LE (List.drop (w.length - 8) w)) = true
  rw [← hlids, ← hkey, msgKeys_effSalt]
  by_contra hne
  have hf : ((hmacScheme P.C.F).tag
      (deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt))
        (keyToBytes32 (evictedMessageKey P encPt sC s_fig8 Q Dh epExp c h))).2
      ((lIds idOf (sC.base.mir.epoch Q + 1)).toList ++ w.take (w.length - 8)) ==
        bytesToWord64LE (w.drop (w.length - 8))) = false := Bool.eq_false_iff.mpr hne
  simp [hf] at hevent

end CryptoGames.LibsignalSM.Proofs.Refinement
