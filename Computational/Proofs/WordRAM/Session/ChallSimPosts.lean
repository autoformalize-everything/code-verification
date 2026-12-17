/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound and fig8SmRTSer appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8ChalAnsA_at appears in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap appears in exported theorems

/-!
# `challSim` / `privRedB` output post-conditions (`ChallSimPosts`)

**Not trusted.** Converts `fig8ChalAnsA_at` into `Fig8ROutBound` (including challenge-message
masking in `simDeliverC` and the `.cr` tail condition).
-/

public section

set_option autoImplicit false

open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (PlainT fig8CtOfV fig8CtT fig8SmIface fig8StOfV fig8StT lpubOfV lpubT smRrDec
  smRrT)

namespace Computational.Proofs.WordRAM.Session.ChallSimPosts

open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer fig8SmRTSer_bits_arm0
  fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)

theorem encode_opt_recvResult_mask_le {M : Type} [BitCodec M] (t' i' : ℕ) (m : Option M) :
    (BitCodec.encode (some (RecvResult.accepted t' i' (none : Option M)))).length ≤
      (BitCodec.encode (some (RecvResult.accepted t' i' m))).length := by
  cases m with
  | none => exact le_rfl
  | some _ =>
      change (false :: _).length ≤ (false :: _).length
      simp only [BitCodec.encode, List.length_cons, List.length_append, List.length_nil]; omega

theorem fig8ROutBound_arm1_mask {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] (t' i' : ℕ)
    (m : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × (PlainT (ℓ := ℓ) (Pt := Pt)).denote))
    (h : Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (t', i', m)))))) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (t', i', none))))) := by
  have hle : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (.inr (.inl (some (.inr (t', i', none)))))).length ≤
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (.inr (.inl (some (.inr (t', i', m)))))).length := by
    rw [fig8SmRTSer_bits_arm1, fig8SmRTSer_bits_arm1]
    simpa only [Option.map_some, smRrDec, Option.map_none] using
      encode_opt_recvResult_mask_le t' i' (m.map fun (pv, p) => (lpubOfV pv, p))
  exact le_trans hle h

theorem fig8ROutBound_arm1_rejected {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inl ())))) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inl ()))))).length ≤ _
  rw [fig8SmRTSer_bits_arm1]
  have h1 : (BitCodec.encode (some (RecvResult.rejected :
      RecvResult (LibsignalMsgPublicPart × Plain ℓ)))).length = 2 := rfl
  exact h1.le.trans (by omega)

section FromChalAns

variable {ℓ w n q capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem fig8ROutBound_of_ans_tr
    {x : ((fig8SmIface ℓ Pt).dom .tr).denote} {y : ((fig8SmIface ℓ Pt).cod .tr).denote}
    (h : fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim (fig8AnsCap ℓ q n) capNat (.inr (.inr .tr)) x y) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y)).length ≤ _
  rw [fig8SmRTSer_bits_arm0]
  have hl : (BitCodec.encode (y.map fig8CtOfV)).length ≤ fig8AnsCap ℓ q n .tr := h.1
  dsimp only [fig8AnsCap] at hl; omega

theorem fig8ROutBound_of_ans_ch
    {x : ((fig8SmIface ℓ Pt).dom .ch).denote} {y : ((fig8SmIface ℓ Pt).cod .ch).denote}
    (h : fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim (fig8AnsCap ℓ q n) capNat (.inr (.inr .ch)) x y) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y)).length ≤ _
  rw [fig8SmRTSer_bits_arm0]
  have hl : (BitCodec.encode (y.map fig8CtOfV)).length ≤ fig8AnsCap ℓ q n .ch := h.1
  dsimp only [fig8AnsCap] at hl; omega

theorem fig8ROutBound_of_ans_dl
    {x : ((fig8SmIface ℓ Pt).dom .dl).denote} {y : ((fig8SmIface ℓ Pt).cod .dl).denote}
    (h : fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim (fig8AnsCap ℓ q n) capNat (.inr (.inr .dl)) x y) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤ _
  rw [fig8SmRTSer_bits_arm1]
  have hl : (BitCodec.encode (y.map (smRrDec fun (pv, m) => (lpubOfV pv, m)))).length ≤
      fig8AnsCap ℓ q n .dl := h.1
  dsimp only [fig8AnsCap] at hl; exact hl.trans (by omega)

theorem fig8ROutBound_of_ans_ij
    {x : ((fig8SmIface ℓ Pt).dom .ij).denote} {y : ((fig8SmIface ℓ Pt).cod .ij).denote}
    (h : fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim (fig8AnsCap ℓ q n) capNat (.inr (.inr .ij)) x y) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤ _
  rw [fig8SmRTSer_bits_arm1]
  have hl : (BitCodec.encode (y.map (smRrDec fun (pv, m) => (lpubOfV pv, m)))).length ≤
      fig8AnsCap ℓ q n .ij := h.1
  dsimp only [fig8AnsCap] at hl; exact hl.trans (by omega)

theorem fig8ROutBound_and_tail_of_ans_cr
    {x : ((fig8SmIface ℓ Pt).dom .cr).denote} {y : ((fig8SmIface ℓ Pt).cod .cr).denote}
    (h : fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim (fig8AnsCap ℓ q n) capNat (.inr (.inr .cr)) x y) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr y)) ∧
      ∀ p rk vs? vrTbl γv cur? tc,
        y = some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
        ∀ k > tc, vrTbl k = none := by
  refine ⟨?_, ?_⟩
  · show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y))).length ≤ _
    rw [fig8SmRTSer_bits_arm2]
    have hl : (BitCodec.encode (y.map fig8StOfV)).length ≤ fig8AnsCap ℓ q n .cr := h.1
    exact hl.trans (Nat.le_add_left _ _)
  · rintro p rk vs? vrTbl γv cur? tc rfl k hk
    have ht := h.2.2.2 (fig8StOfV (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) rfl k hk
    dsimp only [fig8StOfV] at ht; exact Option.map_eq_none_iff.mp ht

end FromChalAns

end Computational.Proofs.WordRAM.Session.ChallSimPosts
