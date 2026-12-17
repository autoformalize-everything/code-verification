/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import SnapWFProd appears in GhostSnapWF and SnapsWF
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import fig8ChalAnsA_at, dfChalAnsA_at, f8SessQueryCodeAll_at, and dfSessQueryCodeAll_at appear in RedGenOK1 signatures
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin

/-!
# Quadratic Headroom, `outerOpHooks`, and `GhostSnapWF` Bounds for `simFig8` & `simDeliverForge` (`OuterDFSimHooks`)

**Not trusted.** Provides three shared building blocks for `OuterDFSimSOK`:

1. **Quadratic `w ≥ 64` word-width headroom (`sessionRAMTimeMax_fits_headroom64`) (§1)**.
2. **Wire & SPQR-state `OpHooks` (`outerPureHooks`, `outerOpHooks`) and soundness (§2)**.
3. **Snapshot invariant `GhostSnapWF` / `SnapsWF` and direct `.ghostStateSplit` / `.ghostStateJoin`
   bounds (§3)**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicPureOp B BV256 GhostStT IdKey PK PU32 Ty U32 U64 U8
  atomicPureOps atomicSessionOps atomicSig bits drRecvChainT drSenderChainT e2eDecodePreKeyMsg
  e2eHdrOfPreKeyMsg e2ePartneredInnerBytes e2eWireInnerBytes ghostPartsT ghostSplitEval ghostStIo
  hdrT hdrV splitSpqrPrev spqrChainT spqrChainToV spqrDirT spqrDirToV spqrEpochLinkT spqrJoinEval
  spqrParamsT spqrParamsToV spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT spqrVnToV)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (SnapWFProd)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps OpHooks Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genOpHooks genOpHooks_sound
  overrideHooks override_sound)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessCap sessCap_sound sessPureHooks sessPureHooks_sound sumOpHooks sumOpHooks_sound)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-! ## §1. Quadratic `w ≥ 64` Word-Width Headroom -/

/-- Strengthened `w ≥ 64` word-width headroom from `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`. -/
theorem sessionRAMTimeMax_fits_headroom64 {ℓ w n qep q : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w := by
  unfold RAMWidthOK at hW
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w by omega)
  have hRatch : 2 ^ 26 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN; rw [show maxForwardJumps = 25000 from rfl]
    have h2 := Nat.mul_le_mul_left ((q + 3) ^ 2) (show 2 ^ 26 ≤ 2 ^ 12 * (25000 + (Nat.log 2 (qep + 1) + 1)) by omega)
    nlinarith
  have hTimeGe : 2 ^ 42 * (q + 3) ^ 2 + 1024 * (q + 3) * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith
  have hmul : 65 * (2 ^ 43 * (q + 3) ^ 2) ≤ (w + 1) * (2 ^ 43 * (q + 3) ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  exact lt_of_le_of_lt (by nlinarith) hp

/-! ## §2. Wire & SPQR-State `OpHooks` (`outerPureHooks`, `outerOpHooks`) and Soundness -/

section OuterHooks

theorem splitSpqrPrev_len_le : ∀ (fuel : ℕ) (bs : Bytes),
    (splitSpqrPrev fuel bs).1.length ≤ fuel ∧ (splitSpqrPrev fuel bs).2.length ≤ 35
  | 0, bs => ⟨by simp [splitSpqrPrev], List.length_take_le 35 bs⟩
  | fuel + 1, bs => by
      simp only [splitSpqrPrev]; split_ifs
      · exact ⟨Nat.zero_le _, by dsimp only; omega⟩
      · obtain ⟨h1, h2⟩ := splitSpqrPrev_len_le fuel (bs.drop 36)
        exact ⟨Nat.succ_le_succ h1, h2⟩

/-- Exact constant shape of `hdrT`. -/
@[expose] def hdrConstShp {ℓ : ℕ} {Pt : Type} : Shp (hdrT (ℓ := ℓ) (Pt := Pt)) :=
  ((1, 289), ((1, 289), ((1, 32), ((1, 32), ((1, 32), (1, 14113))))))

/-- Exact constant shape of `spqrStatePartsT` produced by `spqrSplitEval`. -/
@[expose] def spqrStatePartsConstShp {ℓ : ℕ} {Pt : Type} :
    Shp (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)) :=
  let paramsShp : Shp (spqrParamsT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (1, 32))
  let vnShp : Shp (spqrVnT (ℓ := ℓ) (Pt := Pt)) := ((2, 577), ((1, 32), ((1, 32), paramsShp)))
  let prevEntryShp : Shp (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (1, 256))
  let dirShp : Shp (spqrDirT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((2, 577), ((2201, prevEntryShp), (1, 316))))
  let linkShp : Shp (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) := (dirShp, dirShp)
  let chainShp : Shp (spqrChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((1, 32), ((1, 64), ((4, linkShp), ((2, 577), ((1, 64), paramsShp)))))
  ((2000, 576001), (vnShp, chainShp))

/-- Additional pure operators refined beyond `SessLiftSOK.sessPureHooks`. -/
@[expose] def isOuterPureExtra : AtomicPureOp → Bool
  | .parsePreKeyWire | .partneredInnerBytes | .wireInnerBytes
  | .spqrParsePreamble | .spqrStateJoin | .spqrStateSplit => true
  | _ => false

/-- Tighter output shapes for the 6 outer wire / SPQR-state pure operators. -/
@[expose] def outerPureExtraShp (ℓ : ℕ) (Pt : Type) :
    (o : AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom o) → Shp ((atomicPureOps ℓ Pt).cod o)
  | .parsePreKeyWire, s => ((1, 32), (hdrConstShp, (show ℕ × ℕ from s)))
  | .partneredInnerBytes, s =>
      (show Unit × (ℕ × ℕ) × Shp (hdrT (ℓ := ℓ) (Pt := Pt)) × (ℕ × ℕ) from s).2.2.2
  | .wireInnerBytes, s => (show ℕ × ℕ from s)
  | .spqrParsePreamble, s => ((1, 8), ((1, 64), ((1, 32), (show ℕ × ℕ from s))))
  | .spqrStateJoin, _ => ((11000 : ℕ), 9 * 352000 + 1)
  | .spqrStateSplit, _ => spqrStatePartsConstShp (ℓ := ℓ) (Pt := Pt)
  | o, s => (sessPureHooks ℓ Pt).opShp o s

/-- Outer wire + SPQR-state `OpHooks` on `atomicPureOps ℓ Pt`. -/
@[expose] def outerPureHooks (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) :=
  let H1 := sessPureHooks ℓ Pt
  overrideHooks H1 { opShp := outerPureExtraShp ℓ Pt, opIo := H1.opIo } isOuterPureExtra

section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)

private theorem sat_u8 (v : BitVec 8) : SatE U8 (1, 8) v := ⟨le_rfl, (encode_bv_length v).le⟩
private theorem sat_u32v (v : BitVec 32) : SatE U32 (1, 32) v := ⟨le_rfl, (encode_bv_length v).le⟩
private theorem sat_u64 (v : BitVec 64) : SatE U64 (1, 64) v := ⟨le_rfl, (encode_bv_length v).le⟩
private theorem sat_bv256 (v : BitVec 256) : SatE BV256 (1, 256) v := ⟨le_rfl, (encode_bv_length v).le⟩
private theorem sat_u32 (u : UInt32) : SatE PU32 (1, 32) u := ⟨le_rfl, (encode_bv_length u.toBitVec).le⟩
private theorem sat_pk (pk : PublicKey) : SatE PK (2, 256) pk := ⟨le_rfl, (pk_len pk).le⟩
private theorem sat_ik (ik : CryptoGames.LibsignalSession.IdentityKey) : SatE IdKey (2, 256) ik :=
  ⟨le_rfl, (encode_identityKey_len ik).le⟩

private theorem sat_bytes_le (w : ℕ+) {sb se : ℕ} {c ys : Bytes}
    (hc : SatE (.base (.bytes w)) (sb, se) c) (hlen : ys.length ≤ c.length) :
    SatE (.base (.bytes w)) (sb, se) ys := by
  dsimp only [Sat, atomicSig, ReductionDsl.AtomicSort.blocks] at hc ⊢
  obtain ⟨hb, he⟩ := hc; rw [aEnc_bytes_length] at he ⊢
  exact ⟨(Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hlen w.val) 1)).trans hb, by omega⟩

private theorem sat_bytes_cap (w : ℕ+) {sb se m : ℕ} {bs : Bytes} (hlen : bs.length ≤ m)
    (hb : (m + w.val - 1) / w.val ≤ sb) (he : 9 * m + 1 ≤ se) :
    SatE (.base (.bytes w)) (sb, se) bs := by
  dsimp only [Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
  rw [aEnc_bytes_length]
  exact ⟨(Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hlen w.val) 1)).trans hb, by omega⟩

private theorem sat_pbytes_eq (w : ℕ+) {se : ℕ}
    {bs : (Ty.base (S := atomicSig ℓ Pt) (.pbytes w)).denote} (hlen : bs.length = w.val)
    (he : 9 * w.val + 1 ≤ se) : SatE (.base (.pbytes w)) (1, se) bs := by
  dsimp only [Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
  rw [aEnc_pbytes_length, hlen]
  exact ⟨Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by have := w.pos; omega)), he⟩

private theorem sat_opt {t : Ty (atomicSig ℓ Pt)} {s : Shp t} {o : Option t.denote}
    (h : ∀ x, o = some x → SatE t s x) : SatE (.opt t) s o := by
  cases o with | none => exact trivial | some x => exact h x rfl

private theorem sat_opt_map {α : Type} {t : Ty (atomicSig ℓ Pt)} {s : Shp t}
    (f : α → t.denote) (o : Option α) (h : ∀ a, o = some a → SatE t s (f a)) :
    SatE (.opt t) s (o.map f) := by
  cases o with | none => exact trivial | some a => exact h a rfl

private theorem sat_hdrConstShp (m : CryptoVerification.E2E.PreKeyMessageFields) :
    SatE (hdrT (ℓ := ℓ) (Pt := Pt)) hdrConstShp (hdrV (e2eHdrOfPreKeyMsg m)) :=
  ⟨sat_pbytes_eq 32 (by change (List.map _ m.idPub.val).length = 32; rw [List.length_map]; exact m.idPub.2)
      (by decide),
    ⟨sat_pbytes_eq 32 (by change (List.map _ m.baseKey.val).length = 32; rw [List.length_map]; exact m.baseKey.2)
        (by decide),
      ⟨sat_u32 _, ⟨sat_opt fun u _ => sat_u32 u,
        ⟨sat_u32 _, sat_pbytes_eq 1568
          (by change (List.map _ m.kyberCt.val).length = 1568; rw [List.length_map]; exact m.kyberCt.2)
          (by decide)⟩⟩⟩⟩⟩

private theorem sat_spqrParams (p : CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    SatE (spqrParamsT (ℓ := ℓ) (Pt := Pt)) ((1, 32), (1, 32)) (spqrParamsToV p) :=
  ⟨sat_u32v p.maxJump, sat_u32v p.maxOooKeys⟩

private theorem sat_spqrDir (d : CryptoVerification.LibsignalSpqrV1.EpochDirectionPB) :
    SatE (spqrDirT (ℓ := ℓ) (Pt := Pt))
      ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))) (spqrDirToV d) := by
  obtain ⟨h1, h2⟩ := splitSpqrPrev_len_le 2201 d.prev
  exact ⟨sat_u32v d.ctr, ⟨sat_bytes_cap 32 (List.length_take_le 64 d.next) (by decide) (by decide),
    ⟨⟨h1, fun e _ => ⟨sat_u32v e.1, sat_bv256 e.2⟩⟩,
      sat_bytes_cap 35 h2 (by decide) (by decide)⟩⟩⟩

private theorem sat_wireInner {sb se : ℕ} {c : Bytes} (hc : SatE (B 32) (sb, se) c) :
    SatE (.opt (B 32)) (sb, se) (e2eWireInnerBytes c) := by
  dsimp only [e2eWireInnerBytes]
  cases e2eDecodePreKeyMsg c with
  | some m => exact sat_bytes_le 32 hc (List.length_take_le c.length m.inner)
  | none =>
      cases c with
      | nil => exact trivial
      | cons _ body => dsimp only; split_ifs; exact sat_bytes_le 32 hc (Nat.le_succ body.length); exact trivial

end AutoVars

/-- Soundness of `outerPureHooks` with respect to `aEnc ℓ Pt`. -/
theorem outerPureHooks_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (outerPureHooks ℓ Pt).Sound (aEnc ℓ Pt) := by
  have hBase := sessPureHooks_sound ℓ Pt hPt
  refine override_sound (aEnc ℓ Pt) (sessPureHooks ℓ Pt)
    { opShp := outerPureExtraShp ℓ Pt, opIo := (sessPureHooks ℓ Pt).opIo }
    isOuterPureExtra hBase fun p ho s x hx => ⟨?_, (hBase p s x hx).2⟩
  cases p <;> simp only [isOuterPureExtra, Bool.false_eq_true] at ho <;>
    dsimp only [atomicPureOps, AtomicPureOp.eval, outerPureExtraShp] at hx ⊢
  case parsePreKeyWire =>
    rcases s with ⟨sb, se⟩; cases e2eDecodePreKeyMsg x with
    | none => exact trivial
    | some m => exact ⟨sat_u32v m.regId, sat_hdrConstShp m, sat_bytes_le 32 hx (List.length_take_le x.length m.inner)⟩
  case partneredInnerBytes =>
    rcases x with ⟨bobAcc, regIdA, hdr, c⟩; rcases s with ⟨_, _, _, sb, se⟩
    have hc : Sat (aEnc ℓ Pt) (B 32) (sb, se) c := hx.2.2.2
    dsimp only [e2ePartneredInnerBytes]; split_ifs
    · cases e2eDecodePreKeyMsg c with
      | none => exact trivial
      | some m => dsimp only; split_ifs; exact sat_bytes_le 32 hc (List.length_take_le c.length m.inner); exact trivial
    · cases e2eDecodePreKeyMsg c with
      | some m => dsimp only; split_ifs; exact sat_bytes_le 32 hc (List.length_take_le c.length m.inner); exact trivial
      | none =>
          cases c with
          | nil => exact trivial
          | cons _ body => dsimp only; split_ifs; exact sat_bytes_le 32 hc (Nat.le_succ body.length); exact trivial
  case wireInnerBytes => rcases s with ⟨sb, se⟩; exact sat_wireInner hx
  case spqrParsePreamble =>
    rcases s with ⟨sb, se⟩; split
    · rename_i pr _
      exact ⟨sat_u8 pr.version, sat_u64 pr.epoch, sat_u32v pr.index,
        sat_bytes_le 32 hx (List.length_take_le x.length pr.remaining)⟩
    · exact trivial
  case spqrStateJoin =>
    exact sat_bytes_cap 32 (m := 352000) (List.length_take_le (32 * 11000) _) (by decide) (by decide)
  case spqrStateSplit =>
    dsimp only [spqrSplitEval]; split
    · exact trivial
    · rename_i st _
      dsimp only [spqrStatePartsConstShp]
      refine ⟨sat_opt_map _ st.inner fun ⟨_⟩ _ =>
          sat_bytes_cap 32 (List.length_take_le 64000 _) (by decide) (by decide),
        sat_opt_map _ st.versionNegotiation fun vn _ => by
          dsimp only [spqrVnToV]
          exact ⟨sat_bytes_cap 32 (List.length_take_le 64 vn.authKey) (by decide) (by decide),
            sat_u32v vn.direction, sat_u32v vn.minVersion,
            sat_opt_map _ vn.chainParams fun cp _ => sat_spqrParams cp⟩,
        sat_opt_map _ st.chain fun ch _ => by
          dsimp only [spqrChainToV]
          exact ⟨sat_u32v ch.direction, sat_u64 ch.currentEpoch,
            ⟨by rw [List.length_map]; exact List.length_take_le 4 ch.links, fun lk hmem => by
              obtain ⟨lk0, _, rfl⟩ := List.mem_map.mp hmem
              exact ⟨sat_opt_map _ lk0.send fun d _ => sat_spqrDir d,
                sat_opt_map _ lk0.recv fun d _ => sat_spqrDir d⟩⟩,
            sat_bytes_cap 32 (List.length_take_le 64 ch.nextRoot) (by decide) (by decide),
            sat_u64 ch.sendEpoch, sat_opt_map _ ch.params fun cp _ => sat_spqrParams cp⟩⟩

/-- Full `OpHooks` on `atomicSessionOps` lifting `outerPureHooks` across the 4 `Ops.sum` layers. -/
@[expose] def outerOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpHooks (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  let g := fun O => genOpHooks O (sessCap ℓ Pt)
  sumOpHooks (sumOpHooks (sumOpHooks (sumOpHooks (outerPureHooks ℓ Pt) (g _)) (g _)) (g _)) (g _)

/-- Soundness of `outerOpHooks` with respect to `aEnc ℓ Pt`. -/
theorem outerOpHooks_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (outerOpHooks ℓ Pt C K Dh encPt encT decT lam).Sound (aEnc ℓ Pt) := by
  have hcap := sessCap_sound ℓ Pt hPt
  have hSig := ReductionDsl.atomicSig_ioCapSound ℓ Pt
  have hAll := Computational.Proofs.WordRAM.Session.Fig8AstOps.sessOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam
  exact sumOpHooks_sound (sumOpHooks_sound (sumOpHooks_sound (sumOpHooks_sound (outerPureHooks_sound ℓ Pt hPt)
    (genOpHooks_sound _ _ _ hcap (fun o x W h => hAll (.inl (.inl (.inl (.inr o)))) x W h) hSig))
    (genOpHooks_sound _ _ _ hcap (fun o x W h => hAll (.inl (.inl (.inr o))) x W h) hSig))
    (genOpHooks_sound _ _ _ hcap (fun o x W h => hAll (.inl (.inr o)) x W h) hSig))
    (genOpHooks_sound _ _ _ hcap (fun o x W h => hAll (.inr o) x W h) hSig)

end OuterHooks

/-! ## §3. Snapshot Invariant `GhostSnapWF` & Direct `.ghostStateSplit` / `.ghostStateJoin` Bounds -/

section GhostSnapBounds

/-- Well-formedness of a stored corruption snapshot `g : GhostState Bytes` in `scSnaps`. -/
@[expose] def GhostSnapWF (g : GhostState Bytes) : Prop :=
  SnapWFProd g ∧ g.epoch ≤ 2 ^ 61 ∧ (∀ ep ∈ g.chainEpochs, ep ≤ 2 ^ 61) ∧
    g.chainEpochs.length ≤ 5 ∧ (BitCodec.encode g).length ≤ 2 ^ 25

/-- Snapshot-list invariant on `scSnaps`. -/
@[expose] def SnapsWF (snaps : List (Party × ℕ × GhostState Bytes)) : Prop := ∀ e ∈ snaps, GhostSnapWF e.2.2

/-- Tight concrete shape for `ghostPartsT` produced by `ghostSplitEval` on any `GhostSnapWF` snapshot. -/
@[expose] def ghostSnapPartsShp {ℓ : ℕ} {Pt : Type} : Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) := (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (2 ^ 61, ((5, 2 ^ 61), (scShp, ((5, rcShp), (2 ^ 21, 2 ^ 25))))))))))))

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] in
theorem caps_ghostSnapPartsShp (hw64 : 64 ≤ w) :
    Caps w (ghostPartsT (ℓ := ℓ) (Pt := Pt)) ghostSnapPartsShp := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B, ghostSnapPartsShp, Caps]
  repeat' first | exact trivial | constructor | exact hf _ (by omega)

theorem ghostSnapWF_pq_enc_len_le {g : GhostState Bytes} (hg : GhostSnapWF g) :
    (sEnc (.bytes 32) g.session.pqRatchetState).length ≤ 2 ^ 25 ∧
      g.session.pqRatchetState.length ≤ 2 ^ 22 := by
  have heq := congrArg List.length (encode_ghostState_eq g)
  have htot := hg.2.2.2.2
  simp only [List.length_append, List.length_cons, List.length_nil] at heq
  have h9 := aEnc_bytes_length ℓ Pt 32 g.session.pqRatchetState
  have ha : sEnc (.bytes 32) g.session.pqRatchetState = BitCodec.encode g.session.pqRatchetState := rfl
  rw [ha] at h9 ⊢; exact ⟨by omega, by omega⟩

/-- Every `GhostSnapWF` snapshot satisfies `Sat (aEnc ℓ Pt) ghostPartsT ghostSnapPartsShp (ghostSplitEval g)`. -/
theorem ghostSnapWF_sat_parts {g : GhostState Bytes} (hg : GhostSnapWF g) :
    SatE (ghostPartsT (ℓ := ℓ) (Pt := Pt)) ghostSnapPartsShp (ghostSplitEval g) := by
  obtain ⟨hpqEnc, hpqBytes⟩ := ghostSnapWF_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨_, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  dsimp only [ghostSnapPartsShp, ghostSplitEval]
  refine ⟨trivial, sat_u32v _, sat_ik _, sat_opt fun ik _ => sat_ik ik,
    sat_bv256 _, sat_u32v _, trivial, hep, ⟨hcEpsLen, hcEps⟩,
    sat_opt_map _ g.session.senderChain fun sc _ =>
      ⟨⟨sat_pk sc.ratchetKey.publicKey, sat_bv256 _⟩, ⟨sat_bv256 _, sat_u32v _⟩⟩,
    ⟨by rw [List.length_map]; exact List.length_take_le 5 _, fun rc' hmem => ?_⟩,
    ⟨by show (g.session.pqRatchetState.length + 32 - 1) / 32 ≤ 2 ^ 21; omega, hpqEnc⟩⟩
  obtain ⟨rc, hrcTake, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hmkLen, _⟩ := hrcEl rc (List.mem_of_mem_take hrcTake)
  refine ⟨sat_pk rc.senderRatchetKey,
    sat_opt_map _ rc.chainKey fun ck _ => ⟨sat_bv256 ck.key, sat_u32v ck.index⟩,
    by rw [List.length_map]; exact hmkLen, fun mk' hmk => ?_⟩
  obtain ⟨mk, _, rfl⟩ := List.mem_map.mp hmk
  exact ⟨sat_bv256 _, sat_u32v mk.counter⟩

/-- `ValFitsW w (aEnc ℓ Pt) ghostPartsT (ghostSplitEval g)` holds for all `64 ≤ w` whenever `GhostSnapWF g`. -/
theorem ghostSnapWF_valFitsW_parts (hw64 : 64 ≤ w) {g : GhostState Bytes} (hg : GhostSnapWF g) :
    ValFitsW w sEnc (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval g) :=
  valFitsW_of_sat (enc := sEnc) w _ ghostSnapPartsShp _ (caps_ghostSnapPartsShp hw64) (ghostSnapWF_sat_parts hg)

private theorem sum_map_le_mul {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega

private theorem opt_io_le {S : ReductionDsl.Sig} {t : Ty S} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with | none => exact Nat.le_add_right 1 c | some a => exact Nat.add_le_add_left (h a rfl) 1

private theorem prod_io_le {S : ReductionDsl.Sig} {a b : Ty S} {x : (a.prod b).denote} {ca cb : ℕ}
    (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

private theorem list_io_le {S : ReductionDsl.Sig} {a : Ty S} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

/-- Direct `ioW` and `Fits w (opFitsK * w * (ioW + 1))` bound for `.ghostStateSplit` under `GhostSnapWF g`. -/
theorem ghostSnapWF_ioW_split (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {g : GhostState Bytes} (hg : GhostSnapWF g) :
    (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1)) := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWF_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨hrcLen, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  have hbits61 : bits (2 ^ 61) ≤ 64 := by decide
  have hepIo : bits g.epoch / 256 + 1 ≤ 2 := by have := bits_mono hep; omega
  have hcEpsSum : (g.chainEpochs.map fun e => bits e / 256 + 1).sum ≤ 2 * g.chainEpochs.length :=
    sum_map_le_mul 2 _ g.chainEpochs (fun e he => by have := bits_mono (hcEps e he); omega)
  have hrcSum : (g.session.receiverChains.map fun rc =>
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤ 5 * 6008 := by
    have hm := sum_map_le_mul 6008
      (fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
      g.session.receiverChains fun rc hrc => by
      obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
      have := sum_map_le_mul 3 (fun mk => (mk.seed.length + 31) / 32 + 2) rc.messageKeys
        fun mk hmk => by rw [hmkS mk hmk]
      omega
    omega
  have hgio : ghostStIo g ≤ 2 ^ 18 := by unfold ghostStIo; omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 18 := by
    have hrem := opt_io_le (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) g.session.remoteIdentity fun _ _ => le_rfl
    have hsc := opt_io_le (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8)
      (ghostSplitEval g).2.2.2.2.2.2.2.2.2.1 fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := sSig)).list).io g.chainEpochs ≤ 1 + 2 * 5 :=
      list_io_le (a := Ty.nat (S := sSig)) 2 5 g.chainEpochs hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2; have := bits_mono (hcEps e he); omega
    have hrcs : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io (ghostSplitEval g).2.2.2.2.2.2.2.2.2.2.1 ≤
        1 + 6010 * 5 := by
      dsimp only [ghostSplitEval]
      refine list_io_le 6010 5 _ (by rw [List.length_map]; exact List.length_take_le 5 _) fun x hx => ?_
      obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hx
      exact (prod_io_le (ca := 2) le_rfl (prod_io_le (opt_io_le (c := 3) _ fun _ _ => le_rfl)
        (list_io_le 3 2000 _ (by rw [List.length_map]; exact (hrcEl rc (List.mem_of_mem_take hrc)).1)
          fun _ _ => le_rfl))).trans (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io g.session.pqRatchetState ≤ 2 ^ 17 + 1 := by
      show (g.session.pqRatchetState.length + 31) / 32 + 1 ≤ 2 ^ 17 + 1; omega
    exact (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 2) le_rfl
      (prod_io_le hrem (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl
        (prod_io_le (ca := 1) le_rfl (prod_io_le hepIo (prod_io_le hcEpsIo
          (prod_io_le hsc (prod_io_le hrcs hpqIo))))))))))).trans (by decide)
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 := by
    change ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 22; omega
  refine ⟨hioW, lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hw64)⟩
  dsimp only [opFitsK]
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (show (atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1 ≤ 2 ^ 22 + 1 by omega)
  omega

end AutoVars

end GhostSnapBounds

end Computational.Proofs.WordRAM.Session.OuterDFSimHooks
