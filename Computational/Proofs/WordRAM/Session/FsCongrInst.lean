/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import capChalS appears in RamAdv1CongrOK/RamAdv2CongrOK signatures
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import capChal appears in RamCoin2CongrOK signature
public import Computational.Proofs.WordRAM.Session.FsCodeDefs
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import re-exported for downstream FsCongrDsl/DynFsCongr importers
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import WFits/sessionClassesAbs/sharedWF_fs/ImplWFit appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit appears in exported per-reduction DSL WF signatures
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.SessAnsBridge

/-!
# `WF` Foundations, Pure-DSL Loop Congruence, & RAM `FsCongrW` Bridge (`Session/FsCongrInst`)

**Not trusted.** Provides structural `WF` constructors and generic 1-stage/2-stage pure-DSL and
word-RAM congruence infrastructure for `FsCongrDsl` and `DynFsCongr*`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32)
open CryptoVerification.E2E.RAM (FsG FsPubG SessPrimArgs SlotG advCls advDflt advWire advWire2
  coinCls coinDflt coinWire2 fsQ runAdv runAdv2 runCoin2 sessionRAMTimeMax)
open MainSecurity (BitCodec Fits GameWireCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMSnapshot RAMWidthOK RAMWordWindow TwoStageRAMTransducer TwoStageWireSpec capDec capQ
  evalRAMPhase runRAMHandleLoop runRAMStage1Loop stepFuel unifBridge)
open ReductionDsl (CostedReduction FSAEADTag GameCodec Iface OTCCATag Ops Sig
  TwoStageCostedReduction Ty atomicSig fsaeadHeaderIface fsaeadPubTargetIface runFuel
  slotOtccaTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (lpubOfV_lpubV salt32OfV_salt32V)

namespace Computational.Proofs.WordRAM.Session.FsCongrInst

open Compile.CompileSim (AllGameQueries)
open Compile.Interface (ValFitsW)
open Compile.MacroWord.Nav (fits_mono)
open Compile.ReSampDist (CoinUnif)
open Form1.AdvTransfer (capChalS run_simulateQ_capQ)
open Form1.QueryCapTransfer (capChal simulateQ_capQ)
open Native.DesComb (layEnc_prod)
open Native.Layout (layEnc)
open Native.PqLay (aEnc)
open Native.SessAnsBridge (adm_noTbl fsaeadHeaderCod_adm fsaeadPubCod_adm sLay_fsRecvSt_layEnc
  sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc
  sLay_wireSaltCt_layEnc slotOtccaCod_adm)
open Native.SessLay (sLay sLay_layEnc)
open Native.SessQuerySer (length_lt_layEncList mem_layEnc_le_layEncList)
open Session.Fig8WireBij (fsHdrAnsBack fsHdrOfQ fsHdrToQ)
open Session.FsCodeDefs (fsPubAnsCap fsSlotAnsCap fsWF_pub fsWF_slot)
open Session.FsWireSurj (fsaeadPubWireBij slotOtccaWireBij)
open Session.LinkSlices (ImplWFitOn NatLeavesLt advEqW_of_allGameQueries fsAnsCap sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sharedWF_fs sharedWF_fs_dflt)
open Session.MapsCongr (AdvEqW ImplWFit PrgEq advCoin)
open Session.OuterDFCongrW (DslRedWFit dsl_congrW)
open CryptoVerification.LibsignalSession (evalTwoStage1)

/-! ## 1. Fallback lemmas & structural `ValFitsW` / `WF` constructors -/

section WFFoundations

/-- Fallback `OracleRangeCodec.dflt t` (`none`) satisfies `fsWF_slot` for every `t`. -/
theorem fsWF_slot_dflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w : ℕ)
    (t : (SlotG Pt ℓ).Domain) :
    fsWF_slot Pt ℓ w t (OracleRangeCodec.dflt (G := SlotG Pt ℓ) t) := by
  refine ⟨fun g x h => by subst h; cases g <;> exact trivial, ?_⟩
  rcases t with ⟨_, _⟩ | ⟨_, _⟩ <;> (
    dsimp only [slotOtccaWireBij, OracleRangeCodec.dflt, OracleRangeCodec.codec, fsSlotAnsCap]
    change 1 ≤ _; omega)

/-- `default` (`none`) on `SlotG Pt ℓ` coincides with `OracleRangeCodec.dflt t`. -/
theorem fsWF_slot_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w : ℕ)
    (t : (SlotG Pt ℓ).Domain) : fsWF_slot Pt ℓ w t default := by
  rw [show (default : (SlotG Pt ℓ).Range t) = OracleRangeCodec.dflt (G := SlotG Pt ℓ) t by
    rcases t with _ | _ <;> rfl]
  exact fsWF_slot_dflt ℓ w t

/-- Fallback `OracleRangeCodec.dflt t` (`none`) satisfies `fsWF_pub` for every `t`. -/
theorem fsWF_pub_dflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w q : ℕ)
    (t : (FsPubG Pt ℓ).Domain) :
    fsWF_pub Pt ℓ w q t (OracleRangeCodec.dflt (G := FsPubG Pt ℓ) t) := by
  refine ⟨fun g x h => by subst h; cases g <;> exact trivial, ?_,
    fun g x h => by subst h; cases g <;> exact trivial⟩
  rcases t with (((((⟨_, _⟩ | ⟨_, _, _⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> (
    dsimp only [fsaeadPubWireBij, OracleRangeCodec.dflt, OracleRangeCodec.codec, fsPubAnsCap]
    change 1 ≤ _; omega)

/-- `default` (`none`) on `FsPubG Pt ℓ` coincides with `OracleRangeCodec.dflt t`. -/
theorem fsWF_pub_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w q : ℕ)
    (t : (FsPubG Pt ℓ).Domain) : fsWF_pub Pt ℓ w q t default := by
  rw [show (default : (FsPubG Pt ℓ).Range t) = OracleRangeCodec.dflt (G := FsPubG Pt ℓ) t by
    rcases t with (((((_ | _) | _) | _) | _) | _) <;> rfl]
  exact fsWF_pub_dflt ℓ w q t

/-- `default` (`none`) on `FsG Pt ℓ` coincides with `OracleRangeCodec.dflt t`. -/
theorem sharedWF_fs_default {Pt : Type} [BitCodec Pt] [SampleableType Pt] (ℓ w n q : ℕ)
    (t : (FsG Pt ℓ).Domain) : sharedWF_fs Pt ℓ w n q t default := by
  rw [show (default : (FsG Pt ℓ).Range t) = OracleRangeCodec.dflt (G := FsG Pt ℓ) t by
    rcases t with (((((_ | _) | _) | _) | _) | _) <;> rfl]
  exact sharedWF_fs_dflt ℓ w n q t

/-- Monotonicity of `NatLeavesLt` in the bound `B`. -/
theorem natLeavesLt_mono {S : Sig} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ (t : Ty S) (v : t.denote), NatLeavesLt B₁ t v → NatLeavesLt B₂ t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hv => Nat.lt_of_lt_of_le hv hB
  | .opt _, none, _ => trivial
  | .opt t, some a, hv => natLeavesLt_mono hB t a hv
  | .prod t u, v, hv => ⟨natLeavesLt_mono hB t v.1 hv.1, natLeavesLt_mono hB u v.2 hv.2⟩
  | .sum t _, .inl a, hv => natLeavesLt_mono hB t a hv
  | .sum _ u, .inr b, hv => natLeavesLt_mono hB u b hv
  | .list t, _, hv => fun a ha => natLeavesLt_mono hB t a (hv a ha)
  | .tbl t, _, hv => fun k => natLeavesLt_mono hB t _ (hv k)

/-- Structural `ValFitsW` criterion on table-free `atomicSig ℓ Pt` types. -/
theorem valFitsW_of_sLay_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      NatLeavesLt (2 ^ w) t v → Fits w (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v).length →
      ValFitsW w (aEnc ℓ Pt) t v
  | .base _, _, _, _, hf => by simpa only [sLay, layEnc, ValFitsW] using hf
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, hNat, _ => hNat
  | .opt _, _, none, _, _ => trivial
  | .opt t, h, some a, hNat, hf =>
      valFitsW_of_sLay_fits t h a hNat (fits_mono hf (by simp [sLay, layEnc]))
  | .prod t u, h, v, hNat, hf =>
      ⟨valFitsW_of_sLay_fits t h.1 v.1 hNat.1 (fits_mono hf (by simp [sLay, layEnc])),
       valFitsW_of_sLay_fits u h.2 v.2 hNat.2 (fits_mono hf (by simp [sLay, layEnc]))⟩
  | .sum t _, h, .inl a, hNat, hf =>
      valFitsW_of_sLay_fits t h.1 a hNat (fits_mono hf (by simp [sLay, layEnc]))
  | .sum _ u, h, .inr b, hNat, hf =>
      valFitsW_of_sLay_fits u h.2 b hNat (fits_mono hf (by simp [sLay, layEnc]))
  | .list t, h, l, hNat, hf =>
      ⟨fits_mono hf (Nat.le_of_lt (by
          simpa only [sLay, layEnc] using
            length_lt_layEncList (enc := aEnc ℓ Pt) (sLay ℓ Pt t h) l)),
       fun x hx => valFitsW_of_sLay_fits t h x (hNat x hx) (fits_mono hf (by
          simpa only [sLay, layEnc] using
            mem_layEnc_le_layEncList (enc := aEnc ℓ Pt) (sLay ℓ Pt t h) l x hx))⟩
  | .tbl _, h, _, _, _ => nomatch h

section AnsBackLayEnc
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

private theorem sLay_opt_lctV_layEnc (h : (ReductionDsl.lctT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (y : Option (ℕ × LibsignalCiphertextWithSalt32)) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt ReductionDsl.lctT) h) (y.map ReductionDsl.lctV) =
      BitCodec.encode y := by
  rw [sLay_opt_map_layEnc (msgT := ReductionDsl.lctT) h ReductionDsl.lctOfV (sLay_lct_layEnc h)]
  rcases y with _ | ⟨_, ⟨_, _⟩, _⟩; rfl
  simp only [Option.map_some, ReductionDsl.lctOfV, ReductionDsl.lctV, ReductionDsl.wireSaltCtOfV,
    ReductionDsl.wireSaltCtV, salt32OfV_salt32V]

private theorem sLay_opt_fsSendStV_layEnc (h : (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (y : Option (RatchetSenderState (BitVec 256))) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt ReductionDsl.fsSendStT) h) (y.map ReductionDsl.fsSendStV) =
      BitCodec.encode y := by
  rw [sLay_opt_map_layEnc (msgT := ReductionDsl.fsSendStT) h ReductionDsl.fsSendStOfV
    (sLay_fsSendSt_layEnc h)]
  rcases y with _ | ⟨_, _⟩ <;> rfl

private theorem sLay_opt_fsSendRecvStV_layEnc
    (h : (Ty.prod (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.fsRecvStT).NoTbl)
    (y : Option (RatchetSenderState (BitVec 256) × RatchetReceiverState (BitVec 256) (BitVec 256))) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)) h)
      (y.map fun p => (ReductionDsl.fsSendStV p.1, ReductionDsl.fsRecvStV p.2)) =
      BitCodec.encode y := by
  rw [sLay_opt_map_layEnc (msgT := .prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT) h
    (fun p => (ReductionDsl.fsSendStOfV p.1, ReductionDsl.fsRecvStOfV p.2)) (fun ⟨ss, rs⟩ => by
      rw [sLay_layEnc]
      change ((ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).bitCodec h.1).encode ss ++
          ((ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).bitCodec h.2).encode rs = _
      rw [← sLay_layEnc _ h.1, ← sLay_layEnc _ h.2, sLay_fsSendSt_layEnc, sLay_fsRecvSt_layEnc]; rfl)]
  rcases y with _ | ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ <;> rfl

private theorem slotOtcca_ansBack_layEnc [Inhabited Pt] (g : OTCCATag)
    (h : ((slotOtccaTargetIface ℓ Pt).cod g).NoTbl)
    (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote)
    (y : (SlotG Pt ℓ).Range ((slotOtccaWireBij ℓ Pt).toQ g x)) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g) h)
      ((slotOtccaWireBij ℓ Pt).ansBack g x y) =
    (OracleRangeCodec.codec (G := SlotG Pt ℓ) ((slotOtccaWireBij ℓ Pt).toQ g x)).encode y := by
  cases g
  · dsimp only [slotOtccaTargetIface, slotOtccaWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.wireSaltCtT (ℓ := ℓ) (Pt := Pt)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.wireSaltCtT) h ReductionDsl.wireSaltCtOfV
      (sLay_wireSaltCt_layEnc h)]
    rcases y with _ | ⟨⟨_, _⟩, _⟩; rfl
    simp only [Option.map_some, ReductionDsl.wireSaltCtOfV, ReductionDsl.wireSaltCtV,
      salt32OfV_salt32V]; rfl
  · dsimp only [slotOtccaTargetIface, slotOtccaWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).opt.NoTbl at h
    rw [sLay_layEnc]; rcases y with _ | _ <;> rfl

private theorem fsaeadPub_ansBack_layEnc [Inhabited Pt] (g : FSAEADTag)
    (h : ((fsaeadPubTargetIface ℓ Pt).cod g).NoTbl)
    (x : ((fsaeadPubTargetIface ℓ Pt).dom g).denote)
    (y : (FsPubG Pt ℓ).Range ((fsaeadPubWireBij ℓ Pt).toQ g x)) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g) h)
      ((fsaeadPubWireBij ℓ Pt).ansBack g x y) =
    (OracleRangeCodec.codec (G := FsPubG Pt ℓ) ((fsaeadPubWireBij ℓ Pt).toQ g x)).encode y := by
  cases g with
  | tr | ch => exact sLay_opt_lctV_layEnc h y
  | cs => exact sLay_opt_fsSendStV_layEnc h y
  | cr => exact sLay_opt_fsSendRecvStV_layEnc h y
  | dl | ij =>
    dsimp only [fsaeadPubTargetIface, fsaeadPubWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.fsRrT (ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt))).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.fsRrT ReductionDsl.PlainT) h
      (ReductionDsl.fsRrDec id)
      (sLay_fsRr_layEnc (msgT := ReductionDsl.PlainT) h id (sLay_layEnc ReductionDsl.PlainT _))]
    rcases y with _ | (_ | ⟨_, _ | _⟩) <;> rfl

private theorem fsHdr_ansBack_layEnc [SampleableType Pt] (g : FSAEADTag)
    (h : ((fsaeadHeaderIface ℓ Pt).cod g).NoTbl)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g).denote)
    (y : (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g x)) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g) h) (fsHdrAnsBack ℓ Pt g x y) =
    (OracleRangeCodec.codec (G := FsG Pt ℓ) (fsHdrToQ ℓ Pt g x)).encode y := by
  cases g with
  | tr | ch => exact sLay_opt_lctV_layEnc h y
  | cs => exact sLay_opt_fsSendStV_layEnc h y
  | cr => exact sLay_opt_fsSendRecvStV_layEnc h y
  | dl | ij =>
    dsimp only [fsaeadHeaderIface, fsHdrToQ, fsHdrAnsBack, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.fsRrT
      (Ty.prod (ReductionDsl.lpubT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.PlainT)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.fsRrT (.prod ReductionDsl.lpubT ReductionDsl.PlainT))
      h (ReductionDsl.fsRrDec fun pm => (ReductionDsl.lpubOfV pm.1, pm.2))
      (sLay_fsRr_layEnc (msgT := .prod ReductionDsl.lpubT ReductionDsl.PlainT) h
        (fun pm => (ReductionDsl.lpubOfV pm.1, pm.2)) fun ⟨pv, m⟩ => by
          change layEnc (aEnc ℓ Pt)
              ((sLay ℓ Pt ReductionDsl.lpubT h.2.2.1).prod (sLay ℓ Pt ReductionDsl.PlainT h.2.2.2))
              (pv, m) = _
          rw [layEnc_prod, sLay_lpub_layEnc h.2.2.1 pv, sLay_layEnc ReductionDsl.PlainT _ m]; rfl)]
    rcases y with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩)
    · rfl
    · rfl
    · rfl
    · simp only [Option.map_some, ReductionDsl.fsRrDec, ReductionDsl.fsRrEnc, lpubOfV_lpubV]; rfl

end AnsBackLayEnc

/-- `fsSlotAnsCap ℓ tag < 2 ^ w` under `64 ≤ w` and `ℓ < 10 ^ 6`. -/
theorem fsSlotAnsCap_lt_two_pow_w {ℓ w : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (tag : OTCCATag) : fsSlotAnsCap ℓ tag < 2 ^ w := by
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  cases tag <;> (dsimp only [fsSlotAnsCap]; omega)

/-- `fsPubAnsCap ℓ q tag < 2 ^ w` under `64 ≤ w`, `ℓ < 10 ^ 6`, and `2 * (q + 1) + 25002 < 2 ^ 32`. -/
theorem fsPubAnsCap_lt_two_pow_w {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (tag : FSAEADTag) :
    fsPubAnsCap ℓ q tag < 2 ^ w := by
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have : fsQ q < 2 ^ 32 := by unfold fsQ; omega
  cases tag <;> (dsimp only [fsPubAnsCap]; omega)

/-- `fsAnsCap ℓ q n tag < 2 ^ w`. -/
theorem fsAnsCap_lt_two_pow_w {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (tag : FSAEADTag) :
    fsAnsCap ℓ q n tag < 2 ^ w := by
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have : fsQ q < 2 ^ 32 := by unfold fsQ; omega
  have hSlot' : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by have := hWin.1; omega))
      (sessQueryMaxSlot_fits_headroom48 hWin hℓ hW)
  cases tag <;> (dsimp only [fsAnsCap, sessQueryMaxSlot] at hSlot' ⊢; omega)

/-- Establish `fsWF_slot Pt ℓ w t y` directly from its encoded bit-length bound. -/
theorem fsWF_slot_of_len {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (t : (SlotG Pt ℓ).Domain) (y : (SlotG Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := SlotG Pt ℓ) t).encode y).length ≤
      fsSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).ofQ t).1) :
    fsWF_slot Pt ℓ w t y := by
  refine ⟨fun g x h => ?_, hlen⟩; subst h
  refine valFitsW_of_sLay_fits _ (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g)) _
    (by cases g <;> (rcases y with _ | _ <;> trivial)) ?_
  rw [slotOtcca_ansBack_layEnc]
  exact Nat.lt_of_le_of_lt hlen (fsSlotAnsCap_lt_two_pow_w hw64 hℓ _)

/-- Establish `fsWF_pub Pt ℓ w q t y` from its encoded bit-length bound and `NatLeavesLt (2 ^ 58)`. -/
theorem fsWF_pub_of_len_nat {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w q : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (t : (FsPubG Pt ℓ).Domain) (y : (FsPubG Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) t).encode y).length ≤
      fsPubAnsCap ℓ q ((fsaeadPubWireBij ℓ Pt).ofQ t).1)
    (hnat : ∀ g x (h : t = (fsaeadPubWireBij ℓ Pt).toQ g x),
      NatLeavesLt (2 ^ 58) ((fsaeadPubTargetIface ℓ Pt).cod g)
        ((fsaeadPubWireBij ℓ Pt).ansBack g x (h ▸ y))) :
    fsWF_pub Pt ℓ w q t y := by
  refine ⟨fun g x h => ?_, hlen, hnat⟩; have hnat' := hnat g x h; subst h
  refine valFitsW_of_sLay_fits _ (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g)) _
    (natLeavesLt_mono (Nat.pow_le_pow_right (by decide) (by omega)) _ _ hnat') ?_
  rw [fsaeadPub_ansBack_layEnc]
  exact Nat.lt_of_le_of_lt hlen (fsPubAnsCap_lt_two_pow_w hw64 hℓ hq32 _)

/-- Establish `sharedWF_fs Pt ℓ w n q t y` from its encoded bit-length bound and `NatLeavesLt (2 ^ 58)`. -/
theorem sharedWF_fs_of_len_nat {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain) (y : (FsG Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode y).length ≤
      fsAnsCap ℓ q n (fsHdrOfQ ℓ Pt t).1)
    (hnat : ∀ g x (h : t = fsHdrToQ ℓ Pt g x),
      NatLeavesLt (2 ^ 58) ((fsaeadHeaderIface ℓ Pt).cod g) (fsHdrAnsBack ℓ Pt g x (h ▸ y))) :
    sharedWF_fs Pt ℓ w n q t y := by
  refine ⟨fun g x h => ?_, hlen, hnat⟩; have hnat' := hnat g x h; subst h
  refine valFitsW_of_sLay_fits _ (adm_noTbl _ (fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) g)) _
    (natLeavesLt_mono (Nat.pow_le_pow_right (by decide) (by have := hWin.1; omega)) _ _ hnat') ?_
  rw [fsHdr_ansBack_layEnc]
  exact Nat.lt_of_le_of_lt hlen (fsAnsCap_lt_two_pow_w hWin hℓ hq32 hW _)

end WFFoundations

/-! ## 2. Generic Abstract Two-Stage Machine (`S2Mach`) & Pure-DSL Loop Congruence -/

section GenericS2Mach

private theorem uniformFin_bind_const {β : Type} (u : Nat) (y : β) :
    (($[0..u] : ProbComp (Fin (u + 1))) >>= fun _ => (pure y : ProbComp β)) =ᵈ
      (pure y : ProbComp β) := by
  let : MeasurableSpace β := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_const _ _)

private theorem evalDistEq_bind_of_support {α β : Type} (oa : ProbComp α)
    {f g : α → ProbComp β} (h : ∀ a ∈ support oa, f a =ᵈ g a) : (oa >>= f) =ᵈ (oa >>= g) := by
  let : MeasurableSpace β := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support oa f g fun a ha => (h a ha).evalDist_eq)

/-- Unified state for all 1-stage/2-stage DSL and Word-RAM loop congruences. -/
private inductive S2State (Out σR σ : Type) : Type
  | halted (out : Out) (s : σ)
  | stage1 (fuel : ℕ) (sR : σR) (s : σ)
  | stage2 (fuel : ℕ) (sR : σR) (s : σ)

/-- Abstract 2-stage state machine parameterized over coin, stage-1/2 transitions, and post-actions. -/
private structure S2Mach {κ : Type} (G : OracleSpec κ) (aOut Out σR σ : Type) where
  dflt : aOut
  qR : ℕ
  coin : ∀ u, σ → ProbComp (Fin (u + 1) × σ)
  done1 : aOut → σR → σ → ProbComp (Out × σ)
  fin : aOut → σR → σ → ProbComp (Out × σ)
  stepPre : ∀ t : G.Domain, σR → σ → ProbComp ((G.Range t × σR ⊕ G.Range t × σR) × σ)
  stepPost : ∀ t : G.Domain, σR → σ → ProbComp ((G.Range t × σR) × σ)

section S2MachOps
variable {κ : Type} {G : OracleSpec κ} {aOut Out σR σ : Type}

private def S2Mach.finishPost (M : S2Mach G aOut Out σR σ) :
    aOut × S2State Out σR σ → ProbComp (Out × σ)
  | (_, .halted o s) => pure (o, s)
  | (b, .stage1 _ sR s) => M.done1 b sR s
  | (b, .stage2 _ sR s) => M.fin b sR s

variable [∀ t, Inhabited (G.Range t)]

private def S2Mach.loopImpl (M : S2Mach G aOut Out σR σ) :
    QueryImpl (unifSpec + G) (StateT (S2State Out σR σ) ProbComp)
  | .inl u => fun
      | .halted o s => (fun v => (v, .halted o s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))
      | .stage1 fuel sR s => (fun p => (p.1, .stage1 fuel sR p.2)) <$> M.coin u s
      | .stage2 fuel sR s => (fun p => (p.1, .stage2 fuel sR p.2)) <$> M.coin u s
  | .inr t => fun
      | .halted o s => pure (default, .halted o s)
      | .stage1 0 sR s => (fun p => (default, .halted p.1 p.2)) <$> M.done1 M.dflt sR s
      | .stage1 (fuel' + 1) sR s => (fun p => match p.1 with
          | .inl (r, sR') => (r, .stage1 fuel' sR' p.2)
          | .inr (r, sR₂) => (r, .stage2 M.qR sR₂ p.2)) <$> M.stepPre t sR s
      | .stage2 0 sR s => (fun p => (default, .halted p.1 p.2)) <$> M.fin M.dflt sR s
      | .stage2 (fuel' + 1) sR s => (fun p => (p.1.1, .stage2 fuel' p.1.2 p.2)) <$> M.stepPost t sR s

private theorem S2Mach.coinUnif_loopImpl (M : S2Mach G aOut Out σR σ)
    (hc : ∀ u s, M.coin u s =ᵈ ((fun v => (v, s)) <$> ($[0..u] : ProbComp (Fin (u + 1))))) :
    CoinUnif (advCoin G) M.loopImpl := by
  intro n st
  rw [show advCoin G n = liftM ((unifSpec + G).query (.inl n)) from rfl, simulateQ_spec_query]
  rcases st with ⟨o, s⟩ | ⟨fuel, sR, s⟩ | ⟨fuel, sR, s⟩
  · exact EvalDistEq.rfl
  · simpa [S2Mach.loopImpl, StateT.run, Functor.map_map] using
      (hc n s).map (fun p => (p.1, S2State.stage1 fuel sR p.2))
  · simpa [S2Mach.loopImpl, StateT.run, Functor.map_map] using
      (hc n s).map (fun p => (p.1, S2State.stage2 fuel sR p.2))

private theorem S2Mach.loopImpl_halted (M : S2Mach G aOut Out σR σ)
    (oa : OracleComp (unifSpec + G) aOut) (o : Out) (s : σ) :
    ((simulateQ M.loopImpl oa).run (.halted o s) >>= M.finishPost) =ᵈ
      (pure (o, s) : ProbComp (Out × σ)) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp [S2Mach.finishPost]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
    rcases q with u | t
    · dsimp only [S2Mach.loopImpl, StateT.run]; rw [bind_map_left]
      exact (EvalDistEq.rfl.bind fun v => ih v).trans (uniformFin_bind_const u _)
    · dsimp only [S2Mach.loopImpl, StateT.run]; rw [pure_bind]; exact ih default

private theorem S2Mach.loopImpl_stage2 (M : S2Mach G aOut Out σR σ)
    (run2 : OracleComp (unifSpec + G) aOut → ℕ → σR → σ → ProbComp (Out × σ))
    (hPure : ∀ b fuel sR s, run2 (pure b) fuel sR s = M.fin b sR s)
    (hCoin : ∀ u k fuel sR s, run2 (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel sR s =
        (M.coin u s >>= fun p => run2 (k p.1) fuel sR p.2))
    (hZero : ∀ t k sR s, run2 (liftM ((unifSpec + G).query (.inr t)) >>= k) 0 sR s = M.fin M.dflt sR s)
    (hSucc : ∀ t k fuel' sR s, run2 (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1) sR s =
        (M.stepPost t sR s >>= fun p => run2 (k p.1.1) fuel' p.1.2 p.2))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : ℕ) (sR : σR) (s : σ) :
    ((simulateQ M.loopImpl oa).run (.stage2 fuel sR s) >>= M.finishPost) =ᵈ run2 oa fuel sR s := by
  induction oa using OracleComp.inductionOn generalizing fuel sR s with
  | pure b => simp [hPure, S2Mach.finishPost]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
    rcases q with u | t
    · rw [hCoin]; dsimp only [S2Mach.loopImpl, StateT.run]; rw [bind_map_left]
      exact EvalDistEq.rfl.bind fun p => ih p.1 fuel sR p.2
    · cases fuel with
      | zero =>
        rw [hZero]; dsimp only [S2Mach.loopImpl, StateT.run]; rw [bind_map_left]
        simpa [StateT.run] using (EvalDistEq.rfl.bind fun (p : Out × σ) => M.loopImpl_halted (k default) p.1 p.2)
      | succ fuel' =>
        rw [hSucc]; dsimp only [S2Mach.loopImpl, StateT.run]; rw [bind_map_left]
        exact EvalDistEq.rfl.bind fun p => ih p.1.1 fuel' p.1.2 p.2

private theorem S2Mach.loopImpl_stage1 (M : S2Mach G aOut Out σR σ)
    (run1 run2 : OracleComp (unifSpec + G) aOut → ℕ → σR → σ → ProbComp (Out × σ))
    (hStage2 : ∀ oa fuel sR s,
      ((simulateQ M.loopImpl oa).run (.stage2 fuel sR s) >>= M.finishPost) =ᵈ run2 oa fuel sR s)
    (hPure : ∀ b fuel sR s, run1 (pure b) fuel sR s = M.done1 b sR s)
    (hCoin : ∀ u k fuel sR s, run1 (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel sR s =
        (M.coin u s >>= fun p => run1 (k p.1) fuel sR p.2))
    (hZero : ∀ t k sR s, run1 (liftM ((unifSpec + G).query (.inr t)) >>= k) 0 sR s = M.done1 M.dflt sR s)
    (hSucc : ∀ t k fuel' sR s, run1 (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1) sR s =
        (M.stepPre t sR s >>= fun p => match p.1 with
          | .inl (r, sR') => run1 (k r) fuel' sR' p.2
          | .inr (r, sR₂) => run2 (k r) M.qR sR₂ p.2))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : ℕ) (sR : σR) (s : σ) :
    ((simulateQ M.loopImpl oa).run (.stage1 fuel sR s) >>= M.finishPost) =ᵈ run1 oa fuel sR s := by
  induction oa using OracleComp.inductionOn generalizing fuel sR s with
  | pure b => simp [hPure, S2Mach.finishPost]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
    rcases q with u | t
    · rw [hCoin]; dsimp only [S2Mach.loopImpl, StateT.run]; rw [bind_map_left]
      exact EvalDistEq.rfl.bind fun p => ih p.1 fuel sR p.2
    · cases fuel with
      | zero =>
        rw [hZero]; dsimp only [S2Mach.loopImpl, StateT.run]; rw [bind_map_left]
        simpa [StateT.run] using (EvalDistEq.rfl.bind fun (p : Out × σ) => M.loopImpl_halted (k default) p.1 p.2)
      | succ fuel' =>
        rw [hSucc]; dsimp only [S2Mach.loopImpl, StateT.run]; rw [bind_map_left]
        refine EvalDistEq.rfl.bind fun ⟨res, s'⟩ => ?_
        rcases res with ⟨r, sR'⟩ | ⟨r, sR₂⟩
        · exact ih r fuel' sR' s'
        · exact hStage2 (k r) M.qR sR₂ s'

end S2MachOps

private theorem S2Mach.congr_at {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {Out σR σ : Type} (M : S2Mach G Bool Out σR σ)
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop}
    (LInv1 LInv2 : ℕ → σR → σ → Prop)
    (hc : ∀ u s, M.coin u s =ᵈ ((fun v => (v, s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))))
    (hCoin1 : ∀ fuel sR s u p, LInv1 fuel sR s → p ∈ support (M.coin u s) → LInv1 fuel sR p.2)
    (hCoin2 : ∀ fuel sR s u p, LInv2 fuel sR s → p ∈ support (M.coin u s) → LInv2 fuel sR p.2)
    (hPre : ∀ fuel', fuel' < M.qR → ∀ t, Q_in t → ∀ sR s, LInv1 (fuel' + 1) sR s →
      ∀ p ∈ support (M.stepPre t sR s), match p.1 with
        | .inl (r, sR') => WF_in t r ∧ LInv1 fuel' sR' p.2
        | .inr (r, sR₂) => WF_in t r ∧ LInv2 M.qR sR₂ p.2)
    (hPost : ∀ fuel', fuel' < M.qR → ∀ t, Q_in t → ∀ sR s, LInv2 (fuel' + 1) sR s →
      ∀ p ∈ support (M.stepPost t sR s), WF_in t p.1.1 ∧ LInv2 fuel' p.1.2 p.2)
    (hdflt : ∀ t, WF_in t default) (useStage2 : Bool) {sR₀ : σR} {s₀ : σ}
    (hInit : if useStage2 then LInv2 M.qR sR₀ s₀ else LInv1 M.qR sR₀ s₀)
    {run0 : OracleComp (unifSpec + G) Bool → ProbComp (Out × σ)}
    (hRun : ∀ Z, ((simulateQ M.loopImpl Z).run
      (if useStage2 then .stage2 M.qR sR₀ s₀ else .stage1 M.qR sR₀ s₀) >>= M.finishPost) =ᵈ run0 Z)
    {X X' : OracleComp (unifSpec + G) Bool} (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    run0 X =ᵈ run0 X' := by
  let SInv : S2State Out σR σ → Prop
    | .halted _ _ | .stage1 0 _ _ | .stage2 0 _ _ => True
    | .stage1 (fuel' + 1) sR s => fuel' < M.qR ∧ LInv1 (fuel' + 1) sR s
    | .stage2 (fuel' + 1) sR s => fuel' < M.qR ∧ LInv2 (fuel' + 1) sR s
  have hS1 : ∀ f ≤ M.qR, ∀ sR s, LInv1 f sR s → SInv (.stage1 f sR s) := fun f hf sR s hL => by
    cases f with | zero => trivial | succ f' => exact ⟨by omega, hL⟩
  have hS2 : ∀ f ≤ M.qR, ∀ sR s, LInv2 f sR s → SInv (.stage2 f sR s) := fun f hf sR s hL => by
    cases f with | zero => trivial | succ f' => exact ⟨by omega, hL⟩
  have hLoopFit : ImplWFitOn Q_in WF_in M.loopImpl SInv := by
    refine ⟨fun u st hst q hq => ?_, fun t ht st hst q hq => ?_⟩
    · rcases st with ⟨_, _⟩ | ⟨_ | fuel', sR, s⟩ | ⟨_ | fuel', sR, s⟩ <;> (
        dsimp only [S2Mach.loopImpl, StateT.run] at hq; rw [support_map, Set.mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq)
      · exact trivial
      · exact trivial
      · exact ⟨hst.1, hCoin1 (fuel' + 1) sR s u p hst.2 hp⟩
      · exact trivial
      · exact ⟨hst.1, hCoin2 (fuel' + 1) sR s u p hst.2 hp⟩
    · rcases st with ⟨o, s⟩ | ⟨_ | fuel', sR, s⟩ | ⟨_ | fuel', sR, s⟩
      · simp [S2Mach.loopImpl, StateT.run] at hq; subst hq; exact ⟨hdflt t, trivial⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq; rw [support_map, Set.mem_image] at hq
        obtain ⟨_, -, rfl⟩ := hq; exact ⟨hdflt t, trivial⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq; rw [support_map, Set.mem_image] at hq
        obtain ⟨⟨⟨r, sR'⟩ | ⟨r, sR₂⟩, s'⟩, hp, rfl⟩ := hq <;> have hp' := hPre fuel' hst.1 t ht sR s hst.2 _ hp
        · exact ⟨hp'.1, hS1 fuel' (by omega) sR' s' hp'.2⟩
        · exact ⟨hp'.1, hS2 M.qR le_rfl sR₂ s' hp'.2⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq; rw [support_map, Set.mem_image] at hq
        obtain ⟨_, -, rfl⟩ := hq; exact ⟨hdflt t, trivial⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq; rw [support_map, Set.mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq; obtain ⟨hwf, hinv2⟩ := hPost fuel' hst.1 t ht sR s hst.2 p hp
        exact ⟨hwf, hS2 fuel' (by omega) p.1.2 p.2 hinv2⟩
  have hDist := advEqW_of_allGameQueries (fun _ => default) hdflt hGX' hXX' M.loopImpl SInv
    (M.coinUnif_loopImpl hc) hLoopFit
    (if useStage2 then .stage2 M.qR sR₀ s₀ else .stage1 M.qR sR₀ s₀)
    (by cases useStage2 <;> [exact hS1 M.qR le_rfl sR₀ s₀ hInit; exact hS2 M.qR le_rfl sR₀ s₀ hInit])
  exact (hRun X).symm.trans ((EvalDistEq.bind hDist fun z => EvalDistEq.refl (M.finishPost z)).trans (hRun X'))

end GenericS2Mach

section DslLoopCongr

/-- **1-stage pure-DSL `AdvEqW` congruence** from `DslRedWFit`. -/
theorem costedRed_advEqW_of_stepWF {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WF_out : ∀ t : W.Domain, W.Range t → Prop} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ}
    {R_d : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hFitR : DslRedWFit WF_out WF_in Q_in qF R_d)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hqX' : IsQueryBoundP X' (fun q => q.isRight = true) qF)
    (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    AdvEqW WF_out (R_d.eval (fun _ => X) ()) (R_d.eval (fun _ => X') ()) :=
  dsl_congrW hIU hFitR hqX' hGX' hXX'

section DslS2Core
variable {S : Sig} {O : Ops S} {ιT κ : Type} {T : OracleSpec ιT} {G : OracleSpec κ}
  {I : Iface S T} {Cd : GameCodec S G}

private def dslS2PostRun {rIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn .unit aOut .unit .unit out) (dflt : aOut.denote)
    (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (sR : R.σ.denote) :
    OracleComp T out.denote := do
  let (b, sR₂) ← runFuel R.handlePost dflt oa fuel sR
  R.finish.eval (.cons sR₂ (.cons b (.cons () .nil)))

private def dslS2Stage12Run {rIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn .unit aOut .unit .unit out) (dflt : aOut.denote)
    (qR : ℕ) (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (sR : R.σ.denote) :
    OracleComp T out.denote := do
  let m ← R.run1 dflt oa fuel sR
  let _ ← match m with | .done b s' => R.chDone.eval (.cons s' (.cons b .nil)) | .paused _ c _ _ _ => pure c
  R.eval2 m () qR dflt

private theorem evalTwoStage1_eq_init_bind_stage12 {rIn : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool)
    (qR : ℕ) (x_in : rIn.denote) (Z : OracleComp (unifSpec + G) Bool) :
    evalTwoStage1 R qR false (fun _ => Z) x_in =
      (R.init.eval (.cons x_in .nil) >>= fun p₀ => dslS2Stage12Run R false qR Z qR p₀.2) := by
  unfold evalTwoStage1 TwoStageCostedReduction.eval1 dslS2Stage12Run; simp only [bind_assoc]
  refine bind_congr fun ⟨_, _⟩ => bind_congr fun m => ?_
  rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> simp

private structure DslEvRun {ιT : Type} (T : OracleSpec ιT) (σ : Type) where
  ev : {α : Type} → OracleComp T α → σ → ProbComp (α × σ)
  ev_pure : ∀ {α : Type} (a : α) (s : σ), ev (pure a) s = pure (a, s)
  ev_bind : ∀ {α β : Type} (oa : OracleComp T α) (k : α → OracleComp T β) (s : σ),
    ev (oa >>= k) s = (ev oa s >>= fun p => ev (k p.1) p.2)

private theorem dslS2_congr_core [∀ t, Inhabited (G.Range t)] {rIn : Ty S} {σ : Type}
    (E : DslEvRun T σ) {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop}
    {qR : ℕ} {x_in : rIn.denote} {s₀ : σ}
    {R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool}
    (LInv1 LInv2 : ℕ → R_d.σ.denote → σ → Prop)
    (hc : ∀ u s, E.ev (I.fwdU u) s =ᵈ ((fun v => (v, s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))))
    (hCoin1 : ∀ fuel sR s u p, LInv1 fuel sR s → p ∈ support (E.ev (I.fwdU u) s) → LInv1 fuel sR p.2)
    (hCoin2 : ∀ fuel sR s u p, LInv2 fuel sR s → p ∈ support (E.ev (I.fwdU u) s) → LInv2 fuel sR p.2)
    (hInit : ∀ p ∈ support (E.ev (R_d.init.eval (.cons x_in .nil)) s₀), LInv1 qR p.1.2 p.2)
    (hPre : ∀ fuel' < qR, ∀ t, Q_in t → ∀ sR s, LInv1 (fuel' + 1) sR s →
      ∀ p ∈ support (E.ev (R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil))) s),
        match p.1 with
        | .inl (ans, sR') => WF_in t (Cd.rdec t ans) ∧ LInv1 fuel' sR' p.2
        | .inr (_, pv, sR₁) =>
            ∀ r ∈ support (E.ev (R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil)))) p.2),
              WF_in t (Cd.rdec t r.1.1) ∧ LInv2 qR r.1.2 r.2)
    (hPost : ∀ fuel' < qR, ∀ t, Q_in t → ∀ sR s, LInv2 (fuel' + 1) sR s →
      ∀ p ∈ support (E.ev (R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil))) s),
        WF_in t (Cd.rdec t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)
    (hdflt : ∀ t, WF_in t default) {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    E.ev (evalTwoStage1 R_d qR false (fun _ => X) x_in) s₀ =ᵈ
      E.ev (evalTwoStage1 R_d qR false (fun _ => X') x_in) s₀ := by
  rw [evalTwoStage1_eq_init_bind_stage12 R_d qR x_in X,
      evalTwoStage1_eq_init_bind_stage12 R_d qR x_in X', E.ev_bind, E.ev_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, sR₀⟩, s₁⟩ hp₀ => ?_
  let M : S2Mach G Bool Bool R_d.σ.denote σ :=
    { dflt := false, qR := qR, coin := fun u s => E.ev (I.fwdU u) s
      done1 := fun b sR s => E.ev (R_d.chDone.eval (.cons sR (.cons b .nil))) s >>= fun p =>
        E.ev (R_d.finish.eval (.cons sR (.cons b (.cons () .nil)))) p.2
      fin := fun b sR s => E.ev (R_d.finish.eval (.cons sR (.cons b (.cons () .nil)))) s
      stepPre := fun t sR s => E.ev (R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil))) s >>= fun ⟨res, s'⟩ =>
        match res with
        | .inl (ans, sR') => pure (.inl (Cd.rdec t ans, sR'), s')
        | .inr (_, pv, sR₁) => (fun r => (.inr (Cd.rdec t r.1.1, r.1.2), r.2)) <$>
            E.ev (R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil)))) s'
      stepPost := fun t sR s => (fun p => ((Cd.rdec t p.1.1, p.1.2), p.2)) <$>
        E.ev (R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil))) s }
  let run2 := fun oa fuel sR s => E.ev (dslS2PostRun R_d false oa fuel sR) s
  let run1 := fun oa fuel sR s => E.ev (dslS2Stage12Run R_d false qR oa fuel sR) s
  have hStage2 := M.loopImpl_stage2 run2
    (fun b _ sR s => by simp [run2, dslS2PostRun, runFuel, M])
    (fun u k fuel sR s => by dsimp only [run2, dslS2PostRun]; rw [runFuel, construct_query_bind, bind_assoc, E.ev_bind]; rfl)
    (fun t k sR s => by dsimp only [run2, dslS2PostRun]; rw [runFuel, construct_query_bind]; simp [M])
    (fun t k fuel' sR s => by dsimp only [run2, dslS2PostRun, M]; rw [runFuel, construct_query_bind]; dsimp only; rw [bind_assoc, E.ev_bind, bind_map_left]; rfl)
  refine M.congr_at LInv1 LInv2 hc hCoin1 hCoin2 (fun fuel' hlt t ht sR s hL p hp => by
      dsimp only [M] at hp; rw [mem_support_bind_iff] at hp; obtain ⟨⟨res, s'⟩, hres, hp⟩ := hp
      have hres' := hPre fuel' hlt t ht sR s hL (res, s') hres
      rcases res with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hres'
      · rw [support_map, Set.mem_image] at hp; obtain ⟨r, hr, rfl⟩ := hp; exact hres' r hr)
    (fun fuel' hlt t ht sR s hL p hp => by
      dsimp only [M] at hp; rw [support_map, Set.mem_image] at hp; obtain ⟨q, hq, rfl⟩ := hp
      exact hPost fuel' hlt t ht sR s hL q hq)
    hdflt false (hInit _ hp₀) (fun Z => M.loopImpl_stage1 run1 run2 hStage2
      (fun b _ sR s => by dsimp only [run1, dslS2Stage12Run, TwoStageCostedReduction.run1, TwoStageCostedReduction.eval2, M]; simp only [construct_pure, pure_bind, E.ev_bind, runFuel])
      (fun u k fuel sR s => by dsimp only [run1, dslS2Stage12Run]; rw [TwoStageCostedReduction.run1, construct_query_bind, bind_assoc, E.ev_bind]; rfl)
      (fun t k sR s => by dsimp only [run1, dslS2Stage12Run]; rw [TwoStageCostedReduction.run1, construct_query_bind]; simp only [pure_bind, TwoStageCostedReduction.eval2, E.ev_bind, runFuel, M])
      (fun t k fuel' sR s => by
        dsimp only [run1, dslS2Stage12Run, M]; rw [TwoStageCostedReduction.run1, construct_query_bind]
        dsimp only; rw [bind_assoc, E.ev_bind, bind_assoc]
        refine bind_congr fun ⟨res, s'⟩ => ?_
        rcases res with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
        · rw [pure_bind]; rfl
        · simp only [bind_map_left, pure_bind, TwoStageCostedReduction.eval2, dslS2PostRun, run2, E.ev_bind])
      Z qR sR₀ s₁) hGX' hXX'

end DslS2Core

/-- **2-stage pure-DSL step-WF bundle** for `evalTwoStage1 R_d qR false (fun _ => X) x_in` over an
assumption target `unifSpec + W`. -/
structure Dsl2StepWF {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G} {rIn : Ty S}
    (WF_out : ∀ t : W.Domain, W.Range t → Prop) (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (qR : ℕ) (x_in : rIn.denote)
    (R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool) : Prop where
  default_fit : ∀ t : G.Domain, WF_in t default
  step_fit :
    ∀ {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      ImplWFit WF_out impl Inv →
      ∃ (SInv1 SInv2 : ℕ → R_d.σ.denote → Prop),
        (∀ s₀, Inv s₀ →
          ∀ p ∈ support ((simulateQ impl (R_d.init.eval (.cons x_in .nil))).run s₀),
            SInv1 qR p.1.2 ∧ Inv p.2) ∧
        (∀ b sR s, Inv s →
          ∀ p ∈ support ((simulateQ impl (R_d.chDone.eval (.cons sR (.cons b .nil)))).run s),
            Inv p.2) ∧
        (∀ b sR s, Inv s →
          ∀ p ∈ support
              ((simulateQ impl (R_d.finish.eval (.cons sR (.cons b (.cons () .nil))))).run s),
            Inv p.2) ∧
        (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR s, SInv1 (fuel' + 1) sR → Inv s →
          ∀ p ∈ support
              ((simulateQ impl (R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil)))).run s),
            Inv p.2 ∧
            match p.1 with
            | .inl (ans, sR') => WF_in t (Cd.rdec t ans) ∧ SInv1 fuel' sR'
            | .inr (_, pv, sR₁) =>
                ∀ r ∈ support
                    ((simulateQ impl
                      (R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil))))).run p.2),
                  WF_in t (Cd.rdec t r.1.1) ∧ SInv2 qR r.1.2 ∧ Inv r.2) ∧
        (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR s, SInv2 (fuel' + 1) sR → Inv s →
          ∀ p ∈ support
              ((simulateQ impl (R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil)))).run s),
            WF_in t (Cd.rdec t p.1.1) ∧ SInv2 fuel' p.1.2 ∧ Inv p.2)

/-- **2-stage pure-DSL `AdvEqW` congruence** for `evalTwoStage1 R_d qR false`. -/
theorem twoStageRed_advEqW_of_stepWF {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G} {rIn : Ty S}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WF_out : ∀ t : W.Domain, W.Range t → Prop} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qR : ℕ} {x_in : rIn.denote}
    {R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool}
    (hStep : Dsl2StepWF WF_out WF_in Q_in qR x_in R_d)
    {X X' : OracleComp (unifSpec + G) Bool} (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    AdvEqW WF_out (evalTwoStage1 R_d qR false (fun _ => X) x_in)
      (evalTwoStage1 R_d qR false (fun _ => X') x_in) := by
  intro σ impl Inv hc hFit s₀ hs₀
  obtain ⟨SInv1, SInv2, hInit, _, _, hPre, hPost⟩ := hStep.step_fit hFit
  let E : DslEvRun (unifSpec + W) σ :=
    { ev := fun oa s => (simulateQ impl oa).run s, ev_pure := fun _ _ => by simp
      ev_bind := fun _ _ _ => by rw [simulateQ_bind, StateT.run_bind] }
  have hCoin : ∀ {L : ℕ → R_d.σ.denote → Prop} fuel sR s u p,
      L fuel sR ∧ Inv s → p ∈ support (E.ev (I.fwdU u) s) → L fuel sR ∧ Inv p.2 :=
    fun _ _ s u p hL hp =>
      ⟨hL.1, hFit.coin_inv u s hL.2 p (by dsimp only [E] at hp; rw [hIU u, simulateQ_spec_query] at hp; exact hp)⟩
  exact dslS2_congr_core E (fun fuel sR s => SInv1 fuel sR ∧ Inv s) (fun fuel sR s => SInv2 fuel sR ∧ Inv s)
    (fun u s => by dsimp only [E]; rw [hIU u]; exact hc u s) hCoin hCoin (fun p hp => hInit s₀ hs₀ p hp)
    (fun fuel' hlt t ht sR s hL p hp => by
      have h' := hPre fuel' hlt t ht sR s hL.1 hL.2 p hp
      rcases p with ⟨⟨_, _⟩ | ⟨_, _, _⟩, _⟩
      · exact ⟨h'.2.1, h'.2.2, h'.1⟩
      · exact fun r hr => let ⟨a, b, c⟩ := h'.2 r hr; ⟨a, b, c⟩)
    (fun fuel' hlt t ht sR s hL p hp => let ⟨a, b, c⟩ := hPost fuel' hlt t ht sR s hL.1 hL.2 p hp; ⟨a, b, c⟩)
    hStep.default_fit hGX' hXX'

/-- **2-stage pure-DSL coin-only step-WF bundle** for `evalTwoStage1 R_d qR false` over `unifSpec`. -/
structure Dsl2CoinStepWF {S : Sig} {O : Ops S} {κ : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] {I : Iface S unifSpec} {Cd : GameCodec S G} {rIn : Ty S}
    (WF_in : ∀ t : G.Domain, G.Range t → Prop) (Q_in : G.Domain → Prop) (qR : ℕ) (x_in : rIn.denote)
    (R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool) : Prop where
  default_fit : ∀ t : G.Domain, WF_in t default
  step_fit :
    ∃ (SInv1 SInv2 : ℕ → R_d.σ.denote → Prop),
      (∀ p ∈ support (R_d.init.eval (.cons x_in .nil)), SInv1 qR p.2) ∧
      (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR, SInv1 (fuel' + 1) sR →
        ∀ res ∈ support (R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil))),
          match res with
          | .inl (ans, sR') => WF_in t (Cd.rdec t ans) ∧ SInv1 fuel' sR'
          | .inr (_, pv, sR₁) =>
              ∀ r ∈ support (R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil)))),
                WF_in t (Cd.rdec t r.1) ∧ SInv2 qR r.2) ∧
      (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR, SInv2 (fuel' + 1) sR →
        ∀ r ∈ support (R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil))),
          WF_in t (Cd.rdec t r.1) ∧ SInv2 fuel' r.2)

/-- **2-stage pure-DSL `PrgEq` congruence** for coin-target reductions (`prgRedZero`, `prgRedAuth`). -/
theorem twoStageRed_prgEq_of_stepWF {S : Sig} {O : Ops S} {κ : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] {I : Iface S unifSpec} {Cd : GameCodec S G} {rIn : Ty S}
    (hIU : ∀ u, I.fwdU u = (liftM (unifSpec.query u) : ProbComp (unifSpec.Range u)))
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {qR : ℕ}
    {R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool}
    (hStep : ∀ x_in : rIn.denote, Dsl2CoinStepWF WF_in Q_in qR x_in R_d)
    {X X' : OracleComp (unifSpec + G) Bool} (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    PrgEq (fun x_in => evalTwoStage1 R_d qR false (fun _ => X) x_in)
      (fun x_in => evalTwoStage1 R_d qR false (fun _ => X') x_in) := by
  intro x_in; obtain ⟨SInv1, SInv2, hInit, hPre, hPost⟩ := (hStep x_in).step_fit
  let E : DslEvRun unifSpec Unit :=
    { ev := fun oa _ => (fun a => (a, ())) <$> oa, ev_pure := fun _ _ => by simp
      ev_bind := fun _ _ _ => by simp [map_bind, bind_map_left] }
  have hEq := dslS2_congr_core (s₀ := ()) E (fun fuel sR _ => SInv1 fuel sR) (fun fuel sR _ => SInv2 fuel sR)
    (fun u _ => by dsimp only [E]; rw [hIU u, ProbComp.uniformFin_def])
    (fun _ _ _ _ _ hL _ => hL) (fun _ _ _ _ _ hL _ => hL)
    (fun p hp => by rw [support_map, Set.mem_image] at hp; obtain ⟨a, ha, rfl⟩ := hp; exact hInit a ha)
    (fun fuel' hlt t ht sR _ hL p hp => by
      rw [support_map, Set.mem_image] at hp; obtain ⟨res, hres, rfl⟩ := hp
      have h' := hPre fuel' hlt t ht sR hL res hres
      rcases res with ⟨_, _⟩ | ⟨_, _, _⟩; exact h'
      exact fun r hr => by rw [support_map, Set.mem_image] at hr; obtain ⟨q, hq, rfl⟩ := hr; exact h' q hq)
    (fun fuel' hlt t ht sR _ hL p hp => by
      rw [support_map, Set.mem_image] at hp; obtain ⟨q, hq, rfl⟩ := hp; exact hPost fuel' hlt t ht sR hL q hq)
    (hStep x_in).default_fit hGX' hXX'
  simpa [E, Functor.map_map] using hEq.map Prod.fst

end DslLoopCongr

/-! ## 3. Generic RAM `FsCongrW` Bridge -/

section RamCongrBridge

section RamS2Core
variable {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
  {In₁ Ch In₂ aIn aOut Out : Type}
  [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
  (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)

private def ramS2PostRun (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn aOut Out) (x₂ : In₂)
    (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + W_chal) Out := do
  let (b, snap₂) ← runRAMHandleLoop (W_chal := W_chal) wd M R.handlePostP
    (stepFuel wd R.tPost R.tPostK wt.game) wt.game wt.cAOut oa fuel snap
  let (outBits, _) ← evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap₂
    (wt.cAOut.encode b ++ wt.cIn₂.encode x₂)
  pure (wt.cOut.decodeOut outBits)

private def ramS2Stage12Run (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn aOut Out)
    (x₂ : In₂) (qFuel₂ : Nat) (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat)
    (snap : RAMSnapshot R.r) : OracleComp (unifSpec + W_chal) Out := do
  let r ← runRAMStage1Loop (W_chal₁ := W_chal) wd M R.handlePreP
    (stepFuel wd R.tPre R.tPreK wt.game) R.chDoneP R.tCD wt.game wt.cCh wt.cAOut oa fuel snap
  R.eval2Kernel wd M wt r.2 x₂ qFuel₂

private theorem ram2_eval12_eq (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn aOut Out)
    (x₁ : In₁) (x₂ : In₂) (qF : Nat) (Z : OracleComp (unifSpec + G) aOut) :
    (R.eval1Kernel wd M wt (fun _ => Z) x₁ qF >>= fun r => R.eval2Kernel wd M wt r.2 x₂ qF) =
      (evalRAMPhase (spec := W_chal) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (wt.cIn₁.encode x₁) >>=
        fun p₀ => ramS2Stage12Run R wd M wt x₂ qF Z qF p₀.2) := by
  unfold TwoStageRAMTransducer.eval1Kernel ramS2Stage12Run; rw [bind_assoc]

private theorem ramS2_congr_kernel [∀ t, Inhabited (G.Range t)]
    (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn Bool Bool) (x₂ : In₂) (qF : Nat)
    {σ : Type} (chal : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop}
    (LInv1 LInv2 : ℕ → RAMSnapshot R.r → σ → Prop)
    (hc : CoinUnif (advCoin W_chal) chal)
    (hCoin1 : ∀ fuel snap s u p, LInv1 fuel snap s →
      p ∈ support ((simulateQ chal (advCoin W_chal u)).run s) → LInv1 fuel snap p.2)
    (hCoin2 : ∀ fuel snap s u p, LInv2 fuel snap s →
      p ∈ support ((simulateQ chal (advCoin W_chal u)).run s) → LInv2 fuel snap p.2)
    (hPre : ∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap s, LInv1 (fuel' + 1) snap s →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK wt.game t) snap (wt.game.encQ t))).run s),
        match p.1.1 with
        | true :: _ =>
            ∀ r ∈ support ((simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.resumeP R.tRes
                p.1.2 (wt.cIn₂.encode x₂))).run p.2), WF_in t (wt.game.decR t r.1.1) ∧ LInv2 qF r.1.2 r.2
        | false :: respBits => WF_in t (wt.game.decR t respBits) ∧ LInv1 fuel' p.1.2 p.2
        | [] => WF_in t (wt.game.decR t []) ∧ LInv1 fuel' p.1.2 p.2)
    (hPost : ∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap s, LInv2 (fuel' + 1) snap s →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePostP
          (stepFuel wd R.tPost R.tPostK wt.game t) snap (wt.game.encQ t))).run s),
        WF_in t (wt.game.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)
    (hdflt : ∀ t, WF_in t default) {snap₀ : RAMSnapshot R.r} {s₀ : σ} (hInit : LInv1 qF snap₀ s₀)
    {X X' : OracleComp (unifSpec + G) Bool} (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    (simulateQ chal (ramS2Stage12Run R wd M wt x₂ qF X qF snap₀)).run s₀ =ᵈ
      (simulateQ chal (ramS2Stage12Run R wd M wt x₂ qF X' qF snap₀)).run s₀ := by
  let S : S2Mach G Bool Bool (RAMSnapshot R.r) σ :=
    { dflt := wt.cAOut.defaultVal, qR := qF
      coin := fun u s => (simulateQ chal (advCoin W_chal u)).run s
      done1 := fun b snap s =>
        (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.chDoneP R.tCD snap (wt.cAOut.encode b))).run s >>= fun p =>
          (fun q => (wt.cOut.decodeOut q.1.1, q.2)) <$>
            (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin p.1.2
              (wt.cAOut.encode b ++ wt.cIn₂.encode x₂))).run p.2
      fin := fun b snap s => (fun q => (wt.cOut.decodeOut q.1.1, q.2)) <$>
        (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap
          (wt.cAOut.encode b ++ wt.cIn₂.encode x₂))).run s
      stepPre := fun t snap s =>
        (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK wt.game t) snap (wt.game.encQ t))).run s >>= fun p =>
        match p.1.1 with
        | true :: _ => (fun r => (.inr (wt.game.decR t r.1.1, r.1.2), r.2)) <$>
            (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.resumeP R.tRes p.1.2
              (wt.cIn₂.encode x₂))).run p.2
        | false :: respBits => pure (.inl (wt.game.decR t respBits, p.1.2), p.2)
        | [] => pure (.inl (wt.game.decR t [], p.1.2), p.2)
      stepPost := fun t snap s => (fun p => ((wt.game.decR t p.1.1, p.1.2), p.2)) <$>
        (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePostP
          (stepFuel wd R.tPost R.tPostK wt.game t) snap (wt.game.encQ t))).run s }
  let run2 := fun oa fuel snap s => (simulateQ chal (ramS2PostRun R wd M wt x₂ oa fuel snap)).run s
  let run1 := fun oa fuel snap s => (simulateQ chal (ramS2Stage12Run R wd M wt x₂ qF oa fuel snap)).run s
  have hStage2 := S.loopImpl_stage2 run2
    (fun b _ snap s => by simp [run2, ramS2PostRun, runRAMHandleLoop, S, map_eq_bind_pure_comp])
    (fun u k fuel snap s => by dsimp only [run2, ramS2PostRun, S]; rw [runRAMHandleLoop, construct_query_bind, bind_assoc, simulateQ_bind, StateT.run_bind]; rfl)
    (fun t k snap s => by dsimp only [run2, ramS2PostRun, S]; rw [runRAMHandleLoop, construct_query_bind]; simp [map_eq_bind_pure_comp])
    (fun t k fuel' snap s => by dsimp only [run2, ramS2PostRun, S]; rw [runRAMHandleLoop, construct_query_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_map_left]; rfl)
  exact S.congr_at LInv1 LInv2 hc hCoin1 hCoin2
    (fun fuel' hlt t ht snap s hL q hq => by
      dsimp only [S] at hq; rw [mem_support_bind_iff] at hq; obtain ⟨p, hp, hq⟩ := hq
      have hp' := hPre fuel' hlt t ht snap s hL p hp
      rcases hbits : p.1.1 with _ | ⟨_ | _, tl⟩ <;> rw [hbits] at hp' hq
      · rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hp'
      · rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hp'
      · rw [support_map, Set.mem_image] at hq; obtain ⟨r, hr, rfl⟩ := hq; exact hp' r hr)
    (fun fuel' hlt t ht snap s hL q hq => by
      dsimp only [S] at hq; rw [support_map, Set.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
      exact hPost fuel' hlt t ht snap s hL p hp)
    hdflt false hInit (fun Z => S.loopImpl_stage1 run1 run2 hStage2
      (fun b _ snap s => by simp [run1, ramS2Stage12Run, runRAMStage1Loop, TwoStageRAMTransducer.eval2Kernel, S, map_eq_bind_pure_comp])
      (fun u k fuel snap s => by dsimp only [run1, ramS2Stage12Run, S]; rw [runRAMStage1Loop, construct_query_bind, bind_assoc, simulateQ_bind, StateT.run_bind]; rfl)
      (fun t k snap s => by dsimp only [run1, ramS2Stage12Run, S]; rw [runRAMStage1Loop, construct_query_bind]; simp [TwoStageRAMTransducer.eval2Kernel, map_eq_bind_pure_comp])
      (fun t k fuel' snap s => by
        dsimp only [run1, ramS2Stage12Run, S]
        rw [runRAMStage1Loop, construct_query_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc]
        refine bind_congr fun ⟨⟨bits, snap'⟩, s'⟩ => ?_
        rcases bits with _ | ⟨_ | _, tl⟩
        · rw [pure_bind]; rfl
        · rw [pure_bind]; rfl
        · simp only [bind_map_left, TwoStageRAMTransducer.eval2Kernel, ramS2PostRun, run2, pure_bind, simulateQ_bind, StateT.run_bind])
      Z qF snap₀ s₀) hGX' hXX'

end RamS2Core

variable {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem run_capChalS_advCoin {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    [∀ t, Inhabited (W t)] {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (u : ℕ) (b : Fin 2 → ℕ) (s : σ) :
    (simulateQ (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (advCoin (sessPrimSpec ℓ Pt + W) u)).run (b, s) =
      (fun r => (r.1, (b, r.2))) <$> (simulateQ impl (advCoin W u)).run s := by
  rw [QueryImpl.simulateQ_compose]
  have : simulateQ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl (advCoin (sessPrimSpec ℓ Pt + W) u) =
      liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) := by
    simp [advCoin, unifBridge, MainSecurity.TargetWireBridge.toQueryImpl]
  rw [this, simulateQ_spec_query]
  have hnb : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ b j = 0 := by
    rintro ⟨j, hj, _⟩; fin_cases j <;> simp [advCls] at hj
  have hdec : capDec (advCls ℓ Pt ιW) (.inl u) b = b := by funext j; fin_cases j <;> rfl
  dsimp only [capChalS, StateT.run]
  simp only [hnb, ↓reduceIte, hdec, QueryImpl.apply_compose]; rfl

private theorem run_capChal_advCoin (P : SessPrimArgs ℓ Pt) (u : ℕ) (b : Fin 1 → ℕ) :
    (simulateQ (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl)
      (advCoin (sessPrimSpec ℓ Pt) u)).run b =
      (fun v => (v, b)) <$> ($[0..u] : ProbComp (Fin (u + 1))) := by
  rw [QueryImpl.simulateQ_compose]
  have : simulateQ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl (advCoin (sessPrimSpec ℓ Pt) u) =
      liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl u)) := by
    simp [advCoin, unifBridge, MainSecurity.TargetWireBridge.toQueryImpl]
  rw [this, simulateQ_spec_query]
  have hnb : ¬ ∃ j : Fin 1, coinCls ℓ Pt j (.inl u) = true ∧ b j = 0 := by
    rintro ⟨j, hj, _⟩; fin_cases j; simp [coinCls] at hj
  have hdec : capDec (coinCls ℓ Pt) (.inl u) b = b := by funext j; fin_cases j; rfl
  dsimp only [capChal, StateT.run]
  simp only [hnb, ↓reduceIte, hdec]; rw [ProbComp.uniformFin_def]; rfl

private theorem coinUnif_capChalS_adv {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    [∀ t, Inhabited (W t)] {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)}
    (hc : CoinUnif (advCoin W) impl) :
    CoinUnif (advCoin (sessPrimSpec ℓ Pt + W))
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl) := fun n ⟨b, s⟩ => by
  rw [run_capChalS_advCoin]; simpa [Functor.map_map] using (hc n s).map (fun p => (p.1, (b, p.2)))

private theorem coinUnif_capChal_coin (P : SessPrimArgs ℓ Pt) :
    CoinUnif (advCoin (sessPrimSpec ℓ Pt))
      (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl) :=
  fun n b => by rw [run_capChal_advCoin]

variable [BitCodec Pt]

local macro "ram2StepWF" spec:term:max chal:term:max wt:term:max w:term:max qF:term:max
    Q_in:term:max WF_in:term:max g:term:max R_ram:term:max LInv1:term:max LInv2:term:max : term => `(
  (∀ fuel', fuel' < $qF → ∀ t, $Q_in t → ∀ snap bs, $LInv1 (fuel' + 1) snap bs →
    ∀ p ∈ support ((simulateQ $chal
        (evalRAMPhase (spec := $spec) $w RAMMacros.none ($R_ram).handlePreP
          (stepFuel $w ($R_ram).tPre ($R_ram).tPreK $g t) snap (($g).encQ t))).run bs),
      match p.1.1 with
      | true :: _ =>
          ∀ r ∈ support ((simulateQ $chal
              (evalRAMPhase (spec := $spec) $w RAMMacros.none ($R_ram).resumeP
                ($R_ram).tRes p.1.2 (($wt).cIn₂.encode ()))).run p.2),
            $WF_in t (($g).decR t r.1.1) ∧ $LInv2 $qF r.1.2 r.2
      | false :: respBits => $WF_in t (($g).decR t respBits) ∧ $LInv1 fuel' p.1.2 p.2
      | [] => $WF_in t (($g).decR t []) ∧ $LInv1 fuel' p.1.2 p.2) ∧
  (∀ fuel', fuel' < $qF → ∀ t, $Q_in t → ∀ snap bs, $LInv2 (fuel' + 1) snap bs →
    ∀ p ∈ support ((simulateQ $chal
        (evalRAMPhase (spec := $spec) $w RAMMacros.none ($R_ram).handlePostP
          (stepFuel $w ($R_ram).tPost ($R_ram).tPostK $g t) snap (($g).encQ t))).run bs),
      $WF_in t (($g).decR t p.1.1) ∧ $LInv2 fuel' p.1.2 p.2))

section RamAdvDefs
variable {ιG ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
  [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  (WFit : ∀ t : W.Domain, W.Range t → Prop) {G : OracleSpec ιG}
  (WF_in : ∀ t : G.Domain, G.Range t → Prop)

/-- **Self-contained 1-stage RAM step-WF predicate (`RamAdv1CongrOK`)** for `runAdv`. -/
@[expose] def RamAdv1CongrOK (Q_in : G.Domain → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : OracleRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let wt := advWire ℓ Pt W g () ()
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ LInv : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop,
      (∀ fuel snap b s u q, LInv fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
              (RAMSnapshot.empty R_ram.r) (wt.cIn.encode ()))).run (![qOut, cc], s₀)),
          LInv qF p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.handleP
              (stepFuel w R_ram.tStep R_ram.tStepK g t) snap (g.encQ t))).run bs),
          WF_in t (g.decR t p.1.1) ∧ LInv fuel' p.1.2 p.2)

/-- **Self-contained 2-stage assumption-target RAM step-WF predicate (`RamAdv2CongrOK`)** for `runAdv2`. -/
@[expose] def RamAdv2CongrOK (Q_in : G.Domain → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let wt := advWire2 ℓ Pt W g () ()
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ (LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop),
      (∀ fuel snap b s u q, LInv1 fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv1 fuel snap (b, q.2)) ∧
      (∀ fuel snap b s u q, LInv2 fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv2 fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
              (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode ()))).run (![qOut, cc], s₀)),
          LInv1 qF p.1.2 p.2) ∧
      ram2StepWF (sessPrimSpec ℓ Pt + W) chal wt w qF Q_in WF_in g R_ram LInv1 LInv2

/-- Class-relativized wrapper around `RamAdv1CongrOK`. -/
@[expose] def RamAdv1CongrAt (K_in : OracleComp (unifSpec + G) Bool → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : OracleRAMTransducer) : Prop :=
  ∃ Q_in : G.Domain → Prop, (∀ X, K_in X → AllGameQueries Q_in X) ∧
    RamAdv1CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram

/-- Class-relativized wrapper around `RamAdv2CongrOK`. -/
@[expose] def RamAdv2CongrAt (K_in : OracleComp (unifSpec + G) Bool → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  ∃ Q_in : G.Domain → Prop, (∀ X, K_in X → AllGameQueries Q_in X) ∧
    RamAdv2CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram

end RamAdvDefs

section RamAdvThms
variable {ιG ιW : Type} {P : SessPrimArgs ℓ Pt} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {WFit : ∀ t : W.Domain, W.Range t → Prop} {G : OracleSpec ιG} [∀ t, Inhabited (G.Range t)]
  {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {g : GameWireCodec G}
  {w qF qOut cc : ℕ}

/-- **`RamAdv1CongrOK` implies `AdvEqW` congruence of `runAdv`.** -/
theorem ramAdv1CongrOK_advEqW {R_ram : OracleRAMTransducer}
    (hOK : RamAdv1CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram)
    (hdflt : ∀ t, WF_in t default)
    {X X' : OracleComp (unifSpec + G) Bool} (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    AdvEqW WFit (runAdv P W g () () w qF qOut cc R_ram (fun _ => X) ())
      (runAdv P W g () () w qF qOut cc R_ram (fun _ => X') ()) := by
  intro σ impl Inv hc hFit s₀ hs₀
  obtain ⟨LInv, hCoin, hInit, hStep⟩ := hOK impl Inv hc hFit
  let wt := advWire ℓ Pt W g () ()
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
  have hUnfold : ∀ Z : OracleComp (unifSpec + G) Bool,
      (simulateQ impl (runAdv P W g () () w qF qOut cc R_ram (fun _ => Z) ())).run s₀ =
        (fun p => (p.1, p.2.2)) <$>
          (simulateQ chal (R_ram.evalKernel w RAMMacros.none wt (fun _ => Z) () qF)).run (![qOut, cc], s₀) :=
    fun Z => by
      unfold runAdv OracleRAMTransducer.eval
      rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ, ← QueryImpl.simulateQ_compose]; rfl
  rw [hUnfold X, hUnfold X']
  refine EvalDistEq.map ?_ (fun (p : Bool × (Fin 2 → ℕ) × σ) => (p.1, p.2.2))
  unfold OracleRAMTransducer.evalKernel; simp only [simulateQ_bind, StateT.run_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, snap₀⟩, bs₀⟩ hp₀ => ?_
  let tStepFn := stepFuel w R_ram.tStep R_ram.tStepK wt.game
  let M : S2Mach G Bool (Bool × RAMSnapshot R_ram.r) (RAMSnapshot R_ram.r) ((Fin 2 → ℕ) × σ) :=
    { dflt := wt.cAOut.defaultVal, qR := qF
      coin := fun u bs => (simulateQ chal (advCoin (sessPrimSpec ℓ Pt + W) u)).run bs
      done1 := fun b snap bs => pure ((b, snap), bs)
      fin := fun b snap bs => pure ((b, snap), bs)
      stepPre := fun t snap bs => (fun p => (.inl (wt.game.decR t p.1.1, p.1.2), p.2)) <$>
        (simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.handleP
          (tStepFn t) snap (wt.game.encQ t))).run bs
      stepPost := fun t snap bs => (fun p => ((wt.game.decR t p.1.1, p.1.2), p.2)) <$>
        (simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.handleP
          (tStepFn t) snap (wt.game.encQ t))).run bs }
  let run2 := fun oa fuel snap bs =>
    (simulateQ chal (runRAMHandleLoop (W_chal := sessPrimSpec ℓ Pt + W) w RAMMacros.none
      R_ram.handleP tStepFn wt.game wt.cAOut oa fuel snap)).run bs
  have hCoinL : ∀ fuel snap bs u p, LInv fuel snap bs → p ∈ support (M.coin u bs) → LInv fuel snap p.2 :=
    fun fuel snap ⟨b, s⟩ u p hL hp => by
      dsimp only [M] at hp; rw [run_capChalS_advCoin, support_map, Set.mem_image] at hp
      obtain ⟨r, hr, rfl⟩ := hp; exact hCoin fuel snap b s u r hL hr
  have hStepL : ∀ fuel' < qF, ∀ t, Q_in t → ∀ snap bs, LInv (fuel' + 1) snap bs →
      ∀ q ∈ support (M.stepPost t snap bs), WF_in t q.1.1 ∧ LInv fuel' q.1.2 q.2 :=
    fun fuel' hlt t ht snap bs hL q hq => by
      dsimp only [M] at hq; rw [support_map, Set.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq; exact hStep fuel' hlt t ht snap bs hL p hp
  exact EvalDistEq.bind (M.congr_at LInv LInv (coinUnif_capChalS_adv P W hc) hCoinL hCoinL
    (fun fuel' hlt t ht snap bs hL q hq => by
      dsimp only [M] at hq; rw [support_map, Set.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq; exact hStep fuel' hlt t ht snap bs hL p hp)
    hStepL hdflt true (hInit s₀ hs₀ _ hp₀) (fun Z => M.loopImpl_stage2 run2
      (fun b _ snap bs => by simp [run2, runRAMHandleLoop, M])
      (fun u k fuel snap bs => by dsimp only [run2, M]; rw [runRAMHandleLoop, construct_query_bind, simulateQ_bind, StateT.run_bind]; rfl)
      (fun t k snap bs => by dsimp only [run2, M]; rw [runRAMHandleLoop, construct_query_bind]; simp)
      (fun t k fuel' snap bs => by dsimp only [run2, M]; rw [runRAMHandleLoop, construct_query_bind, simulateQ_bind, StateT.run_bind, bind_map_left]; rfl)
      Z qF snap₀ bs₀) hGX' hXX') fun _ => EvalDistEq.rfl

/-- **`RamAdv2CongrOK` implies `AdvEqW` congruence of `runAdv2`.** -/
theorem ramAdv2CongrOK_advEqW {R_ram : TwoStageRAMTransducer}
    (hOK : RamAdv2CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram)
    (hdflt : ∀ t, WF_in t default)
    {X X' : OracleComp (unifSpec + G) Bool} (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    AdvEqW WFit (runAdv2 P W g () () w qF qOut cc R_ram (fun _ => X) ())
      (runAdv2 P W g () () w qF qOut cc R_ram (fun _ => X') ()) := by
  intro σ impl Inv hc hFit s₀ hs₀
  obtain ⟨LInv1, LInv2, hCoin1, hCoin2, hInit, hPre, hPost⟩ := hOK impl Inv hc hFit
  let wt := advWire2 ℓ Pt W g () ()
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
  have hUnfold : ∀ Z : OracleComp (unifSpec + G) Bool,
      (simulateQ impl (runAdv2 P W g () () w qF qOut cc R_ram (fun _ => Z) ())).run s₀ =
        (fun p => (p.1, p.2.2)) <$> (simulateQ chal
          (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
              (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode ()) >>= fun p₀ =>
            ramS2Stage12Run R_ram w RAMMacros.none wt () qF Z qF p₀.2)).run (![qOut, cc], s₀) := fun Z => by
    unfold runAdv2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
    change (simulateQ impl (simulateQ (P.simAdv W) (capQ (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W)
      (simulateQ (unifBridge _).toQueryImpl (R_ram.eval1Kernel w RAMMacros.none wt (fun _ => Z) () qF) >>= fun r =>
        simulateQ (unifBridge _).toQueryImpl (R_ram.eval2Kernel w RAMMacros.none wt r.2 () qF))))).run s₀ = _
    rw [← simulateQ_bind, ram2_eval12_eq, ← QueryImpl.simulateQ_compose, run_simulateQ_capQ,
      ← QueryImpl.simulateQ_compose]
  rw [hUnfold X, hUnfold X']
  refine EvalDistEq.map ?_ (fun (p : Bool × (Fin 2 → ℕ) × σ) => (p.1, p.2.2))
  simp only [simulateQ_bind, StateT.run_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, snap₀⟩, bs₀⟩ hp₀ =>
    ramS2_congr_kernel R_ram w RAMMacros.none wt () qF chal LInv1 LInv2 (coinUnif_capChalS_adv P W hc)
      (fun fuel snap ⟨b, s⟩ u p hL hp => by
        rw [run_capChalS_advCoin, support_map, Set.mem_image] at hp; obtain ⟨r, hr, rfl⟩ := hp; exact hCoin1 fuel snap b s u r hL hr)
      (fun fuel snap ⟨b, s⟩ u p hL hp => by
        rw [run_capChalS_advCoin, support_map, Set.mem_image] at hp; obtain ⟨r, hr, rfl⟩ := hp; exact hCoin2 fuel snap b s u r hL hr)
      hPre hPost hdflt (hInit s₀ hs₀ _ hp₀) hGX' hXX'

end RamAdvThms

section RamCoinDefs
variable {ιG : Type} (P : SessPrimArgs ℓ Pt) {G : OracleSpec ιG}
  (WF_in : ∀ t : G.Domain, G.Range t → Prop)

/-- **Self-contained 2-stage coin-target RAM step-WF predicate (`RamCoin2CongrOK`)** for `runCoin2`. -/
@[expose] def RamCoin2CongrOK (Q_in : G.Domain → Prop) (g : GameWireCodec G)
    {In : Type} [BitCodec In] (x : In) (w qF cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  let wt := coinWire2 ℓ Pt g x ()
  let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
  ∃ (LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 1 → ℕ) → Prop),
    (∀ p ∈ support ((simulateQ chal
        (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.initP R_ram.tInit
          (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode x))).run ![cc]),
      LInv1 qF p.1.2 p.2) ∧
    ram2StepWF (sessPrimSpec ℓ Pt) chal wt w qF Q_in WF_in g R_ram LInv1 LInv2

/-- Class-relativized wrapper around `RamCoin2CongrOK`. -/
@[expose] def RamCoin2CongrAt (K_in : OracleComp (unifSpec + G) Bool → Prop) (g : GameWireCodec G)
    {In : Type} [BitCodec In] (w qF cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  ∃ Q_in : G.Domain → Prop, (∀ X, K_in X → AllGameQueries Q_in X) ∧
    ∀ x : In, RamCoin2CongrOK P WF_in Q_in g x w qF cc R_ram

end RamCoinDefs

/-- **`RamCoin2CongrOK` implies `PrgEq` congruence of `runCoin2`.** -/
theorem ramCoin2CongrOK_prgEq {ιG : Type} {P : SessPrimArgs ℓ Pt}
    {G : OracleSpec ιG} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {g : GameWireCodec G}
    {In : Type} [BitCodec In] {w qF cc : ℕ} {R_ram : TwoStageRAMTransducer}
    (hOK : ∀ x : In, RamCoin2CongrOK P WF_in Q_in g x w qF cc R_ram)
    (hdflt : ∀ t, WF_in t default)
    {X X' : OracleComp (unifSpec + G) Bool} (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    PrgEq (fun x : In => runCoin2 P g x () w qF cc R_ram (fun _ => X) x)
      (fun x : In => runCoin2 P g x () w qF cc R_ram (fun _ => X') x) := by
  intro x; obtain ⟨LInv1, LInv2, hInit, hPre, hPost⟩ := hOK x
  let wt := coinWire2 ℓ Pt g x ()
  let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
  have hUnfold : ∀ Z : OracleComp (unifSpec + G) Bool,
      runCoin2 P g x () w qF cc R_ram (fun _ => Z) x = Prod.fst <$> (simulateQ chal
        (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.initP R_ram.tInit
            (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode x) >>= fun p₀ =>
          ramS2Stage12Run R_ram w RAMMacros.none wt () qF Z qF p₀.2)).run ![cc] := fun Z => by
    unfold runCoin2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
    change simulateQ P.simCoin (capQ (coinCls ℓ Pt) ![cc] (coinDflt ℓ Pt)
      (simulateQ (unifBridge _).toQueryImpl (R_ram.eval1Kernel w RAMMacros.none wt (fun _ => Z) x qF) >>= fun r =>
        simulateQ (unifBridge _).toQueryImpl (R_ram.eval2Kernel w RAMMacros.none wt r.2 () qF))) = _
    rw [← simulateQ_bind, ram2_eval12_eq, simulateQ_capQ, StateT.run'_eq, ← QueryImpl.simulateQ_compose]
  dsimp only at hInit hPre hPost ⊢; rw [hUnfold X, hUnfold X']
  refine EvalDistEq.map ?_ (Prod.fst : Bool × (Fin 1 → ℕ) → Bool)
  simp only [simulateQ_bind, StateT.run_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, snap₀⟩, b₀⟩ hp₀ =>
    ramS2_congr_kernel R_ram w RAMMacros.none wt () qF chal LInv1 LInv2 (coinUnif_capChal_coin P)
      (fun _ _ _ u p hL hp => by rw [run_capChal_advCoin, support_map, Set.mem_image] at hp; obtain ⟨_, -, rfl⟩ := hp; exact hL)
      (fun _ _ _ u p hL hp => by rw [run_capChal_advCoin, support_map, Set.mem_image] at hp; obtain ⟨_, -, rfl⟩ := hp; exact hL)
      hPre hPost hdflt (hInit _ hp₀) hGX' hXX'

end RamCongrBridge

end Computational.Proofs.WordRAM.Session.FsCongrInst
