/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimBase  -- proof-setup: allow-public-import fsPubPadA/fsSlotPadA/fsSaltPadA/fsWirePadA/fsCoinPadA and RedGenOK theorems appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import FsSlice, RAMWordWindow, and sessionClassesAbs appear in public signatures
import Computational.Proofs.WordRAM.Native.SessLayPt

/-!
# Session-Width Specialization and `FsSlice` Residuals (`Session/FsSliceInst`, SC2)

**Not trusted.** Provides unconditional `Fits w` discharges for all 4 FS answer-cap families (§1),
session-width `RedGenOK1 35` specializations (§2), and `FsSimResidual`/`FsCongrResidual` (§3).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsPubG SaltPrfG SessPrimArgs SlotG WireG fsQ
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsCostedReds)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (FSAEADTag OTCCATag)
open SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)

namespace Computational.Proofs.WordRAM.Session.FsSliceInst

open Compile.CompileSim (RedGenOK1)
open Compile.MacroWord.Nav (fits_mono)
open Compile.ReSamp (reSampR)
open Native.PqLay (aEnc)
open Native.SessLayPt (ptBitsOf_spec)
open Session.DslMaps (dslMaps)
open Session.FsAssembly (fsLiftRest1)
open Session.FsCodeDefs (fsCompileCodeInst fsPrimAnsCap fsPubAnsCap fsSlotAnsCap fsWF_pub
  fsWF_slot fsWireAnsCap)
open Session.FsReSamp (FsCompileCodeR compileFsRAMRedsR fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR
  saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR
  wireOtccaTargetIfaceR)
open Session.FsSimBase (fsPubPadA fsSaltPadA fsSlotPadA fsWirePadA lSaltRed_gen lWireRed_gen
  padDomCodec padPairCodec pubRed_gen slotSaltRed_gen slotWireRed_gen)
open Session.FsSimW (FsInstSimRW)
open Session.LinkInst (pos_of_ramWordWindow)
open Session.LinkSlices (sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessionClassesAbs
  sharedWF_fs)
open Session.MapsCongr (FsCongrW WFits wireGameFit)

/-! ## 1. Unconditional `Fits w` discharges for all 4 FS answer-cap families -/

private theorem head_fits {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by have := hWin.1; omega))
    (sessQueryMaxSlot_fits_headroom48 hWin hℓ hW)

theorem fits_fsSlotAnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : OTCCATag) :
    Fits w (fsSlotAnsCap ℓ g₀) := by
  have hH := head_fits hWin hℓ hW
  cases g₀ <;> exact fits_mono hH (by dsimp only [fsSlotAnsCap]; omega)

theorem fits_fsPubAnsCap {ℓ w q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (g₀ : FSAEADTag) :
    Fits w (fsPubAnsCap ℓ q g₀) := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hWin.1
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  cases g₀ <;> exact lt_of_lt_of_le (by dsimp only [fsPubAnsCap]; omega) hpow

theorem fits_fsWireAnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : OTCCATag) :
    Fits w (fsWireAnsCap ℓ n g₀) := by
  have hH := head_fits hWin hℓ hW
  cases g₀ <;> exact fits_mono hH (by dsimp only [fsWireAnsCap]; omega)

theorem fits_fsPrimAnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (sOp : SessOp) :
    Fits w (fsPrimAnsCap ℓ n sOp) := by
  have hH := head_fits hWin hℓ hW
  rcases sOp with symOp | _ | _ | _ | _ | _ | _
  · cases symOp <;> exact fits_mono hH (by dsimp only [fsPrimAnsCap]; omega)
  all_goals exact fits_mono hH (by dsimp only [fsPrimAnsCap]; omega)

/-! ## 2. Session-width `RedGenOK1 35` across the 1-stage `fsCompileCodeInst` fields -/

local macro "padGen1" ℓ:term:max Pt:term:max C:term:max idA:term:max idB:term:max encT:term:max
    w:term:max n:term:max q:term:max hWin:term:max W:term:max iface:term:max surj:term:max
    padA:term:max ccF:term:max redF:term:max : term => `(
  let hw0 := pos_of_ramWordWindow $hWin
  let _ := padDomCodec $ℓ $Pt $C $encT $W ($iface $ℓ $Pt $w hw0) ($surj $ℓ $Pt $w hw0)
  let _ := padPairCodec $ℓ $Pt $C $encT $W ($iface $ℓ $Pt $w hw0) ($surj $ℓ $Pt $w hw0)
  RedGenOK1 35 $w RAMMacros.none (aEnc $ℓ $Pt) ($padA hw0)
    ($ccF (fsCompileCodeInst $ℓ $Pt $C $idA $idB $encT $w hw0 $n $q)).E
    ($ccF (fsCompileCodeInst $ℓ $Pt $C $idA $idB $encT $w hw0 $n $q)).EC
    (fsLiftRest1 $ℓ $Pt $C $encT $W ($iface $ℓ $Pt $w hw0)
      (reSampR (fsSampFn $ℓ $Pt $w hw0)
        ($redF (fsCostedRedsInst (Pt := $Pt) $C protoSignalCodec $ℓ $encT (idsOf $idA $idB) (fsQ $q))))))

section GenSessionInhab
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)

include hPtL hPtF hℓ

theorem pubRed_gen_session (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    padGen1 ℓ Pt C idA idB encT w n q hWin (FsPubG Pt ℓ) fsaeadPubTargetIfaceR fsaeadPubWireSurjR
      (fun hw0 => fsPubPadA ℓ Pt C encT w hw0 n q) FsCompileCodeR.pubRed FsCostedReds.pubRed :=
  pubRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2
    (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsPubAnsCap hWin hℓ hq32)

theorem slotSaltRed_gen_session (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    padGen1 ℓ Pt C idA idB encT w n q hWin (SlotG Pt ℓ) slotOtccaTargetIfaceR slotOtccaWireSurjR
      (fun hw0 => fsSlotPadA ℓ Pt C encT w hw0 n) (FsCompileCodeR.slotSaltRed · m)
      (FsCostedReds.slotSaltRed · m) :=
  slotSaltRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) m

theorem slotWireRed_gen_session (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    padGen1 ℓ Pt C idA idB encT w n q hWin (SlotG Pt ℓ) slotOtccaTargetIfaceR slotOtccaWireSurjR
      (fun hw0 => fsSlotPadA ℓ Pt C encT w hw0 n) (FsCompileCodeR.slotWireRed · m)
      (FsCostedReds.slotWireRed · m) :=
  slotWireRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) m

end GenSessionInhab

section GenSessionNoInhab
variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)

include hPtL hPtF hℓ hW

theorem lSaltRed_gen_session :
    padGen1 ℓ Pt C idA idB encT w n q hWin SaltPrfG saltPrfTargetIfaceR saltPrfWireSurjR
      (fun hw0 => fsSaltPadA ℓ Pt C encT w hw0 n) FsCompileCodeR.lSaltRed FsCostedReds.lSaltRed :=
  lSaltRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW)

theorem lWireRed_gen_session :
    padGen1 ℓ Pt C idA idB encT w n q hWin (WireG ℓ) wireOtccaTargetIfaceR wireOtccaSurjR
      (fun hw0 => fsWirePadA ℓ Pt C encT w hw0 n) FsCompileCodeR.lWireRed FsCostedReds.lWireRed :=
  lWireRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsWireAnsCap hWin hℓ hW)

end GenSessionNoInhab

/-! ## 3. Named `FsSlice` residuals -/

local macro "fsResidualProp" Pt:term:max ℓ:term:max w:term:max n:term:max
    body:term:max : term => `(
  LawfulBitCodec $Pt → (∃ k ≤ 512, ∀ p : $Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ $n →
    ∀ (WF_f8 : ∀ t : (Fig8G $Pt $ℓ).Domain, (Fig8G $Pt $ℓ).Range t → Prop)
      (WF_df : ∀ t : (Fig8DFG $Pt $ℓ).Domain, (Fig8DFG $Pt $ℓ).Range t → Prop)
      C K idA idB Dh encPt encT decT qep q,
      $ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK $w (2 * sessionRAMTimeMax $ℓ qep q $n) $n →
        let wf : WFits $Pt $ℓ :=
          { f8 := WF_f8, df := WF_df, fs := sharedWF_fs $Pt $ℓ $w $n q,
            pub := fsWF_pub $Pt $ℓ $w q, slot := fsWF_slot $Pt $ℓ $w,
            wire := wireGameFit (lWire C protoSignalCodec $ℓ) }
        $body wf C K idA idB Dh encPt encT decT qep q)

/-- Named residual simulation obligation for `fsCompileCodeInst` at `fsWF_pub` / `fsWF_slot`. -/
@[expose] def FsSimResidual (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop :=
  fsResidualProp Pt ℓ w n (fun wf C K idA idB Dh encPt encT decT _ q =>
    FsInstSimRW (idOf := idsOf idA idB) (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
      wf w (pos_of_ramWordWindow hWin) (fsQ q)
      (fsCompileCodeInst ℓ Pt C idA idB encT w (pos_of_ramWordWindow hWin) n q)
      (sessionClassesAbs Pt ℓ w n q).fs (sessionClassesAbs Pt ℓ w n q).pub
      (sessionClassesAbs Pt ℓ w n q).slot)

/-- Named residual congruence obligation (`FsCongrW` on compiled RAM maps and `dslMaps`) at
`fsWF_pub` / `fsWF_slot`. -/
@[expose] def FsCongrResidual (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop :=
  fsResidualProp Pt ℓ w n (fun wf C K idA idB Dh encPt encT decT qep q =>
    let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2))
      ((compileFsRAMRedsR ℓ Pt C encT w (pos_of_ramWordWindow hWin)
        (fsCompileCodeInst ℓ Pt C idA idB encT w (pos_of_ramWordWindow hWin) n q) R.fs).toMaps
        (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w (fsQ q) (qep + 1)) ∧
    FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2)) (dslMaps q R).fs)

end Computational.Proofs.WordRAM.Session.FsSliceInst
