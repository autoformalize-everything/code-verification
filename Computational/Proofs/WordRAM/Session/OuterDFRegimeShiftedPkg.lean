/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import adaptQDFVal, adaptRDFVal, Fig8DFROutBound, and sessReI appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK  -- proof-setup: allow-public-import bv256_valFitsW appears in exported proofs
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import EngineWordFit and GsOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK  -- proof-setup: allow-public-import RecvOutPost appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK  -- proof-setup: allow-public-import modeCfgEC_*_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import sessOpByteCap and shiftedBfs* appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import outerDFQinOf appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxSlot appears in exported signatures
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Shared Outer `DeliverForge` CKA/PRNG Regime Infrastructure (`OuterDFRegimeShiftedPkg`)

**Not trusted.** Shared regime-parameterized infrastructure for `#54` (`B_cka2`/`B_cka3`),
`#55` (`B_prng2`/`B_prng3`), `#57` (`B_cka_u`), and `#58` (`B_prng_u`):

* **§1. Caps, Arithmetic, `EngineWordFit`, & `SessOK` Env Helpers:**
  `sendMsgCap`, `serCap`, `pos_of_ge64`, `fits_of_lt64`, `fits_mono`,
  `fitsBytesHead_of_slotHeadroom`, `engineWordFit_gen`, `fit_maxAccSkip_*`,
  `maxAcc_lt_pow60`, `idx_succ_le_maxAcc`, `mul_maxForwardJumps_le`, `ptLen_le_512_of_eq`,
  `sessOK_conseq_env`, `sessOK_with_valFitsW`, `sessOK_of_and_envFitsW`,
  `shiftedBfsRecvOpCap_serCap_le`, `shiftedBfsSendOpCap_sendMsgCap_le`.
* **§2. Shared `outerDFQinOf` Payload Guards:**
  `ShiftedMsgOK`, `ShiftedHdrCtOK`, `lpubV_msgOK_of_len`, `fig8CtV_hdrCtOK_of_len`,
  `ShiftedBaseQOK`, `ShiftedQueryPayloadOK`, `outerDFQinOf_imp_shiftedQueryPayloadOK`.
* **§3. Shared `vrSkippedSum` & Receiver-Table Update Bounds.**
* **§4. Polymorphic `VpInvCore` (shared by CKA, CKA_u, PRNG, PRNG_u) & Raw Output Invariants:**
  `VpInvCore` + `mono` / `initA` / `initB` / `stepStartSend` / `stepFsSend` / `stepStartRecv` /
  `stepFsRecv` / `toPsOK`, `ShiftedCtOK`, `ShiftedRecOK`, `ShiftedOutMsgOK`, `ShiftedRrOK`,
  `ShiftedPsOK`, `ShiftedRawOutOK`.
* **§5. Shared `ValFitsW`, `rawOutOK_imp_match_and_outBound`, `recvOutPost_imp_rawOut`, &
  `modeCfgEC` Certs.**
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaOps ckaPsTy ckaRrTy ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header Mode)
open CryptoGames.SM.Engine (ConfigEC cGsTy cRecTy esTy modeCfgEC vpTblTy vpTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ops PlainT Sig Ty
  atomicFig8Ops atomicSessionOps atomicSig ckaStT fig8CtT fig8CtV fig8SmCodecDF fsRecvStT fsSendStT
  lctT lctV lpubT lpubV smRrT)

namespace Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lctOfV_lctV lpubOfV_lpubV)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters fig8CkaOpsShallow
  fig8SrcQDFT fig8SrcRDFT fSortCKA)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_party_len encode_prod_len
  encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit sessQueryMaxF8
  sessQueryMaxSlot sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  ckaDFCompilePureAuxRed_finish_sessOK ckaDFCompilePureAuxRed_handle_sessOK
  ckaDFCompilePureAuxRed_init_sessOK encode_lctOfV_len_eq encode_lpubOfV_len_eq
  fig8AdaptRDF_match_and_outBound fig8DFROutBound_arm0_of_ctLen fig8DFROutBound_arm1_accepted_none
  fig8DFROutBound_arm1_accepted_some fig8DFROutBound_arm1_rejected
  fig8DFROutBound_arm2_of_skippedSum fig8SplitIn_sessOK_sessDynKit sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (bv256_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvOutPost)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (modeCfgEC_challOKE_sessOK
  modeCfgEC_injectFullE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead aEnc_plain_len optBytesLen
  valFitsW_bytes)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap sessOpByteCap_eq
  shiftedBfsRecvOpCap shiftedBfsSendOpCap)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)

/-! ## §1. Shared Caps, Arithmetic, `EngineWordFit`, & `SessOK` Env Helpers -/

section CapsAndArith

/-- Header `(pqmsg, addrs?)` byte-length cap on `.tr`/`.ch` queries (`sessSendMaxF8 ℓ / 9`). -/
@[expose] def sendMsgCap (ℓ : ℕ) : ℕ := sessSendMaxF8 ℓ / 9

/-- Wire ciphertext `ser` byte-length cap on `.dl`/`.ij`/`.df` queries (`sessQueryMaxF8 ℓ n`). -/
@[expose] def serCap (ℓ n : ℕ) : ℕ := (2 * n + 36 * ℓ + 2 ^ 22) / 9

theorem pos_of_ge64 {w : ℕ} (hw64 : 64 ≤ w) : 0 < w := lt_of_lt_of_le (by decide) hw64

theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

/-- Discharges `FitsBytesHead w ℓ byteCap` directly from the slot-headroom bound. -/
theorem fitsBytesHead_of_slotHeadroom {ℓ w n byteCap : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hb : byteCap ≤ 256 * n + 7600 * ℓ + 2 ^ 30) : FitsBytesHead w ℓ byteCap := by
  unfold FitsBytesHead
  show 16 * w * (byteCap + 2 * (ℓ / 32) + 256) < 2 ^ w
  have hinner : byteCap + 2 * (ℓ / 32) + 256 ≤ 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [sessQueryMaxSlot]; omega
  have hle : 16 * w * (byteCap + 2 * (ℓ / 32) + 256) ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    calc 16 * w * (byteCap + 2 * (ℓ / 32) + 256)
        ≤ 16 * w * (64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)) :=
          Nat.mul_le_mul_left (16 * w) hinner
      _ = 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by ring
  exact lt_of_le_of_lt hle hSlot

theorem shiftedBfsRecvOpCap_serCap_le {ℓ w n : ℕ} (hw64 : 64 ≤ w) :
    shiftedBfsRecvOpCap ℓ w (serCap ℓ n) ≤ 489 * n + 65000 * ℓ + 158100000000 := by
  have hdiv : (serCap ℓ n + 8) / w ≤ (serCap ℓ n + 8) / 64 := Nat.div_le_div_left hw64 (by decide)
  have h9 : 9 * serCap ℓ n ≤ 2 * n + 36 * ℓ + 4194304 := by dsimp only [serCap]; omega
  dsimp only [shiftedBfsRecvOpCap]
  have hmax : max 873 873 = 873 := rfl
  rw [hmax]; omega

theorem shiftedBfsSendOpCap_sendMsgCap_le (ℓ : ℕ) :
    shiftedBfsSendOpCap ℓ (sendMsgCap ℓ) (sendMsgCap ℓ) ≤ 120000 * ℓ + 330000000 := by
  dsimp only [shiftedBfsSendOpCap, sendMsgCap, sessSendMaxF8]; omega

/-- Unified `EngineWordFit` constructor at `epCap = 2 * q + 6` for all CKA/PRNG regimes. -/
theorem engineWordFit_gen {w q Δ qep_c l tStar idxCap usedCap : ℕ}
    (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) (hΔ : Δ ≤ 4) (hqep : qep_c ≤ q + 4)
    (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
    (hidx : idxCap ≤ q + 1) (hused : usedCap ≤ 2 * q + 2) :
    EngineWordFit w (q + 1) Δ (qep_c + 1) maxForwardJumps l tStar
      (2 * q + 6) idxCap ((q + 1) * (maxForwardJumps + 1)) usedCap := by
  have hmf : maxForwardJumps = 25000 := rfl
  exact
    { fit2 := fits_of_lt64 hw64 (by norm_num)
      fitL1 := fits_of_lt64 hw64 (by omega)
      fitEpDelta := fits_of_lt64 hw64 (by omega)
      fitQep1 := fits_of_lt64 hw64 (by omega)
      fitMaxAccSkip := fits_of_lt64 hw64 (by rw [hmf]; omega)
      fitIdx1 := fits_of_lt64 hw64 (by omega)
      fitUsed1 := fits_of_lt64 hw64 (by omega)
      fitLShift := fits_of_lt64 hw64 (by omega)
      fitTStar := fits_of_lt64 hw64 (by omega) }

private theorem maxAcc_le_pow55 {q : ℕ} (hq : q < 2 ^ 40) :
    (q + 1) * (maxForwardJumps + 1) ≤ 2 ^ 40 * 2 ^ 15 :=
  Nat.mul_le_mul (Nat.succ_le_of_lt hq) (by decide : maxForwardJumps + 1 ≤ 2 ^ 15)

theorem fit_maxAccSkip_pair {w q : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) :
    Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps) ∧
    Fits w ((q + 1) * (maxForwardJumps + 1)) :=
  have hmul := maxAcc_le_pow55 hq
  ⟨fits_of_lt64 hw64 (lt_of_le_of_lt (Nat.add_le_add hmul (by decide : maxForwardJumps ≤ 2 ^ 15)) (by norm_num)),
    fits_of_lt64 hw64 (lt_of_le_of_lt hmul (by norm_num))⟩

theorem fit_maxAccSkip_succ {w q : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) :
    Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps + 1) := by
  rw [Nat.add_assoc]
  exact fits_of_lt64 hw64 (lt_of_le_of_lt
    (Nat.add_le_add (maxAcc_le_pow55 hq) (by decide : maxForwardJumps + 1 ≤ 2 ^ 15)) (by norm_num))

theorem maxAcc_lt_pow60 {q : ℕ} (hq : q < 2 ^ 40) :
    2 * q + 6 < 2 ^ 60 ∧ (q + 1) * (maxForwardJumps + 1) < 2 ^ 60 :=
  ⟨by omega, lt_of_le_of_lt (maxAcc_le_pow55 hq) (by norm_num)⟩

theorem idx_succ_le_maxAcc {j q : ℕ} (hj : j < q) : j + 1 ≤ (q + 1) * (maxForwardJumps + 1) :=
  Nat.le_trans (Nat.le_succ_of_le (Nat.succ_le_of_lt hj))
    (Nat.le_mul_of_pos_right (q + 1) (Nat.succ_pos maxForwardJumps))

theorem mul_maxForwardJumps_le {j q : ℕ} (hj : j < q) : j * maxForwardJumps ≤ (q + 2) * 50000 :=
  Nat.mul_le_mul (by omega) (by decide : maxForwardJumps ≤ 50000)

theorem ptLen_le_512_of_eq {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k, hk, h⟩ := hPtF
  exact fun p => (h p).le.trans hk

theorem sessOK_conseq_env {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SessOK w enc A Wd (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B)
    (hQ : ∀ ρ y, P ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    SessOK w enc A Wd P cm Q' B' where
  fits ρ hp hρ := h.fits ρ ⟨hp, hρ⟩ hρ
  post ρ hp hρ y hy := hQ ρ y hp hρ (h.post ρ ⟨hp, hρ⟩ hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ ⟨hp, hρ⟩ hρ).trans hB

theorem sessOK_with_valFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd P cm Q B) :
    SessOK w enc A Wd P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

end CapsAndArith

/-! ## §2. Shared `outerDFQinOf` Payload Guards -/

section PayloadGuards

/-- Input message invariant on `.tr` and `.ch` queries. -/
@[expose] def ShiftedMsgOK (ℓ : ℕ) {Pt : Type}
    (m : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote) : Prop :=
  m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ sendMsgCap ℓ

/-- Input `(hdr, ct)` invariant on `.dl`, `.ij`, and `.df` queries. -/
@[expose] def ShiftedHdrCtOK (ℓ n : ℕ) {Pt : Type}
    (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ c.2.2.1.1.length ≤ serCap ℓ n

theorem lpubV_msgOK_of_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (pub : LibsignalMsgPublicPart) (m : Plain ℓ)
    (hlen : (BitCodec.encode pub).length ≤ sessSendMaxF8 ℓ) : ShiftedMsgOK ℓ (Pt := Pt) (lpubV pub, m) := by
  have heq : pub = ReductionDsl.lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub) :=
    (lpubOfV_lpubV (ℓ := ℓ) (Pt := Pt) pub).symm
  rw [heq] at hlen
  rcases pub with ⟨pn, pqmsg, salt, addrs?⟩
  change (BitCodec.encode (ReductionDsl.lpubOfV (ℓ := ℓ) (Pt := Pt)
    (pn, (pqmsg, (ReductionDsl.salt32V salt, addrs?))))).length ≤ sessSendMaxF8 ℓ at hlen
  rw [encode_lpubOfV_len_eq] at hlen
  dsimp only [ShiftedMsgOK, lpubV, optBytesLen, sendMsgCap, sessSendMaxF8] at hlen ⊢
  cases addrs? <;> dsimp only at hlen ⊢ <;> omega

theorem fig8CtV_hdrCtOK_of_len {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hnat : Ty.NatLeavesFit 60 (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV c))
    (hlen : (BitCodec.encode c.2).length ≤ sessQueryMaxF8 ℓ n) : ShiftedHdrCtOK ℓ n (Pt := Pt) (fig8CtV c) := by
  rcases c with ⟨⟨ep, t?⟩, lc⟩
  have heq : lc = ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV lc) :=
    (lctOfV_lctV (ℓ := ℓ) (Pt := Pt) lc).symm
  rw [heq] at hlen
  rcases lc with ⟨i, ⟨⟨ct, tag⟩, salt⟩⟩
  change (BitCodec.encode (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt)
    (i, ((ct, tag), ReductionDsl.salt32V salt)))).length ≤ sessQueryMaxF8 ℓ n at hlen
  rw [encode_lctOfV_len_eq] at hlen
  dsimp only [Ty.NatLeavesFit, fig8CtV, lctV, ReductionDsl.wireSaltCtV] at hnat
  dsimp only [ShiftedHdrCtOK, fig8CtV, lctV, ReductionDsl.wireSaltCtV, serCap, sessQueryMaxF8] at hlen ⊢
  exact ⟨hnat.1.1, hnat.2.1, by omega⟩

/-- Per-arm payload guard on the 5 base arms of `fig8SrcQDFT ℓ Pt`. -/
@[expose] def ShiftedBaseQOK (ℓ n : ℕ) (Pt : Type) :
    (Ty.sum (Ty.sum (Ty.sum (Ty.sum (.prod .bool (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
              (.opt (.base .bv256))))
            (.prod .bool (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
              (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) (.opt (.base .bv256))))))
          (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
        (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
      .bool).denote → Prop
  | .inl (.inl (.inl (.inl (_, m, _)))) => ShiftedMsgOK ℓ m
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => ShiftedMsgOK ℓ m0 ∧ ShiftedMsgOK ℓ m1
  | .inl (.inl (.inr (_, c))) => ShiftedHdrCtOK ℓ n c
  | .inl (.inr (_, c)) => ShiftedHdrCtOK ℓ n c
  | .inr _ => True

/-- Full 6-arm payload guard on `fig8SrcQDFT ℓ Pt`. -/
@[expose] def ShiftedQueryPayloadOK (ℓ n : ℕ) (Pt : Type) :
    (fig8SrcQDFT ℓ Pt).denote → Prop
  | .inl qBase => ShiftedBaseQOK ℓ n Pt qBase
  | .inr (_, c1, c2) => ShiftedHdrCtOK ℓ n c1 ∧ ShiftedHdrCtOK ℓ n c2

private theorem encode_fst_le {α β : Type} [BitCodec α] [BitCodec β] (x : α × β) :
    (BitCodec.encode x.1).length ≤ (BitCodec.encode x).length := by
  rw [encode_prod_len]; omega

private theorem encode_snd_le {α β : Type} [BitCodec α] [BitCodec β] (x : α × β) :
    (BitCodec.encode x.2).length ≤ (BitCodec.encode x).length := by
  rw [encode_prod_len]; omega

/-- Extracts `ShiftedQueryPayloadOK` directly from `outerDFQinOf Pt ℓ w n qt`. -/
theorem outerDFQinOf_imp_shiftedQueryPayloadOK {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n : ℕ} (qt : (Fig8DFG Pt ℓ).Domain) (h : outerDFQinOf Pt ℓ w n qt) :
    ShiftedQueryPayloadOK ℓ n Pt (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  obtain ⟨_, hfit, hnat60⟩ := h
  rcases qt with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) |
    p) | ⟨p, c1, c2⟩)
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_prod_len, encode_party_len] at hfit
    exact lpubV_msgOK_of_len pub m (by omega)
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_party_len] at hfit
    exact ⟨lpubV_msgOK_of_len pub0 m0 (by omega), lpubV_msgOK_of_len pub1 m1 (by omega)⟩
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_sum_inr_len] at hfit
    have hc := (encode_snd_le c).trans (encode_snd_le (p, c))
    exact fig8CtV_hdrCtOK_of_len c hnat60.2 (by omega)
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_sum_inr_len] at hfit
    have hc := (encode_snd_le c).trans (encode_snd_le (p, c))
    exact fig8CtV_hdrCtOK_of_len c hnat60.2 (by omega)
  · trivial
  · simp only [fig8DFQueryFit, encode_sum_inr_len] at hfit
    have hc1 := (encode_snd_le c1).trans ((encode_fst_le (c1, c2)).trans (encode_snd_le (p, (c1, c2))))
    have hc2 := (encode_snd_le c2).trans ((encode_snd_le (c1, c2)).trans (encode_snd_le (p, (c1, c2))))
    exact ⟨fig8CtV_hdrCtOK_of_len c1 hnat60.2.1 (by omega), fig8CtV_hdrCtOK_of_len c2 hnat60.2.2 (by omega)⟩

end PayloadGuards

/-! ## §3. Shared `vrSkippedSum` & Receiver-Table Update Bounds -/

section SkippedSum

variable {ℓ : ℕ} {Pt : Type}

/-- Skipped-key count at epoch `k` of a receiver table `vrTbl`. -/
@[expose] def vrSkippedAt
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (k : ℕ) : ℕ :=
  match vrTbl k with
  | none => 0
  | some (_, (_, sk)) => sk.length

/-- Total skipped-key count across epochs `< N`. -/
@[expose] def vrSkippedSum
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (N : ℕ) : ℕ :=
  ((List.range N).map (vrSkippedAt vrTbl)).sum

theorem vrSkippedSum_succ (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (N : ℕ) :
    vrSkippedSum vrTbl (N + 1) = vrSkippedSum vrTbl N + vrSkippedAt vrTbl N := by
  simp [vrSkippedSum, List.range_succ]

theorem vrSkippedAt_le_sum (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) {k N : ℕ}
    (hk : k < N) : vrSkippedAt vrTbl k ≤ vrSkippedSum vrTbl N :=
  List.le_sum_of_mem (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)

theorem vrSkippedSum_zero_init (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (h0 : ∀ rs, vrTbl 0 = some rs → rs.2.2 = []) : vrSkippedSum vrTbl 1 = 0 := by
  simp only [vrSkippedSum, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, vrSkippedAt]
  cases hv : vrTbl 0 with | none => rfl | some rs => simp [h0 rs hv]

theorem vrSkippedSum_succ_of_none (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (N : ℕ) (hN : vrTbl N = none) : vrSkippedSum vrTbl (N + 1) = vrSkippedSum vrTbl N := by
  rw [vrSkippedSum_succ]; simp [vrSkippedAt, hN]

theorem vrSkippedSum_update_le (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (N t0 extra : ℕ) (rs' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (hgrow : rs'.2.2.length ≤ vrSkippedAt vrTbl t0 + extra) :
    vrSkippedSum (fun k => if k = t0 then some rs' else vrTbl k) N ≤
      vrSkippedSum vrTbl N + extra := by
  have haux : ∀ ks : List ℕ, ks.Nodup →
      (ks.map (vrSkippedAt (fun k => if k = t0 then some rs' else vrTbl k))).sum ≤
        (ks.map (vrSkippedAt vrTbl)).sum + (if t0 ∈ ks then extra else 0) := by
    intro ks hnd; induction ks with
    | nil => simp
    | cons k tl ih =>
      rw [List.nodup_cons] at hnd; have htl := ih hnd.2
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hkt : k = t0
      · subst hkt; simp only [↓reduceIte, hnd.1, true_or] at htl ⊢
        rw [List.map_congr_left (g := vrSkippedAt vrTbl) fun x hx => by
          simp [vrSkippedAt, show x ≠ k from fun h => hnd.1 (h ▸ hx)]]
        rcases rs' with ⟨_, _, sk⟩; simp only [vrSkippedAt, ↓reduceIte] at hgrow ⊢; omega
      · have hneq : (t0 = k) = False := propext ⟨fun h => hkt h.symm, False.elim⟩
        simp only [vrSkippedAt, hkt, ↓reduceIte, hneq, false_or] at htl ⊢; omega
  have h := haux (List.range N) List.nodup_range; dsimp only [vrSkippedSum]; split at h <;> omega

theorem vrSkippedSum_step_new (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (tc : ℕ) (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (_habove : vrTbl (tc + 1) = none)
    (hsk : rs.2.2 = []) :
    vrSkippedSum (Function.update vrTbl (tc + 1) (some rs)) (tc + 2) = vrSkippedSum vrTbl (tc + 1) := by
  rw [vrSkippedSum_succ, show vrSkippedAt (Function.update vrTbl (tc + 1) (some rs)) (tc + 1) = 0 by
    simp [vrSkippedAt, Function.update, hsk], Nat.add_zero]
  exact congrArg List.sum (List.map_congr_left fun k hk => by
    simp [vrSkippedAt, Function.update, Nat.ne_of_lt (List.mem_range.mp hk)])

end SkippedSum

/-! ## §4. Polymorphic `VpInvCore` & Raw Output Invariants -/

section VpAndOutputs

variable {ℓ : ℕ} {Pt : Type}

local notation "VpTup" A:arg B:arg =>
  Bool × A × Option (Ty.denote (fsSendStT (ℓ := ℓ) (Pt := Pt))) ×
    (ℕ → Option (Ty.denote (fsRecvStT (ℓ := ℓ) (Pt := Pt)))) × B × Option Pt × ℕ

/-- 3-parameter virtual party invariant shared across CKA, CKA_u, PRNG, and PRNG_u. -/
structure VpInvCore {A B : Type} (sends tcCap skSteps : ℕ) (v : VpTup A B) : Prop where
  tc_le : v.2.2.2.2.2.2 ≤ tcCap
  vs_le : ∀ ss, v.2.2.1 = some ss → ss.2 ≤ sends
  vr_above : ∀ k > v.2.2.2.2.2.2, v.2.2.2.1 k = none
  vr_nat : ∀ k rs, v.2.2.2.1 k = some rs → rs.2.1 < 2 ^ 60 ∧ ∀ e ∈ rs.2.2, e.1 < 2 ^ 60
  vr_sum : vrSkippedSum v.2.2.2.1 (v.2.2.2.2.2.2 + 1) ≤ skSteps * maxForwardJumps

theorem VpInvCore.initA {A B : Type} {v : VpTup A B} (hvs : v.2.2.1 = none) (htc : v.2.2.2.2.2.2 = 0)
    (hvrEx : ∃ rs, (∀ k, v.2.2.2.1 k = if k == 0 then some rs else none) ∧
      rs.2.1 = 0 ∧ rs.2.2 = []) :
    VpInvCore 0 0 0 v := by
  obtain ⟨rs, hvr, hri, hsk⟩ := hvrEx
  refine ⟨htc.le, (fun _ h => by rw [hvs] at h; nomatch h),
    (fun k hk => by rw [htc] at hk; rw [hvr k, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hk)]; rfl),
    (fun k rs0 hk => ?_), ?_⟩
  · rw [hvr k] at hk; by_cases hk0 : k = 0
    · simp only [hk0, beq_self_eq_true, ↓reduceIte] at hk; cases Option.some.inj hk
      exact ⟨by rw [hri]; norm_num, fun _ he => by rw [hsk] at he; nomatch he⟩
    · rw [beq_eq_false_iff_ne.mpr hk0] at hk; nomatch hk
  · rw [htc]; rcases rs with ⟨_, _, sk⟩; have h0 := hvr 0
    simp only [beq_self_eq_true, ↓reduceIte] at h0
    have hsk' : sk = [] := hsk; simp [vrSkippedSum, vrSkippedAt, h0, hsk']

theorem VpInvCore.initB {A B : Type} {v : VpTup A B}
    (hvsEx : ∃ ss, v.2.2.1 = some ss ∧ ss.2 = 0) (htc : v.2.2.2.2.2.2 = 0)
    (hvr : ∀ k, v.2.2.2.1 k = none) :
    VpInvCore 0 0 0 v := by
  obtain ⟨ss, hvs, hss⟩ := hvsEx
  exact ⟨htc.le, (fun _ h => by rw [hvs] at h; cases Option.some.inj h; exact hss.le),
    (fun k _ => hvr k), (fun k _ hk => by rw [hvr k] at hk; nomatch hk),
    (by rw [htc]; simp [vrSkippedSum, vrSkippedAt, hvr 0])⟩

theorem VpInvCore.mono {A B : Type} {sends tcCap skSteps sends' tcCap' skSteps' : ℕ} {v : VpTup A B}
    (hv : VpInvCore sends tcCap skSteps v) (hs : sends ≤ sends') (ht : tcCap ≤ tcCap')
    (hsk : skSteps ≤ skSteps') : VpInvCore sends' tcCap' skSteps' v :=
  ⟨hv.tc_le.trans ht, fun ss h => (hv.vs_le ss h).trans hs, hv.vr_above, hv.vr_nat,
    hv.vr_sum.trans (Nat.mul_le_mul_right maxForwardJumps hsk)⟩

theorem VpInvCore.of_sameShape {A B A' B' : Type} {sends tcCap skSteps : ℕ}
    {v : VpTup A B} {v0 : VpTup A' B'} (hv0 : VpInvCore sends tcCap skSteps v0)
    (hvs : v.2.2.1 = v0.2.2.1) (hvr : v.2.2.2.1 = v0.2.2.2.1) (htc : v.2.2.2.2.2.2 = v0.2.2.2.2.2.2) :
    VpInvCore sends tcCap skSteps v :=
  ⟨htc ▸ hv0.tc_le, fun ss h => hv0.vs_le ss (hvs ▸ h), fun k hk => hvr ▸ hv0.vr_above k (htc ▸ hk),
    fun k rs h => hv0.vr_nat k rs (hvr ▸ h), by rw [hvr, htc]; exact hv0.vr_sum⟩

theorem VpInvCore.stepStartSend {A B : Type} {sends tcCap skSteps : ℕ} {v : VpTup A B}
    (hv : VpInvCore sends tcCap skSteps v) (σ' : A) (γ' : B) (T' : Pt)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) (hss : ss.2 = 0) :
    VpInvCore sends (tcCap + 1) skSteps
      (v.1, σ', some ss, v.2.2.2.1, γ', some T', v.2.2.2.2.2.2 + 1) :=
  ⟨Nat.succ_le_succ hv.tc_le, fun _ h => by cases Option.some.inj h; rw [hss]; exact Nat.zero_le _,
    fun k hk => hv.vr_above k (Nat.lt_of_succ_lt hk), hv.vr_nat,
    by rw [vrSkippedSum_succ_of_none _ _ (hv.vr_above _ (Nat.lt_succ_self _))]; exact hv.vr_sum⟩

theorem VpInvCore.stepFsSend {A B : Type} {sends tcCap skSteps : ℕ} {v : VpTup A B}
    (hv : VpInvCore sends tcCap skSteps v)
    {ss ss' : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote} (hssLe : ss.2 ≤ sends) (hinc : ss'.2 = ss.2 + 1) :
    VpInvCore (sends + 1) tcCap skSteps
      (v.1, v.2.1, some ss', v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2) :=
  ⟨hv.tc_le, fun _ h => by cases Option.some.inj h; rw [hinc]; exact Nat.succ_le_succ hssLe,
    hv.vr_above, hv.vr_nat, hv.vr_sum⟩

theorem VpInvCore.stepStartRecv {A B : Type} {sends tcCap skSteps ep : ℕ} {v : VpTup A B}
    (hv : VpInvCore sends tcCap skSteps v) (hep : ep = v.2.2.2.2.2.2 + 1) (σ' : A) (γ' : B)
    {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (hrs : rs.2.1 = 0 ∧ rs.2.2 = []) :
    VpInvCore sends (tcCap + 1) skSteps
      (v.1, σ', v.2.2.1, (fun k => if k = ep then some rs else v.2.2.2.1 k), γ', v.2.2.2.2.2.1, ep) where
  tc_le := by rw [hep]; exact Nat.succ_le_succ hv.tc_le
  vs_le := hv.vs_le
  vr_above k hk := by
    have hne : k ≠ ep := Nat.ne_of_gt hk
    change (if k = ep then some rs else v.2.2.2.1 k) = none
    simp only [hne, ↓reduceIte]; rw [hep] at hk; exact hv.vr_above k (Nat.lt_of_succ_lt hk)
  vr_nat k rs0 hk := by
    by_cases hkeq : k = ep
    · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hk
      subst hk; exact ⟨by rw [hrs.1]; norm_num, fun _ he => by rw [hrs.2] at he; cases he⟩
    · simp only [hkeq, ↓reduceIte] at hk; exact hv.vr_nat k rs0 hk
  vr_sum := by
    subst hep
    have hupd : (fun k => if k = v.2.2.2.2.2.2 + 1 then some rs else v.2.2.2.1 k) =
        Function.update v.2.2.2.1 (v.2.2.2.2.2.2 + 1) (some rs) := by
      funext k; by_cases h : k = v.2.2.2.2.2.2 + 1 <;> simp [Function.update, h]
    rw [hupd, show v.2.2.2.2.2.2 + 1 + 1 = v.2.2.2.2.2.2 + 2 from rfl,
      vrSkippedSum_step_new v.2.2.2.1 v.2.2.2.2.2.2 rs (hv.vr_above _ (Nat.lt_succ_self _)) hrs.2]
    exact hv.vr_sum

theorem VpInvCore.stepFsRecv {A B : Type} {sends tcCap skSteps t0 : ℕ} {v : VpTup A B}
    (hv : VpInvCore sends tcCap skSteps v) (ht0 : t0 ≤ v.2.2.2.2.2.2)
    {rs rs' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (hcur : v.2.2.2.1 t0 = some rs)
    (hri' : rs'.2.1 < 2 ^ 60) (hsk' : ∀ e ∈ rs'.2.2, e.1 < 2 ^ 60)
    (hgrow : rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps) :
    VpInvCore sends tcCap (skSteps + 1)
      (v.1, v.2.1, v.2.2.1, (fun k => if k = t0 then some rs' else v.2.2.2.1 k),
        v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2) where
  tc_le := hv.tc_le
  vs_le := hv.vs_le
  vr_above k hk := by
    have hne : k ≠ t0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt ht0 hk)
    change (if k = t0 then some rs' else v.2.2.2.1 k) = none
    simp only [hne, ↓reduceIte]; exact hv.vr_above k hk
  vr_nat k rs0 hk := by
    by_cases hkeq : k = t0
    · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hk; subst hk; exact ⟨hri', hsk'⟩
    · simp only [hkeq, ↓reduceIte] at hk; exact hv.vr_nat k rs0 hk
  vr_sum := by
    have hgr : rs'.2.2.length ≤ vrSkippedAt v.2.2.2.1 t0 + maxForwardJumps := by
      simpa [vrSkippedAt, hcur] using hgrow
    calc vrSkippedSum (fun k => if k = t0 then some rs' else v.2.2.2.1 k) (v.2.2.2.2.2.2 + 1)
        ≤ vrSkippedSum v.2.2.2.1 (v.2.2.2.2.2.2 + 1) + maxForwardJumps :=
          vrSkippedSum_update_le v.2.2.2.1 (v.2.2.2.2.2.2 + 1) t0 maxForwardJumps rs' hgr
      _ ≤ skSteps * maxForwardJumps + maxForwardJumps := Nat.add_le_add_right hv.vr_sum _
      _ = (skSteps + 1) * maxForwardJumps := by rw [Nat.succ_mul]

/-- Sent `(hdr, ct)` output invariant (`arm 0`). -/
@[expose] def ShiftedCtOK (ℓ : ℕ) {Pt : Type}
    (hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 < 2 ^ 60 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ sessOpByteCap ℓ

/-- In-transit record invariant (`cRecTy`). -/
@[expose] def ShiftedRecOK (ℓ : ℕ) {Pt : Type}
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) cRecTy).denote) : Prop :=
  ShiftedMsgOK ℓ r.2.1 ∧ ShiftedCtOK ℓ r.2.2

/-- Accepted decrypted message invariant (`arm 1`). -/
@[expose] def ShiftedOutMsgOK (ℓ n : ℕ) {Pt : Type}
    (m : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote) : Prop :=
  m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ serCap ℓ n + 8

/-- Receive result output invariant (`arm 1`). -/
@[expose] def ShiftedRrOK (ℓ n : ℕ) {Pt : Type} :
    (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote → Prop
  | .inl () => True
  | .inr (ep, (i, msg?)) =>
      ep < 2 ^ 60 ∧ i < 2 ^ 60 ∧ ∀ m, msg? = some m → ShiftedOutMsgOK ℓ n m

/-- Revealed party state output invariant (`arm 2`). -/
@[expose] def ShiftedPsOK (ℓ q : ℕ) {Pt : Type}
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
        (vrT := .tbl (.opt (.base .rs))))).denote) : Prop :=
  ps.2.2.2.2.2.2 ≤ 2 * q + 4 ∧
  (∀ k > ps.2.2.2.2.2.2, ps.2.2.2.1 k = none) ∧
  (∀ ss, ps.2.2.1 = some ss → ss.2 < 2 ^ 60) ∧
  (∀ k ≤ ps.2.2.2.2.2.2, ∀ rck ri sk, ps.2.2.2.1 k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60) ∧
  vrSkippedSum ps.2.2.2.1 (ps.2.2.2.2.2.2 + 1) ≤ (q + 2) * 50000

/-- Full 6-arm raw output invariant on `(fig8SrcRDFT ℓ Pt).denote`. -/
@[expose] def ShiftedRawOutOK (ℓ n q : ℕ) (Pt : Type) :
    (fig8SrcRDFT ℓ Pt).denote → Prop
  | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → ShiftedCtOK ℓ hc
  | .inl (.inl (.inl (.inl (.inr ct?)))) => ∀ hc, ct? = some hc → ShiftedCtOK ℓ hc
  | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → ShiftedRrOK ℓ n rr
  | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → ShiftedRrOK ℓ n rr
  | .inl (.inr ps?) => ∀ ps, ps? = some ps → ShiftedPsOK ℓ q ps
  | .inr rr? => ∀ rr, rr? = some rr → ShiftedRrOK ℓ n rr

theorem VpInvCore.toPsOK {A B : Type} {q j : ℕ} (hq : q < 2 ^ 40) (hj : j < q)
    {v : Bool × A × Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) × B × Option Pt × ℕ}
    (hv : VpInvCore j j j v)
    {ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
        (vrT := .tbl (.opt (.base .rs))))).denote}
    (hvs : ps.2.2.1 = v.2.2.1) (hvr : ps.2.2.2.1 = v.2.2.2.1) (htc : ps.2.2.2.2.2.2 = v.2.2.2.2.2.2) :
    ShiftedPsOK ℓ q ps := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [htc]; exact hv.tc_le.trans (by omega)
  · intro k hk; rw [hvr]; rw [htc] at hk; exact hv.vr_above k hk
  · intro ss hss; rw [hvs] at hss
    have h60 : q < 2 ^ 60 := lt_trans hq (by norm_num)
    exact Nat.lt_of_le_of_lt (hv.vs_le ss hss) (lt_trans hj h60)
  · intro k _ rck ri sk hk; rw [hvr] at hk; exact hv.vr_nat k (rck, (ri, sk)) hk
  · rw [hvr, htc]; exact hv.vr_sum.trans (mul_maxForwardJumps_le hj)

end VpAndOutputs

/-! ## §5. Shared `ValFitsW`, `rawOutOK_imp_match_and_outBound`, `recvOutPost_imp_rawOut`, & `modeCfgEC` -/

section SharedProofs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

theorem pt_valFitsW (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (p : Pt) :
    ValFitsW w (aEnc ℓ Pt) (.base .pt) p := by
  change (BitCodec.encode p).length < 2 ^ w
  exact fits_of_lt64 hw64 (lt_of_le_of_lt (hPt p) (by norm_num))

theorem ckaSt_valFitsW (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (g : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) : ValFitsW w (aEnc ℓ Pt) (ckaStT (ℓ := ℓ) (Pt := Pt)) g := by
  rcases g with p | bv
  · exact pt_valFitsW hw64 hPt p
  · exact bv256_valFitsW hw64 bv

theorem bytes32_valFitsW (hw64 : 64 ≤ w) {cap : ℕ} (hcap : 9 * cap + 1 < 2 ^ 64) (bs : Bytes)
    (hbs : bs.length ≤ cap) : ValFitsW w (aEnc ℓ Pt) (.base (.bytes 32)) bs :=
  valFitsW_bytes 32 bs (fits_of_lt64 hw64 (by omega))

theorem u32_valFitsW (hw64 : 64 ≤ w) (x : BitVec 32) : ValFitsW w (aEnc ℓ Pt) (.base .u32) x := by
  change (aEnc ℓ Pt .u32 x).length < 2 ^ w
  have : (aEnc ℓ Pt .u32 x).length = 32 := by change (List.ofFn _).length = 32; exact List.length_ofFn
  rw [this]; exact fits_of_lt64 hw64 (by norm_num)

theorem u64_valFitsW (hw64 : 64 ≤ w) (x : BitVec 64) : ValFitsW w (aEnc ℓ Pt) (.base .u64) x := by
  change (aEnc ℓ Pt .u64 x).length < 2 ^ w
  have : (aEnc ℓ Pt .u64 x).length = 64 := by change (List.ofFn _).length = 64; exact List.length_ofFn
  rw [this]; exact fits_of_lt64 hw64 (by norm_num)

theorem plain_valFitsW (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (pl : Plain ℓ) :
    ValFitsW w (aEnc ℓ Pt) PlainT pl := by
  change (aEnc ℓ Pt .plain pl).length < 2 ^ w
  rw [aEnc_plain_len]
  exact fits_of_lt64 hw64 (by omega)

/-- Shared `ValFitsW` for any `vpTblTy` satisfying `VpInvCore` (covers both CKA and PRNG). -/
theorem vpInvCore_valFitsW {γvT svT : Ty (ckaSrcSig ℓ Pt)} {q j : ℕ}
    (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) (hj : j ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (vpTblTy (γvT := γvT) (svT := svT) (ssvT := .base .ss) (rsvT := .base .rs))).denote)
    (hv : VpInvCore j j j v)
    (hSv : ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) svT) v.2.1)
    (hGv : ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) γvT) v.2.2.2.2.1) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (vpTblTy (γvT := γvT) (svT := svT) (ssvT := .base .ss) (rsvT := .base .rs))) v := by
  have hmf : maxForwardJumps = 25000 := rfl
  refine ⟨trivial, hSv, ?_, ?_, hGv, ?_, ?_⟩
  · cases hvs : v.2.2.1 with
    | none => trivial
    | some ss =>
        have hss := hv.vs_le ss hvs
        exact ⟨bv256_valFitsW hw64 ss.1,
          fits_mono (hss.trans (hj.trans (Nat.le_of_lt hq))) (fits_of_lt64 hw64 (by norm_num))⟩
  · intro k _
    by_cases hkt : k ≤ v.2.2.2.2.2.2
    · cases hvr : v.2.2.2.1 k with
      | none => trivial
      | some rs =>
          obtain ⟨hri, hsk⟩ := hv.vr_nat k rs hvr
          have hlen : rs.2.2.length ≤ j * maxForwardJumps := by
            have h1 := vrSkippedAt_le_sum v.2.2.2.1 (Nat.lt_succ_of_le hkt)
            dsimp only [vrSkippedAt] at h1; rw [hvr] at h1
            exact h1.trans hv.vr_sum
          exact ⟨bv256_valFitsW hw64 rs.1, fits_of_lt64 hw64 (lt_trans hri (by norm_num)),
            fits_of_lt64 hw64 (by rw [hmf] at hlen; omega),
            fun e he => ⟨fits_of_lt64 hw64 (lt_trans (hsk e he) (by norm_num)), bv256_valFitsW hw64 e.2⟩⟩
    · rw [hv.vr_above k (Nat.lt_of_not_ge hkt)]; trivial
  · cases v.2.2.2.2.2.1 with
    | none => trivial
    | some p => exact pt_valFitsW hw64 hPt p
  · exact fits_mono (hv.tc_le.trans (hj.trans (Nat.le_of_lt hq))) (fits_of_lt64 hw64 (by norm_num))

/-- Shared `ValFitsW` for in-transit `cRecTy` payload given pq/addr/ep/idx/ct caps (CKA & PRNG). -/
theorem rec_valFitsW_of (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {pqB addrB : ℕ}
    (hpqCap : 9 * pqB + 1 < 2 ^ 64) (haddrCap : 9 * addrB + 1 < 2 ^ 64)
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) cRecTy).denote)
    (hpq : r.2.1.1.2.1.length ≤ pqB) (haddr : optBytesLen r.2.1.1.2.2.2 ≤ addrB)
    (hep : r.2.2.1.1 < 2 ^ 60) (hi : r.2.2.2.1 < 2 ^ 60)
    (hct : r.2.2.2.2.1.1.length ≤ sessOpByteCap ℓ) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        (.prod (.base .msg) (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      r.2 := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ⟨⟨⟨u32_valFitsW hw64 _, bytes32_valFitsW hw64 hpqCap _ hpq, bv256_valFitsW hw64 _, ?_⟩,
      plain_valFitsW hw64 hℓ _⟩,
    ⟨fits_of_lt64 hw64 (lt_trans hep (by norm_num)), ?_⟩,
    fits_of_lt64 hw64 (lt_trans hi (by norm_num)),
    ⟨bytes32_valFitsW hw64 (cap := sessOpByteCap ℓ) (by rw [hbc]; omega) _ hct,
      u64_valFitsW hw64 _⟩, bv256_valFitsW hw64 _⟩
  · cases ha : r.2.1.1.2.2.2 with
    | none => trivial
    | some ad => rw [ha] at haddr; exact bytes32_valFitsW hw64 haddrCap ad haddr
  · cases r.2.2.1.2 with
    | none => trivial
    | some p => exact pt_valFitsW hw64 hPt p

/-- Shared `ValFitsW` for in-transit records `cRecTy` under `ShiftedRecOK`. -/
theorem shiftedRec_valFitsW (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) cRecTy).denote)
    (hr : ShiftedRecOK ℓ r) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        (.prod (.base .msg) (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      r.2 :=
  rec_valFitsW_of hw64 hℓ hPt (pqB := sendMsgCap ℓ) (addrB := sendMsgCap ℓ)
    (by dsimp only [sendMsgCap, sessSendMaxF8]; omega)
    (by dsimp only [sendMsgCap, sessSendMaxF8]; omega) r
    (le_trans (Nat.le_add_right _ _) hr.1) (le_trans (Nat.le_add_left _ _) hr.1)
    hr.2.1 hr.2.2.1 hr.2.2.2

/-- Shared `ShiftedRawOutOK → Fig8DFRMatch ∧ Fig8DFROutBound` bridge (replaces 3 identical copies). -/
theorem shiftedRawOutOK_imp_match_and_outBound {n q : ℕ} (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (qt : (Fig8DFG Pt ℓ).Domain)
    (r : (fig8SrcRDFT ℓ Pt).denote) (hr : ShiftedRawOutOK ℓ n q Pt r) :
    Fig8DFRMatch qt (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hrr : ∀ rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote, ShiftedRrOK ℓ n rr →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr))) := by
    intro rr hok
    rcases rr with ⟨⟩ | ⟨ep, i, msg?⟩
    · exact fig8DFROutBound_arm1_rejected w n q
    · obtain ⟨hep, hi, hm⟩ := hok
      cases msg? with
      | none => exact fig8DFROutBound_arm1_accepted_none hep hi
      | some m =>
          rcases m with ⟨⟨pn, pqmsg, salt, addrs?⟩, pl⟩
          have hm' := hm _ rfl
          dsimp only [ShiftedOutMsgOK, optBytesLen, serCap] at hm'
          refine fig8DFROutBound_arm1_accepted_some hep hi ?_
          cases addrs? <;> dsimp only at hm' ⊢ <;> omega
  have hct : ∀ hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, ShiftedCtOK ℓ hc →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc)) := by
    rintro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ ⟨hep, hi, hct⟩
    exact fig8DFROutBound_arm0_of_ctLen t? hep hi hPt (by dsimp only at hct; rw [hbc] at hct; omega)
  refine fig8AdaptRDF_match_and_outBound qt r
    (fun hc heq => hct hc ((heq ▸ hr) hc rfl)) (fun hc heq => hct hc ((heq ▸ hr) hc rfl))
    (fun rr heq => hrr rr ((heq ▸ hr) rr rfl)) (fun rr heq => hrr rr ((heq ▸ hr) rr rfl))
    ?_ (fun rr heq => hrr rr ((heq ▸ hr) rr rfl))
  intro ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩ heq
  rw [heq] at hr; obtain ⟨htc, hab, hvs, hnat, hsum⟩ := hr _ rfl
  exact ⟨hab, fig8DFROutBound_arm2_of_skippedSum hPt hvs htc
    (Nat.lt_of_le_of_lt htc (show 2 * q + 4 < 2 ^ 60 by omega)) hnat hsum⟩

section ModeCfgHelpers

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}

omit [BitCodec Pt] in
/-- Opaque-`M`, `OutMsgOK`-polymorphic `RecvOutPost → RrOK ∧ GsOK ∧ HsPost` bridge (CKA & PRNG). -/
theorem recvOutPost_imp_rr {idOf : Party → IdentityKey} {B0 : ℕ}
    {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty (ckaSrcSig ℓ Pt)} {q j : ℕ}
    {VpPost : (mapTy M.fSort (vpTblTy (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT))).denote → Prop}
    {HsPost : (mapTy M.fSort hsT).denote → Prop} {RecOK : (mapTy M.fSort cRecTy).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    (hq : q < 2 ^ 40)
    {es0 : (mapTy M.fSort (esTy (vpTblTy (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT)) hsT)).denote}
    {res : (mapTy M.fSort (.prod (.opt (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
      (esTy (vpTblTy (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT)) hsT))).denote}
    (h : RecvOutPost (I := I) M (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
      VpPost HsPost RecOK OutMsgOK es0 res)
    (RrOK : (mapTy M.fSort (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote → Prop)
    (hInl : RrOK (.inl ()))
    (hInr : ∀ ep i mOut, ep < 2 ^ 60 → i < 2 ^ 60 →
      (∀ m, mOut = some m → OutMsgOK ep i m) → RrOK (.inr (ep, i, mOut))) :
    (∀ rr, res.1 = some rr → RrOK rr) ∧
      GsOK M.fSort (2 * q + 6) (j + 1) ((q + 1) * (maxForwardJumps + 1)) (2 * (j + 1))
        VpPost RecOK res.2.1 ∧ HsPost res.2.2.1 := by
  have ⟨hEp60, hMa60⟩ := maxAcc_lt_pow60 hq
  refine ⟨fun rr hrr => ?_, h.1.mono le_rfl (Nat.le_succ j) le_rfl
      (Nat.mul_le_mul_left 2 (Nat.le_succ j)) (fun _ hv => hv), h.2.1⟩
  rcases rr with ⟨⟩ | ⟨ep, i, mOut⟩
  · exact hInl
  · obtain ⟨hep, hi, hm⟩ := h.2.2.2.2.2 ep i mOut hrr
    exact hInr ep i mOut (hep.trans_lt hEp60) (hi.trans_lt hMa60) hm

/-- Shared `modeCfgEC` `challMsgE` op-free / fits / payload-preserving certificate. -/
theorem modeCfgEC_challMsg_props
    {O₁ : Ops (ckaSrcSig ℓ Pt)} {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    (mo : Mode) (MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop)
    {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (tE : Expr O₁ Γ' .nat) (bE : Expr O₁ Γ' .bool)
    (m0E m1E : Expr O₁ Γ' (.base .msg))
    (hbNo : ExprOps (fun _ => False) bE) (hm0No : ExprOps (fun _ => False) m0E)
    (hm1No : ExprOps (fun _ => False) m1E) :
    ExprOps (fun _ => False) ((modeCfgEC O₁ mo).challMsgE tE bE m0E m1E) ∧
    (∀ ρ, exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M bE) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M m0E) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M m1E) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M ((modeCfgEC O₁ mo).challMsgE tE bE m0E m1E)) ρ) ∧
    (∀ ρ, MsgOK ((compilePureAuxExpr M m0E).eval ρ) → MsgOK ((compilePureAuxExpr M m1E).eval ρ) →
      MsgOK ((compilePureAuxExpr M ((modeCfgEC O₁ mo).challMsgE tE bE m0E m1E)).eval ρ)) := by
  refine ⟨⟨hbNo, hm1No, hm0No⟩, fun ρ hb hm0 hm1 => ?_, fun ρ hm0 hm1 => ?_⟩
  · dsimp only [modeCfgEC, compilePureAuxExpr, exprFitsW]
    refine ⟨hb, ?_⟩; cases (compilePureAuxExpr M bE).eval ρ <;> assumption
  · dsimp only [modeCfgEC, compilePureAuxExpr, Expr.eval]
    cases (compilePureAuxExpr M bE).eval ρ <;> assumption

section ModeZero
variable {K : MlKem} {decT : PublicKey → Option Pt} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {O₁ : Ops (ckaSrcSig ℓ Pt)} {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}

theorem modeCfgEC_injectFull_zero
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    (mo : Mode) (htStarFit : Fits w mo.tStar) {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
    (tE : Expr O₁ Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop}
    (htNo : ExprOps (fun _ => False) tE)
    (htFit : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M tE) ρ) :
    SessOK w (aEnc ℓ Pt) A Wd P'
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ((modeCfgEC O₁ mo).injectFullE tE)))
      (fun _ _ => True) 0 :=
  modeCfgEC_injectFullE_sessOK (I := I) M mo htStarFit
    (pureAux_of_noOps (I := I) (enc := aEnc ℓ Pt) (Q := fun _ _ => True) M tE htNo htFit (fun _ _ _ => trivial))

theorem modeCfgEC_challOK_zero
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    (mo : Mode) (htStarFit : Fits w mo.tStar) {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
    (tE : Expr O₁ Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop}
    (htNo : ExprOps (fun _ => False) tE)
    (htFit : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M tE) ρ) :
    SessOK w (aEnc ℓ Pt) A Wd P'
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ((modeCfgEC O₁ mo).challOKE tE)))
      (fun _ _ => True) 0 :=
  modeCfgEC_challOKE_sessOK (I := I) M mo htStarFit
    (pureAux_of_noOps (I := I) (enc := aEnc ℓ Pt) (Q := fun _ _ => True) M tE htNo htFit (fun _ _ _ => trivial))

end ModeZero
end ModeCfgHelpers

section KitTripleFunctor

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {O₁ : Ops (ckaSrcSig ℓ Pt)}
  {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}

local notation "KReI" hw64:max =>
  sessReI ℓ w Pt W C K Dh encPt encT decT lam I (pos_of_ge64 hw64)
local notation "KCod" =>
  CryptoGames.CKA.ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "KM[" opM "," sampM "," qM "]" =>
  (PureAuxBundle.mk (S₁ := ckaSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (O₁ := O₁)
    (O₂ := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I₁ := I₁) (I₂ := withAtomicSmp I)
    (auxT := Ty.prod IdKey IdKey) (fSortCKA ℓ Pt) opM sampM qM)

/-- Shared `KitSessTriple` functor for compiled `ckaDFToFig8Adapters` reductions (CKA, CKA_u, PRNG, PRNG_u, dummy). -/
theorem ckaDF_kitSessTriple_of {n q xDI xDS xDF Binit Bstep : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (KReI hw64)} (hfin : GsuppFiniteAll (KReI hw64) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8DFG Pt ℓ) KCod .unit .unit .bool .bool)
    (Reach : ℕ → ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) → Prop)
    (Qinit : Unit × (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop)
    (Pst : ℕ → (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop)
    (Qc : ℕ → (fig8SrcRDFT ℓ Pt).denote × (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop)
    (hReachVal : ∀ k s, k ≤ q → Reach k s →
      ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey)) s)
    (hInit : SessOK (I := KReI hw64) w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun (ρ : Env [.unit, .prod IdKey IdKey]) => envHd (envTl ρ) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam I (pos_of_ge64 hw64)
        (compilePureAuxComp KM[opMacro, sampMacro, queryMacro] R.init))
      (fun _ y => Qinit y) Binit)
    (hInitPost : ∀ s, Qinit ((), s) →
      ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
        (s, (idOf .A, idOf .B)) → Reach q (s, (idOf .A, idOf .B)))
    (hBinit : 560000 + Binit ≤ xDI)
    (hReachSt : ∀ k s aux, k < q → Reach (k + 1) (s, aux) →
      Pst (q - (k + 1)) s ∧ aux = (idOf .A, idOf .B))
    (hHandle : ∀ j < q, ∀ qt : (Fig8DFG Pt ℓ).Domain, outerDFQinOf Pt ℓ w n qt →
      SessOK (I := KReI hw64) w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun (ρ : Env [mapTy (fSortCKA ℓ Pt) R.σ, fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
          Pst j (envHd ρ) ∧ envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt) ∧
          envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
        (kitLiftC C K Dh encPt encT decT lam I (pos_of_ge64 hw64)
          (compilePureAuxComp KM[opMacro, sampMacro, queryMacro] R.handle))
        (fun _ y => Qc j y) Bstep)
    (hHandlePost : ∀ k < q, ∀ qt r s', Qc (q - (k + 1)) (r, s') →
      ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
        (s', (idOf .A, idOf .B)) →
      Reach k (s', (idOf .A, idOf .B)) ∧
        Fig8DFRMatch qt (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)))
    (hBstep : Bstep ≤ xDS)
    (hFin : ∀ k ≤ q,
      SessOK (I := KReI hw64) w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (kitLiftC C K Dh encPt encT decT lam I (pos_of_ge64 hw64)
          (compilePureAuxRed KM[opMacro, sampMacro, queryMacro]
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).finish)
        (fun _ _ => True) xDF) :
    KitSessTriple hw64 hw192 hfin qc
      (compilePureAuxRed KM[opMacro, sampMacro, queryMacro]
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      Reach (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q xDI xDS xDF := by
  refine { reachVal := hReachVal, init := ?_, handle := ?_, fin := hFin }
  · have hL := ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam I
      (hw0 := pos_of_ge64 hw64) idOf opMacro sampMacro queryMacro R (Pin := fun _ => True)
      (Qout := fun y => y.2.2 = (idOf .A, idOf .B) ∧ Qinit ((), y.2.1))
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam I hw64 hw192 RAMMacros.none idOf hfin qc)
      hInit (fun _ h => ⟨rfl, h⟩)
    exact (sessOK_with_valFitsW hL).conseq (fun _ h => h)
      (fun _ ⟨_, s, aux⟩ _ ⟨⟨haux, hq⟩, hv⟩ => by
        dsimp only at haux hq hv; subst haux; exact hInitPost s hq hv.2) hBinit
  · intro k hk qt hqt
    let j := q - (k + 1)
    have hL := ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam I
      (hw0 := pos_of_ge64 hw64) idOf opMacro sampMacro queryMacro R (Pst := Pst j)
      (q := (fig8SmCodecDF ℓ Pt).qenc qt) (Qc := fun _ y => Qc j y)
      (Qout := fun y => ∃ r, y.1 = adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt) ∧
        y.2.2 = (idOf .A, idOf .B) ∧ Qc j (r, y.2.1))
      (hHandle j (by omega) qt hqt) (fun _ r _ _ hqc => ⟨r, rfl, rfl, hqc⟩)
    exact (sessOK_with_valFitsW hL).conseq
      (fun _ ⟨hR, hqEq⟩ => let ⟨hp, ha⟩ := hReachSt k _ _ hk hR; ⟨hp, ha, hqEq⟩)
      (fun _ ⟨y1, s', aux⟩ _ ⟨⟨r, hrEq, haux, hqc⟩, hv⟩ => by
        dsimp only at hrEq haux hqc hv; subst hrEq; subst haux
        exact hHandlePost k hk qt r s' hqc hv.2) hBstep

/-- Wraps a source-level `finish` `SessOK` into `KitSessTriple.fin` via `ckaDFCompilePureAuxRed_finish_sessOK`. -/
theorem ckaDF_finish_true_of_core {xDF Bc : ℕ} (hw64 : 64 ≤ w) {A : AnsPred (KReI hw64)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (KReI hw64)}
    (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8DFG Pt ℓ) KCod .unit .unit .bool .bool)
    {P : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) → Prop}
    (hAux : ∀ s, P s → s.2 = (idOf .A, idOf .B))
    (hCore : SessOK (I := KReI hw64) w (aEnc ℓ Pt) A Wd (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam I (pos_of_ge64 hw64)
        (compilePureAuxComp KM[opMacro, sampMacro, queryMacro] R.finish))
      (fun _ _ => True) Bc) (hB : Bc ≤ xDF) :
    SessOK (I := KReI hw64) w (aEnc ℓ Pt) A Wd (fun ρ => P (envHd ρ))
      (kitLiftC C K Dh encPt encT decT lam I (pos_of_ge64 hw64)
        (compilePureAuxRed KM[opMacro, sampMacro, queryMacro]
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).finish)
      (fun _ _ => True) xDF :=
  (ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam I (hw0 := pos_of_ge64 hw64)
    idOf opMacro sampMacro queryMacro R (Pst := fun _ => True) (Qout := fun _ => True)
    (hCore.conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => ⟨trivial, hAux _ h⟩) (fun _ _ _ h => h) hB

end KitTripleFunctor

end SharedProofs

end Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg
