/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst  -- proof-setup: allow-public-import RedFSAuth4ArmCert, Fig8SimPkg, FsAuthHandleGoal, and router/slice types appear in exported signatures
import Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjA
import Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjB

/-!
# Unconditional `#47` (`redFSAuth`) `Fig8SimPkg` & Closure (`Session/RedFSAuthInst`, C7C)

**Not trusted.** Wires `SessRestRegimeRedFSAuthDlIjB.redFSAuth_hDlIj_of_router` together with
`RedFSAuthPkgInst.routerQueryCert_fsAuth`, `fsAuth_dlIj_budget_le_fig8XS`, and
`redFSAuth_fig8SimPkg_of_dlIj` to close leaf **`#47` (`redFSAuth`, `SESS-FIG8-8`)** unconditionally
at `(fig8XI ℓ q, fig8XS ℓ n q, fig8XF)`, plus the Regime A (`ℓ = 999999`) `RAMWidthOK` witness.

LEAVES: `#47` (`redFSAuth`, `SESS-FIG8-8`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthInst

open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XF fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr (FsAuthHandleGoal fsAuth_wd_cs_le)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst (fsAuthRouterQBudget
  fsAuth_dlIj_budget_le_fig8XS fsAuth_rInv_of fsAuth_rInv_to fsAuth_wd_dl_le fsAuth_wd_ij_le
  redFSAuthDlIjRecvBOfCap redFSAuth_fig8SimPkg_of_dlIj routerQueryCert_fsAuth)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (fsAuthCapIn lPubOfExpr_eval_bytes_sum_le
  localRouterOut_dl_idx_le localRouterOut_ij_idx_le)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (fits_maxWNat)
open Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjA (MsgOutOK
  msgOutOK_of_bytes_sum)
open Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjB (fsCertAns_dl_bounds
  fsCertAns_ij_bounds redFSAuth_hDlIj_of_router)

/-- **Completely closed `hDlIj` for `#47 redFSAuth`** at `fig8XS ℓ n q`. -/
theorem redFSAuth_hDlIj_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨ (∃ p c, tq = .inl (.inr (p, c)))) →
      FsAuthHandleGoal ℓ n q hWin hLawfulPt C K idA idB Dh encPt encT decT lam
        stage la j qep' tL t k (fig8XS ℓ n q) tq := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by omega)
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hMax192 : ∀ k, k ≤ RouterMacroCerts.maxWNat w → k < 2 ^ 192 := fun _ hk =>
    lt_of_le_of_lt hk (lt_of_lt_of_le (fits_maxWNat (pos_of_ramWordWindow hWin)) hpow192)
  have hSerCap : ∀ ser : Bytes, (BitCodec.encode ser).length ≤ sessQueryMaxF8 ℓ n →
      9 * ser.length + 1 ≤ fsAuthCapIn ℓ n := fun ser hser => by
    rw [bv8List_encode_length] at hser; dsimp only [sessQueryMaxF8, fsAuthCapIn] at hser ⊢; omega
  have mkPost : ∀ {u idx : ℕ} {ser : Bytes} {mo}, u < 2 * q →
      (BitCodec.encode ser).length ≤ sessQueryMaxF8 ℓ n →
      idx ≤ (u + 1) * (maxForwardJumps + 1) →
      (∀ pv pl, mo = some (pv, pl) →
        pv.2.1.length + Fig8ProtoLen.optBytesLen pv.2.2.2 ≤ ser.length + 8) →
      idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg) := fun hu hser hi hmsg => by
    refine ⟨(hi.trans (Nat.mul_le_mul_right _ (by omega))).trans (le_max_left _ _),
      fun ⟨pv, pl⟩ hm => ?_⟩
    rw [bv8List_encode_length] at hser; dsimp only [sessQueryMaxF8] at hser
    exact msgOutOK_of_bytes_sum (hmsg pv pl hm) (by omega)
  exact redFSAuth_hDlIj_of_router hWin hℓ hW hLawfulPt hPt768 C K idA idB Dh encPt encT decT lam
    stage la j qep' tL t hqep' htL
    (routerQueryCert_fsAuth hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
      stage la j qep' tL t hqep' ht hj)
    fsAuth_rInv_of fsAuth_rInv_to
    (fun _ hu _ _ => ⟨hu, fun _ => fsAuth_wd_cs_le hWin hLawfulPt C K Dh encPt encT decT lam,
      fun _ => trivial⟩)
    (fun _ hu x _ hhdr hser hLoc =>
      ⟨hu, fun _ => fsAuth_wd_dl_le hWin hLawfulPt hPt768 C K Dh encPt encT decT lam x.2
          (lt_of_lt_of_le hhdr hpow192) (hMax192 _ hLoc.2.1) (hSerCap _ hser),
       fun _ => hLoc⟩)
    (fun _ hu x _ hhdr hser hLoc =>
      ⟨hu, fun _ => fsAuth_wd_ij_le hWin hLawfulPt hPt768 C K Dh encPt encT decT lam x.2
          (lt_of_lt_of_le hhdr hpow192) (hMax192 _ hLoc.2.1) (hSerCap _ hser),
       fun _ => hLoc⟩)
    (fun _ hu x y1 hser hQP idx mo hy => by
      rcases hQP.2 with ⟨_, hCert⟩ | ⟨_, hLoc⟩
      · subst hy; obtain ⟨hi, hm⟩ := fsCertAns_dl_bounds x.2 hCert; exact ⟨hi.trans (le_max_right _ _), hm⟩
      · exact mkPost hu hser (localRouterOut_dl_idx_le hLoc hy) fun pv pl hm =>
          lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hLoc.2 idx pv pl (hm ▸ hy)))
    (fun _ hu x y1 hser hQP idx mo hy => by
      rcases hQP.2 with ⟨_, hCert⟩ | ⟨_, hLoc⟩
      · subst hy; obtain ⟨hi, hm⟩ := fsCertAns_ij_bounds x.2 hCert; exact ⟨hi.trans (le_max_right _ _), hm⟩
      · exact mkPost hu hser (localRouterOut_ij_idx_le hLoc hy) fun pv pl hm =>
          lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hLoc.2 idx pv pl (hm ▸ hy)))
    (fsAuth_dlIj_budget_le_fig8XS (cIn := 2 ^ 22) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) (idsOf idA idB) hWin hℓ (by norm_num))

/-- **Unconditional `Fig8SimPkg` for `#47 redFSAuth`**. -/
noncomputable def redFSAuth_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q + 1) (stage la : Bool) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redFSAuth stage la j tL t) :=
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hlen⟩ := hPtF; fun p => (hlen p).trans_le hk
  redFSAuth_fig8SimPkg_of_dlIj hWin hℓ hW hLawfulPt hPtF C K idA idB Dh encPt encT decT lam
    tL htL t ht j hj stage la fun qep' hqep' htL' ht' =>
      redFSAuth_hDlIj_closed hWin hℓ hW hLawfulPt hPt512 C K idA idB Dh encPt encT decT lam
        stage la j qep' tL t hqep' htL' ht' hj

/-- Kernel-checked `RAMWidthOK` witness for **Regime A at `ℓ = 999999`**. -/
theorem redFSAuth_regimeA_maxℓ_hW :
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) := by
  dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide

end Computational.Proofs.WordRAM.Session.RedFSAuthInst
