/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import slotPadI, slotSiteD, slotLiftE, SlotAdBound, and WireSaltCtBound appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimSlotOps  -- proof-setup: allow-public-import lifted expression combinators and pure-op bounds appear in public theorem signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import lHeaderExpr, aeadKEncExpr, aeadREncExpr, aeadKDecExpr, aeadRDecExpr appear in public signatures
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.LinkSlices
import ProofLib.Solvers

/-!
# Lifted `SlotG` Header & AEAD Expression Macros (`FsSimSlotAeadOps`)

**Not trusted.** Thin delegating facade over `FsSim2Ops.slotLiftKit` providing `SessOK` bounds for
`signalMsgEncode`, `lHeaderExpr`, and the 4 AEAD expression macros used by `slotSaltRed` and
`slotWireRed`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E.RAM (SlotG sessionRAMTimeMax)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicSymOp BV256 Comp Env Expr PlainT Ty Var atomicFsOps atomicSig
  derivedMsgKeysT slotAdT wireSaltCtT wireSignalHdrT)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr lHeaderExpr opSym)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fs2LiftKit sessOK_mono_siteD slotLiftKit)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotAdBound WireSaltCtBound
  fits_bytes_of_len fsCovPrimAns_signalMsgEncode_len slotE slotEC slotEC_sym_XQ_signalMsgEncode
  slotLiftE slotPadI slotSiteD)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (qFree_pkLitExpr slotLiftE_letE_eq
  slotLiftE_renameM slotLiftE_ret_of_qFree)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessSendMaxSlot)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps

private theorem aead_slotE_opX_le_fsSiteOpX {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (o : (atomicFsOps ℓ Pt C encT).Op)
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) :
    (slotE ℓ Pt C encT w).opX o x ≤ FsSim2Ops.fsSiteOpX ℓ Pt C encT w o x := by
  rw [show slotE ℓ Pt C encT w = _ from FsSim2Base.fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  exact FsSim2Ops.fsEMF0_opX_le_fsSiteOpX hw64 C encT o x

private def dupHdRen {S : ReductionDsl.Sig} {Γ : List (Ty S)} {a : Ty S} :
    ∀ ⦃u : Ty S⦄, Var [a, a] u → Var (a :: Γ) u
  | _, .zero => .zero
  | _, .succ .zero => .zero
  | _, .succ (.succ u) => nomatch u

private theorem sessOK_of_bind_ret_v0 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {ι : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I} {a t : Ty S}
    {c : Comp O I [a, a] t} {Q : a.denote → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W (fun _ : Env [a] => True) (.bind (.ret (.var .zero)) c)
      (fun ρ y => Q (envHd ρ) y) B) :
    SessOK w enc A W (fun ρ' : Env [a, a] => envHd ρ' = envHd (envTl ρ')) c
      (fun ρ' y => Q (envHd ρ') y) B := by
  have hPure : ∀ (x : a.denote),
      gsupp I A (pure x : OracleComp (unifSpec +
        Computational.Proofs.WordRAM.Compile.Interface.wireSpec I) a.denote) = {x} := fun x => by
    ext y; simp [gsupp]
  refine ⟨fun ρ' hp hρ' => ?_, fun ρ' hp hρ' y hy => ?_, fun ρ' hp hρ' => ?_⟩
  · rcases ρ' with _ | ⟨x, _ | ⟨x', _ | _⟩⟩; change x = x' at hp; subst hp
    exact ((h.fits (.cons x .nil) trivial ⟨hρ'.1, trivial⟩).2 x
      (by simp [wireEval, Expr.eval, hPure])).2
  · rcases ρ' with _ | ⟨x, _ | ⟨x', _ | _⟩⟩; change x = x' at hp; subst hp
    exact h.post (.cons x .nil) trivial ⟨hρ'.1, trivial⟩ y
      (by simpa [wireEval, Expr.eval, Env.get] using hy)
  · rcases ρ' with _ | ⟨x, _ | ⟨x', _ | _⟩⟩; change x = x' at hp; subst hp
    have hd := h.dyn (.cons x .nil) trivial ⟨hρ'.1, trivial⟩
    simpa [dynX, exprWork, Expr.eval, Env.get, wireEval, hPure] using hd

public section

theorem slotLiftE_signalMsgEncode {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.signalMsgEncode.dom ℓ Pt)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT a)
      (fun _ x => 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧ x.2.2.1.length ≤ 96 ∧
        ∀ ad ∈ x.2.2.2.1, ad.length ≤ 128) Ba) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (opSym ℓ Pt C encT .signalMsgEncode a))
      (fun _ raw => 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16) (Ba + (4000 * ℓ + 2 ^ 24)) := by
  let g : (slotPadI ℓ Pt C encT w hw0).Tag := .inl (.inl ⟨.inr (.inr .signalMsgEncode), rfl⟩)
  change SessOK _ _ _ _ _ (.bind (slotLiftE hw0 C encT a)
    (.bind (.query (I := slotPadI ℓ Pt C encT w hw0) g (.var .zero)) (.ret (.var .zero)))) _ _
  have hAns : ∀ x raw, fsSlotPadA ℓ Pt C encT w hw0 n g x raw →
      Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w (aEnc ℓ Pt)
        (AtomicSymOp.signalMsgEncode.cod ℓ Pt) raw ∧ 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16 :=
    fun _ raw hr => let hlen := fsCovPrimAns_signalMsgEncode_len (n := n) (C := C) (encT := encT) rfl raw hr
      ⟨fits_bytes_of_len hWin hℓ hW raw (by unfold sessQueryMaxSlot; omega), hlen⟩
  have hq : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env ((slotPadI ℓ Pt C encT w hw0).dom g :: Γ) =>
        P (envTl ρ') ∧ 9 * (envHd ρ').2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
          (envHd ρ').2.2.1.length ≤ 96 ∧ ∀ ad ∈ (envHd ρ').2.2.2.1, ad.length ≤ 128)
      (.query (I := slotPadI ℓ Pt C encT w hw0) g (.var .zero))
      (fun _ raw => 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16) (0 + (4000 * ℓ + 2 ^ 24)) :=
    ⟨fun ρ' _ _ => ⟨trivial, fun raw hr => by cases ρ' with | cons x _ => exact (hAns x raw hr).1⟩,
     fun ρ' _ _ raw hr => by
       cases ρ' with | cons x _ =>
         exact (hAns x raw (gsupp_query_inr_subset (fsSlotPadA ℓ Pt C encT w hw0 n) g x hr)).2,
     fun ρ' hp _ => by
       cases ρ' with | cons x _ =>
         dsimp only [dynX, exprWork, slotSiteD]
         exact Nat.add_le_add le_rfl (slotEC_sym_XQ_signalMsgEncode (n := n) hw0 C encT rfl x
           hp.2.1 hp.2.2.1 hp.2.2.2)⟩
  have hret : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ'' : Env ((slotPadI ℓ Pt C encT w hw0).cod g :: (slotPadI ℓ Pt C encT w hw0).dom g :: Γ) =>
        (P (envTl (envTl ρ'')) ∧ 9 * (envHd (envTl ρ'')).2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
          (envHd (envTl ρ'')).2.2.1.length ≤ 96 ∧ ∀ ad ∈ (envHd (envTl ρ'')).2.2.2.1, ad.length ≤ 128) ∧
          9 * (envHd ρ'').length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (.ret (.var .zero)) (fun _ raw => 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16) 0 :=
    SessOK.ret _ _ (fun _ _ _ => trivial) (fun ρ'' hp _ => by cases ρ''; exact hp.2)
      (fun _ _ _ => le_refl 0)
  have hinner : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env ((slotPadI ℓ Pt C encT w hw0).dom g :: Γ) =>
        P (envTl ρ') ∧ 9 * (envHd ρ').2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
          (envHd ρ').2.2.1.length ≤ 96 ∧ ∀ ad ∈ (envHd ρ').2.2.2.1, ad.length ≤ 128)
      (.bind (.query (I := slotPadI ℓ Pt C encT w hw0) g (.var .zero)) (.ret (.var .zero)))
      (fun _ raw => 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16) (0 + (4000 * ℓ + 2 ^ 24) + 0) :=
    SessOK.bind hq hret
  have hAll : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (.bind (slotLiftE hw0 C encT a)
        (.bind (.query (I := slotPadI ℓ Pt C encT w hw0) g (.var .zero)) (.ret (.var .zero))))
      (fun _ raw => 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16) (Ba + (0 + (4000 * ℓ + 2 ^ 24) + 0)) :=
    SessOK.bind ha hinner
  exact hAll.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

section ConcreteMacros

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_lHeaderExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
    (haq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) aE = true)
    {P : Env Γ → Prop} {Ba : ℕ}
    (ha : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) aE ρ ∧ exprWork (slotE ℓ Pt C encT w).opX aE ρ ≤ Ba) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (lHeaderExpr ℓ Pt C encT aE))
      (fun ρ h => h.2.1 = (aE.eval ρ).2.2.2.1 ∧ h.2.2 = (aE.eval ρ).2.2.2.2.2)
      (Ba + 2 ^ 21) := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n
  have hA : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT aE) (fun ρ v => v = aE.eval ρ) Ba :=
    slotLiftE_ret_of_qFree hw0 C encT haq (fun ρ hp hρ => (ha ρ hp hρ).1)
      (fun _ _ _ => rfl) (fun ρ hp hρ => (ha ρ hp hρ).2)
  have h0 := sessOK_mono_siteD K.hfin (W₁ := slotSiteD ℓ Pt C encT w hw0 n) (W₂ := K.siteD)
    (aead_slotE_opX_le_fsSiteOpX hWin.1 C encT) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (K.liftE_lHeaderExpr_ok (Γ := [slotAdT]) (P := fun _ => True) (Ba := 0)
      hWin ⟨ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW (.var .zero) rfl (fun _ _ _ => ⟨trivial, le_rfl⟩))
  have hq0 : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) = false := by
    dsimp only [lHeaderExpr, qFree, ReductionDsl.FsAtomicOps.opPure,
      ReductionDsl.FsAtomicOps.opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hqA : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (lHeaderExpr ℓ Pt C encT aE) = false := by
    dsimp only [lHeaderExpr, qFree, ReductionDsl.FsAtomicOps.opPure,
      ReductionDsl.FsAtomicOps.opPtEncPk]; rw [qFree_pkLitExpr, haq]; rfl
  dsimp only [lHeaderExpr] at h0 hq0 hqA ⊢
  rw [K.liftE_letE_eq _ _ hq0] at h0
  change SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
    _ (.bind (.ret (.var .zero)) (slotLiftE hw0 C encT _)) _ _ at h0
  have hBody0 := sessOK_of_bind_ret_v0
    (Q := fun (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
      h.2.1 = a.2.2.2.1 ∧ h.2.2 = a.2.2.2.2.2)
    (h0.conseq (fun _ _ => trivial) (fun ρ _ _ hy => by cases ρ; exact hy) (Nat.zero_add _).le)
  have hBody : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun _ : Env (slotAdT :: Γ) => True)
      ((slotLiftE hw0 C encT _).renameM (dupHdRen (Γ := Γ) (a := slotAdT)))
      (fun ρ' (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
        h.2.1 = (envHd ρ').2.2.2.1 ∧ h.2.2 = (envHd ρ').2.2.2.2.2) (2 ^ 21) :=
    hBody0.renameM (dupHdRen (Γ := Γ) (a := slotAdT)) fun ρ' _ hρ' => by
      cases ρ' with
      | cons x _ =>
        refine ⟨.cons x (.cons x .nil), rfl, ⟨hρ'.1, hρ'.1, trivial⟩, ?_, fun _ hy => hy⟩
        intro _ v; cases v with
        | zero => rfl
        | succ v' => cases v' with | zero => rfl | succ u => exact nomatch u
  rw [← slotLiftE_renameM hw0 C encT (dupHdRen (Γ := Γ) (a := slotAdT))] at hBody
  rw [slotLiftE_letE_eq hw0 C encT _ _ hqA]
  have hBody' : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT :: Γ) => P (envTl ρ') ∧ envHd ρ' = aE.eval (envTl ρ'))
      (slotLiftE hw0 C encT _)
      (fun ρ' (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
        h.2.1 = (aE.eval (envTl ρ')).2.2.2.1 ∧ h.2.2 = (aE.eval (envTl ρ')).2.2.2.2.2) (2 ^ 21) :=
    hBody.conseq (fun _ _ => trivial) (fun ρ' _ hp h' => by
      cases ρ' with
      | cons a ρ =>
        exact ⟨h'.1.trans (congrArg (fun x => x.2.2.2.1) hp.2),
          h'.2.trans (congrArg (fun x => x.2.2.2.2.2) hp.2)⟩) le_rfl
  exact (SessOK.bind (Qb := fun ρ (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
      h.2.1 = (aE.eval ρ).2.2.2.1 ∧ h.2.2 = (aE.eval ρ).2.2.2.2.2) hA hBody').conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl

private theorem slotMono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hw64 : 64 ≤ w)
    (h : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotLiftKit ℓ Pt C encT w hw0 n).siteD P c Q B) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P c Q B :=
  sessOK_mono_siteD (slotLiftKit ℓ Pt C encT w hw0 n).hfin
    (W₁ := slotSiteD ℓ Pt C encT w hw0 n) (W₂ := (slotLiftKit ℓ Pt C encT w hw0 n).siteD)
    (aead_slotE_opX_le_fsSiteOpX hw64 C encT) (fun _ _ => le_rfl) (fun _ _ => le_rfl) h

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadKEncExpr_ok (idOf : Party → IdentityKey) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (slotLiftE hw0 C encT (aeadKEncExpr ℓ Pt C encT idOf))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c) (20000 * ℓ + 2 ^ 27) :=
  slotMono hw0 C encT hWin.1 ((slotLiftKit ℓ Pt C encT w hw0 n).liftE_aeadKEncExpr_ok_tight
    hWin ⟨ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadREncExpr_ok (idOf : Party → IdentityKey) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (slotLiftE hw0 C encT (aeadREncExpr ℓ Pt C encT idOf))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c) (20000 * ℓ + 2 ^ 28) :=
  slotMono hw0 C encT hWin.1 ((slotLiftKit ℓ Pt C encT w hw0 n).liftE_aeadREncExpr_ok_tight
    hWin ⟨ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadKDecExpr_ok (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (slotLiftE hw0 C encT (aeadKDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) :=
  slotMono hw0 C encT hWin.1 ((slotLiftKit ℓ Pt C encT w hw0 n).liftE_aeadKDecExpr_ok_tight
    hWin ⟨ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf cap hcap)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadRDecExpr_ok (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (slotLiftE hw0 C encT (aeadRDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 27) :=
  slotMono hw0 C encT hWin.1 ((slotLiftKit ℓ Pt C encT w hw0 n).liftE_aeadRDecExpr_ok_tight
    hWin ⟨ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf cap hcap)

end ConcreteMacros

end

end Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
