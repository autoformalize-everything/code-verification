/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import FsMultiRouterBudget, SaltSlotInv, RouterHooks, and macro SessOK certificates appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import WireBij and sessWireAnsA appear in mkFig8CapHooks_sound_of_sessWireAnsA
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA_at appears in exported fsChalAnsA_routerHooks_sound
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Native.SessLay

/-!
# Concrete `RouterHooks.Sound` & Salt-Slot Helpers (`SlotOtccaSessOK`)

**Not trusted.** Provides:
1. Concrete `LiftOpHooks.Sound` instantiation (`mkFig8CapHooks_sound_of_sessWireAnsA`).
2. Structural `liftReE` & `compilePureExpr` combinators (`SessOK.liftReE_{some,not,and,iteU,caseOpt}`,
   `SessOK.liftPureOp`, `liftFsExpr_renameM`, `sessOK_of_false`).
3. Salt-slot sampler bounds and shape helpers (`BaseSampBounds`, `saltSlotShp`,
   `sat_saltSlotShp_of_inv`, `slotOtccaCodSat`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRangeCodec)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSymOp BV128 BV256 Comp Env Expr Iface Ops
  OTCCATag PlainT Sig Ty UniformSamplerTag Var atomicFig8Ops atomicFsOps atomicSessionOps
  atomicSig derivedMsgKeysT fsaeadHeaderIface liftRen slotAdT slotOtccaTargetIface U32 wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureExpr mapPureCtx)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (liftFsExpr saltSlotStAtomTy)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsE ptStbl sessBaseIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (mkFig8CapHooks mkFig8OpHooks_sound)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftWk1 SessOK.ret_dest
  SessOK.wk1 liftRe_rename_aux)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (SaltSlotInv ofCaps sat_bv128 sat_bv256
  sat_pk sat_plain sat_u32 slotAdShp wireSaltCtShp SessOK.liftReE_letE SessOK.liftReE_renameM)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)

/-! ## 1. General `SessOK` & Fixed-Sort `ValFitsW` Helpers -/

section Helpers

/-- Vacuous `SessOK` under an unsatisfiable precondition (`0` cost). -/
theorem sessOK_of_false {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} (hf : ∀ ρ, P ρ → False) :
    SessOK w enc A Wd P cm Q 0 where
  fits ρ hp _ := (hf ρ hp).elim
  post ρ hp _ _ _ := (hf ρ hp).elim
  dyn ρ hp _ := (hf ρ hp).elim

/-- `Sat` for `Pt` under explicit bit-length bound. -/
theorem sat_pt_of_len {ℓ K : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ K) (p : Pt) :
    Sat (aEnc ℓ Pt) ReductionDsl.PtT (K + 2, K) p :=
  ⟨by change 1 ≤ K + 2; omega, hPt p⟩

theorem valFitsW_bytes_of_len {ℓ w K : ℕ} {Pt : Type} [BitCodec Pt] (hK : Fits w K)
    (b : ℕ+) (bs : Bytes) (h : (BitCodec.encode bs).length ≤ K) :
    ValFitsW w (aEnc ℓ Pt) (ReductionDsl.B b) bs ∧
      Sat (aEnc ℓ Pt) (ReductionDsl.B b) (K + 2, K) bs := by
  have hlen := aEnc_bytes_length ℓ Pt b bs
  have h9 : 9 * bs.length + 1 ≤ K := by rw [← hlen]; exact h
  have hblk : (bs.length + (b : ℕ) - 1) / (b : ℕ) ≤ bs.length := by
    rcases Nat.eq_zero_or_pos bs.length with hz | _
    · rw [hz]; exact Nat.le_of_eq (Nat.div_eq_of_lt (by have := b.pos; omega))
    · have h1 : bs.length + (b : ℕ) - 1 < (bs.length + 1) * (b : ℕ) := by
        have := Nat.le_mul_of_pos_right bs.length b.pos
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul b.pos).mpr h1)
  exact ⟨lt_of_le_of_lt h hK,
    ⟨by change (bs.length + (b : ℕ) - 1) / (b : ℕ) ≤ K + 2; omega, h⟩⟩

theorem valFitsW_bv256 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (h : 256 < 2 ^ w) (v : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) BV256 v := by
  change (BitCodec.encode v).length < 2 ^ w; rw [encode_bitvec_len 256 v]; exact h

theorem valFitsW_bv128 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (h : 128 < 2 ^ w) (v : BitVec 128) :
    ValFitsW w (aEnc ℓ Pt) BV128 v := by
  change (BitCodec.encode v).length < 2 ^ w; rw [encode_bitvec_len 128 v]; exact h

theorem valFitsW_u32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (h : 32 < 2 ^ w) (v : BitVec 32) :
    ValFitsW w (aEnc ℓ Pt) U32 v := by
  change (BitCodec.encode v).length < 2 ^ w; rw [encode_bitvec_len 32 v]; exact h

theorem valFitsW_pk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (h : 256 < 2 ^ w) (v : PublicKey) :
    ValFitsW w (aEnc ℓ Pt) ReductionDsl.PK v := by
  change (BitCodec.encode v.bytes).length < 2 ^ w; rw [vector_bv8_length]; exact h

theorem valFitsW_plain {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (h : 8 * ℓ < 2 ^ w)
    (v : (PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    ValFitsW w (aEnc ℓ Pt) PlainT v := by
  change (BitCodec.encode v).length < 2 ^ w; rw [vector_bv8_length]; exact h

theorem valFitsW_pt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {K : ℕ}
    (hK : Fits w K) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ K) (p : Pt) :
    ValFitsW w (aEnc ℓ Pt) ReductionDsl.PtT p :=
  lt_of_le_of_lt (hPt p) hK

end Helpers

/-! ## 2. Concrete `RouterHooks.Sound` from `sessWireAnsA` -/

section ConcreteHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [SampleableType Pt] [OracleRangeCodec W] in
private theorem sym_htblA_tuple
    {capPrim capNat : ℕ} (hK512 : 512 ≤ capPrim) (hKfit : Fits w capPrim)
    (sm : AtomicSymOp)
    (hsm : sm = .sessionRootCreateChain ∨ sm = .chainStep ∨ sm = .deriveMsgKeys)
    (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam
      (.inl (.inl (.inl (.inr (.inr sm)))))).isSome = true)
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom (.inl (.inr (.inr sm)))).denote)
    (y : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam
      (.inl (.inl (.inl (.inr (.inr sm)))))).get h).raw).denote) :
    ValFitsW w (aEnc ℓ Pt) _ y ∧
      Sat (aEnc ℓ Pt) _
        (ofCapAndNat capPrim capNat
          ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod (.inl (.inr (.inr sm)))))
        ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam
          (.inl (.inl (.inl (.inr (.inr sm)))))).get h).postE []).eval
          (.cons y (.cons x .nil))) := by
  have h512w : 512 < 2 ^ w := lt_of_le_of_lt hK512 hKfit
  have h256w : 256 < 2 ^ w := lt_trans (by decide) h512w
  have h128w : 128 < 2 ^ w := lt_trans (by decide) h512w
  have h32w : 32 < 2 ^ w := lt_trans (by decide) h512w
  have h256k : 256 ≤ capPrim := le_trans (by decide) hK512
  have h128k : 128 ≤ capPrim := le_trans (by decide) hK512
  have h32k : 32 ≤ capPrim := le_trans (by decide) hK512
  rcases hsm with rfl | rfl | rfl
  · let y' : Option (BitVec 256 × BitVec 256) := y
    change ValFitsW w (aEnc ℓ Pt) (.opt (.prod BV256 BV256)) y' ∧
      Sat (aEnc ℓ Pt) (.opt (.prod BV256 BV256)) ((capPrim + 2, capPrim), (capPrim + 2, capPrim)) y'
    rcases y' with _ | ⟨a, b⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨⟨valFitsW_bv256 h256w a, valFitsW_bv256 h256w b⟩,
        ⟨sat_bv256 h256k a, sat_bv256 h256k b⟩⟩
  · let y' : Option ((BitVec 256 × BitVec 32) × BitVec 256) := y
    change ValFitsW w (aEnc ℓ Pt) (.opt (.prod (.prod BV256 U32) BV256)) y' ∧
      Sat (aEnc ℓ Pt) (.opt (.prod (.prod BV256 U32) BV256))
        (((capPrim + 2, capPrim), (capPrim + 2, capPrim)), (capPrim + 2, capPrim)) y'
    rcases y' with _ | ⟨⟨a, b⟩, c⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨⟨⟨valFitsW_bv256 h256w a, valFitsW_u32 h32w b⟩, valFitsW_bv256 h256w c⟩,
        ⟨⟨sat_bv256 h256k a, sat_u32 h32k b⟩, sat_bv256 h256k c⟩⟩
  · let y' : BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32 := y
    change ValFitsW w (aEnc ℓ Pt) (.prod BV256 (.prod BV256 (.prod BV128 U32))) y' ∧
      Sat (aEnc ℓ Pt) (.prod BV256 (.prod BV256 (.prod BV128 U32)))
        ((capPrim + 2, capPrim), ((capPrim + 2, capPrim),
          ((capPrim + 2, capPrim), (capPrim + 2, capPrim)))) y'
    rcases y' with ⟨a, b, c, d⟩
    exact ⟨⟨valFitsW_bv256 h256w a, valFitsW_bv256 h256w b,
        valFitsW_bv128 h128w c, valFitsW_u32 h32w d⟩,
      ⟨sat_bv256 h256k a, sat_bv256 h256k b, sat_bv128 h128k c, sat_u32 h32k d⟩⟩

private theorem sym_htblA
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    {capPrim capNat : ℕ}
    (hKlo : 8 * ℓ ≤ capPrim) (hK512 : 512 ≤ capPrim) (hKfit : Fits w capPrim)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hA_prim : ∀ g x y, A (.inl g) x y → sessWireAnsA hI capPrim (.inl g) x y)
    (sm : AtomicSymOp)
    (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam
      (.inl (.inl (.inl (.inr (.inr sm)))))).isSome = true)
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom (.inl (.inr (.inr sm)))).denote)
    (y : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam
      (.inl (.inl (.inl (.inr (.inr sm)))))).get h).raw).denote)
    (hy : A (.inl ⟨.inl (.inl (.inl (.inr (.inr sm)))), h⟩) x y) :
    ValFitsW w (aEnc ℓ Pt) _ y ∧
      Sat (aEnc ℓ Pt) _
        (ofCapAndNat capPrim capNat
          ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod (.inl (.inr (.inr sm)))))
        ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam
          (.inl (.inl (.inl (.inr (.inr sm)))))).get h).postE []).eval
          (.cons y (.cons x .nil))) := by
  have h512w : 512 < 2 ^ w := lt_of_le_of_lt hK512 hKfit
  have h256w : 256 < 2 ^ w := lt_trans (by decide) h512w
  have h128w : 128 < 2 ^ w := lt_trans (by decide) h512w
  have h256k : 256 ≤ capPrim := le_trans (by decide) hK512
  have h128k : 128 ≤ capPrim := le_trans (by decide) hK512
  have h8ℓw : 8 * ℓ < 2 ^ w := lt_of_le_of_lt hKlo hKfit
  revert h x y hy
  cases sm with
  | sessionKeyPairGen =>
    intro _ _ y _
    exact ⟨⟨valFitsW_pk h256w y.1, valFitsW_bv256 h256w y.2⟩,
      ⟨sat_pk h256k y.1, sat_bv256 h256k y.2⟩⟩
  | sessionRootCreateChain =>
    intro h x y _; exact sym_htblA_tuple (W := W) hK512 hKfit _ (.inl rfl) h x y
  | chainStep =>
    intro h x y _; exact sym_htblA_tuple (W := W) hK512 hKfit _ (.inr (.inl rfl)) h x y
  | deriveMsgKeys =>
    intro h x y _; exact sym_htblA_tuple (W := W) hK512 hKfit _ (.inr (.inr rfl)) h x y
  | aes256CbcEnc =>
    intro h x y hy
    have hl : (BitCodec.encode (α := Bytes) y).length ≤ capPrim :=
      hA_prim ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), h⟩ x y hy
    have hb := valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hKfit 32 y hl
    exact ⟨hb.1, by change Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capPrim + 2, capPrim) y; exact hb.2⟩
  | signalMsgEncode =>
    intro h x y hy
    have hl : (BitCodec.encode (α := Bytes) y).length ≤ capPrim :=
      hA_prim ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), h⟩ x y hy
    have hb := valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hKfit 32 y hl
    exact ⟨hb.1, by change Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capPrim + 2, capPrim) y; exact hb.2⟩
  | aes256CbcDec =>
    intro _ _ y _
    let y' : Option (PlainT (ℓ := ℓ) (Pt := Pt)).denote := y
    change ValFitsW w (aEnc ℓ Pt) (.opt PlainT) y' ∧
      Sat (aEnc ℓ Pt) (.opt PlainT) (capPrim + 2, capPrim) y'
    rcases y' with _ | p
    · exact ⟨trivial, trivial⟩
    · exact ⟨valFitsW_plain h8ℓw p, sat_plain hKlo p⟩
  | signalMsgVerifyMac =>
    intro _ _ _ _; exact ⟨trivial, trivial⟩
  | hmacSha256Op _ =>
    intro _ _ y _
    let y' : BitVec 256 := y
    change ValFitsW w (aEnc ℓ Pt) BV256 y' ∧ Sat (aEnc ℓ Pt) BV256 (capPrim + 2, capPrim) y'
    exact ⟨valFitsW_bv256 h256w y', sat_bv256 h256k y'⟩
  | aes256EncBlock =>
    intro _ _ y _
    let y' : BitVec 128 := y
    change ValFitsW w (aEnc ℓ Pt) BV128 y' ∧ Sat (aEnc ℓ Pt) BV128 (capPrim + 2, capPrim) y'
    exact ⟨valFitsW_bv128 h128w y', sat_bv128 h128k y'⟩
  | aes256DecBlock =>
    intro _ _ y _
    let y' : BitVec 128 := y
    change ValFitsW w (aEnc ℓ Pt) BV128 y' ∧ Sat (aEnc ℓ Pt) BV128 (capPrim + 2, capPrim) y'
    exact ⟨valFitsW_bv128 h128w y', sat_bv128 h128k y'⟩

/-- **Concrete `LiftOpHooks.Sound` instantiation** for `mkFig8CapHooks ℓ capPrim capNat` over ANY
interface `I` with `WireBij W I` whose answer predicate implies `sessWireAnsA hI capPrim` on all
tabled primitive tags `.inl o`. -/
theorem mkFig8CapHooks_sound_of_sessWireAnsA
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    {capPrim capNat : ℕ}
    (hKlo : 8 * ℓ ≤ capPrim) (hK512 : 512 ≤ capPrim) (hKfit : Fits w capPrim)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hA_prim : ∀ g x y, A (.inl g) x y → sessWireAnsA hI capPrim (.inl g) x y)
    (hpureW : ∀ (p : AtomicPureOp) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ opW (.inl (.inl p)) s)
    (htblW : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.q (.inl ⟨.inl (.inl o), h⟩) x ≤ opW o s) :
    (mkFig8CapHooks ℓ capPrim capNat Pt C Dh encPt encT lam opW).Sound
      I hw0 (aEnc ℓ Pt) A Wd := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by omega)
  have hPtK : ∀ p : Pt, (BitCodec.encode p).length ≤ capPrim := fun p => (hPt p).trans hK512
  have h256w : 256 < 2 ^ w := lt_trans (by decide) (lt_of_le_of_lt hK512 hKfit)
  have h256k : 256 ≤ capPrim := le_trans (by decide) hK512
  refine mkFig8OpHooks_sound hPt768 I hw0 A Wd _ opW hpureW htblW ?_
  intro o
  rcases o with ((p | (pe | sm)) | grp)
  · intro h; cases h
  · cases pe; intro _ _ _ _ _ y _; exact ⟨valFitsW_pk h256w y, sat_pk h256k y⟩
  · intro h _ x _ _ y hy; exact sym_htblA hI hw0 hKlo hK512 hKfit hA_prim sm h x y hy
  · cases grp with
    | ptBase | ptLam | ptDh =>
      intro _ _ _ _ _ y _; exact ⟨valFitsW_pt hKfit hPtK y, sat_pt_of_len hPtK y⟩
    | ptIsZero | ptEq => intro _ _ _ _ _ _ _; exact ⟨trivial, trivial⟩
    | ptEncBytes =>
      intro h _ x _ _ y hy
      have hl : (BitCodec.encode (α := Bytes) y).length ≤ capPrim :=
        hA_prim ⟨.inl (.inl (.inr .ptEncBytes)), h⟩ x y hy
      have hb := valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hKfit 32 y hl
      exact ⟨hb.1, by change Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capPrim + 2, capPrim) y; exact hb.2⟩
    | extractPrfTag =>
      intro _ _ _ _ _ y _; exact ⟨valFitsW_bv256 h256w y, sat_bv256 h256k y⟩
    | rootExpandPrg =>
      intro _ _ _ _ _ y _
      exact ⟨⟨valFitsW_bv256 h256w y.1, valFitsW_bv256 h256w y.2⟩,
        ⟨sat_bv256 h256k y.1, sat_bv256 h256k y.2⟩⟩

end ConcreteHooks

/-! ## 3. Structural `liftReE` & `compilePureExpr` Combinators -/

section LiftReECombinators
set_option linter.unusedSectionVars false

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem dropReSamp_eq {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {x y : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (withOpQ (withAtomicSmp I)
        (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))) Δ t}
    (heq : x = y) (hx : _) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC x hx) =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC y (heq ▸ hx)) := by
  subst heq; rfl

private theorem liftReE_ret_of_qFree {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Q : Env Δ → t.denote → Prop} {B : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B) :
    SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Q B := by
  simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] using he

private theorem liftReE_unfold_not_qFree {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ t}
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {body : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (withOpQ (withAtomicSmp I)
        (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))) Δ t}
    (hbody : liftC (withAtomicSmp I) (TEmbed.mid _ W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (.ret (liftReX C K Dh encPt encT decT lam e)) =
      guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e) body)
    {rhs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Δ t}
    (hrhs : ∀ hno,
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC body hno) = rhs) :
    liftReE C K Dh encPt encT decT lam I hw0 e = rhs := by
  have h1 : liftC (withAtomicSmp I) (TEmbed.mid _ W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (.ret (liftReX C K Dh encPt encT decT lam e)) = body := by
    rw [hbody]; dsimp only [guardQ]; rw [Bool.eq_false_iff.mpr hq]; rfl
  exact (dropReSamp_eq (hw0 := hw0) h1 _).trans (hrhs _)

private theorem sessOK_ret_mk {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ t}
    {Q : Env Δ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprFitsW w enc e ρ ∧ exprWork Wd.f e ρ ≤ B ∧ Q ρ (e.eval ρ)) :
    SessOK w enc A Wd P (.ret e) Q B :=
  SessOK.ret A Wd (fun ρ hp hρ => (h ρ hp hρ).1) (fun ρ hp hρ => (h ρ hp hρ).2.2)
    (fun ρ hp hρ => (h ρ hp hρ).2.1)

theorem SessOK.liftReE_some {Δ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Qa : Env Δ → a.denote → Prop} {Ba : ℕ}
    (ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ a)
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ea) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.some ea))
      (fun ρ o => ∃ x, o = some x ∧ Qa ρ x) Ba := by
  by_cases hqa : LiftQFree (W := W) C K Dh encPt encT decT lam ea
  · rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.some ea) hqa]
    have ha' := liftReE_ret_of_qFree hqa ha
    exact sessOK_ret_mk fun ρ hp hρ =>
      let h := SessOK.ret_dest ha' ρ hp hρ; ⟨h.1, h.2.1, _, rfl, h.2.2⟩
  · rw [liftReE_unfold_not_qFree (e := .some ea) hqa rfl
      (rhs := .bind (liftReE C K Dh encPt encT decT lam I hw0 ea) (.ret (.some (.var .zero))))
      (fun _ => rfl)]
    exact (SessOK.bind ha (sessOK_ret_mk (B := 0) fun ρ' hp _ => by
      rcases ρ' with _ | ⟨x, _⟩; exact ⟨by simp [exprFitsW], Nat.zero_le _, x, rfl, hp.2⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem SessOK.liftReE_not {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Δ → Prop} {Qa : Env Δ → Bool → Prop} {Ba : ℕ}
    (ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ .bool)
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ea) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.not ea))
      (fun ρ b => Qa ρ (!b)) Ba := by
  by_cases hqa : LiftQFree (W := W) C K Dh encPt encT decT lam ea
  · rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.not ea) hqa]
    have ha' := liftReE_ret_of_qFree hqa ha
    exact sessOK_ret_mk fun ρ hp hρ =>
      let h := SessOK.ret_dest ha' ρ hp hρ
      ⟨h.1, h.2.1, by
        change Qa ρ (!(!(liftReX C K Dh encPt encT decT lam ea).eval ρ))
        rw [Bool.not_not]; exact h.2.2⟩
  · rw [liftReE_unfold_not_qFree (e := .not ea) hqa rfl
      (rhs := .bind (liftReE C K Dh encPt encT decT lam I hw0 ea) (.ret (.not (.var .zero))))
      (fun _ => rfl)]
    exact (SessOK.bind ha (sessOK_ret_mk (B := 0) fun ρ' hp _ => by
      rcases ρ' with _ | ⟨b, _⟩
      exact ⟨by simp [exprFitsW], Nat.zero_le _, by
        change Qa _ (!(!b)); rw [Bool.not_not]; exact hp.2⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem SessOK.liftReE_and {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Δ → Prop} {Qa Qb : Env Δ → Bool → Prop} {Ba Bb : ℕ}
    (ea eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ .bool)
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ea) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eb) Qb Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.and ea eb))
      (fun ρ r => ∃ b₁ b₂, r = (b₁ && b₂) ∧ Qa ρ b₁ ∧ Qb ρ b₂) (Ba + Bb) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.and ea eb)
  · have ⟨hqa, hqb⟩ : LiftQFree (W := W) C K Dh encPt encT decT lam ea ∧
        LiftQFree (W := W) C K Dh encPt encT decT lam eb := Bool.and_eq_true_iff.mp hq
    rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.and ea eb) hq]
    have ha' := liftReE_ret_of_qFree hqa ha
    have hb' := liftReE_ret_of_qFree hqb hb
    exact sessOK_ret_mk fun ρ hp hρ =>
      let h1 := SessOK.ret_dest ha' ρ hp hρ
      let h2 := SessOK.ret_dest hb' ρ hp hρ
      ⟨⟨h1.1, h2.1⟩, Nat.add_le_add h1.2.1 h2.2.1, _, _, rfl, h1.2.2, h2.2.2⟩
  · rw [liftReE_unfold_not_qFree (e := .and ea eb) hq rfl
      (rhs := .bind (liftReE C K Dh encPt encT decT lam I hw0 ea)
        (.bind (liftReE C K Dh encPt encT decT lam I hw0 eb).wk1
          (.ret (.and (.var (.succ .zero)) (.var .zero))))) fun _ => by
      dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1
      exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _]
    have hb' := (SessOK.wk1 hb).conseq
      (P' := fun ρ' : Env (Ty.bool :: Δ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
    exact (SessOK.bind ha (SessOK.bind hb' (sessOK_ret_mk (B := 0) fun ρ'' hp _ => by
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact ⟨by simp [exprFitsW], Nat.zero_le _, _, _, rfl, hp.1.2, hp.2⟩))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Unconditional-arm `.ite` expression lifting (handles `orE` / pure boolean conditionals where both
arms satisfy `SessOK` under `P`). -/
theorem SessOK.liftReE_iteU {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Qc : Env Δ → Bool → Prop} {Q : Env Δ → t.denote → Prop}
    {Bc Ba Bb : ℕ}
    (ec : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ .bool)
    (ea eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ t)
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ec) Qc Bc)
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ea) Q Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 eb) Q Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.ite ec ea eb))
      Q (Bc + max Ba Bb) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite ec ea eb)
  · have ⟨hqca, hqb⟩ := Bool.and_eq_true_iff.mp hq
    have ⟨hqc, hqa⟩ := Bool.and_eq_true_iff.mp hqca
    rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.ite ec ea eb) hq]
    have hc' := liftReE_ret_of_qFree hqc hc
    have ha' := liftReE_ret_of_qFree hqa ha
    have hb' := liftReE_ret_of_qFree hqb hb
    refine sessOK_ret_mk fun ρ hp hρ => ?_
    have h1 := SessOK.ret_dest hc' ρ hp hρ
    have h2 := SessOK.ret_dest ha' ρ hp hρ
    have h3 := SessOK.ret_dest hb' ρ hp hρ
    refine ⟨⟨h1.1, ?_⟩, Nat.add_le_add h1.2.1
      (max_le (h2.2.1.trans (Nat.le_max_left _ _)) (h3.2.1.trans (Nat.le_max_right _ _))), ?_⟩
    · cases (liftReX C K Dh encPt encT decT lam ec).eval ρ
      · simpa using h3.1
      · simpa using h2.1
    · change Q ρ (if (liftReX C K Dh encPt encT decT lam ec).eval ρ then
        (liftReX C K Dh encPt encT decT lam ea).eval ρ else
        (liftReX C K Dh encPt encT decT lam eb).eval ρ)
      cases (liftReX C K Dh encPt encT decT lam ec).eval ρ
      · simpa using h3.2.2
      · simpa using h2.2.2
  · rw [liftReE_unfold_not_qFree (e := .ite ec ea eb) hq rfl
      (rhs := .bind (liftReE C K Dh encPt encT decT lam I hw0 ec)
        (.ite (.var .zero)
          (liftReE C K Dh encPt encT decT lam I hw0 ea).wk1
          (liftReE C K Dh encPt encT decT lam I hw0 eb).wk1)) fun _ => by
      dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1
      · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
      · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _]
    exact SessOK.bind hc
      ((SessOK.ite (Bb := 0) (Bbody := max Ba Bb) (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _⟩)
        ((SessOK.wk1 ha).conseq (fun _ h => h.1.1) (fun _ _ _ h => h) (Nat.le_max_left _ _))
        ((SessOK.wk1 hb).conseq (fun _ h => h.1.1) (fun _ _ _ h => h) (Nat.le_max_right _ _))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))

theorem SessOK.liftReE_caseOpt {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Qe : Env Δ → Option a.denote → Prop}
    {Q : Env Δ → t.denote → Prop} {Be Bn Bs : ℕ}
    (ee : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (.opt a))
    (en : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ t)
    (es : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Δ) t)
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ee) Qe Be)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (liftReE C K Dh encPt encT decT lam I hw0 en) Q Bn)
    (hs : SessOK w enc A Wd
      (fun ρ' : Env (a :: Δ) => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      (liftReE C K Dh encPt encT decT lam I hw0 es) (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt ee en es))
      Q (Be + max Bn Bs) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.caseOpt ee en es)
  · have ⟨hqen, hqs⟩ := Bool.and_eq_true_iff.mp hq
    have ⟨hqe, hqn⟩ := Bool.and_eq_true_iff.mp hqen
    rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.caseOpt ee en es) hq]
    have he' := liftReE_ret_of_qFree hqe he
    have hn' := liftReE_ret_of_qFree hqn hn
    have hs' := liftReE_ret_of_qFree hqs hs
    refine sessOK_ret_mk fun ρ hp hρ => ?_
    have hed := SessOK.ret_dest he' ρ hp hρ
    have hv := exprFitsW_val w enc (liftReX C K Dh encPt encT decT lam ee) ρ hρ hed.1
    dsimp only [liftReX, inlOpsE, Expr.eval, exprFitsW, exprWork]
    cases hev : (liftReX C K Dh encPt encT decT lam ee).eval ρ with
    | none =>
      have hd := SessOK.ret_dest hn' ρ ⟨hp, hev ▸ hed.2.2⟩ hρ
      exact ⟨⟨hed.1, hd.1⟩, Nat.add_le_add hed.2.1 (hd.2.1.trans (Nat.le_max_left _ _)), hd.2.2⟩
    | some x =>
      rw [hev] at hv
      have hd := SessOK.ret_dest hs' (.cons x ρ) ⟨hp, hev ▸ hed.2.2⟩ ⟨hv, hρ⟩
      exact ⟨⟨hed.1, hd.1⟩, Nat.add_le_add hed.2.1 (hd.2.1.trans (Nat.le_max_right _ _)), hd.2.2⟩
  · rw [liftReE_unfold_not_qFree (e := .caseOpt ee en es) hq rfl
      (rhs := .bind (liftReE C K Dh encPt encT decT lam I hw0 ee)
        (.caseOpt (.var .zero)
          (liftReE C K Dh encPt encT decT lam I hw0 en).wk1
          ((liftReE C K Dh encPt encT decT lam I hw0 es).renameM
            (liftRen (fun ⦃_⦄ v => .succ v))))) fun _ => by
      dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1
      · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
      · exact liftRe_rename_aux hw0 (liftRen (fun ⦃_⦄ v => .succ v)) _ _ _]
    exact SessOK.bind he
      ((SessOK.caseOpt (Be := 0) (Bbody := max Bn Bs)
        (Qa := fun ρ' x => Qe (envTl ρ') (some x))
        (fun ρ' hp _ => ⟨by simp [exprFitsW], Nat.zero_le _, fun x hx => by
          rcases ρ' with _ | ⟨o, ρ⟩; change o = some x at hx; subst hx; exact hp.2⟩)
        ((SessOK.wk1 hn).conseq
          (fun ρ' h => by rcases ρ' with _ | ⟨o, ρ⟩; have ho : o = none := h.2; subst ho; exact h.1)
          (fun _ _ _ h => h) (Nat.le_max_left _ _))
        ((SessOK.liftWk1 hs).conseq
          (fun ρ'' h => by rcases ρ'' with _ | ⟨x, _ | ⟨o, ρ⟩⟩; exact ⟨h.1.1, h.2⟩)
          (fun ρ'' y _ h => by rcases ρ'' with _ | ⟨x, _ | ⟨o, ρ⟩⟩; exact h)
          (Nat.le_max_right _ _))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))

theorem liftFsExpr_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (e.renameM f) =
      (liftFsExpr e).renameM f := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    simp only [Expr.renameM, liftFsExpr, iha, ihb]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp only [Expr.renameM, liftFsExpr, ih]
  | op o _ ih =>
    exact congrArg (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl o)) (ih f)
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb
  | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb =>
    simp only [Expr.renameM, liftFsExpr, ihc, iha, ihb]

/-- Compositional `SessOK` rule for `liftFsExpr (compilePureExpr M (.op o a))`. -/
theorem SessOK.liftPureOp {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} (o : O₁.Op) (a : Expr O₁ Γ (O₁.dom o))
    {P : Env (mapPureCtx M.baseTy Γ) → Prop}
    {Pm : Env [mapTy M.baseTy (O₁.dom o)] → Prop}
    {Qm : Env [mapTy M.baseTy (O₁.dom o)] → (mapTy M.baseTy (O₁.cod o)).denote → Prop}
    {Q : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy (O₁.cod o)).denote → Prop}
    {Ba Bm B : ℕ}
    (hm : SessOK w enc A Wd Pm
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (M.opMacro o))) Qm Bm)
    (ha : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (compilePureExpr M a)))
      (fun _ x => Pm (.cons x .nil)) Ba)
    (hpost : ∀ ρ x y, P ρ → Pm (.cons x .nil) → Qm (.cons x .nil) y → Q ρ y)
    (hB : Ba + Bm ≤ B) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (compilePureExpr M (.op o a))))
      Q B := by
  have h0 : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (.letE (liftFsExpr (compilePureExpr M a)) (liftFsExpr (Expr.wkTop1 (M.opMacro o)))))
      Q (Ba + Bm) := by
    rw [Expr.wkTop1, liftFsExpr_renameM]
    exact SessOK.liftReE_letE _ _ ha
      (SessOK.liftReE_renameM _ hm fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨.cons x .nil, hp.2, ⟨hρ'.1, trivial⟩,
          (fun _ v => match v with | .zero => rfl | .succ w => nomatch w),
          fun y hy => hpost ρ x y hp.1 hp.2 hy⟩)
  exact h0.conseq (fun _ h => h) (fun _ _ _ h => h) hB

end LiftReECombinators

/-! ## 4. Salt-Slot Sampler Bounds & Shape Helpers -/

section SlotOtcca

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}

/-- Bundle of sampler weights + `support`-fit facts on `fsaeadHeaderIface ℓ Pt`. -/
structure BaseSampBounds
    (Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Bbool Bs128 Bs256 : ℕ) : Prop where
  wBool : Wdf.s UniformSamplerTag.bool () ≤ Bbool
  w128 : Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv128) () ≤ Bs128
  w256 : Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs256
  fit128 : ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).smp.samp
      (UniformSamplerTag.base AtomicBaseUnif.bv128) ()), ValFitsW w (aEnc ℓ Pt) BV128 y
  fit256 : ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).smp.samp
      (UniformSamplerTag.base AtomicBaseUnif.bv256) ()), ValFitsW w (aEnc ℓ Pt) BV256 y

/-- Shape of a single `saltSlotStAtomTy` value under `SaltSlotInv capK u (maxWNat w)`. -/
@[expose] def saltSlotShp (capK u maxNat : ℕ) : Shp (saltSlotStAtomTy ℓ Pt) :=
  ((slotAdShp capK maxNat, wireSaltCtShp capK),
    (u, ((capK + 2, capK), ofCaps capK 0 0 derivedMsgKeysT)))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_saltSlotShp_of_inv {capK u maxNat : ℕ} {st : (saltSlotStAtomTy ℓ Pt).denote}
    (h : SaltSlotInv capK u maxNat st) :
    Sat (aEnc ℓ Pt) (saltSlotStAtomTy ℓ Pt) (saltSlotShp capK u maxNat) st := by
  rcases st with ⟨_ | p, tbl⟩
  · exact ⟨trivial, h.2.1, fun e he => h.2.2 e he⟩
  · exact ⟨h.1, h.2.1, fun e he => h.2.2 e he⟩

/-- Output shape on `(slotOtccaTargetIface ℓ Pt).cod g`. -/
@[expose] def slotOtccaCodSat (capK : ℕ) :
    (g : OTCCATag) → ((slotOtccaTargetIface ℓ Pt).cod g).denote → Prop
  | .enc, r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r
  | .dec, r => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r

end SlotOtcca

end Computational.Proofs.WordRAM.Session.SlotOtccaSessOK
