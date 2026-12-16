/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import TblBnd appears in exported sessSpqrExtCode_opTableOKSize
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import sessPhaseCodecCode and smRTFitsTS appear in exported phase codec theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessSpqrExtCode appears in exported opTableOKSize theorem
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import re-exported for OuterDFChalAt and OuterDFSimBridge
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# `SessG` Phase Codec Wrapper, `Fig8DFG` Sim Glue, & `sessSpqrExtCode` Bounds (`OuterDFPhaseCap`)

**Not trusted.** Provides three shared infrastructure pieces for `OuterDFSlice`:
1. **`sessPhaseCodec_natHoles_of_stepDes` (§1)**: generic 6-obligation `NatCodecHolesRB`
   assembly for `sessPhaseCodecCode` parameterized by any step-deserializer certificate `DesOK`.
2. **`Fig8DFG` simulation glue (§2)**: `df_gsuppFiniteAll_of_wire_cr` and `dfDefault_chalAns`.
3. **`sessSpqrExtCode` bounds (§3)**: `withInlineE_orElse`, `exprOps_true`, `exprCalls_true`,
   `sitesOK_true`, and `sessSpqrExtCode_opTableOKSize`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros
  TransducerWireSpec nativeWire packBits wordsFor)
open ReductionDsl (Comp CostedReduction Env Expr Iface Ops SMTagDF Sig Ty
  atomicPureOps atomicSig e2eSessionCodec fig8SmIfaceDF fig8StOfV smQenc)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec
  lawfulBitCodec_bool lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option
  lawfulBitCodec_prod lawfulBitCodec_sum lawfulBitCodec_vector)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_libsignalMsgPublicPart
  lawful_party lawful_sessCod lawful_via)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps
  gsuppFiniteAll_of_injOn_sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesOK
  boolPhaseSerNatOKP nativeWire_decodeOut_encode sessPhaseCodecCode smRT_decR
  smRT_serNatOKP unitPhaseDesOK unitPhaseSerNatOKP)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_ser nativeRC)

namespace Computational.Proofs.WordRAM.Session.OuterDFPhaseCap

/-! ## §1. Generic `SessG ℓ` Phase-Codec Wrapper (`0 * n` slope on `tS`) -/

section SessPhaseCap

-- Per-`(q, v)` step-budget guard for `smRTSerCode` (`export` from `OuterDFNativeKitPhase`).
export Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smRTFitsTS)

/-- Generic 6-obligation `NatCodecHolesRB` codec assembly for `sessPhaseCodecCode` at any
`(tD, tS)` (`w + 72 ≤ tD`, `142 ≤ tS`), parameterized by the step-deserializer proof `hStepDes`. -/
theorem sessPhaseCodec_natHoles_of_stepDes {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) (M : RAMMacros)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (E : ExtCode O)
    (EC : ExtCodeC O I)
    (R : CostedReduction O I (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (FB HB dst xI xS xF Δ qFuel qCap tD tS : ℕ) (htDb : w + 72 ≤ tD) (htSb : 142 ≤ tS)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec I) T Unit Unit Bool Bool)
    (hwsIn : ws.cIn = nativeWire ()) (_hwsAIn : ws.cAIn = nativeWire ())
    (hwsAOut : ws.cAOut = nativeWire false) (hwsOut : ws.cOut = nativeWire false)
    (hwsGame : ws.game = gameOf (SessG ℓ))
    (hlI : (Compile.CompCompile.compileComp w E EC R.init [1] dst
      (1 + (sessPhaseCodecCode ℓ Pt w (by omega) FB tD tS).desLen .unit + 5)).length =
      compLen E EC R.init)
    (hlS : (Compile.CompCompile.compileComp w E EC R.handle [0, 1] dst
      ((sessPhaseCodecCode ℓ Pt w (by omega) FB tD tS).desLen
        (e2eSessionCodec ℓ Pt).Q + 5)).length =
      compLen E EC R.handle)
    (hlF : (Compile.CompCompile.compileComp w E EC R.finish [0, 1] dst
      ((sessPhaseCodecCode ℓ Pt w (by omega) FB tD tS).desLen .bool + 5)).length =
      compLen E EC R.finish)
    (hFB : FB + 1 < HB) (hHBq : 1 + wordsFor w qCap ≤ HB) (hfQ : Fits w (qCap + 4))
    (hStepDes :
      let hw0 : 0 < w := by omega
      let cc := sessPhaseCodecCode ℓ Pt w hw0 FB tD tS
      let rc := nativeRC E EC R cc FB HB dst xI xS xF
      DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) (compilePhase w E EC rc.step R.handle)
        0 (cc.desLen (e2eSessionCodec ℓ Pt).Q) HB cc.tD (e2eSessionCodec ℓ Pt).Q
        (fun bs v => ∃ q : (SessG ℓ).Domain,
          bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
          (BitCodec.encode q).length ≤ qCap)) :
    let hw0 : 0 < w := by omega
    let cc := sessPhaseCodecCode ℓ Pt w hw0 FB tD tS
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    let Q_in : (SessG ℓ).Domain → Prop := fun q => (BitCodec.encode q).length ≤ qCap
    (∃ InD : List Bool → Unit → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init) 1 (cc.desLen .unit) HB cc.tD .unit InD ∧
      InD (ws.cIn.encode ()) () ∧ InOK w HB (ws.cIn.encode ())) ∧
    (∃ InD : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop,
      DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.step R.handle) 0 (cc.desLen (e2eSessionCodec ℓ Pt).Q)
        HB cc.tD (e2eSessionCodec ℓ Pt).Q InD ∧
      ∀ q, Q_in q → InD (ws.game.encQ q) ((e2eSessionCodec ℓ Pt).qenc q) ∧
        InOK w HB (ws.game.encQ q)) ∧
    (∃ InD : List Bool → Bool → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.fin R.finish) 0 (cc.desLen .bool) HB cc.tD .bool InD ∧
      ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)) ∧
    (∃ Out : List Bool → Unit → Prop, SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init)
        (1 + cc.desLen .unit + 5 + compLen E EC R.init + 7 + 2) (cc.serLen .unit) HB
        (Hmax HB Δ qFuel) cc.tS .unit (fun _ => True) (fun _ => True) Out ∧
      ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r) ∧
    (∀ (q : (SessG ℓ).Domain),
      ∃ Out : List Bool → (e2eSessionCodec ℓ Pt).R.denote → Prop,
        SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
          (compilePhase w E EC rc.step R.handle)
          (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC R.handle + 7 + 2)
          (cc.serLen (e2eSessionCodec ℓ Pt).R) HB (Hmax HB Δ qFuel) cc.tS
          (e2eSessionCodec ℓ Pt).R (smRTFitsTS ℓ Pt tS q)
          (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
            (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q)
            (c.data.mem (FB + 1)))
          Out ∧
        ∀ bs v, Out bs v → ws.game.decR q bs = (e2eSessionCodec ℓ Pt).rdec q v) ∧
    (∃ (P_out : Bool → Prop) (Out : List Bool → Bool → Prop), (∀ v, P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.fin R.finish)
        (cc.desLen .bool + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen .bool) HB
        (Hmax HB Δ qFuel) cc.tS .bool P_out (fun _ => True) Out ∧
      ∀ bs v, Out bs v → ws.cOut.decodeOut bs = v) := by
  dsimp only
  set hw0 : 0 < w := by omega
  set cc := sessPhaseCodecCode ℓ Pt w hw0 FB tD tS
  set rc := nativeRC E EC R cc FB HB dst xI xS xF
  have hwf0 : wordsFor w 0 = 0 := by
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
  have hwf1 : wordsFor w 1 = 1 := by
    simp [wordsFor, show w ≠ 0 by omega, show 1 + w - 1 = w by omega, Nat.div_self hw0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun bs v => bs = [] ∧ v = (),
      unitPhaseDesOK hw0 hPt M _ 1 HB tD (by omega)
        (blockAt_initN_des w E EC R cc FB HB dst xI xS xF),
      ⟨by rw [hwsIn]; rfl, rfl⟩, ?_⟩
    rw [hwsIn]
    refine ⟨Nat.two_pow_pos w, ?_⟩
    show (packBits w []).length + 1 ≤ HB
    rw [packBits_length hw0]; simp [hwf0]; omega
  · refine ⟨_, hStepDes, fun q hq => ⟨⟨q, by rw [hwsGame]; rfl, rfl, hq⟩, ?_⟩⟩
    rw [hwsGame]
    have hle : wordsFor w (BitCodec.encode q).length ≤ wordsFor w qCap := by
      unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_le_div_right (by omega)
    refine ⟨fits_mono (show (BitCodec.encode q).length ≤ qCap + 4 by omega) hfQ, ?_⟩
    show (packBits w (BitCodec.encode q)).length + 1 ≤ HB
    rw [packBits_length hw0]; omega
  · refine ⟨fun bs b => bs = [b],
      boolPhaseDesOK hw0 hPt M _ 0 HB tD htDb
        (blockAt_finN_des w E EC R cc FB HB dst xI xS xF),
      fun b => ⟨by rw [hwsAOut]; rfl, ?_⟩⟩
    rw [hwsAOut]
    refine ⟨Nat.one_lt_two_pow (by omega), ?_⟩
    show (packBits w [b]).length + 1 ≤ HB
    rw [packBits_length hw0, List.length_singleton, hwf1]; omega
  · refine ⟨fun bs _ => bs = [],
      unitPhaseSerNatOKP hw0 (by show 20 ≤ tS; omega)
        (blockAt_initN_ser w E EC R cc FB HB dst xI xS xF hlI),
      fun _ _ _ => rfl⟩
  · intro q
    refine ⟨fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v),
      smRT_serNatOKP hw3 FB _ HB (Hmax HB Δ qFuel) tS hFB q
        (blockAt_stepN_ser w E EC R cc FB HB dst xI xS xF hlS),
      fun bs v hbs => by rw [hbs, hwsGame]; exact smRT_decR q v⟩
  · refine ⟨fun _ => True, fun bs b => bs = [b], fun _ => trivial,
      boolPhaseSerNatOKP hw0 htSb (blockAt_finN_ser w E EC R cc FB HB dst xI xS xF hlF),
      fun bs b hbs => by
        rw [hbs, hwsOut]
        exact (nativeWire_decodeOut_encode lawfulBitCodec_bool false b).1⟩

end SessPhaseCap

/-! ## §2. `Fig8DFG` Simulation Glue (`df_gsuppFiniteAll_of_wire_cr`, `dfDefault_chalAns`) -/

section Fig8DFSimGlue

private theorem encode_inj_of_lawful {α : Type} [BitCodec α] (hL : LawfulBitCodec α) :
    Function.Injective (BitCodec.encode (α := α)) := fun a₁ a₂ heq => by
  have h1 := hL a₁ []; have h2 := hL a₂ []
  rw [List.append_nil] at h1 h2; rw [heq, h2] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

private def psToTuple {Γ T Sig SS RS : Type} :
    CryptoGames.SM.Construction.PartyState Γ T Sig SS RS →
      CryptoGames.Party × Sig × Option SS × List (Option RS) × Γ × Option T × ℕ
  | ⟨p, rk, vS, vR, γ, cur, tc⟩ => (p, rk, vS, (List.range (tc + 1)).map vR, γ, cur, tc)

private theorem partyState_encode_injOn {Γ T Sig SS RS : Type} [BitCodec Γ] [BitCodec T]
    [BitCodec Sig] [BitCodec SS] [BitCodec RS]
    (hΓ : LawfulBitCodec Γ) (hT : LawfulBitCodec T) (hSig : LawfulBitCodec Sig)
    (hSS : LawfulBitCodec SS) (hRS : LawfulBitCodec RS)
    {s₁ s₂ : CryptoGames.SM.Construction.PartyState Γ T Sig SS RS}
    (hv₁ : ∀ k > s₁.tcur, s₁.vR k = none) (hv₂ : ∀ k > s₂.tcur, s₂.vR k = none)
    (heq : BitCodec.encode s₁ = BitCodec.encode s₂) : s₁ = s₂ := by
  have hL : LawfulBitCodec (CryptoGames.Party × Sig × Option SS ×
      List (Option RS) × Γ × Option T × ℕ) :=
    lawfulBitCodec_prod lawful_party (lawfulBitCodec_prod hSig
      (lawfulBitCodec_prod (lawfulBitCodec_option hSS)
        (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_option hRS))
          (lawfulBitCodec_prod hΓ (lawfulBitCodec_prod (lawfulBitCodec_option hT)
            lawfulBitCodec_nat)))))
  rcases s₁ with ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩
  rcases s₂ with ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩
  have hTup : psToTuple ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩ =
      psToTuple ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩ :=
    encode_inj_of_lawful hL heq
  dsimp only [psToTuple] at hTup hv₁ hv₂
  rcases Prod.mk.inj hTup with ⟨rfl, h1⟩
  rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
  rcases Prod.mk.inj h3 with ⟨hmap, h4⟩
  rcases Prod.mk.inj h4 with ⟨rfl, h5⟩
  rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩
  congr 1; funext k
  by_cases hk : k ≤ tc₁
  · have hg := congrArg (fun l : List (Option RS) => l[k]?) hmap
    simpa [List.getElem?_range (show k < tc₁ + 1 by omega)] using hg
  · rw [hv₁ k (by omega), hv₂ k (by omega)]

/-- Closed `GsuppFiniteAll` on `reSampI (sessBaseIface … (fig8SmIfaceDF ℓ Pt)) f` for any `A`
implying `sessWireAnsA (fig8SmDFWireBij ℓ Pt) capMax` and `vR`-support truncation on `.cr`. -/
theorem df_gsuppFiniteAll_of_wire_cr {ℓ capMax : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)))
    {A : AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt))}
    (hWire : ∀ g x y, A g x y → Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmDFWireBij ℓ Pt) capMax g x y)
    (hCr : ∀ x y s, A (.inr (.inr .cr)) x y →
      (fig8SmDFWireBij ℓ Pt).ansFwd .cr x y = some s → ∀ k > s.tcur, s.vR k = none) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)) f) A := by
  refine gsuppFiniteAll_of_injOn_sessWireAnsA (fig8SmDFWireBij ℓ Pt) f hWire ?_
  intro g x B y₁ hy₁ y₂ hy₂ heq
  dsimp only at heq
  have hPrimInj : ∀ (q : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)
      (pq : SessPrimQuery ℓ Pt), q = .inl pq →
      Function.Injective (primAddAnsBits (ℓ := ℓ) (Pt := Pt) q) := by
    rintro _ pq rfl a₁ a₂ h
    exact encode_inj_of_lawful (lawful_sessCod ℓ Pt hLawfulPt pq.1) h
  suffices hfwd : B.ansFwd g x y₁ = B.ansFwd g x y₂ by
    rw [← B.back_fwd g x y₁, ← B.back_fwd g x y₂, hfwd]
  rcases g with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact hPrimInj _ _ rfl heq
  · exact hPrimInj _ _ rfl heq
  · exact hPrimInj _ _ rfl heq
  · exact hPrimInj _ _ rfl heq
  · exact hPrimInj _ _ rfl heq
  · exact hPrimInj _ _ rfl heq
  · exact hPrimInj _ _ rfl heq
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact hPrimInj _ ⟨.samplePt, ()⟩ rfl heq
  · have hFig8C : LawfulBitCodec (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt) :=
      lawfulBitCodec_prod (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option hLawfulPt))
        (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_prod
          (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8))
            (lawfulBitCodec_bitVec 64))
          (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))))
    have hSmRr : LawfulBitCodec (CryptoGames.SM.RecvResult
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)) := by
      delta MainSecurity.instBitCodecSMRecvResult
      exact lawful_via (lawfulBitCodec_option (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option
          (lawfulBitCodec_prod lawful_libsignalMsgPublicPart
            (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))))
        (fun x => by cases x <;> rfl)
    have hCkaSt : LawfulBitCodec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) := by
      delta MainSecurity.instBitCodecDDHState
      exact lawful_via (lawfulBitCodec_sum hLawfulPt (lawfulBitCodec_bitVec 256))
        (fun x => by cases x <;> rfl)
    have hFsSend : LawfulBitCodec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) := by
      delta MainSecurity.instBitCodecRatchetSenderState
      exact lawful_via (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) lawfulBitCodec_nat)
        (fun _ => rfl)
    have hFsRecv :
        LawfulBitCodec (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) := by
      delta MainSecurity.instBitCodecRatchetReceiverState
      exact lawful_via (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
        (lawfulBitCodec_prod lawfulBitCodec_nat
          (lawfulBitCodec_list (lawfulBitCodec_prod lawfulBitCodec_nat
            (lawfulBitCodec_bitVec 256))))) (fun _ => rfl)
    cases g₀ with
    | tr | ch => exact encode_inj_of_lawful (lawfulBitCodec_option hFig8C) heq
    | dl | ij | df => exact encode_inj_of_lawful (lawfulBitCodec_option hSmRr) heq
    | cr =>
        change BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₁) =
          BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₂) at heq
        cases y₁ <;> cases y₂
        · rfl
        · cases heq
        · cases heq
        · rename_i v₁ v₂
          change true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₁) =
            true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₂) at heq
          injection heq with _ hs
          exact congrArg some (partyState_encode_injOn hCkaSt hLawfulPt
            (lawfulBitCodec_bitVec 256) hFsSend hFsRecv
            (hCr x (some v₁) _ hy₁ rfl) (hCr x (some v₂) _ hy₂ rfl) hs)

/-- Default challenger answer `default : (Fig8DFG Pt ℓ).Range _` satisfies `fig8DFChalAnsA`. -/
theorem dfDefault_chalAns {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} (hcap : 1 ≤ cap) (g₀ : SMTagDF)
    (x' : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) :
    fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat (.inr (.inr g₀)) x'
      ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default) := by
  have hfb := (fig8SmDFWireBij ℓ Pt).fwd_back g₀ x' default
  have hlen : Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (fig8SmDFWireBij ℓ Pt) cap (.inr (.inr g₀)) x'
      ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default) := by
    change ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) _).encode
      ((fig8SmDFWireBij ℓ Pt).ansFwd g₀ x'
        ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default))).length ≤ cap
    rw [hfb]; cases g₀ <;> exact hcap
  cases g₀ with
  | tr | ch | dl | ij | df => exact ⟨hlen, trivial, trivial⟩
  | cr => exact ⟨hlen, trivial, trivial, fun _ hy => by rw [hfb] at hy; cases hy⟩

end Fig8DFSimGlue

/-! ## §3. `sessSpqrExtCode` `TblBnd` Bounds -/

section SessSpqrExtBounds

theorem withInlineE_orElse {S : Sig} {O : Ops S} (E : ExtCode O) (t₁ t₂ : InlineTbl O) :
    withInlineE E (t₁.orElse t₂) = withInlineE (withInlineE E t₂) t₁ := by
  cases E; dsimp only [withInlineE, InlineTbl.orElse]
  congr 1 <;> (funext o; cases t₁ o <;> rfl)

theorem exprOps_true {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun _ => True) e := by
  intro Γ t e; induction e <;> simp_all [ExprOps]

theorem exprCalls_true {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ρ : Env Γ) : ExprCalls (fun _ _ => True) e ρ :=
  exprCalls_of_exprOps e ρ (exprOps_true e)

/-- `SitesOK A (fun _ _ => True) cm ρ` holds unconditionally for every `cm` and `ρ`. -/
theorem sitesOK_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) : ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A (fun _ _ => True) cm ρ := by
  intro Γ t cm
  induction cm with
  | caseOpt e _ _ ihn ihs => intro ρ; refine ⟨trivial, ?_⟩; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; refine ⟨trivial, ?_⟩; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | _ => intro ρ; simp_all [SitesOK]

/-- Unconditional `OpTableOKSize` on `(fun _ => True)` for `sessSpqrExtCode`. -/
theorem sessSpqrExtCode_opTableOKSize {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hBnd : TblBnd extraTbl (fun _ _ => 0) 7 4225 N (compOpW ℓ Pt)) :
    OpTableOKSize (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl).opX
      (fun _ => True) 1377 1377
      (sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w) := by
  have hBase : OpTableOKSize (loopBase (atomicPureOps ℓ Pt)).opX (fun _ => True) 1377 1377
      (compSz ℓ Pt w) := fun _ _ _ => Nat.zero_le _
  have hExtra := withInlineE_opTableOKSize (loopBase (atomicPureOps ℓ Pt)) extraTbl hBase
    (hBnd.mono (fun _ _ => Nat.zero_le _) le_rfl le_rfl (fun _ => le_rfl))
  have hMF := withInlineE_opTableOKSize (P := fun _ => True)
    (withInlineE (loopBase (atomicPureOps ℓ Pt)) extraTbl) (compMFTbl ℓ Pt w)
    (fun o _ x => hExtra o (Or.inr trivial) x)
    (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl)
  rintro ((((o₁ | _) | _) | _) | _) _ x
  · change (withInlineE (loopBase (atomicPureOps ℓ Pt))
      ((compMFTbl ℓ Pt w).orElse extraTbl)).opX o₁ x ≤ _
    rw [withInlineE_orElse]; exact hMF o₁ (Or.inr trivial) x
  all_goals exact Nat.zero_le _

end SessSpqrExtBounds

end Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
