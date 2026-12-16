/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Touched.NatInvAt

/-! # Touched-address sidecar: `CompGameDesSer` phase wrappers (`CompGamePhase`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot Fits
  wordsFor ramRunPhase nativeWire)
open _root_.ReductionDsl (Sig SigCodec Ty Env Ops Comp Iface atomicSig)
open _root_.SignalPqxdh (Setup)
open _root_.CryptoVerification.E2E.RAM (BhG bhGame)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp wireSpec wireEval
  AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regOut regLen InvN Hmax LayoutOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseProg)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rC fits_mono)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD laySlope layConst)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (WrPostS NSerPreS NSerS
  nsersPrefixed nsersProd noTblSer)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (e2eTargetGameCodecSat
  unitLayA boolLayA unitLayA_layEnc boolLayA_layEnc unitLayA_layOK boolLayA_layOK
  bhQueryDesCode bhQueryDesLen bhQueryTD unitSerA boolSerA unitSerA_time boolSerA_time
  nsersRaiseStk nsersConst DepAnd IsInl IsInr SubNav NSerSP nsersSub nsersCaseSub
  idxFlatArmS dhSecretsArmS keyIndRSerFull bhRespPairSer natSerSufS NatSerHaltPreS
  pairQLoadCode compInitPC compHandlePC compFinishPC)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrsTouchedBelow BlockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT DetBT DetBT.of_detB_blockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NatInvAt (natInitPC_touched_where_at
  natFinishPC_touched_where_at)

/-! ## 1. Stack-Buffered Native Bit-Stream Serializer Aliases -/

section NSerSTAliases
variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

@[expose] def NSerST {stk : Nat} {t : Ty S} {π : List Bool} (S0 : NSerS w enc lenR stk t π) : Prop :=
  Form1.Composition.CompQuerySer.NSerST S0

theorem NSerST.detBT {stk : Nat} {t : Ty S} {π : List Bool} {S0 : NSerS w enc lenR stk t π}
    (hT : NSerST S0) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length) g
      (WrPostS w lenR stk acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) :=
  Form1.Composition.CompQuerySer.NSerST.detBT hT M p o hb H R v acc hc

theorem nsersRaiseStk_t {stk stk' : Nat} {t : Ty S} {π : List Bool} (hs : stk ≤ stk')
    {A : NSerS w enc lenR stk t π} (hA : NSerST A) : NSerST (nsersRaiseStk hs A) :=
  Form1.Composition.CompGameDesSer.nsersRaiseStk_t hs hA

theorem nsersPrefixed_t {stk : Nat} (h13 : 13 ≤ lenR.val) (bs : List Bool) {t : Ty S}
    {π : List Bool} {A : NSerS w enc lenR stk t π} (hA : NSerST A) :
    NSerST (nsersPrefixed h13 bs A) :=
  Form1.Composition.CompQuerySer.nsersPrefixed_t h13 bs hA

theorem nsersProd_t {stk : Nat} (h13 : 13 ≤ lenR.val) {t u : Ty S} {π : List Bool}
    {A : NSerS w enc lenR stk t (π ++ [false])} {B : NSerS w enc lenR stk u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) : NSerST (nsersProd h13 A B) :=
  Form1.Composition.CompQuerySer.nsersProd_t h13 hA hB

theorem nsersConst_t (stk : Nat) (h13 : 13 ≤ lenR.val) (t : Ty S) (bs π : List Bool) :
    NSerST (nsersConst (w := w) (enc := enc) stk h13 t bs π) :=
  Form1.Composition.CompGameDesSer.nsersConst_t stk h13 t bs π

@[expose] def NSerSPT {stk : Nat} {T : Ty S} {π : List Bool} {P : T.denote → Prop}
    (A : NSerSP w enc lenR stk T π P) : Prop :=
  Form1.Composition.CompGameDesSer.NSerSPT A

theorem NSerSPT.detBT {stk : Nat} {T : Ty S} {π : List Bool} {P : T.denote → Prop}
    {A : NSerSP w enc lenR stk T π P} (hT : NSerSPT A) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (o hb H R : Nat) (v : T.denote) (hv : P v) (acc : List Bool)
    (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (NSerPreS w enc lenR stk hb H R T v π acc (A.bits v hv).length) g
      (WrPostS w lenR stk acc (A.bits v hv)) (A.time v hv)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v hv).length)) :=
  let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v hv acc hc
  ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v hv acc hc)⟩

theorem NSerSP.toNSerS_t {stk : Nat} {T : Ty S} {π : List Bool}
    {A : NSerSP w enc lenR stk T π (fun _ => True)} (hA : NSerSPT A) : NSerST A.toNSerS :=
  Form1.Composition.CompGameDesSer.NSerSP.toNSerS_t hA

theorem nsersSub_t {stk : Nat} {T subT : Ty S} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P subT) {A : NSerS w enc lenR stk subT F.πs} (hA : NSerST A) :
    NSerSPT (nsersSub F A) :=
  Form1.Composition.CompGameDesSer.nsersSub_t F hA

theorem nsersCaseSub_t {stk : Nat} {T A B : Ty S} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    {onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv)))}
    {onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv)))}
    (hL_ok : NSerSPT onInl) (hR_ok : NSerSPT onInr) : NSerSPT (nsersCaseSub h13 F onInl onInr) :=
  Form1.Composition.CompGameDesSer.nsersCaseSub_t h13 F hL_ok hR_ok

end NSerSTAliases

theorem noTblSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S) (ht : t.NoTbl) (π : List Bool) : NSerST (noTblSer (w := w) h13 t ht π) :=
  Form1.Composition.CompQuerySer.noTblSer_t h13 t ht π

section AtomicSerT
variable {ℓ : Nat} {Pt : Type} [BitCodec Pt]

theorem unitSerA_t (w : Nat) (π : List Bool := []) :
    NSerIT (unitSerA (ℓ := ℓ) (Pt := Pt) w π) := Form1.Composition.CompGameDesSer.unitSerA_t w π
theorem boolSerA_t (w : Nat) (π : List Bool := []) :
    NSerIT (boolSerA (ℓ := ℓ) (Pt := Pt) w π) := Form1.Composition.CompGameDesSer.boolSerA_t w π
theorem idxFlatArmS_t (w idx : Nat) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) {π : List Bool} :
    NSerST (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)) :=
  Form1.Composition.CompGameDesSer.idxFlatArmS_t w idx t ht
theorem dhSecretsArmS_t (w : Nat) {π : List Bool} :
    NSerST (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)) :=
  Form1.Composition.CompGameDesSer.dhSecretsArmS_t w
theorem keyIndRSerFull_t (w : Nat) (π : List Bool := []) :
    NSerST (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π) :=
  Form1.Composition.CompGameDesSer.keyIndRSerFull_t w π

end AtomicSerT

theorem natSerHaltST_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw : 0 < w)
    {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {stk : Nat} {St : Ty S}
    (S0 : NSerS w enc regLen stk St []) (hS0 : NSerST S0) {p : RAMProgram numRegs}
    {o extra HB Hm tS B : Nat} (hB : Hm + tS ≤ B) (Pser : St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c) (fun _ => B) := by
  obtain ⟨tSH', _, gH, _, hsp⟩ := Form1.Composition.CompGameDesSer.natSerHaltS_spec_regOut
    (spec := spec) hw M enc p o extra stk HB Hm tS S0 Pser (fun _ _ => True) htS (fun _ _ => trivial) hblk
  exact ⟨tSH', gH, block_mono hsp (fun _ _ h => h) (fun c _ _ ⟨v, hv, hSH⟩ _ hp =>
      by have := (hp v hv hSH).2; have := hSH.2.2.1; omega) le_rfl,
    (Form1.Composition.CompGameDesSer.natSerSufS_touched (spec := spec) hw M enc p o extra stk HB Hm tS
      S0 hS0 Pser htS hblk).mono (fun _ _ h => h) (fun _ _ ⟨_, _, _, _, hHm, _⟩ => by omega)⟩

/-! ## 2. `bhQueryDes_desOKT`, Glue Aliases, and Phase `*_touched_where` Theorems -/

theorem bhQueryDes_desOKT {S : Setup} {ℓ w : Nat} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (In : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop)
    (hIn : ∀ bs q, In bs q → ∃ t : (BhG S ℓ).Domain,
      bs = (bhGame S ℓ).encQ t ∧ q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
      Fits w bs.length ∧ bhQueryTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o bhQueryDesLen HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In :=
  Form1.Composition.CompGameDesSer.bhQueryDes_desOKT hw4 M p o HB T In hIn hc

@[simp] theorem pairQLoadCode_isSimpleAll (dst qSlot : Nat) :
    isSimpleAll (pairQLoadCode dst qSlot) = true := rfl

theorem pairQLoadCode_instrsTouchedBelow (dst qSlot B : Nat) (c : RAMCfg numRegs)
    (hq : c.data.regs regFp + qSlot < B) (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B) (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (pairQLoadCode dst qSlot) c :=
  Form1.Composition.CompGameDesSer.pairQLoadCode_instrsTouchedBelow dst qSlot B c hq hd hp hhp

section PhaseTouched
variable {ℓ w B : Nat} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type}
  {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)

theorem compInitPC_touched_where (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat) (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [.unit] (.prod .unit σ)) (hW : NatWidthOK w HB Δ Q tS)
    (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ) (htD : w + 25 ≤ tD) (htS : 10 ≤ tS)
    (bs : List Bool) (hbs : bs = []) {time : Env [.unit] → Nat} (htime : time (.cons () .nil) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons () .nil))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body)
      (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst).pre.length lB cm [1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body)
        fuel (RAMSnapshot.empty numRegs) bs) → ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end; have hHB0 := hL.2.1
  have hin : InOK w HB [] := ⟨fits_mono hW.2 (by change 0 ≤ Hmax HB Δ Q + tS; omega), by
    rw [packBits_length hw]
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]; omega⟩
  have hHm : HB + Δ ≤ Hmax HB Δ Q := by
    unfold Hmax; have := Nat.le_mul_of_pos_left Δ (show 0 < Q + 2 by omega); omega
  exact natInitPC_touched_where_at P hw M (aEnc ℓ Pt) Ans FB HB dst room (HB + Δ) (Hmax HB Δ Q)
    xMax lB tB tD tS hB (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (unitSerA_t w []) body hlB cm (x := ())
    (fun _ => True) (fun _ _ => trivial) hW hL (by omega) hHm
    (fun _ _ => by rw [unitSerA_time]; omega) [] hin (unitLayA_layEnc ()).symm (unitLayA_layOK ())
    trivial (by simp [unitLayA, ndesSlopeTD, laySlope, layConst]; omega) htime hfits hok fuel

theorem compFinishPC_touched_where (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat) (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool) {s : σ.denote} {b : Bool} {k : Nat} (hkQ : k ≤ Q)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (bs : List Bool) (hbs : bs = (nativeWire false).encode b) (hin : InOK w HB bs)
    {time : Env [σ, .bool] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body)
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  have hle : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + (Q - k + 1) * Δ ≤ Hmax HB Δ Q := by unfold Hmax; omega
  exact natFinishPC_touched_where_at P hw M (aEnc ℓ Pt) Ans FB HB dst room (HB + (Q - k + 1) * Δ)
    (Hmax HB Δ Q) xMax lB tB tD tS hB (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (boolSerA_t w []) body hlB cm (s := s) (b := b)
    (fun _ => True) (fun _ _ => trivial) hW hL (by unfold Hmax; omega)
    (fun o _ => by rw [boolSerA_time]; omega) snap hsnap_tch ⟨hinv.1, hinv.2.1, hHm, hinv.2.2⟩
    _ hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega) htime hfits hok fuel

theorem compHandlePC_touched_where {S : Setup} (hw4 : 4 ≤ w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat) (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {s : σ.denote} (t : (BhG S ℓ).Domain)
    (hResp : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    {k k' : Nat} (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t)) (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    {time : Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → Nat}
    (htime : time (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
        fuel snap ((bhGame S ℓ).encQ t)) → ∀ a ∈ c_end.touched, a < B := by
  have hDS : Form1.Composition.CompGameDesSer.DesSerOKGT I w M (aEnc ℓ Pt) Ans
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
      (fun p v => True ∧ InvN w (aEnc ℓ Pt) HB Δ Q σ k' p.2 v.2) B :=
    Form1.Composition.CompGameDesSer.compHandle_desSerOKVT hw4 M FB HB dst room Δ Q xMax lB tB tD tS
      B body hlB t (fun _ _ => True)
      (fun r => 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
      _ hResp hW hL hΔ (fun _ h => h) (fun _ _ => trivial) k k' hk hkQ snap s hinv hin htD hB
  have hHB : HB ≤ Hmax HB Δ Q := by change HB ≤ HB + _; omega
  exact fun {_ _} h =>
    hDS.phaseProg_touched_where_comp P hlB htime hfits hok hsnap_tch (by have := hin.2; omega) h

end PhaseTouched

end Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase
