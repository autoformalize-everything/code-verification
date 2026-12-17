/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import flatPtCodecCode/SerNatOKP/CodecCode/SessG appear in public phase codec signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import LibsignalBinary.Specifications.CryptoGames.SM.Game
import Computational.Proofs.WordRAM.Session.FsPhaseCodec

/-!
# Native Phase `CodecCode` for `SessG ℓ` (`e2eSessionCodec ℓ Pt`) (`Session/SpkSessCodec`)

**Not trusted.** Concrete, table-free, loop-free native phase deserializers (`smQDesCode`) and
query-conditioned serializers (`smRSerCode`) for `e2eSessionCodec ℓ Pt` (`SessG ℓ`), plus
`sessGameCodecCode` and `(sessionClassesAbs …).sess` extractors.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (Bytes SessAdv)
open CryptoVerification.E2E.RAM (SessG gameOf)
open MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram instBitCodecSMRecvResult)
open ReductionDsl (B BV256 BV512 GhostStT PlainT Sig Ty atomicSig e2eSessionCodec partyToBool
  recvResultDec recvResultT smQT smRT)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_nat
  lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK desPrologue)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.Interface (Repr numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_ite_false det_ite_true det_of
  det_seq det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rD rN rONE rR rT rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (InOK fits_mono regC regOut regSt regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.DslBitCodecProofs (lawfulBitCodec_bytes
  lawfulBitCodec_ghostState)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_via)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_of_le_w fits_one)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nwSerCode nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPtDesCode sLayPtDesCode_length
  sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP SerNatPost SerNatPre regLen_ge13
  serNatOKP_of_flatSer)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode nativeWire_decodeOut)

namespace Computational.Proofs.WordRAM.Session.SpkSessCodec

/-! ## 1. `(sessionClassesAbs Pt ℓ w n q).sess` Extractors -/

theorem allGameQueries_of_fit {ι α : Type} {G : OracleSpec ι} [BitCodec G.Domain] (n : ℕ)
    (oa : OracleComp (unifSpec + G) α) (h : AllGameQueriesFit n oa) :
    AllGameQueries (fun t : G.Domain => (BitCodec.encode t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih =>
    cases qy with
    | inl _ => exact fun u => ih u (h u)
    | inr _ => exact ⟨h.1, fun u => ih u (h.2 u)⟩

theorem sessClass_queryBound {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ}
    (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    IsQueryBoundP X (fun qy => qy.isRight = true) q :=
  hX.1.1.1.of_imp fun qy hqy => by rcases qy with _ | _ <;> cases hqy; rfl

theorem sessClass_allGameQueries {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ}
    (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    AllGameQueries (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n) X :=
  allGameQueries_of_fit n X hX.1.1.2

/-! ## 2. In-Heap Sum Reassociation (`assocSumCode`, `desFOK_assocSum`) -/

section AssocSum

/-- Right-reassociate `(α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ)`. -/
@[expose] def assocSumVal {α β γ : Type} : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

@[expose] def assocSumInrArm : List (RAMInstr numRegs) :=
  [.store regHp rONE, .bin .add rD regHp rONE, .store rD regX, .copy regX regHp,
   .bin .add regHp rD rONE]

@[expose] def assocSumInlInrArm : List (RAMInstr numRegs) :=
  [.bin .add rD regX rONE, .load rN rD, .store regHp rZ, .bin .add rD regHp rONE, .store rD rN,
   .bin .add rT rD rONE, .store rT rONE, .bin .add rD rT rONE, .store rD regHp, .copy regX rT,
   .bin .add regHp rD rONE]

@[expose] def assocSumInlArm (o' : Nat) : List (RAMInstr numRegs) :=
  [.bin .add rD regX rONE, .load regX rD, .load rT regX] ++
    iteC (.eq rT rZ) (o' + 3) (fun _ => assocSumInlInrArm) (fun _ => [])

/-- In-heap pointer reassociator converting `Repr (.sum (.sum A B) C) v` in `regX` into
`Repr (.sum A (.sum B C)) (assocSumVal v)` in `regX` (`26` instructions, `≤ 4` heap words). -/
@[expose] def assocSumCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .load rT regX] ++
    iteC (.eq rT rZ) (o + 3) (fun _ => assocSumInrArm) assocSumInlArm

theorem assocSumCode_length (o : Nat) : (assocSumCode o).length = 26 := by
  simp [assocSumCode, assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC]

/-- Append `assocSumCode` to a `DesFOK` block keeping `regSt` (delegated to `FsPhaseCodec`). -/
theorem desFOK_assocSum {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : Nat} {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (hD : DesFOK (spec := spec) w M enc p o len hb regC regT regX (· = regSt)
      (.sum (.sum A B) C) tD In)
    (hc : BlockAt p (o + len) (assocSumCode (o + len)))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOK (spec := spec) w M enc p o (len + 26) hb regC regT regX (· = regSt)
      (.sum A (.sum B C)) (fun n => tD n + 26) In' :=
  Computational.Proofs.WordRAM.Session.FsPhaseCodec.desFOK_assocSum_keep
    hw (fun _ h => Or.inr h) hD hc
    (fun bs v' hv' => by
      obtain ⟨v, hv, rfl⟩ := hIn bs v' hv'
      exact ⟨v, hv, by rcases v with (a | b) | c <;> rfl⟩)

end AssocSum

/-! ## 3. `smQT` 5-Way Deserializer (`smQDesCode`) -/

section SmQDes

@[expose, reducible] def sumL5 {S : Sig} (Q0 Q1 Q2 Q3 Q4 : Ty S) : Ty S :=
  .sum (.sum (.sum (.sum Q0 Q1) Q2) Q3) Q4

@[expose, reducible] def sumR5 {S : Sig} (Q0 Q1 Q2 Q3 Q4 : Ty S) : Ty S :=
  .sum Q0 (.sum Q1 (.sum Q2 (.sum Q3 Q4)))

@[expose] def assoc5Val {α0 α1 α2 α3 α4 : Type} :
    ((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) → α0 ⊕ (α1 ⊕ (α2 ⊕ (α3 ⊕ α4)))
  | .inl (.inl (.inl (.inl q0))) => .inl q0
  | .inl (.inl (.inl (.inr q1))) => .inr (.inl q1)
  | .inl (.inl (.inr q2)) => .inr (.inr (.inl q2))
  | .inl (.inr q3) => .inr (.inr (.inr (.inl q3)))
  | .inr q4 => .inr (.inr (.inr (.inr q4)))

@[expose] def assoc5Code (o : Nat) : List (RAMInstr numRegs) :=
  assocSumCode o ++ (assocSumCode (o + 26) ++ assocSumCode (o + 52))

theorem assoc5Code_length (o : Nat) : (assoc5Code o).length = 78 := by
  simp [assoc5Code, assocSumCode_length]

@[expose, reducible] def smQ0 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod PlainT (.opt BV512))

@[expose, reducible] def smQ1 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))

@[expose, reducible] def smQ23 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (B 32)

@[expose, reducible] def smQL (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  sumL5 (smQ0 ℓ Pt) (smQ1 ℓ Pt) (smQ23 ℓ Pt) (smQ23 ℓ Pt) .bool

@[expose] def smQLOfQ {ℓ : ℕ} {Pt : Type} : (SessG ℓ).Domain → (smQL ℓ Pt).denote
  | .inl (.inl (.inl (.inl (p, m, r)))) => .inl (.inl (.inl (.inl (partyToBool p, (m, r)))))
  | .inl (.inl (.inl (.inr (p, m0, m1, r)))) =>
      .inl (.inl (.inl (.inr (partyToBool p, (m0, (m1, r))))))
  | .inl (.inl (.inr (p, c))) => .inl (.inl (.inr (partyToBool p, c)))
  | .inl (.inr (p, c)) => .inl (.inr (partyToBool p, c))
  | .inr p => .inr (partyToBool p)

theorem assoc5Val_smQLOfQ {ℓ : ℕ} {Pt : Type} (q : (SessG ℓ).Domain) :
    assoc5Val (smQLOfQ (Pt := Pt) q) = (e2eSessionCodec ℓ Pt).qenc q := by
  rcases q with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> rfl

theorem smQL_noTbl (ℓ : ℕ) (Pt : Type) : (smQL ℓ Pt).NoTbl := adm_noTbl (smQL ℓ Pt) rfl

theorem smQL_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (q : (SessG ℓ).Domain) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)) (smQLOfQ q) =
      BitCodec.encode q := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  rcases q with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;>
    (cases p <;> try cases r) <;> rfl

@[expose] def smQDesCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw0 : 0 < w) (o : Nat) : List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++
    (sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt) (o + 4) ++
      assoc5Code (o + 4 + sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt))))

@[expose] def smQDesLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw0 : 0 < w) : Nat :=
  4 + sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt) + 78

theorem smQDesCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw0 : 0 < w) (o : Nat) :
    (smQDesCode ℓ Pt w hw0 o).length = smQDesLen ℓ Pt w hw0 := by
  simp [smQDesCode, smQDesLen, desPrologue, sLayPtDesCode_length, assoc5Code_length]; omega

end SmQDes

/-! ## 4. Query-Dispatched `smRT GhostStT` Serializer (`smRSerCode`, `smRSerCode_serNatOKP`, `smR_decR`) -/

section SmRSer

/-- Prepend a straight-line register/state-preserving prefix `code` before a `SerNatOKP` block. -/
private theorem serNatOKP_prepend {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lP lR HB Hmax tS : Nat}
    {Rt Ut : Ty S} {P : Rt.denote → Prop} {Q : Ut.denote → Prop}
    {Extra1 Extra2 : RAMCfg numRegs → Prop} {Out : List Bool → Ut.denote → Prop}
    (proj : Rt.denote → Ut.denote) (code : List (RAMInstr numRegs)) (hlP : code.length = lP)
    (hPblk : BlockAt p o code) (hPQ : ∀ v, P v → Q (proj v)) (hle : 2 * lP ≤ tS)
    (hSub : SerNatOKP (spec := spec) w M enc p (o + lP) lR HB Hmax (tS - 2 * lP) Ut Q Extra2 Out)
    (hStep : ∀ v c, P v → SerNatPre w enc HB Hmax tS Rt v Extra1 c →
      SafeAll w code c ∧
      SerNatPre w enc HB Hmax (tS - 2 * lP) Ut (proj v) Extra2 (execs code c) ∧
      (execs code c).data.regs regHp = c.data.regs regHp ∧
      (execs code c).data.regs regFp = c.data.regs regFp ∧
      (execs code c).data.regs regSt = c.data.regs regSt ∧
      (execs code c).data.mem = c.data.mem) :
    SerNatOKP (spec := spec) w M enc p o (lP + lR) HB Hmax tS Rt P Extra1
      (fun bs v => Out bs (proj v)) := by
  obtain ⟨tS', hw', hsum, hSubSpec⟩ := hSub
  refine ⟨lP + tS', hw', by omega, fun v hvP => ?_⟩
  obtain ⟨gS, hgS⟩ := hSubSpec (proj v) (hPQ v hvP)
  have hD1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hPblk)
      hlP).mono'
    (Pre' := SerNatPre w enc HB Hmax tS Rt v Extra1) (Q' := fun c c' => c' = execs code c)
    (t' := lP) (fun c hc => (hStep v c hvP hc).1) (fun _ _ _ _ => rfl) hlP.le
  have hSeq := det_seq hD1 (det_of hgS) (fun c _ hc rfl => (hStep v c hvP hc).2.1)
  refine ⟨_, hSeq.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c'' ⟨_, hcPre⟩ ⟨hpc'', rfl, -, oOut, oFit, oWords, oHp, oFp, oSt, oMem⟩
  obtain ⟨-, -, eHp, eFp, eSt, eMem⟩ := hStep v c hvP hcPre
  exact ⟨hpc'', oOut, oFit, oWords, oHp.trans eHp, oFp.trans eFp, oSt.trans eSt,
    fun a ha => by rw [oMem a (by rw [eHp]; exact ha), eMem]⟩

private theorem serNatOKP_of_proj_flatSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw0 : 0 < w) {M : RAMMacros}
    {Rt Ut : Ty (atomicSig ℓ Pt)} (hf : tyFlat Ut = true) (proj : Rt.denote → Ut.denote)
    (projCode : List (RAMInstr numRegs)) (lP : Nat) (hlP : projCode.length = lP)
    (hSafe : ∀ (HB Hmax : Nat) (v : Rt.denote) (c : RAMCfg numRegs),
      Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem Rt v (c.data.regs regX) →
      Fits w (Hmax + 1) → c.data.regs regHp ≤ Hmax →
      SafeAll w projCode c ∧
      Repr w (aEnc ℓ Pt) HB ((execs projCode c).data.regs regHp) (execs projCode c).data.mem Ut
        (proj v) ((execs projCode c).data.regs regX) ∧
      (execs projCode c).data.regs regHp = c.data.regs regHp ∧
      (execs projCode c).data.regs regFp = c.data.regs regFp ∧
      (execs projCode c).data.regs regSt = c.data.regs regSt ∧
      (execs projCode c).data.regs regOut = c.data.regs regOut ∧
      (execs projCode c).data.regs regC = c.data.regs regC ∧
      (execs projCode c).data.mem = c.data.mem)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : Rt.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v →
      2 * lP + 2 * (5 + (48 * ((Ut.bitCodec (tyFlat_noTbl Ut hf)).encode (proj v)).length +
        flatTimeConst Ut []) + 5) ≤ tS)
    (hlP_pos : 0 < lP) (hlP_le : 2 * lP ≤ tS)
    (hc : BlockAt p o
      (projCode ++ nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 Ut hf []) regX
        (o + lP))) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o
      (lP + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 Ut hf []).len + 5))
      HB Hmax tS Rt P Extra
      (fun bs v => bs = (Ut.bitCodec (tyFlat_noTbl Ut hf)).encode (proj v)) := by
  obtain ⟨hPblk, hSblk⟩ := blockAt_app hc hlP
  exact serNatOKP_prepend (spec := spec) (Q := fun u => ∃ v, P v ∧ proj v = u)
    (Extra2 := fun _ => True)
    proj projCode hlP hPblk (fun v hv => ⟨v, hv, rfl⟩) hlP_le
    (serNatOKP_of_flatSer (spec := spec) (M := M) hw0 Ut hf
      (fun _ ⟨v, hvP, hvu⟩ => by subst hvu; have := htS v hvP; omega) hSblk)
    fun v c _ ⟨hR, hOut, hC, hHB, hHm, hFit, _⟩ => by
      obtain ⟨hSf, hRu, eHp, eFp, eSt, eOut, eC, eMem⟩ :=
        hSafe HB Hmax v c hR (fits_mono (by omega) hFit) hHm
      exact ⟨hSf, ⟨hRu, by rw [eOut, eHp, hOut], by rw [eC, eHp, hC], by rw [eHp]; exact hHB,
        by rw [eHp]; exact hHm, fits_mono (by omega) hFit, trivial⟩, eHp, eFp, eSt, eMem⟩

theorem optBytes_noTbl (ℓ : ℕ) (Pt : Type) : (Ty.opt (B 32) (S := atomicSig ℓ Pt)).NoTbl :=
  tyFlat_noTbl _ rfl

theorem optRecv_noTbl (ℓ : ℕ) (Pt : Type) :
    (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).NoTbl := tyFlat_noTbl _ rfl

theorem optGhost_noTbl (ℓ : ℕ) (Pt : Type) :
    (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).NoTbl := tyFlat_noTbl _ rfl

@[expose] def smRArm0Code (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : Nat) :
    List (RAMInstr numRegs) :=
  [.load regX regX] ++
    nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []) regX
      (o + 1)

@[expose] def smRArm0Len (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) : Nat :=
  1 + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []).len + 5)

theorem smRArm0Code_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : Nat) :
    (smRArm0Code ℓ Pt w o).length = smRArm0Len ℓ Pt w := by
  simp [smRArm0Code, smRArm0Len, nwSerCode_length]; omega

@[expose] def smRArm1Code (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : Nat) :
    List (RAMInstr numRegs) :=
  [.const rONE 1, .bin .add rD regX rONE, .load regX rD, .load regX regX] ++
    nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) rfl []) regX (o + 4)

@[expose] def smRArm1Len (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) : Nat :=
  4 + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) rfl []).len + 5)

theorem smRArm1Code_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : Nat) :
    (smRArm1Code ℓ Pt w o).length = smRArm1Len ℓ Pt w := by
  simp [smRArm1Code, smRArm1Len, nwSerCode_length]; omega

@[expose] def smRArm2Code (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : Nat) :
    List (RAMInstr numRegs) :=
  [.const rONE 1, .bin .add rD regX rONE, .load regX rD, .bin .add rD regX rONE, .load regX rD] ++
    nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []) regX
      (o + 5)

@[expose] def smRArm2Len (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) : Nat :=
  5 + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []).len + 5)

theorem smRArm2Code_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : Nat) :
    (smRArm2Code ℓ Pt w o).length = smRArm2Len ℓ Pt w := by
  simp [smRArm2Code, smRArm2Len, nwSerCode_length]; omega

section SmRArms
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
  {P : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop} {Extra : RAMCfg numRegs → Prop}

private theorem smRArm0_serNatOKP (hw0 : 0 < w) (htS0 : 2 ≤ tS)
    (htS : ∀ v, P v → 2 + 2 * (5 + (48 * (((Ty.opt (B 32) (S := atomicSig ℓ Pt)).bitCodec
        (optBytes_noTbl ℓ Pt)).encode v.1).length +
      flatTimeConst (Ty.opt (B 32) (S := atomicSig ℓ Pt)) []) + 5) ≤ tS)
    (hc : BlockAt p o (smRArm0Code ℓ Pt w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (smRArm0Len ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) P Extra
      (fun bs v => bs = ((Ty.opt (B 32) (S := atomicSig ℓ Pt)).bitCodec
        (optBytes_noTbl ℓ Pt)).encode v.1) :=
  serNatOKP_of_proj_flatSer (Rt := smRT GhostStT) (Ut := .opt (B 32)) hw0 rfl Prod.fst
    [.load regX regX] 1 rfl
    (fun _ _ _ c hR _ _ => ⟨by simp [SafeAll, Safe],
      by simpa [exec, RAMData.set, regHp, regX] using hR.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    htS (by decide) htS0 hc

private theorem smRArm1_serNatOKP (hw0 : 0 < w) (htS0 : 8 ≤ tS)
    (htS : ∀ v, P v → 8 + 2 * (5 + (48 * (((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
        (optRecv_noTbl ℓ Pt)).encode v.2.1).length +
      flatTimeConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS)
    (hc : BlockAt p o (smRArm1Code ℓ Pt w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (smRArm1Len ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) P Extra
      (fun bs v => bs = ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
        (optRecv_noTbl ℓ Pt)).encode v.2.1) :=
  serNatOKP_of_proj_flatSer (Rt := smRT GhostStT) (Ut := .opt recvResultT) hw0 rfl
    (fun v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote => v.2.1)
    [.const rONE 1, .bin .add rD regX rONE, .load regX rD, .load regX regX] 4 rfl
    (fun _ _ _ c hR hFit hHm => by
      have h1 := fits_one hw0; have hxH := hR.2.2.1
      have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono (by omega) hFit
      simp only [regX] at hfX1
      exact ⟨by simp [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, regX, rONE, h1, hfX1],
        by simpa [exec, RAMData.set, RAMBinOp.eval, regHp, regX, rD, rONE] using
          hR.2.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    htS (by decide) htS0 hc

private theorem smRArm2_serNatOKP (hw0 : 0 < w) (htS0 : 10 ≤ tS)
    (htS : ∀ v, P v → 10 + 2 * (5 + (48 * (((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec
        (optGhost_noTbl ℓ Pt)).encode v.2.2).length +
      flatTimeConst (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS)
    (hc : BlockAt p o (smRArm2Code ℓ Pt w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (smRArm2Len ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) P Extra
      (fun bs v => bs = ((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec
        (optGhost_noTbl ℓ Pt)).encode v.2.2) :=
  serNatOKP_of_proj_flatSer (Rt := smRT GhostStT) (Ut := .opt GhostStT) hw0 rfl
    (fun v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote => v.2.2)
    [.const rONE 1, .bin .add rD regX rONE, .load regX rD, .bin .add rD regX rONE, .load regX rD]
    5 rfl
    (fun _ _ _ c hR hFit hHm => by
      have h1 := fits_one hw0; have hxH := hR.2.2.1; have hyH := hR.2.2.2.2.2.2.1
      have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono (by omega) hFit
      have hfY1 : Fits w (c.data.mem (c.data.regs regX + 1) + 1) := fits_mono (by omega) hFit
      simp only [regX] at hfX1 hfY1
      exact ⟨by simp [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, h1,
          hfX1, hfY1],
        by simpa [exec, RAMData.set, RAMBinOp.eval, regHp, regX, rD, rONE] using
          hR.2.2.2.2.2.2.2.2, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    htS (by decide) htS0 hc

end SmRArms

/-- Inductive `.sum QtA QtB` tag-branching combinator reading `mem[rR]`:
* on `.inl qa` (`mem[rR] = 0`), jumps to `serA` (`5` steps);
* on `.inr qb` (`mem[rR] = 1`), advances `rR := mem[rR + 1]` and runs `serB` (`7` steps). -/
@[expose] def serSumStepCode (serA serB : Nat → List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .load rT rR] ++
    iteC (.eq rT rZ) (o + 3)
      (fun oE => [.bin .add rD rR rONE, .load rR rD] ++ serB (oE + 2))
      serA

theorem serSumStepCode_length (serA serB : Nat → List (RAMInstr numRegs)) (lA lB : Nat)
    (hA : ∀ o, (serA o).length = lA) (hB : ∀ o, (serB o).length = lB) (o : Nat) :
    (serSumStepCode serA serB o).length = 7 + lA + lB := by
  simp [serSumStepCode, iteC, hA, hB]; omega

private theorem serSumStep_ok {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw0 : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {serA serB : Nat → List (RAMInstr numRegs)}
    {lA lB o HB Hmax tS : Nat} {QtA QtB Rt : Ty S} (q : (Ty.sum QtA QtB).denote)
    {P : Rt.denote → Prop} {Out : List Bool → Rt.denote → Prop}
    (hAlen : ∀ o', (serA o').length = lA) (hBlen : ∀ o', (serB o').length = lB) (htS0 : 14 ≤ tS)
    (hc : BlockAt p o (serSumStepCode serA serB o))
    (hArm : match q with
      | .inl _ => BlockAt p (o + 3 + (2 + lB) + 2) (serA (o + 3 + (2 + lB) + 2)) →
          SerNatOKP (spec := spec) w M enc p (o + 3 + (2 + lB) + 2) lA HB Hmax (tS - 14) Rt P
            (fun _ => True) Out
      | .inr qb => BlockAt p (o + 3 + 1 + 2) (serB (o + 3 + 1 + 2)) →
          SerNatOKP (spec := spec) w M enc p (o + 3 + 1 + 2) lB HB Hmax (tS - 14) Rt P
            (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem QtB qb (c.data.regs rR)) Out) :
    SerNatOKP (spec := spec) w M enc p o (7 + lA + lB) HB Hmax tS Rt P
      (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) q
        (c.data.regs rR)) Out := by
  obtain ⟨hpre, hite⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rONE 1, .const rZ 0, .load rT rR]).length = 3)
  dsimp only [List.length_cons, List.length_nil] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : ([RAMInstr.bin .add rD rR rONE, .load rR rD] ++ serB (o + 3 + 1 + 2)).length =
      2 + lB := by simp [hBlen]; omega
  rw [hELen] at hbr hj hT; rw [hAlen _] at hj
  have h1fit := fits_one hw0; have h0fit : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  let ExD : RAMCfg numRegs → Prop := fun d =>
    d.data.regs rT = d.data.mem (d.data.regs rR) ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
      Repr w enc HB (d.data.regs regHp) d.data.mem (.sum QtA QtB) q (d.data.regs rR)
  have hLift : ∀ {tS' hw' tSB oArm : Nat}, tS' + hw' ≤ tSB → 2 + tSB ≤ tS - 6 →
      (∀ v, P v → ∃ (g cEnd : RAMCfg numRegs → RAMCfg numRegs), (∀ c, (g c).data = (cEnd c).data) ∧
        DetB (spec := spec) w M p (o + 3) (4 + lA + lB)
          (SerNatPre w enc HB Hmax (tS - 6) Rt v ExD) g
          (fun c _ => SerNatPost w hw' Out v (goto c oArm) (cEnd c)) (tS' + 2)) →
      SerNatOKP (spec := spec) w M enc p (o + 3) (4 + lA + lB) HB Hmax (tS - 6) Rt P ExD Out := by
    intro tS' hw' _ _ hsum hle hD
    refine ⟨tS' + 2, hw', by omega, fun v hvP => ?_⟩
    obtain ⟨g, cEnd, hEq, hg⟩ := hD v hvP
    refine ⟨g, hg.mono (fun _ h => h) ?_ le_rfl⟩
    rintro c c'' _ ⟨hpc'', rfl, oOut, oFit, oWords, oHp, oFp, oSt, oMem⟩
    rw [← hEq c] at oFit oWords oHp oFp oSt oMem
    exact ⟨hpc'', by simpa [Compile.PhaseSim.haltOut, hEq c] using oOut, oFit, oWords,
      by simpa [goto_data] using oHp, by simpa [goto_data] using oFp, by simpa [goto_data] using oSt,
      fun a ha => oMem a (by simpa [goto_data] using ha)⟩
  have hSub : SerNatOKP (spec := spec) w M enc p (o + 3) (4 + lA + lB) HB Hmax (tS - 6) Rt P ExD Out := by
    cases q with
    | inl qa =>
      obtain ⟨tS', hw', hsum, hASpec⟩ := hArm hT
      exact hLift hsum (by omega) fun v hvP => by
        obtain ⟨gA, hgA⟩ := hASpec v hvP
        have hIte := DetB.len_eq (len' := 4 + lA + lB)
          (det_ite_true (.eq rT rZ) (Pre := SerNatPre w enc HB Hmax (tS - 6) Rt v ExD)
            hbr hj (det_of hgA)
            (fun _ _ ⟨_, _, _, _, _, _, hTm, _, hZ0, hRq⟩ => by simp [condHolds, hTm, hRq.2.2.2.1, hZ0])
            (fun _ _ ⟨hR, hOut, hC, hHB, hHm, hFit, _⟩ =>
              ⟨hR, hOut, hC, hHB, hHm, fits_mono (by omega) hFit, trivial⟩)) (by omega)
        exact ⟨_, _, fun _ => rfl, hIte.mono (fun _ h => h)
          (fun _ _ _ ⟨h1, h2, h3⟩ => by subst h2; exact ⟨h1, rfl, h3⟩) le_rfl⟩
    | inr qb =>
      obtain ⟨hAdv, hBblk⟩ := blockAt_app hE
        (rfl : ([RAMInstr.bin .add rD rR rONE, .load rR rD]).length = 2)
      dsimp only [List.length_cons, List.length_nil] at hBblk
      have hElseOK := serNatOKP_prepend (spec := spec) (w := w) (M := M) (enc := enc)
        (HB := HB) (Hmax := Hmax) (lP := 2) (tS := tS - 10)
        (Extra1 := fun d => d.data.regs rONE = 1 ∧
          Repr w enc HB (d.data.regs regHp) d.data.mem (.sum QtA QtB) (.inr qb) (d.data.regs rR))
        (Rt := Rt) (Ut := Rt) (P := P) (Q := P) id [.bin .add rD rR rONE, .load rR rD] rfl hAdv
        (fun _ h => h) (by omega) (by simpa [show tS - 10 - 2 * 2 = tS - 14 by omega] using hArm hBblk)
        fun v d _ ⟨hR, hOut, hC, hHB, hHm, hFit, h1, hRq⟩ => by
          have hrH := hRq.2.2.1; have hfR1 : Fits w (d.data.regs rR + 1) := fits_mono (by omega) hFit
          exact ⟨by simp [SafeAll, Safe, RAMBinOp.eval, rR, rONE, h1, hfR1],
            ⟨by simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR,
             by simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut,
             by simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC,
             by simpa [exec, RAMData.set, regHp, rD, rR] using hHB,
             by simpa [exec, RAMData.set, regHp, rD, rR] using hHm, fits_mono (by omega) hFit,
             by simpa [exec, RAMData.set, RAMBinOp.eval, regHp, rD, rR, rONE, h1] using hRq.2.2.2.2⟩,
            rfl, rfl, rfl, rfl⟩
      obtain ⟨tS', hw', hsum, hESpec⟩ := hElseOK
      exact hLift hsum (by omega) fun v hvP => by
        obtain ⟨gE, hgE⟩ := hESpec v hvP
        exact ⟨_, fun c => gE (goto c (o + 3 + 1)), fun _ => goto_data _ _,
          DetB.len_eq (len' := 4 + lA + lB)
            (det_ite_false (.eq rT rZ) (lt := lA) (Pre := SerNatPre w enc HB Hmax (tS - 6) Rt v ExD)
              hbr hj (det_of hgE)
              (fun _ _ ⟨_, _, _, _, _, _, hTm, _, hZ0, hRq⟩ => by simp [condHolds, hTm, hRq.2.2.2.1, hZ0])
              (fun _ _ ⟨hR, hOut, hC, hHB, hHm, hFit, _, h1, _, hRq⟩ =>
                ⟨hR, hOut, hC, hHB, hHm, fits_mono (by omega) hFit, h1, hRq⟩)) (by omega)⟩
  have hRes := serNatOKP_prepend (spec := spec) (w := w) (M := M) (enc := enc)
    (HB := HB) (Hmax := Hmax) (lP := 3) (lR := 4 + lA + lB) (Rt := Rt) (Ut := Rt) (P := P) (Q := P)
    (Extra1 := fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) q (c.data.regs rR))
    id [.const rONE 1, .const rZ 0, .load rT rR] rfl hpre (fun _ h => h) (by omega) hSub
    fun v c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ =>
      ⟨by simp [SafeAll, Safe, h1fit, h0fit],
       ⟨by simpa [exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR,
        by simpa [exec, RAMData.set, regOut, regHp, rONE, rZ, rT] using hOut,
        by simpa [exec, RAMData.set, regC, regHp, rONE, rZ, rT] using hC,
        by simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHB,
        by simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHm, fits_mono (by omega) hFit,
        by simp [exec, RAMData.set, rONE, rZ, rT, rR], by simp [exec, RAMData.set, rONE, rZ, rT],
        by simp [exec, RAMData.set, rONE, rZ, rT],
        by simpa [exec, RAMData.set, regHp, rR, rONE, rZ, rT] using hRq⟩,
       rfl, rfl, rfl, rfl⟩
  simpa only [show 3 + (4 + lA + lB) = 7 + lA + lB by omega, id_eq] using hRes

/-- 4-level nested sum-tag tree dispatching `smQT` to `smRArm0Code`, `smRArm1Code`, `smRArm2Code`. -/
@[expose] def smRBodyCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) :
    Nat → List (RAMInstr numRegs) :=
  serSumStepCode (smRArm0Code ℓ Pt w)
    (serSumStepCode (smRArm0Code ℓ Pt w)
      (serSumStepCode (smRArm1Code ℓ Pt w)
        (serSumStepCode (smRArm1Code ℓ Pt w) (smRArm2Code ℓ Pt w))))

@[expose] def smRBodyLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) : Nat :=
  7 + smRArm0Len ℓ Pt w +
    (7 + smRArm0Len ℓ Pt w +
      (7 + smRArm1Len ℓ Pt w + (7 + smRArm1Len ℓ Pt w + smRArm2Len ℓ Pt w)))

theorem smRBodyCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : Nat) :
    (smRBodyCode ℓ Pt w o).length = smRBodyLen ℓ Pt w := by
  unfold smRBodyCode smRBodyLen
  exact serSumStepCode_length _ _ _ _ (smRArm0Code_length ℓ Pt w)
    (serSumStepCode_length _ _ _ _ (smRArm0Code_length ℓ Pt w)
      (serSumStepCode_length _ _ _ _ (smRArm1Code_length ℓ Pt w)
        (serSumStepCode_length _ _ _ _ (smRArm1Code_length ℓ Pt w)
          (smRArm2Code_length ℓ Pt w)))) o

/-- Full `smRT GhostStT` serializer reading `rR := mem[FB + 1]` and running `smRBodyCode`. -/
@[expose] def smRSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (FB w o : Nat) :
    List (RAMInstr numRegs) :=
  [.const rD (FB + 1), .load rR rD] ++ smRBodyCode ℓ Pt w (o + 2)

@[expose] def smRSerLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) : Nat :=
  2 + smRBodyLen ℓ Pt w

theorem smRSerCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (FB w o : Nat) :
    (smRSerCode ℓ Pt FB w o).length = smRSerLen ℓ Pt w := by
  simp [smRSerCode, smRSerLen, smRBodyCode_length]; omega

/-- Exact encoded response bits emitted by `smRSerCode` for query `q` and value `v`. -/
@[expose] def smRBits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q : (SessG ℓ).Domain)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) : List Bool :=
  match q with
  | .inl (.inl (.inl (.inl _))) | .inl (.inl (.inl (.inr _))) =>
      ((Ty.opt (B 32) (S := atomicSig ℓ Pt)).bitCodec (optBytes_noTbl ℓ Pt)).encode v.1
  | .inl (.inl (.inr _)) | .inl (.inr _) =>
      ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec (optRecv_noTbl ℓ Pt)).encode v.2.1
  | .inr _ =>
      ((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec (optGhost_noTbl ℓ Pt)).encode v.2.2

/-- Upper bound on static `flatTimeConst` across the three `smRT GhostStT` option arms. -/
@[expose] def smRMaxFlatConst (ℓ : ℕ) (Pt : Type) : Nat :=
  max (flatTimeConst (Ty.opt (B 32) (S := atomicSig ℓ Pt)) [])
    (max (flatTimeConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [])
      (flatTimeConst (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) []))

/-- Closed `SerNatOKP` for `smRSerCode` conditioned on `Repr … smQT (smQenc q) (mem (FB + 1))`
and `(smRBits q v).length ≤ respCap`. -/
theorem smRSerCode_serNatOKP {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw0 : 0 < w)
    {M : RAMMacros} {p : RAMProgram numRegs} (FB o HB Hmax tS respCap : Nat) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain)
    (htS : 70 + 2 * (5 + (48 * respCap + smRMaxFlatConst ℓ Pt) + 5) ≤ tS)
    (hc : BlockAt p o (smRSerCode ℓ Pt FB w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (smRSerLen ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
      (fun bs v => bs = smRBits q v) := by
  obtain ⟨hld, hbody⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rD (FB + 1), .load rR rD]).length = 2)
  dsimp only [List.length_cons, List.length_nil] at hbody
  have hBodyOK : SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p (o + 2) (smRBodyLen ℓ Pt w)
      HB Hmax (tS - 4) (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.regs rR))
      (fun bs v => bs = smRBits q v) := by
    have hC0 : flatTimeConst (Ty.opt (B 32) (S := atomicSig ℓ Pt)) [] ≤ smRMaxFlatConst ℓ Pt :=
      le_max_left _ _
    have hC1 : flatTimeConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [] ≤
        smRMaxFlatConst ℓ Pt := (le_max_left _ _).trans (le_max_right _ _)
    have hC2 : flatTimeConst (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) [] ≤ smRMaxFlatConst ℓ Pt :=
      (le_max_right _ _).trans (le_max_right _ _)
    have l4 := serSumStepCode_length _ _ _ _ (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w)
    have l3 := serSumStepCode_length _ _ _ _ (smRArm1Code_length ℓ Pt w) l4
    have l2 := serSumStepCode_length _ _ _ _ (smRArm0Code_length ℓ Pt w) l3
    refine serSumStep_ok hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody ?_
    rcases q with ((((q0 | q1) | q2) | q3) | q4)
    · exact fun hA => smRArm0_serNatOKP hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    all_goals (intro hB1; refine serSumStep_ok hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 ?_)
    · exact fun hA => smRArm0_serNatOKP hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    all_goals (intro hB2; refine serSumStep_ok hw0 _ (smRArm1Code_length ℓ Pt w) l4 (by omega) hB2 ?_)
    · exact fun hA => smRArm1_serNatOKP hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    all_goals (intro hB3; refine serSumStep_ok hw0 _ (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w) (by omega) hB3 ?_)
    · exact fun hA => smRArm1_serNatOKP hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact fun hB4 => smRArm2_serNatOKP hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hB4
  exact serNatOKP_prepend (spec := spec) (lP := 2) (lR := smRBodyLen ℓ Pt w)
    id [.const rD (FB + 1), .load rR rD] rfl hld (fun _ h => h) (by omega) hBodyOK
    fun _ c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ =>
      ⟨by have hfFB : Fits w (FB + 1) := fits_mono (by omega) hFit; simp [SafeAll, Safe, hfFB],
       ⟨by simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR,
        by simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut,
        by simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC,
        by simpa [exec, RAMData.set, regHp, rD, rR] using hHB,
        by simpa [exec, RAMData.set, regHp, rD, rR] using hHm,
        fits_mono (by omega) hFit,
        by simpa [exec, RAMData.set, regHp, rD, rR] using hRq⟩,
       rfl, rfl, rfl, rfl⟩

private theorem lawfulBitCodec_smRecvResult (ℓ : ℕ) : LawfulBitCodec (RecvResult (Plain ℓ)) := by
  unfold instBitCodecSMRecvResult
  exact lawful_via
    (lawfulBitCodec_option (lawfulBitCodec_prod lawfulBitCodec_nat
      (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))))))
    (by rintro (_ | ⟨_, _, _⟩) <;> rfl)

private theorem optRecvResult_encode_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (rr : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote) :
    ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec (optRecv_noTbl ℓ Pt)).encode rr =
      BitCodec.encode (rr.map recvResultDec) := by
  rcases rr with _ | (⟨⟩ | ⟨_, _, _ | _⟩) <;> rfl

/-- `(gameOf (SessG ℓ)).decR q` decodes `smRBits q v` to `(e2eSessionCodec ℓ Pt).rdec q v`. -/
theorem smR_decR {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q : (SessG ℓ).Domain)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) :
    (gameOf (SessG ℓ)).decR q (smRBits q v) = (e2eSessionCodec ℓ Pt).rdec q v := by
  rcases q with ((((q0 | q1) | q2) | q3) | q4)
  · exact nativeWire_decodeOut (lawfulBitCodec_option lawfulBitCodec_bytes) none v.1
  · exact nativeWire_decodeOut (lawfulBitCodec_option lawfulBitCodec_bytes) none v.1
  · rw [show smRBits (.inl (.inl (.inr q2))) v = _ from optRecvResult_encode_eq v.2.1]
    exact nativeWire_decodeOut (lawfulBitCodec_option (lawfulBitCodec_smRecvResult ℓ)) none _
  · rw [show smRBits (.inl (.inr q3)) v = _ from optRecvResult_encode_eq v.2.1]
    exact nativeWire_decodeOut (lawfulBitCodec_option (lawfulBitCodec_smRecvResult ℓ)) none _
  · rw [show smRBits (.inr q4) v = BitCodec.encode (v.2.2.map id) by
      dsimp only [smRBits]; cases v.2.2 <;> rfl]
    exact nativeWire_decodeOut
      (lawfulBitCodec_option (lawfulBitCodec_ghostState lawfulBitCodec_bytes)) none _

end SmRSer

/-! ## 5. Unified `CodecCode` (`sessGameCodecCode`) for `SessG ℓ` Reductions -/

@[expose] def sessGameCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (FB w : ℕ) (hw0 : 0 < w) (tD tS : ℕ) : CodecCode (atomicSig ℓ Pt) where
  des
    | .sum _ _, o => smQDesCode ℓ Pt w hw0 o
    | t, o => (flatPtCodecCode ℓ Pt w hw0 tD tS).des t o
  desLen
    | .sum _ _ => smQDesLen ℓ Pt w hw0
    | t => (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen t
  des_length
    | .sum _ _, o => smQDesCode_length ℓ Pt w hw0 o
    | .base _, o | .unit, o | .bool, o | .nat, o | .opt _, o | .prod _ _, o | .list _, o
    | .tbl _, o => (flatPtCodecCode ℓ Pt w hw0 tD tS).des_length _ o
  ser
    | .prod _ _, o => smRSerCode ℓ Pt FB w o
    | t, o => (flatPtCodecCode ℓ Pt w hw0 tD tS).ser t o
  serLen
    | .prod _ _ => smRSerLen ℓ Pt w
    | t => (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen t
  ser_length
    | .prod _ _, o => smRSerCode_length ℓ Pt FB w o
    | .base _, o | .unit, o | .bool, o | .nat, o | .opt _, o | .sum _ _, o | .list _, o
    | .tbl _, o => (flatPtCodecCode ℓ Pt w hw0 tD tS).ser_length _ o
  tD := tD
  tS := tS

/-- `InOK w HB` for any encoded query `bs` of length `≤ n` whenever `n + 2 ≤ HB` and `Fits w n`. -/
theorem inOK_of_len_le {w HB n : ℕ} (hw0 : 0 < w) {bs : List Bool}
    (hlen : bs.length ≤ n) (hFitN : Fits w n) (hHB : n + 2 ≤ HB) :
    InOK w HB bs := by
  have hpk := packBits_length_le hw0 bs
  exact ⟨fits_mono hlen hFitN, by omega⟩

end Computational.Proofs.WordRAM.Session.SpkSessCodec
