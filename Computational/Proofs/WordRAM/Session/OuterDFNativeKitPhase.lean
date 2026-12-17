/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import clampNat, valFitsW_clampNat, and Fig8 wire types appear in public signatures
public import Computational.Proofs.WordRAM.Session.HolesOfBounded  -- proof-setup: allow-public-import CodecKit and WireKit appear in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import Ty.NatLeavesFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import sLayPtPhaseDesCode, nativeRC, SerNatOKP, and NatCodecHolesRB appear in public signatures
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Table-Free Native Phase Codecs for `SessG` (`e2eSessionCodec`)

**Not trusted.**

Provides the 100% table-free native phase codec infrastructure (`RAMMacros.none`) for `OuterDFSlice`:

1. **Value-relativized `ValFitsW`, `sLayPt` phase deserializer, `.unit`/`.bool` boundary codecs, &
   `reSampR` invariance (§1)**.
2. **Left-nested `+` sum tag reader (`rdLeftTag`) & generic `TagLay` phase deserializer (§2)**.
3. **`e2eSessionCodec ℓ Pt` (`SessG ℓ`) complete native phase codecs (`sessPhaseCodecCode`) (§3)**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SessG gameOf)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMInstr
  RAMMacros RAMProgram WireCodec nativeWire packBits wordsFor)
open ReductionDsl (B BV512 Comp CostedReduction GameCodec GhostStT Iface Ops PlainT Sig
  Ty atomicSig e2eSessionCodec partyToBool recvResultDec recvResultT smQenc smQT smRT)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec
  lawfulBitCodec_list lawfulBitCodec_option)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (BlobAt Repr ValFitsW numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB DetB.queries QFree QFree.append
  det_ite_false det_ite_true det_of det_seq det_straight noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navSteps rC rD rI rN
  rONE rR rSB rT rWR rZ set_mem set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app det_point)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK regC regOut regSt regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain
  lawful_sessG_sigma)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.BitsRd (rdFixOK)
open Computational.Proofs.WordRAM.Native.Code (rdFix rdFix_length)
open Computational.Proofs.WordRAM.Native.Des (TagW ntag)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD tagWB tagW_of_le)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs bitsAt_norm div_le_wordsFor div_split
  load_facts nwP nwP_facts nwP_length nwP_safe qfree_nwP)
open Computational.Proofs.WordRAM.Native.DesI (NDesPost NDesPre NScratch fixBits_one_one
  fixBits_one_zero nscr_ne qfree_rdFix rdPre_prefix)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth idx_inl idx_inr idx_le_depth
  tagPay_inl tagPay_inr tagPay_one)
open Computational.Proofs.WordRAM.Native.Layout (TagLay TagOK fixBits layEnc tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPost RdPre)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nwSerCode nwSerCode_length nwSer_serFOK
  serKeepN_regFp_regQ serKeepN_regOut_regQ serKeepN_regSt_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode sLayPtDesLen
  sLayPt_layEnc sLayPt_layOK sLayPt_layW sLayPt_layWB)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_bits flatSer_time_le
  flatTimeConst tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat_eq_self valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (reSampEC)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP SerNatPost SerNatPre
  desFOK_of_constZero_desFOKN keep_regSt nativeRC regLen_eq_regQ regLen_ge13
  sLayPtPhaseDesCode sLayPtPhaseDesCode_length sLayPtPhaseDesLen serNatOKP_of_flatSer)

namespace Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase

/-! ## 1. Value-relativized `ValFitsW`, `sLayPt` phase deserializer, `.unit`/`.bool` codecs, &
`reSampR` invariance -/

section ValFitsAndBoundaries

/-- On table-free types, `Ty.NatLeavesFit w` implies `NatLeavesLt (2 ^ w)`. -/
theorem natLeavesLt_of_natLeavesFit {S : Sig} {w : ℕ} :
    ∀ (t : Ty S), t.NoTbl → ∀ (v : t.denote), Ty.NatLeavesFit w t v → NatLeavesLt (2 ^ w) t v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .opt _, _, none, _ => trivial
  | .nat, _, _, hn => hn
  | .opt t, h, some a, hv => natLeavesLt_of_natLeavesFit t h a hv
  | .prod t u, h, (a, b), hv =>
      ⟨natLeavesLt_of_natLeavesFit t h.1 a hv.1, natLeavesLt_of_natLeavesFit u h.2 b hv.2⟩
  | .sum t _, h, .inl a, hv => natLeavesLt_of_natLeavesFit t h.1 a hv
  | .sum _ u, h, .inr b, hv => natLeavesLt_of_natLeavesFit u h.2 b hv
  | .list t, h, _, hv => fun x hx => natLeavesLt_of_natLeavesFit t h x (hv x hx)
  | .tbl _, h, _, _ => h.elim

/-- **Value-relativized `ValFitsW`:** on any table-free Session type `t`, `Ty.NatLeavesFit w t v`
plus `Fits w |layEnc v|` yields `ValFitsW w (aEnc ℓ Pt) t v`. -/
theorem valFitsW_of_natLeavesFit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote) (hNat : Ty.NatLeavesFit w t v)
    (hf : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length) : ValFitsW w (aEnc ℓ Pt) t v := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hcl := valFitsW_clampNat (ℓ := ℓ) (Pt := Pt) (show Fits w (2 ^ w - 1) by unfold Fits; omega)
    t h v hf
  rwa [clampNat_eq_self t h v (by
    rw [show (2 ^ w - 1) + 1 = 2 ^ w by omega]
    exact natLeavesLt_of_natLeavesFit t h v hNat)] at hcl

/-- `sLayPtDesCode` meets `DesFOKN` keeping `regSt` on any `adm` type under `Ty.NatLeavesFit w`. -/
theorem sLayPt_desFOKN_keepSt_valFits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {w : ℕ} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regSt) t (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        Fits w bs.length ∧ Ty.NatLeavesFit w t v) :=
  Computational.Proofs.WordRAM.Native.DesCost.ndes_desFOKN'
    (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb
    regC regQ regT regX (· = regSt) _ nwRegs_regC_regQ regX_ne_regHp keep_regSt
    (fun _ v ⟨hbs, hf, hNat⟩ =>
      ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v,
       valFitsW_of_natLeavesFit t (adm_noTbl t ha) v hNat (hbs ▸ hf)⟩) hc

/-- **Closed `Phase.DesOK` for `sLayPtPhaseDesCode`** on any `adm` type (including `.nat` leaves)
under `Ty.NatLeavesFit w`. -/
theorem sLayPt_phaseDesOK_valFits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {w : ℕ} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs) (o HB T : ℕ)
    (In : List Bool → t.denote → Prop) (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      Fits w bs.length ∧
      Ty.NatLeavesFit w t v ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hT3 : 3 ≤ T) (hc : BlockAt p o (sLayPtPhaseDesCode ℓ Pt w hw t (adm_noTbl t ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtPhaseDesLen ℓ Pt w hw t (adm_noTbl t ha))
      HB T t In := by
  have hrest : BlockAt p (o + 3) ([.const regQ 0] ++ sLayPtDesCode w hw t (adm_noTbl t ha) (o + 4)) := by
    simpa [desPrologue] using hc.right
  have hFOK := desFOK_of_constZero_desFOKN hw hrest.left
    (sLayPt_desFOKN_keepSt_valFits (spec := spec) hw hPt t ha M p (o + 4) HB
      (by simpa [Nat.add_assoc] using hrest.right)) (by decide)
  have hDOK := DesFOK.toDesOK (tD := fun n => 1 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w n)
    (T := T - 3) hc.left (fun bs v hin => let ⟨h1, h2, h3, _⟩ := hIn bs v hin; hFOK bs v ⟨h1, h2, h3⟩)
    rfl (fun bs v hin => by have := (hIn bs v hin).2.2.2; bound_solve)
  simpa [sLayPtPhaseDesLen, show 3 + (T - 3) = T by omega] using hDOK

/-- Phase deserializer for `.unit`. -/
@[expose] def unitPhaseDesCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (o : ℕ) : List (RAMInstr numRegs) :=
  sLayPtPhaseDesCode ℓ Pt w hw .unit trivial o

@[expose] def unitPhaseDesLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) : ℕ :=
  sLayPtPhaseDesLen ℓ Pt w hw .unit trivial

theorem unitPhaseDesCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w) (o : ℕ) :
    (unitPhaseDesCode ℓ Pt w hw o).length = unitPhaseDesLen ℓ Pt w hw :=
  sLayPtPhaseDesCode_length ℓ Pt w hw .unit trivial o

theorem unitPhaseDesOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (hT : w + 22 ≤ T) (hc : BlockAt p o (unitPhaseDesCode ℓ Pt w hw o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (unitPhaseDesLen ℓ Pt w hw) HB T .unit
      (fun bs v => bs = [] ∧ v = ()) :=
  sLayPt_phaseDesOK_valFits hw hPt .unit rfl M p o HB T _
    (fun _ _ ⟨hbs, _⟩ => ⟨by simpa [sLayPt, layEnc] using hbs, by rw [hbs]; exact Nat.two_pow_pos w,
      trivial, by rw [hbs]; bound_solve [ndesTD, sLayPt, Computational.Proofs.WordRAM.Native.DesCost.layK]⟩)
    (by bound_solve) hc

/-- Phase deserializer for `.bool`. -/
@[expose] def boolPhaseDesCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (o : ℕ) : List (RAMInstr numRegs) :=
  sLayPtPhaseDesCode ℓ Pt w hw .bool trivial o

@[expose] def boolPhaseDesLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) : ℕ :=
  sLayPtPhaseDesLen ℓ Pt w hw .bool trivial

theorem boolPhaseDesCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w) (o : ℕ) :
    (boolPhaseDesCode ℓ Pt w hw o).length = boolPhaseDesLen ℓ Pt w hw :=
  sLayPtPhaseDesCode_length ℓ Pt w hw .bool trivial o

theorem boolPhaseDesOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (hT : w + 72 ≤ T) (hc : BlockAt p o (boolPhaseDesCode ℓ Pt w hw o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (boolPhaseDesLen ℓ Pt w hw) HB T .bool (fun bs b => bs = [b]) :=
  sLayPt_phaseDesOK_valFits hw hPt .bool rfl M p o HB T _
    (fun _ b hbs => ⟨by simpa [sLayPt, layEnc] using hbs,
      by rw [hbs, List.length_singleton]; exact Nat.one_lt_two_pow (by omega), trivial,
      by rw [hbs, List.length_singleton]; bound_solve [ndesTD, sLayPt, Computational.Proofs.WordRAM.Native.DesCost.layK]⟩)
    (by bound_solve) hc

/-- Phase serializer for `.unit` (shared between `nativeRC` and `codecRC`). -/
@[expose] def unitPhaseSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : ℕ) :
    List (RAMInstr numRegs) :=
  nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .unit rfl []) regX o

@[expose] def unitPhaseSerLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) : ℕ :=
  5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .unit rfl []).len + 5

theorem unitPhaseSerCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : ℕ) :
    (unitPhaseSerCode ℓ Pt w o).length = unitPhaseSerLen ℓ Pt w :=
  nwSerCode_length _ _ _

theorem unitPhaseSerNatOKP {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    {o HB Hmax tS : ℕ} {P : Unit → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 20 ≤ tS) (hc : BlockAt p o (unitPhaseSerCode ℓ Pt w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (unitPhaseSerLen ℓ Pt w) HB Hmax tS .unit
      P Extra (fun bs _ => bs = []) :=
  serNatOKP_of_flatSer hw .unit rfl
    (fun _ _ => by dsimp [Ty.bitCodec, flatTimeConst]; omega) hc

/-- Phase serializer for `.bool` (shared between `nativeRC` and `codecRC`). -/
@[expose] def boolPhaseSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : ℕ) :
    List (RAMInstr numRegs) :=
  nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .bool rfl []) regX o

@[expose] def boolPhaseSerLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) : ℕ :=
  5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .bool rfl []).len + 5

theorem boolPhaseSerCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w o : ℕ) :
    (boolPhaseSerCode ℓ Pt w o).length = boolPhaseSerLen ℓ Pt w :=
  nwSerCode_length _ _ _

theorem boolPhaseSerNatOKP {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    {o HB Hmax tS : ℕ} {P : Bool → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 142 ≤ tS) (hc : BlockAt p o (boolPhaseSerCode ℓ Pt w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (boolPhaseSerLen ℓ Pt w) HB Hmax tS .bool
      P Extra (fun bs b => bs = [b]) :=
  serNatOKP_of_flatSer hw .bool rfl
    (fun b _ => by
      have hfc : flatTimeConst (S := atomicSig ℓ Pt) .bool [] = 13 := by simp [flatTimeConst, navCode, navSteps]
      have hbl : (((Ty.bool : Ty (atomicSig ℓ Pt)).bitCodec (tyFlat_noTbl .bool rfl)).encode b).length = 1 := by
        cases b <;> rfl
      rw [hfc, hbl]; omega) hc

theorem nativeWire_decodeOut_encode_append {α : Type} [BitCodec α]
    (hL : LawfulBitCodec α) (d x : α) (rest : List Bool) :
    (nativeWire d).decodeOut (BitCodec.encode x ++ rest) = x ∧
      ((nativeWire d).decode (BitCodec.encode x ++ rest)).isSome = true := by
  simp [nativeWire, WireCodec.decodeOut, hL x rest]

theorem nativeWire_decodeOut_encode {α : Type} [BitCodec α] (hL : LawfulBitCodec α) (d x : α) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x ∧
      ((nativeWire d).decode (BitCodec.encode x)).isSome = true := by
  simpa using nativeWire_decodeOut_encode_append hL d x []

theorem compLen_reSampC_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compLen E (reSampEC f EC) (reSampC f cm) = compLen E EC cm := by
  induction cm <;> simp_all [reSampC, compLen, compileComp.compLen] <;> rfl

theorem compReq_reSampC_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compReq E (reSampEC f EC) (reSampC f cm) = compReq E EC cm := by
  induction cm <;> simp_all [reSampC, compReq] <;> rfl

/-- `nativeRC` is definitionally/syntactically invariant under `reSampEC` + `reSampR`. -/
theorem nativeRC_reSampR {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : ℕ) :
    nativeRC E (reSampEC f EC) (reSampR f R) cc FB HB dst xI xS xF =
      nativeRC E EC R cc FB HB dst xI xS xF := by
  simp only [nativeRC, reSampR, compLen_reSampC_eq, compReq_reSampC_eq]

end ValFitsAndBoundaries

/-! ## 2. Left-nested `+` sum tag reader (`rdLeftTag`) & generic `TagLay` phase deserializer -/

section LeftTagDes

/-- Left-nested `+` sum tag bits for constructor `idx ∈ {0, ..., K}` of a `(K + 1)`-arm sum:
`[true]` when `idx = K + 1`, else `false :: leftTagBits K idx`. -/
@[expose] def leftTagBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | K + 1, idx => if idx = K + 1 then [true] else false :: leftTagBits K idx

/-- Read `leftTagBits K idx` from `(rC, rSB)` into `rD`. -/
@[expose] def rdLeftTag : ℕ → ℕ → List (RAMInstr numRegs)
  | 0, _ => [.copy rD rZ]
  | K + 1, o =>
      rdFix 1 o ++ iteC (.eq rN rZ) (o + 16) (fun _ => [.const rD (K + 1)]) (fun o' => rdLeftTag K o')

@[expose] def rdLeftTagLen : ℕ → ℕ
  | 0 => 1
  | K + 1 => 16 + (1 + 2 + rdLeftTagLen K)

theorem rdLeftTag_length : ∀ (K o : ℕ), (rdLeftTag K o).length = rdLeftTagLen K
  | 0, _ => rfl
  | K + 1, o => by simp [rdLeftTag, rdLeftTagLen, iteC, rdFix_length, rdLeftTag_length K]; bound_solve

theorem qfree_rdLeftTag : ∀ (K o : ℕ), QFree (rdLeftTag K o)
  | 0, _ => qfree_lit rfl
  | K + 1, o =>
      (qfree_rdFix 1 o).append (qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_rdLeftTag K _))

@[expose] def rdLeftTagTime : ℕ → ℕ → ℕ
  | 0, _ => 1
  | K + 1, idx => if idx = K + 1 then 24 + (1 + 2) else 24 + (rdLeftTagTime K idx + 2)

theorem rdLeftTagTime_le : ∀ (K idx : ℕ), rdLeftTagTime K idx ≤ 26 * K + 1
  | 0, _ => by simp [rdLeftTagTime]
  | K + 1, idx => by have := rdLeftTagTime_le K idx; simp only [rdLeftTagTime]; split_ifs <;> bound_solve

/-- Postcondition of `rdLeftTag K`: `rD = idx`, `rSB` advanced by `bs.length`, `mem` and all
non-`NScratch` registers preserved. -/
@[expose] def LeftTagPost (bs : List Bool) (idx : ℕ) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs rD = idx ∧
  c'.data.regs rSB = c.data.regs rSB + bs.length ∧
  c'.data.mem = c.data.mem ∧
  ∀ i, ¬ NScratch i → c'.data.regs i = c.data.regs i

private theorem rdPre_append_left {w : ℕ} {xs ys : List Bool} {c : RAMCfg numRegs}
    (h : RdPre w (xs ++ ys) c) : RdPre w xs c :=
  ⟨h.wpos, h.one, h.zero, h.wr, (bitsAt_append.mp h.bits).1,
    fits_mono h.fit (by simp only [List.length_append]; omega)⟩

private theorem rdPre_after_rdPost {w val : ℕ} {xs ys : List Bool} {c c' : RAMCfg numRegs}
    (h : RdPre w (xs ++ ys) c) (hp : RdPost xs val c c') : RdPre w ys c' := by
  obtain ⟨_, hSB, hM, hR⟩ := hp
  have h1 := hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz := hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwr := hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC := hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h.wpos, h1.trans h.one, hz.trans h.zero, hwr.trans h.wr, ?_, ?_⟩
  · rw [hM, hC, hSB]; exact (bitsAt_append.mp h.bits).2
  · rw [hC, hSB]; have hf := h.fit; simp only [List.length_append] at hf
    exact fits_mono hf (by omega)

theorem rdLeftTag_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ} (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ (K idx o : ℕ), K < 2 ^ w → idx ≤ K → BlockAt p o (rdLeftTag K o) →
      ∃ g, DetB (spec := spec) w M p o (rdLeftTagLen K) (RdPre w (leftTagBits K idx)) g
        (LeftTagPost (leftTagBits K idx) idx) (rdLeftTagTime K idx)
  | 0, idx, o, _, hidx, hc => by
      have hidx0 : idx = 0 := by omega
      subst hidx0
      refine ⟨execs [.copy rD rZ],
        (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rD rZ] o hc).mono'
          (fun _ _ => by simp [SafeAll, Safe])
          (fun c _ hpre _ => ?_) le_rfl⟩
      refine ⟨by simp [execs, exec, set_regs, hpre.zero], by simp [execs, exec, set_regs, leftTagBits],
        rfl, fun i hi => by have hd := (nscr_ne hi).2.2.2.1; simp [execs, exec, set_regs, hd]⟩
  | K + 1, idx, o, hK, hidx, hc => by
      have hw1 : 1 ≤ w := by
        by_contra hnw
        have hw0 : w = 0 := by omega
        subst hw0; simp at hK
      obtain ⟨hFix, hIte⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hIte
      have hEl : ([RAMInstr.const rD (K + 1)] : List (RAMInstr numRegs)).length = 1 := rfl
      have hTl : (rdLeftTag K (o + 16 + 1 + 2)).length = rdLeftTagLen K := rdLeftTag_length K _
      simp only [hEl, hTl] at hbr hj hT
      by_cases heq : idx = K + 1
      · subst heq
        have hbits : leftTagBits (K + 1) (K + 1) = fixBits 1 1 := by simp [leftTagBits, fixBits_one_one]
        obtain ⟨gF, hF0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) 1 1 o hw1
          (by decide : 1 < 2 ^ 1) hFix
        rw [rdFix_length, ← hbits] at hF0
        have hF : DetB (spec := spec) w M p o 16 (RdPre w (leftTagBits (K + 1) (K + 1))) gF
            (fun c c' => RdPre w (leftTagBits (K + 1) (K + 1)) c ∧
              RdPost (leftTagBits (K + 1) (K + 1)) 1 c c') 24 :=
          hF0.mono' (fun _ h => h) (fun _ _ h hq => ⟨h, hq⟩) le_rfl
        have hEb : DetB (spec := spec) w M p (o + 16 + 1) 1 (fun _ => True)
            (execs [.const rD (K + 1)]) (fun _ _ => True) 1 :=
          (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const rD (K + 1)] _ hE).mono'
            (fun _ _ => by simp [SafeAll, Safe, show Fits w (K + 1) from hK])
            (fun _ _ _ _ => trivial) le_rfl
        have hBranch := det_ite_false (.eq rN rZ) (lt := rdLeftTagLen K)
          (Pre := fun c1 => c1.data.regs rN = 1 ∧ c1.data.regs rZ = 0)
          hbr hj hEb (fun c1 _ ⟨hN1, hZ0⟩ => by simp [condHolds, hN1, hZ0]) (fun _ _ _ => trivial)
        have hAll := det_seq hF hBranch (fun c _ hpre ⟨_, hq⟩ =>
          ⟨hq.1, (hq.2.2.2 rZ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hpre.zero⟩)
        refine ⟨_, DetB.len_eq (hAll.mono' (fun _ h => h) ?_ (by simp [rdLeftTagTime])) (by simp [rdLeftTagLen])⟩
        rintro c - _ ⟨⟨_, _, hSB, hM, hR⟩, -⟩
        refine ⟨by simp [goto_data, execs, exec, set_regs],
          by simp [goto_data, execs, exec, set_regs, show rSB ≠ rD by decide, hSB],
          by simp [goto_data, execs, exec, hM], fun i hi => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
        simp [goto_data, execs, exec, set_regs, h4, hR i h1 h2 h3 h4 h5 h6]
      · have hidxK : idx ≤ K := by omega
        have hbits : leftTagBits (K + 1) idx = fixBits 1 0 ++ leftTagBits K idx := by
          simp [leftTagBits, heq, fixBits_one_zero]
        obtain ⟨gF, hF0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) 1 0 o hw1
          (by decide : 0 < 2 ^ 1) hFix
        rw [rdFix_length] at hF0
        have hF : DetB (spec := spec) w M p o 16 (RdPre w (leftTagBits (K + 1) idx)) gF
            (fun c c' => RdPre w (leftTagBits (K + 1) idx) c ∧ RdPost (fixBits 1 0) 0 c c') 24 :=
          hF0.mono' (fun _ h => rdPre_append_left (hbits ▸ h)) (fun _ _ h hq => ⟨h, hq⟩) le_rfl
        obtain ⟨gK, hTK⟩ := rdLeftTag_ok (spec := spec) M p K idx (o + 16 + 1 + 2)
          (lt_of_le_of_lt (Nat.le_succ K) hK) hidxK hT
        have hBranch := det_ite_true (.eq rN rZ) (le := 1)
          (Pre := fun c1 => c1.data.regs rN = 0 ∧ c1.data.regs rZ = 0 ∧ RdPre w (leftTagBits K idx) c1)
          hbr hj hTK (fun c1 _ ⟨hN0, hZ0, _⟩ => by simp [condHolds, hN0, hZ0])
          (fun c1 _ ⟨_, _, hP⟩ => ⟨hP.wpos, hP.one, hP.zero, hP.wr, hP.bits, hP.fit⟩)
        have hAll := det_seq hF hBranch (fun c _ hpre ⟨_, hq⟩ =>
          ⟨hq.1, (hq.2.2.2 rZ (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)).trans hpre.zero,
           rdPre_after_rdPost (hbits ▸ hpre) hq⟩)
        refine ⟨_, DetB.len_eq (hAll.mono' (fun _ h => h) ?_
          (by simp [rdLeftTagTime, heq])) (by simp [rdLeftTagLen])⟩
        rintro c - _ ⟨⟨_, _, hSB1, hM1, hR1⟩, hD2, hSB2, hM2, hR2⟩
        simp only [goto_data] at hSB2 hM2 hR2
        refine ⟨hD2, by rw [hSB2, hSB1, hbits, List.length_append]; omega, hM2.trans hM1, fun i hi => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
        rw [hR2 i hi, hR1 i h1 h2 h3 h4 h5 h6]

/-- Full `leftTagBits`-prefixed tag-chain deserializer body (`rdLeftTag T.depth` ++ `Des.ntag`). -/
@[expose] def ndesLeftTagCode {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ) : List (RAMInstr numRegs) :=
  rdLeftTag (TagLay.depth T) o ++
    (ntag w enc hw T hT).code (o + rdLeftTagLen (TagLay.depth T))

@[expose] def ndesLeftTagLen {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) : ℕ :=
  rdLeftTagLen (TagLay.depth T) + (ntag w enc hw T hT).len

theorem ndesLeftTagCode_length {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ) :
    (ndesLeftTagCode enc hw T hT o).length = ndesLeftTagLen enc hw T hT := by
  simp [ndesLeftTagCode, ndesLeftTagLen, rdLeftTag_length, (ntag w enc hw T hT).code_length]

theorem qfree_ndesLeftTagCode {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ) : QFree (ndesLeftTagCode enc hw T hT o) :=
  (qfree_rdLeftTag (TagLay.depth T) o).append ((ntag w enc hw T hT).qfree _)

theorem ndesLeftTag_ok {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ} (hw : 0 < w) (enc : (b : S.Base) → S.den b → List Bool)
    (M : RAMMacros) (p : RAMProgram numRegs)
    {t : Ty S} (T : TagLay t) (hT : TagW w T) (hdep : TagLay.depth T < 2 ^ w)
    (o : ℕ) (v : t.denote) (hl : TagOK enc T v) (hv : ValFitsW w enc t v)
    (hc : BlockAt p o (ndesLeftTagCode enc hw T hT o)) :
    let B := ntag w enc hw T hT
    let bs := leftTagBits (TagLay.depth T) (T.idx v) ++ tagPay enc T v
    ∃ g, DetB (spec := spec) w M p o (ndesLeftTagLen enc hw T hT) (NDesPre w bs (B.alloc v)) g
      (NDesPost w enc t v bs (B.alloc v))
      (rdLeftTagTime (TagLay.depth T) (T.idx v) + B.time v) := by
  set B := ntag w enc hw T hT
  set pfx := leftTagBits (TagLay.depth T) (T.idx v)
  obtain ⟨hRd, hBc⟩ := blockAt_app hc (rdLeftTag_length (TagLay.depth T) o)
  obtain ⟨gB, hB⟩ := B.ok (spec := spec) M p (o + rdLeftTagLen (TagLay.depth T)) v hl hv hBc
  have hidxLe : T.idx v ≤ TagLay.depth T := idx_le_depth T v
  have hidxFits : Fits w (T.idx v) := lt_of_le_of_lt hidxLe hdep
  obtain ⟨gL, hL0⟩ := rdLeftTag_ok (spec := spec) (w := w) M p (TagLay.depth T) (T.idx v) o
    hdep hidxLe hRd
  have hL : DetB (spec := spec) w M p o (rdLeftTagLen (TagLay.depth T))
      (NDesPre w (pfx ++ tagPay enc T v) (B.alloc v)) gL
      (fun c c' => NDesPre w (pfx ++ tagPay enc T v) (B.alloc v) c ∧ LeftTagPost pfx (T.idx v) c c')
      (rdLeftTagTime (TagLay.depth T) (T.idx v)) :=
    hL0.mono' (fun _ h => rdPre_prefix h) (fun _ _ h hq => ⟨h, hq⟩) le_rfl
  have hAll := det_seq hL hB (fun c _ hpre ⟨_, r2D, r2SB, m2, r2o⟩ => by
    obtain ⟨hw0, h1, hz, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
    simp only [List.length_append] at hsR hfitS hfitH
    refine ⟨⟨hw0, by rw [r2o rONE (by decide)]; exact h1, by rw [r2o rZ (by decide)]; exact hz,
      by rw [r2o rWR (by decide)]; exact hwr, ?_, ?_, ?_, ?_, ?_⟩, r2D, hidxFits⟩
    · rw [m2, r2o rC (by decide), r2SB]; exact (bitsAt_append.mp hbits).2
    · rw [r2o rC (by decide), r2SB, r2o rR (by decide)]
      rw [show c.data.regs rSB + pfx.length + (tagPay enc T v).length =
        c.data.regs rSB + (pfx.length + (tagPay enc T v).length) by omega]
      exact hsR
    · rw [r2o rR (by decide), r2o regHp (by decide)]; exact hRhp
    · rw [r2o rC (by decide), r2SB]; exact fits_mono hfitS (by omega)
    · rw [r2o regHp (by decide)]; exact fits_mono hfitH (by omega))
  refine ⟨_, hAll.mono' (fun _ h => h) ?_ le_rfl⟩
  rintro c - _ ⟨⟨_, _, r2SB, m2, r2o⟩, hHp, hSB, hRep, hMem, hRegs⟩
  rw [r2o regHp (by decide)] at hHp hRep hMem
  rw [r2o rR (by decide)] at hRep hMem
  rw [r2SB] at hSB
  refine ⟨hHp, by rw [hSB, List.length_append]; omega, hRep,
    fun a ha hout => (hMem a ha hout).trans (congrFun m2 a),
    fun i hi hh => (hRegs i hi hh).trans (r2o i hi)⟩

/-- Generic `nwP ... ++ code (o + 8) ++ [load dstR rR]` `DesFOKN` wrapper for arbitrary wire bit
encodings `bs` (not restricted to `layEnc`). -/
theorem nw_desFOKN_bs {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (code : ℕ → List (RAMInstr numRegs)) (len : ℕ)
    (hLen : ∀ o, (code o).length = len) (hQf : ∀ o, QFree (code o)) (alloc time : t.denote → ℕ) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (tD : ℕ → ℕ) (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ dstR)
    (hOk : ∀ bs v, In bs v → BlockAt p (o + 8) (code (o + 8)) →
      alloc v + time v + bs.length + w + 16 ≤ tD bs.length ∧
      ∃ g, DetB (spec := spec) w M p (o + 8) len
        (NDesPre w bs (alloc v)) g (NDesPost w enc t v bs (alloc v)) (time v))
    (hc : BlockAt p o (nwP w inp off ++ (code (o + 8) ++ [.load dstR rR]))) :
    DesFOKN (spec := spec) w M enc p o (8 + len + 1) hb inp off inLen dstR Keep t tD In := by
  intro pre bs v hv
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (hLen (o + 8))
  rw [show o + 8 + len = o + (8 + len) by omega] at hbL
  obtain ⟨hbd, gD, hD⟩ := hOk bs v hv hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => packBits_length hw xs
  let Pre := DesFPreN w hb inp off inLen (tD bs.length) pre bs
  have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w inp off)) (fun _ _ => True) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o hbP).mono'
      (fun c h => by
        obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := h
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w) (pre.length + bs.length)
        have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
        refine nwP_safe hw hr c (fits_mono hfit ?_) (fits_mono hfit (by omega))
        rw [hoff]; omega)
      (fun _ _ _ _ => trivial) le_rfl
  have hL : DetB (spec := spec) w M p (o + (8 + len)) 1 (fun _ => True)
      (execs [.load dstR rR]) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _ hbL).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h1 := det_seq hP hD (fun c _ hpre _ => by
    obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c
    obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
    rw [hplen, List.length_append] at hin
    have := div_le_wordsFor (w := w) (pre.length + bs.length)
    have := div_split hw pre.length bs.length
    have := Nat.mod_lt pre.length hw
    have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
    rw [hoff] at rC1 rSB1
    refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m1, rC1, rSB1]; exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
    · rw [rC1, rSB1, rR1]; omega
    · rw [rR1, rHp1]; omega
    · rw [rC1, rSB1]; exact fits_mono hfit (by omega)
    · rw [rHp1]; exact fits_mono hfit (by omega))
  have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
  have hQF : QFree (nwP w inp off ++ (code (o + 8) ++ [.load dstR rR])) :=
    (qfree_nwP w inp off).append ((hQf (o + 8)).append (qfree_lit rfl))
  have hNQ := noQ_of_block hc hQF
  have hBlkLen : (nwP w inp off ++ (code (o + 8) ++ [RAMInstr.load dstR rR])).length =
      8 + len + 1 := by simp [nwP, hLen]; omega
  rw [hBlkLen] at hNQ
  refine ⟨_, h2.mono (fun _ hc' => hc') (fun c c' hcc hh => ?_) (by omega)⟩
  obtain ⟨hpc, hpre⟩ := hcc
  have hHB := hpre.2.2.2.2.2.1
  obtain ⟨hpc', rfl, ⟨⟨-, hpost⟩, -⟩⟩ := hh
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) hr c
  obtain ⟨hHp, -, hRep, hMem, hRegs⟩ := hpost
  obtain ⟨mL, rLd, rLo⟩ := load_facts dstR (gD (execs (nwP w inp off) c))
  have hRR : (gD (execs (nwP w inp off) c)).data.regs rR = c.data.regs regHp + 1 := by
    rw [hRegs rR (by decide) (by decide), rR1]
  have hHp' : (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.regs regHp =
      c.data.regs regHp + 2 + alloc v := by
    rw [rLo regHp (Ne.symm hdH), hHp, rHp1]
  refine ⟨?_, by rw [hHp']; omega, by rw [hHp']; omega, ?_, hq, fun i hi => ?_⟩
  · rw [hHp', mL, rLd, hRR]
    have := hRep hb (by rw [rHp1]; omega)
    rwa [rHp1, rR1] at this
  · intro a ha
    rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]
  · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := hKeep i hi
    obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
    rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]

/-- Phase deserializer block for any `TagLay` with left-nested wire tag bits. -/
@[expose] def leftTagPhaseDesCode {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (w : ℕ) (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ) : List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++
    (nwP w regC regQ ++ (ndesLeftTagCode enc hw T hT (o + 4 + 8) ++ [.load regX rR])))

@[expose] def leftTagPhaseDesLen {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (w : ℕ) (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) : ℕ :=
  3 + (1 + (8 + ndesLeftTagLen enc hw T hT + 1))

theorem leftTagPhaseDesCode_length {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (w : ℕ) (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ) :
    (leftTagPhaseDesCode enc w hw T hT o).length = leftTagPhaseDesLen enc w hw T hT := by
  simp [leftTagPhaseDesCode, leftTagPhaseDesLen, desPrologue, nwP, ndesLeftTagCode_length]; bound_solve

end LeftTagDes

/-! ## 3. `e2eSessionCodec ℓ Pt` (`SessG ℓ`) native phase codecs (`smQT` + `smRT GhostStT`) -/

section SessionPhaseCodecs

/-- Witness that every arm of `T : TagLay t` is `sLayPt ℓ Pt` of an `adm` type. -/
private inductive IsSLayTag {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    {t : Ty (atomicSig ℓ Pt)} → t.NoTbl → TagLay t → Prop where
  | one {t} (ha : adm ℓ Pt t = true) :
      IsSLayTag (t := t) (adm_noTbl t ha) (.one (sLayPt ℓ Pt t (adm_noTbl t ha)))
  | cons {t₁ t₂} (ha : adm ℓ Pt t₁ = true) {h₂ : t₂.NoTbl} {T : TagLay t₂}
      (hT : IsSLayTag (t := t₂) h₂ T) :
      IsSLayTag (t := .sum t₁ t₂) ⟨adm_noTbl t₁ ha, h₂⟩ (.cons (sLayPt ℓ Pt t₁ (adm_noTbl t₁ ha)) T)

private theorem isSLayTag_tagOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {t : Ty (atomicSig ℓ Pt)} {h : t.NoTbl} {T : TagLay t} (hT : IsSLayTag h T) :
    ∀ v : t.denote, TagOK (aEnc ℓ Pt) T v := by
  induction hT with
  | one ha => exact fun v => by simpa only [TagOK] using sLayPt_layOK hPt _ _ ha v
  | cons ha _ ih =>
      intro v; cases v with
      | inl a => simpa only [TagOK] using sLayPt_layOK hPt _ _ ha a
      | inr b => simpa only [TagOK] using ih b

private theorem isSLayTag_layEnc_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t : Ty (atomicSig ℓ Pt)} {h : t.NoTbl} {T : TagLay t} (hT : IsSLayTag h T) :
    ∀ v : t.denote,
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length ≤
        (tagPay (aEnc ℓ Pt) T v).length + TagLay.depth T := by
  induction hT with
  | one _ => exact fun _ => by simp only [tagPay_one, TagLay.depth, Nat.add_zero]; exact le_rfl
  | cons _ _ ih =>
      intro v; cases v with
      | inl a =>
          simp only [sLayPt, layEnc, tagPay_inl, TagLay.depth, List.length_cons]; omega
      | inr b =>
          have hb := ih b
          simp only [sLayPt, layEnc, tagPay_inr, TagLay.depth, List.length_cons]; omega

/-- 5-arm `TagLay` chain for `smQT` (`depth = 4`). -/
@[expose] def smQTagLay (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    TagLay (smQT (ℓ := ℓ) (Pt := Pt)) :=
  .cons (sLayPt ℓ Pt (.prod .bool (.prod PlainT (.opt BV512))) (adm_noTbl _ rfl))
  (.cons (sLayPt ℓ Pt (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))) (adm_noTbl _ rfl))
  (.cons (sLayPt ℓ Pt (.prod .bool (B 32)) (adm_noTbl _ rfl))
  (.cons (sLayPt ℓ Pt (.prod .bool (B 32)) (adm_noTbl _ rfl)) (.one (sLayPt ℓ Pt .bool (adm_noTbl _ rfl))))))

theorem smQTagLay_depth (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] : TagLay.depth (smQTagLay ℓ Pt) = 4 := rfl

private theorem smQTagLay_isSLay {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    IsSLayTag (adm_noTbl (smQT (ℓ := ℓ) (Pt := Pt)) rfl) (smQTagLay ℓ Pt) :=
  .cons rfl (.cons rfl (.cons rfl (.cons rfl (.one rfl))))

theorem smQTagLay_tagW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) : TagW w (smQTagLay ℓ Pt) :=
  tagW_of_le _ (by dsimp [smQTagLay, tagWB]; repeat rw [sLayPt_layWB]; exact Nat.zero_le w)

theorem smQTagLay_tagOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (v : (smQT (ℓ := ℓ) (Pt := Pt)).denote) :
    TagOK (aEnc ℓ Pt) (smQTagLay ℓ Pt) v :=
  isSLayTag_tagOK hPt smQTagLay_isSLay v

theorem smQT_natLeavesFit {ℓ w : ℕ} {Pt : Type} (v : (smQT (ℓ := ℓ) (Pt := Pt)).denote) :
    Ty.NatLeavesFit w (smQT (ℓ := ℓ) (Pt := Pt)) v := by
  rcases v with ⟨_, _, _ | _⟩ | (⟨_, _, _, _ | _⟩ | (⟨_, _⟩ | (⟨_, _⟩ | _))) <;> trivial

/-- **Exact wire-bit identity for `SessG ℓ` queries:** `leftTagBits 4` + `tagPay` on `smQTagLay`
equals `BitCodec.encode q`. -/
theorem smQ_bits_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (q : (SessG ℓ).Domain) :
    leftTagBits 4 ((smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q)) ++
      tagPay (aEnc ℓ Pt) (smQTagLay ℓ Pt) (smQenc (ℓ := ℓ) (Pt := Pt) q) =
    BitCodec.encode q := by
  rcases q with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;>
    (dsimp only [smQenc, smQTagLay]
     repeat first | rw [idx_inl] | rw [idx_inr] | rw [tagPay_inl] | rw [tagPay_inr] | rw [tagPay_one]
     rw [sLayPt_layEnc]; cases p <;> rfl)

theorem smQenc_layEnc_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (q : (SessG ℓ).Domain) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (smQT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl))
      (smQenc (ℓ := ℓ) (Pt := Pt) q)).length ≤
    (BitCodec.encode q).length + 4 := by
  have h1 := isSLayTag_layEnc_len_le smQTagLay_isSLay (smQenc (ℓ := ℓ) (Pt := Pt) q)
  rw [smQTagLay_depth] at h1
  rw [← smQ_bits_eq (Pt := Pt) q]; list_solve

@[expose] def smQTPhaseDesCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (o : ℕ) : List (RAMInstr numRegs) :=
  leftTagPhaseDesCode (aEnc ℓ Pt) w hw (smQTagLay ℓ Pt) (smQTagLay_tagW ℓ Pt w) o

@[expose] def smQTPhaseDesLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) : ℕ :=
  leftTagPhaseDesLen (aEnc ℓ Pt) w hw (smQTagLay ℓ Pt) (smQTagLay_tagW ℓ Pt w)

theorem smQTPhaseDesCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w) (o : ℕ) :
    (smQTPhaseDesCode ℓ Pt w hw o).length = smQTPhaseDesLen ℓ Pt w hw :=
  leftTagPhaseDesCode_length _ w hw _ _ o

/-- Walk a right-nested `.sum` chain on the heap starting from pointer `rI`, leaving the constructor
index `T.idx v` in `rD` (`mem` and all registers outside `{rI, rT, rD}` untouched). -/
@[expose] def heapSumIdx : ℕ → ℕ → List (RAMInstr numRegs)
  | 0, _ => [.copy rD rZ]
  | K + 1, o =>
      .load rT rI :: iteC (.eq rT rZ) (o + 1)
        (fun o' => [.bin .add rI rI rONE, .load rI rI] ++ (heapSumIdx K (o' + 2) ++ [.bin .add rD rD rONE]))
        (fun _ => [.copy rD rZ])

@[expose] def heapSumIdxLen : ℕ → ℕ
  | 0 => 1
  | K + 1 => 1 + ((2 + (heapSumIdxLen K + 1)) + 2 + 1)

theorem heapSumIdx_length : ∀ (K o : ℕ), (heapSumIdx K o).length = heapSumIdxLen K
  | 0, _ => rfl
  | K + 1, o => by simp [heapSumIdx, heapSumIdxLen, iteC, heapSumIdx_length K]; omega

theorem heapSumIdx_ok {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ}
    (enc : (b : S.Base) → S.den b → List Bool) (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ {t : Ty S} (T : TagLay t) (hb hp : ℕ) (v : t.denote) (o : ℕ),
      Fits w hp → TagLay.depth T < 2 ^ w → BlockAt p o (heapSumIdx (TagLay.depth T) o) →
      ∃ g, DetB (spec := spec) w M p o (heapSumIdxLen (TagLay.depth T))
        (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ Repr w enc hb hp c.data.mem t v (c.data.regs rI))
        g
        (fun c c' => c'.data.regs rD = T.idx v ∧ c'.data.mem = c.data.mem ∧
          ∀ i, i ≠ rI → i ≠ rT → i ≠ rD → c'.data.regs i = c.data.regs i)
        (6 * TagLay.depth T + 1)
  | _, .one _, _, _, _, o, _, _, hc => by
      refine ⟨execs [.copy rD rZ],
        (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rD rZ] o hc).mono'
          (fun _ _ => by simp [SafeAll, Safe])
          (fun c _ ⟨_, hz, _⟩ _ => ⟨by simp [execs, exec, set_regs, TagLay.idx, hz], rfl,
            fun i _ _ hd => by simp [execs, exec, set_regs, hd]⟩) le_rfl⟩
  | .sum t₁ t₂, .cons L T', hb, hp, v, o, hfHp, hdep, hc => by
      have hLd : BlockAt p o [.load rT rI] := (blockAt_app (b₁ := [.load rT rI]) hc rfl).1
      have hIte : BlockAt p (o + 1) (iteC (.eq rT rZ) (o + 1) (fun o' => [.bin .add rI rI rONE, .load rI rI] ++
              (heapSumIdx (TagLay.depth T') (o' + 2) ++ [.bin .add rD rD rONE]))
            (fun _ => [.copy rD rZ])) :=
        (blockAt_app (b₁ := [.load rT rI]) hc rfl).2
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hIte
      have hEl : ([RAMInstr.bin .add rI rI rONE, .load rI rI] ++
          (heapSumIdx (TagLay.depth T') (o + 1 + 1 + 2) ++ [RAMInstr.bin .add rD rD rONE])).length =
          2 + (heapSumIdxLen (TagLay.depth T') + 1) := by simp [heapSumIdx_length]; bound_solve
      have hTl : ([RAMInstr.copy rD rZ] : List (RAMInstr numRegs)).length = 1 := rfl
      simp only [hEl, hTl] at hbr hj hT
      have hLoad' : DetB (spec := spec) w M p o 1
          (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
            Repr w enc hb hp c.data.mem (.sum t₁ t₂) v (c.data.regs rI))
          (execs [.load rT rI])
          (fun c _ => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
            Repr w enc hb hp c.data.mem (.sum t₁ t₂) v (c.data.regs rI)) 1 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load rT rI] o hLd).mono'
          (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ h _ => h) le_rfl
      cases v with
      | inl a =>
          have hTb := (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rD rZ] _ hT).mono'
            (Pre' := fun _ => True) (Q' := fun _ _ => True)
            (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
          have hBr := det_ite_true (.eq rT rZ) (Pre := fun c1 => c1.data.regs rT = 0 ∧ c1.data.regs rZ = 0)
            hbr hj hTb (fun c1 _ ⟨hT0, hZ0⟩ => by simp [condHolds, hT0, hZ0]) (fun _ _ _ => trivial)
          have hAll := det_seq hLoad' hBr (fun c _ ⟨_, hz, _, _, _, hm0, _⟩ _ =>
            ⟨by simp [execs, exec, set_regs, hm0], by simp [execs, exec, set_regs, show rZ ≠ rT by decide, hz]⟩)
          refine ⟨_, DetB.len_eq (hAll.mono' (fun _ h => h) ?_
            (by bound_solve [TagLay.depth])) (by simp [TagLay.depth, heapSumIdxLen])⟩
          rintro c - ⟨_, hz, _⟩ -
          exact ⟨by simp [goto_data, execs, exec, set_regs, idx_inl, show rZ ≠ rT by decide, hz],
            rfl, fun i _ ht hd => by simp [goto_data, execs, exec, set_regs, ht, hd]⟩
      | inr b =>
          obtain ⟨hStep, hRest⟩ := blockAt_app (b₁ := [.bin .add rI rI rONE, .load rI rI]) hE rfl
          obtain ⟨hMid, hInc⟩ := blockAt_app hRest (heapSumIdx_length (TagLay.depth T') _)
          obtain ⟨gM, hM⟩ := heapSumIdx_ok (spec := spec) enc M p T' hb hp b _ hfHp
            (by simp only [TagLay.depth] at hdep; omega) hMid
          have hStepB : DetB (spec := spec) w M p (o + 1 + 1) 2
              (fun c1 => c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rI + 2 ≤ hp ∧
                Repr w enc hb hp c1.data.mem _ b (c1.data.mem (c1.data.regs rI + 1)))
              (execs [.bin .add rI rI rONE, .load rI rI])
              (fun c1 c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rZ = 0 ∧
                Repr w enc hb hp c2.data.mem _ b (c2.data.regs rI) ∧
                c2.data.mem = c1.data.mem ∧ ∀ i, i ≠ rI → c2.data.regs i = c1.data.regs i) 2 :=
            (det_straight (spec := spec) (w := w) (M := M) (p := p)
              [.bin .add rI rI rONE, .load rI rI] _ hStep).mono'
              (fun c1 ⟨h1, _, hle, _⟩ => by
                have hf1 : Fits w (c1.data.regs rI + 1) := fits_mono hfHp (by omega)
                simp [SafeAll, Safe, RAMBinOp.eval, h1, hf1])
              (fun c1 _ ⟨h1, hz, _, hRb⟩ _ =>
                ⟨by simp [execs, exec, set_regs, show rONE ≠ rI by decide, h1],
                 by simp [execs, exec, set_regs, show rZ ≠ rI by decide, hz],
                 by simpa [execs, exec, set_regs, RAMBinOp.eval, h1] using hRb,
                 rfl, fun i hi => by simp [execs, exec, set_regs, hi]⟩) le_rfl
          have hIncB : DetB (spec := spec) w M p (o + 1 + 1 + (2 + heapSumIdxLen (TagLay.depth T'))) 1
              (fun c3 => c3.data.regs rONE = 1 ∧ c3.data.regs rD = T'.idx b)
              (execs [.bin .add rD rD rONE])
              (fun c3 c4 => c4.data.regs rD = T'.idx b + 1 ∧ c4.data.mem = c3.data.mem ∧
                ∀ i, i ≠ rD → c4.data.regs i = c3.data.regs i) 1 :=
            (det_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .add rD rD rONE] _
              (by convert hInc using 1; bound_solve)).mono'
              (fun c3 ⟨h1, hD⟩ => by
                have hf1 : Fits w (T'.idx b + 1) :=
                  fits_mono hdep (by have := idx_le_depth T' b; simp only [TagLay.depth]; omega)
                simp [SafeAll, Safe, RAMBinOp.eval, h1, hD, hf1])
              (fun c3 _ ⟨h1, hD⟩ _ =>
                ⟨by simp [execs, exec, set_regs, RAMBinOp.eval, h1, hD], rfl,
                 fun i hd => by simp [execs, exec, set_regs, hd]⟩) le_rfl
          have hSMI := det_seq (det_seq hStepB hM (fun _ _ _ ⟨h1, hz, hRb, _, _⟩ => ⟨h1, hz, hRb⟩)) hIncB
            (fun _ _ _ ⟨⟨h1, _, _, _, _⟩, hD, _, hR⟩ =>
              ⟨(hR rONE (by decide) (by decide) (by decide)).trans h1, hD⟩)
          have hEall : DetB (spec := spec) w M p (o + 1 + 1) (2 + (heapSumIdxLen (TagLay.depth T') + 1))
              (fun c1 => c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rI + 2 ≤ hp ∧
                Repr w enc hb hp c1.data.mem t₂ b (c1.data.mem (c1.data.regs rI + 1))) _
              (fun c1 c4 => c4.data.regs rD = T'.idx b + 1 ∧ c4.data.mem = c1.data.mem ∧
                ∀ i, i ≠ rI → i ≠ rT → i ≠ rD → c4.data.regs i = c1.data.regs i)
              (2 + ((6 * TagLay.depth T' + 1) + 1)) :=
            DetB.len_eq (hSMI.mono' (fun _ h => h) (fun c1 _ _ ⟨⟨⟨_, _, _, hm1, hr1⟩, _, hm2, hr2⟩,
                hD3, hm3, hr3⟩ =>
              ⟨hD3, hm3.trans (hm2.trans hm1), fun i hi ht hd => by rw [hr3 i hd, hr2 i hi ht hd, hr1 i hi]⟩)
              (by bound_solve)) (by bound_solve)
          have hBr := det_ite_false (.eq rT rZ) (lt := 1)
            (Pre := fun c1 => c1.data.regs rT = 1 ∧ c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧
              c1.data.regs rI + 2 ≤ hp ∧ Repr w enc hb hp c1.data.mem _ b (c1.data.mem (c1.data.regs rI + 1)))
            hbr hj hEall (fun c1 _ ⟨hT1, _, hZ0, _, _⟩ => by simp [condHolds, hT1, hZ0])
            (fun _ _ ⟨_, h1, hz, hle, hRb⟩ => ⟨h1, hz, hle, hRb⟩)
          have hAll := det_seq hLoad' hBr (fun _ _ _ ⟨h1, hz, _, _, hle, hm1, hRb⟩ =>
            ⟨by simp [execs, exec, set_regs, hm1], by simp [execs, exec, set_regs, show rONE ≠ rT by decide, h1],
             by simp [execs, exec, set_regs, show rZ ≠ rT by decide, hz],
             by simpa [execs, exec, set_regs, show rI ≠ rT by decide] using hle,
             by simpa [execs, exec, set_regs, show rI ≠ rT by decide] using hRb⟩)
          refine ⟨_, DetB.len_eq (hAll.mono' (fun _ h => h) ?_
            (by bound_solve [TagLay.depth])) (by simp [TagLay.depth, heapSumIdxLen])⟩
          rintro c - _ ⟨_, hD4, hm4, hr4⟩
          simp only [goto_data, execs, exec, set_regs] at hm4 hr4
          exact ⟨by simpa [idx_inr] using hD4, hm4,
            fun i hi ht hd => by simpa [goto_data, execs, exec, set_regs, ht] using hr4 i hi ht hd⟩

/-- Static overhead constant across the 3 `flatSer` arms of `smRT GhostStT`. -/
@[expose] def smRTFlatConst (ℓ : ℕ) (Pt : Type) : ℕ :=
  max (flatTimeConst (S := atomicSig ℓ Pt) (.opt (B 32)) [])
    (max (flatTimeConst (S := atomicSig ℓ Pt) (.opt recvResultT) [])
      (flatTimeConst (S := atomicSig ℓ Pt) (.opt GhostStT) []))

/-- Per-`(q, v)` step-budget guard for `smRTSerCode`. -/
@[expose] def smRTFitsTS (ℓ : ℕ) (Pt : Type) (tS : ℕ) (q : (SessG ℓ).Domain)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) : Prop :=
  2 * (64 + 48 * ((OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v)).length +
    smRTFlatConst ℓ Pt) ≤ tS

theorem smRT_arm0_encode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (v0 : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).denote) :
    ((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec (tyFlat_noTbl _ rfl)).encode v0 = BitCodec.encode v0 :=
  rfl

theorem smRT_arm1_encode (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (v1 : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote) :
    ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec (tyFlat_noTbl _ rfl)).encode v1 =
      BitCodec.encode (v1.map recvResultDec) := by
  rcases v1 with _ | (_ | ⟨ep, idx, m⟩) <;> rfl

theorem smRT_arm2_encode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (v2 : (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).denote) :
    ((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec (tyFlat_noTbl _ rfl)).encode v2 = BitCodec.encode v2 :=
  rfl

/-- Query-dispatched native response serializer for `smRT GhostStT`: inspects `mem[FB + 1]`
(`smQenc q`) and emits arm 0 (`v.1`), arm 1 (`v.2.1`), or arm 2 (`v.2.2`). -/
@[expose] def smRTSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w FB o : ℕ) :
    List (RAMInstr numRegs) :=
  let pre := [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI] ++
    (heapSumIdx 4 (o + 4) ++ [.const rI 2, .const rT 4])
  let S0 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []
  let S1 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt recvResultT) rfl []
  let S2 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []
  pre ++ iteC (.lt rD rI) (o + 35)
    (fun o1 => iteC (.lt rD rT) o1 (fun o2 => [.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE,
          .load regX regX] ++ nwSerCode S2 regX (o2 + 4))
      (fun o2 => [.bin .add regX regX rONE, .load regX regX, .load regX regX] ++ nwSerCode S1 regX (o2 + 3)))
    (fun o1 => [.load regX regX] ++ nwSerCode S0 regX (o1 + 1))

@[expose] def smRTSerLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) : ℕ :=
  let l0 := 1 + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []).len + 5)
  let l1 := 3 + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt recvResultT) rfl []).len + 5)
  let l2 := 4 + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []).len + 5)
  35 + ((l2 + 2 + l1) + 2 + l0)

theorem smRTSerCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w FB o : ℕ) :
    (smRTSerCode ℓ Pt w FB o).length = smRTSerLen ℓ Pt w := by
  have h4 : ∀ o', (heapSumIdx 4 o').length = 29 := fun o' => heapSumIdx_length 4 o'
  simp [smRTSerCode, smRTSerLen, iteC, nwSerCode_length, h4]; omega

private theorem serNatPost_goto_src {S : Sig} {w hw : ℕ} {t : Ty S}
    {Out : List Bool → t.denote → Prop} {v : t.denote} {c c' : RAMCfg numRegs} {pc : ℕ}
    (h : SerNatPost w hw Out v (goto c pc) c') : SerNatPost w hw Out v c c' := by
  simpa only [SerNatPost, goto_data] using h

private theorem serNatPost_goto {S : Sig} {w hw : ℕ} {t : Ty S}
    {Out : List Bool → t.denote → Prop} {v : t.denote} {c c' : RAMCfg numRegs} (pc : ℕ)
    (h : SerNatPost w hw Out v c c') : SerNatPost w hw Out v c (goto c' pc) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by simpa [Computational.Proofs.WordRAM.Compile.PhaseSim.haltOut, goto_data] using h1,
    by simpa [goto_data] using h2, by simpa [goto_data] using h3,
    by simpa [goto_data] using h4, by simpa [goto_data] using h5,
    by simpa [goto_data] using h6, fun a ha => by simpa [goto_data] using h7 a ha⟩

private theorem arm_proj_serNat {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} (proj : List (RAMInstr numRegs))
    (t_arm : Ty (atomicSig ℓ Pt)) (hf : tyFlat t_arm = true)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) (v_arm : t_arm.denote)
    (o HB Hmax tS tArm : ℕ) (hpt : 2 * (5 + (48 * ((t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm).length +
      flatTimeConst t_arm []) + 5) ≤ tArm)
    (hArmLe : proj.length + tArm / 2 ≤ tS / 2)
    (hSafe : ∀ c, SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c →
      SafeAll w proj c ∧
      Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem t_arm v_arm ((execs proj c).data.regs regX) ∧
      (execs proj c).data.mem = c.data.mem ∧
      (∀ i, i ≠ regX → (execs proj c).data.regs i = c.data.regs i))
    (hc : BlockAt p o (proj ++ nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf [])
        regX (o + proj.length))) :
    ∃ g, DetB (spec := spec) w M p o
      (proj.length + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []).len + 5))
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1))
      g
      (SerNatPost w (tS / 2) (fun bs _ => bs = (t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm) v)
      (proj.length + tArm / 2) := by
  obtain ⟨hP, hS⟩ := blockAt_app hc rfl
  have hFOK := nwSer_serFOK (spec := spec) hw regLen_ge13
    (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf [])
    M p (o + proj.length) HB regX hS
  obtain ⟨gS, hgS⟩ := hFOK v_arm
  have ht0 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf [] v_arm
  rw [flatSer_bits regLen_ge13 t_arm hf [] v_arm] at ht0
  have htB : 5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []).time v_arm + 5 ≤
      tArm / 2 := by omega
  have hSdet : DetB (spec := spec) w M p (o + proj.length)
      (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []).len + 5)
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS t_arm v_arm (fun _ => True))
      gS
      (SerNatPost w (tS / 2) (fun bs _ => bs = (t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm) v)
      (tArm / 2) := by
    refine det_of (hgS.mono ?_ ?_ htB)
    · rintro d ⟨hpc, hR, -, hC, -, hHmax, hFit, -⟩
      exact ⟨hpc, hR, by omega, fits_mono hFit (by dsimp only; omega)⟩
    · rintro d d' ⟨_, -, hOut, hC, -, hHmax, hFit, -⟩
        ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
      have hKOut := hK regOut (regLen_eq_regQ ▸ serKeepN_regOut_regQ)
      have hKFp := hK regFp (regLen_eq_regQ ▸ serKeepN_regFp_regQ)
      have hKSt := hK regSt (regLen_eq_regQ ▸ serKeepN_regSt_regQ)
      subst hws
      have hpkLen := packBits_length hw
        ((flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []).bits v_arm)
      dsimp only at hwlen
      rw [hpkLen] at hwlen
      refine ⟨hpc', ?_, by rw [hKOut, hOut, hlen]; exact fits_mono hFit (by omega),
        by rw [hlen]; omega, hHp, hKFp, hKSt, fun a ha => ?_⟩
      · simp only [Computational.Proofs.WordRAM.Compile.PhaseSim.haltOut]
        rw [hmem, hKOut, hOut, hC, hlen,
          Computational.Proofs.WordRAM.Compile.QueryG.unpackWords_writeWords_packBits hw
            d.data.mem (d.data.regs regHp),
          flatSer_bits regLen_ge13 t_arm hf [] v_arm]
      · rw [hmem, hC, Computational.Proofs.WordRAM.Compile.QueryG.writeWords_below d.data.mem _ _ ha]
  have hPdet : DetB (spec := spec) w M p o proj.length
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1))
      (execs proj)
      (fun c c1 => SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c ∧
        Repr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem t_arm v_arm (c1.data.regs regX) ∧
        c1.data.mem = c.data.mem ∧
        (∀ i, i ≠ regX → c1.data.regs i = c.data.regs i))
      proj.length :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) proj o hP).mono' (fun c hc' => (hSafe c hc').1)
      (fun c _ hc' _ => by
        obtain ⟨_, hR, hm, hr⟩ := hSafe c hc'
        exact ⟨hc', by rw [hr regHp (by decide), hm]; exact hR, hm, hr⟩) le_rfl
  have hSeq := det_seq hPdet hSdet (fun c _ _ ⟨⟨_, hOut, hC, hHB, hHm, hFit, _⟩, hR, _, hr⟩ =>
    ⟨hR, by rw [hr regOut (by decide), hr regHp (by decide)]; exact hOut,
     by rw [hr regC (by decide), hr regHp (by decide)]; exact hC,
     by rw [hr regHp (by decide)]; exact hHB,
     by rw [hr regHp (by decide)]; exact hHm, hFit, trivial⟩)
  refine ⟨_, hSeq.mono' (fun _ h => h) ?_ le_rfl⟩
  rintro c - _ ⟨⟨_, _, hm1, hr1⟩, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4.trans (hr1 regHp (by decide)), h5.trans (hr1 regFp (by decide)),
    h6.trans (hr1 regSt (by decide)),
    fun a ha => by rw [h7 a (by rw [hr1 regHp (by decide)]; exact ha), hm1]⟩

/-- **Closed `SerNatOKP` for `smRTSerCode`** under `smRTFitsTS ℓ Pt tS q`. -/
theorem smRT_serNatOKP {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) {M : RAMMacros} {p : RAMProgram numRegs} (FB o HB Hmax tS : ℕ) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain) (hc : BlockAt p o (smRTSerCode ℓ Pt w FB o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (smRTSerLen ℓ Pt w) HB Hmax tS (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (smRTFitsTS ℓ Pt tS q)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
      (fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) := by
  have hw0 : 0 < w := by omega
  have hf4 : Fits w 4 := lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw3)
  refine ⟨tS / 2, tS / 2, by omega, fun v hvT => ?_⟩
  have hPreLen : ([RAMInstr.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI] ++
      (heapSumIdx 4 (o + 4) ++ [RAMInstr.const rI 2, .const rT 4])).length = 35 := by
    simp [heapSumIdx_length 4, heapSumIdxLen]
  obtain ⟨hPreBlk, hOuter⟩ := blockAt_app hc hPreLen
  obtain ⟨hInit4, hMidRest⟩ := blockAt_app
    (b₁ := [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI]) hPreBlk rfl
  obtain ⟨hHeapIdx, hEnd2⟩ := blockAt_app hMidRest (heapSumIdx_length 4 (o + 4))
  let PreQ := SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v
    (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
      (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
  have hPreDet : ∃ gPre, DetB (spec := spec) w M p o 35 PreQ gPre
      (fun c c1 => PreQ c ∧ c1.data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
        c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧ c1.data.regs rONE = 1 ∧
        c1.data.mem = c.data.mem ∧
        (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → c1.data.regs i = c.data.regs i))
      31 := by
    refine det_point _ _ (fun c0 _ hc0 => ?_)
    have ⟨_, _, _, hHB0, hHm0, hFit0, hRq0⟩ := hc0
    have hfHp0 : Fits w (c0.data.regs regHp) := fits_mono hFit0 (by omega)
    have hfFB1 : Fits w (FB + 1) := fits_mono hfHp0 (by omega)
    have hf0 : Fits w 0 := Nat.two_pow_pos w
    have hf1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
    have hf2 : Fits w 2 := fits_mono hf4 (by omega)
    have hI4 : DetB (spec := spec) w M p o 4 (fun c => c = c0)
        (execs [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI])
        (fun c _ => c = c0) 4 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI] o hInit4).mono'
        (fun c e => by subst e; simp [SafeAll, Safe, hf0, hf1, hfFB1])
        (fun _ _ e _ => e) le_rfl
    obtain ⟨gH, hH⟩ := heapSumIdx_ok (spec := spec) (aEnc ℓ Pt) M p (smQTagLay ℓ Pt)
      HB (c0.data.regs regHp) (smQenc (ℓ := ℓ) (Pt := Pt) q) (o + 4) hfHp0
      (by rw [smQTagLay_depth]; exact hf4) hHeapIdx
    rw [smQTagLay_depth] at hH
    have hE2 : DetB (spec := spec) w M p (o + 4 + 29) 2 (fun _ => True)
        (execs [.const rI 2, .const rT 4]) (fun _ _ => True) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const rI 2, .const rT 4] _ hEnd2).mono'
        (fun _ _ => by simp [SafeAll, Safe, hf2, hf4]) (fun _ _ _ _ => trivial) le_rfl
    have hIH := det_seq hI4 hH (fun c _ _ e => by
      subst e
      exact ⟨by simp [execs, exec, set_regs], by simp [execs, exec, set_regs],
        by simpa [execs, exec, set_regs] using hRq0⟩)
    have hIHE := det_seq hIH hE2 (fun _ _ _ _ => trivial)
    refine ⟨_, DetB.len_eq (hIHE.mono' (fun _ h => h) ?_ (by omega)) (by simp [heapSumIdxLen])⟩
    rintro c - rfl ⟨⟨_, hDH, hmH, hrH⟩, -⟩ -
    refine ⟨hc0, by simpa [execs, exec, set_regs, show rD ≠ rI by decide, show rD ≠ rT by decide] using hDH,
      by simp [execs, exec, set_regs], by simp [execs, exec, set_regs], ?_,
      by simpa [execs, exec] using hmH, fun i hz h1 hi ht hd => ?_⟩
    · have h1 := hrH rONE (by decide) (by decide) (by decide)
      simpa [execs, exec, set_regs, show rONE ≠ rI by decide, show rONE ≠ rT by decide] using h1
    · simpa [execs, exec, set_regs, hz, h1, hi, ht] using hrH i hi ht hd
  obtain ⟨gPre, hPre⟩ := hPreDet
  set S0 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []
  set S1 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt recvResultT) rfl []
  set S2 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []
  set l0 := 1 + (5 + S0.len + 5)
  set l1 := 3 + (5 + S1.len + 5)
  set l2 := 4 + (5 + S2.len + 5)
  obtain ⟨hbr1, hj1, hInner, hArm0⟩ := iteC_parts (p := p) hOuter
  have hInnerLen : (iteC (.lt rD rT) (o + 35 + 1)
      (fun o2 => [.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE,
          .load regX regX] ++ nwSerCode S2 regX (o2 + 4))
      (fun o2 => [.bin .add regX regX rONE, .load regX regX, .load regX regX] ++
          nwSerCode S1 regX (o2 + 3))).length = l2 + 2 + l1 := by
    simp [iteC, nwSerCode_length, l1, l2]; omega
  have hArm0Len : ([RAMInstr.load regX regX] ++
      nwSerCode S0 regX (o + 35 + (l2 + 2 + l1) + 2 + 1)).length = l0 := by
    simp [nwSerCode_length, l0]; omega
  simp only [hInnerLen, hArm0Len] at hbr1 hj1 hArm0
  obtain ⟨hbr2, hj2, hArm2, hArm1⟩ := iteC_parts (p := p) hInner
  have hArm2Len : ([RAMInstr.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE,
      .load regX regX] ++ nwSerCode S2 regX (o + 35 + 1 + 1 + 4)).length = l2 := by
    simp [nwSerCode_length, l2]; omega
  have hArm1Len : ([RAMInstr.bin .add regX regX rONE, .load regX regX, .load regX regX] ++
      nwSerCode S1 regX (o + 35 + 1 + l2 + 2 + 3)).length = l1 := by
    simp [nwSerCode_length, l1]; omega
  simp only [hArm2Len, hArm1Len] at hbr2 hj2 hArm1
  have hMidPre : ∀ c, PreQ c → PreQ c ∧
      (gPre c).data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
      (gPre c).data.regs rI = 2 ∧ (gPre c).data.regs rT = 4 ∧ (gPre c).data.regs rONE = 1 ∧
      (gPre c).data.mem = c.data.mem ∧
      (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → (gPre c).data.regs i = c.data.regs i) →
      SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v
        (fun d => d.data.regs rONE = 1) (gPre c) := by
    intro c _ ⟨⟨hR, hOut, hC, hHB, hHm, hFit, _⟩, _, _, _, h1, hm, hr⟩
    have hHp := hr regHp (by decide) (by decide) (by decide) (by decide) (by decide)
    have hX := hr regX (by decide) (by decide) (by decide) (by decide) (by decide)
    have hO := hr regOut (by decide) (by decide) (by decide) (by decide) (by decide)
    have hC' := hr regC (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨by rwa [hHp, hm, hX], by rwa [hO, hHp], by rwa [hC', hHp], by rwa [hHp], by rwa [hHp], hFit, h1⟩
  have hPostTransfer : ∀ {Out : List Bool → (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop}
      (c c' : RAMCfg numRegs),
      (gPre c).data.mem = c.data.mem →
      (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → (gPre c).data.regs i = c.data.regs i) →
      SerNatPost w (tS / 2) Out v (gPre c) c' →
      SerNatPost w (tS / 2) Out v c c' := by
    intro Out c c' hm hr ⟨o1, o2, o3, o4, o5, o6, o7⟩
    have hHp := hr regHp (by decide) (by decide) (by decide) (by decide) (by decide)
    have hFp := hr regFp (by decide) (by decide) (by decide) (by decide) (by decide)
    have hSt := hr regSt (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨o1, o2, o3, o4.trans hHp, o5.trans hFp, o6.trans hSt,
      fun a ha => (o7 a (hHp ▸ ha)).trans (congrFun hm a)⟩
  have htS128 : 128 ≤ tS := by unfold smRTFitsTS at hvT; omega
  let OutQ : List Bool → (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop :=
    fun bs v' => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v')
  let idxQ := (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q)
  have hClose : ∀ {tB : ℕ} {gB : RAMCfg numRegs → RAMCfg numRegs} {Mid : RAMCfg numRegs → Prop}
      {PostB : RAMCfg numRegs → RAMCfg numRegs → Prop},
      DetB (spec := spec) w M p (o + 35) ((l2 + 2 + l1) + 2 + l0) Mid gB PostB tB →
      (∀ c, PreQ c → PreQ c ∧ (gPre c).data.regs rD = idxQ ∧ (gPre c).data.regs rI = 2 ∧
        (gPre c).data.regs rT = 4 ∧ (gPre c).data.regs rONE = 1 ∧ (gPre c).data.mem = c.data.mem ∧
        (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → (gPre c).data.regs i = c.data.regs i) →
        Mid (gPre c)) →
      (∀ c, PostB (gPre c) (gB (gPre c)) → SerNatPost w (tS / 2) OutQ v (gPre c) (gB (gPre c))) →
      31 + tB ≤ tS / 2 →
      ∃ g : RAMCfg numRegs → RAMCfg numRegs, BlockSpec (spec := spec) w M p o (smRTSerLen ℓ Pt w)
        PreQ (SerNatPost w (tS / 2) OutQ v) (tS / 2) (fun c => pure (some (g c))) := by
    intro tB gB Mid PostB hBr hMid hP htLe
    refine ⟨_, (DetB.len_eq (det_seq hPre hBr (fun c _ _ hq => hMid c hq.1 hq))
      (by simp [smRTSerLen, l0, l1, l2, S0, S1, S2])).mono (fun _ h => h) ?_ htLe⟩
    rintro c c' _ ⟨hpc', rfl, ⟨_, _, _, _, _, hm, hr⟩, hPost⟩
    exact ⟨hpc', hPostTransfer c _ hm hr (hP c hPost)⟩
  have hArm0Run : idxQ < 2 →
      (OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v) =
        BitCodec.encode v.1 →
      ∃ g : RAMCfg numRegs → RAMCfg numRegs, BlockSpec (spec := spec) w M p o (smRTSerLen ℓ Pt w)
        PreQ (SerNatPost w (tS / 2) OutQ v) (tS / 2) (fun c => pure (some (g c))) := fun hIdx hEnc => by
    have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (B (ℓ := ℓ) (Pt := Pt) 32)) [] ≤
        smRTFlatConst ℓ Pt := le_max_left _ _
    have htArm : 2 * (5 + (48 * (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec
        (tyFlat_noTbl _ rfl)).encode v.1).length +
        flatTimeConst (.opt (B (ℓ := ℓ) (Pt := Pt) 32)) []) + 5) ≤ tS - 80 := by
      rw [smRT_arm0_encode]; unfold smRTFitsTS at hvT; rw [hEnc] at hvT; omega
    obtain ⟨gA, hA⟩ := arm_proj_serNat (spec := spec) hw0 [.load regX regX] (.opt (B 32)) rfl
      v v.1 _ HB Hmax tS (tS - 80) htArm (by simp; omega)
      (fun c ⟨⟨_, _, _, hR1, _⟩, _⟩ => ⟨by simp [SafeAll, Safe],
        by simpa [execs, exec, set_regs] using hR1, rfl, fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm0
    have hBr := det_ite_true (.lt rD rI) (le := l2 + 2 + l1)
      (Pre := fun c1 => c1.data.regs rD < 2 ∧ c1.data.regs rI = 2 ∧
        SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c1)
      hbr1 hj1 hA (fun c1 _ ⟨hD, hI, _⟩ => by simp [condHolds, hD, hI]) (fun _ _ ⟨_, _, hP⟩ => hP)
    exact hClose hBr (fun c hc hq => ⟨hq.2.1 ▸ hIdx, hq.2.2.1, hMidPre c hc hq⟩)
      (fun _ hP => by rw [smRT_arm0_encode, ← hEnc] at hP; exact serNatPost_goto_src hP) (by simp; omega)
  have hArm1Run : 2 ≤ idxQ → idxQ < 4 →
      (OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v) =
        BitCodec.encode (v.2.1.map recvResultDec) →
      ∃ g : RAMCfg numRegs → RAMCfg numRegs, BlockSpec (spec := spec) w M p o (smRTSerLen ℓ Pt w)
        PreQ (SerNatPost w (tS / 2) OutQ v) (tS / 2) (fun c => pure (some (g c))) := fun hLo hHi hEnc => by
    have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [] ≤
        smRTFlatConst ℓ Pt := (le_max_left _ _).trans (le_max_right _ _)
    have htArm : 2 * (5 + (48 * (((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
        (tyFlat_noTbl _ rfl)).encode v.2.1).length +
        flatTimeConst (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS - 80 := by
      rw [smRT_arm1_encode]; unfold smRTFitsTS at hvT; rw [hEnc] at hvT; omega
    obtain ⟨gA, hA⟩ := arm_proj_serNat (spec := spec) hw0
      [.bin .add regX regX rONE, .load regX regX, .load regX regX] (.opt recvResultT) rfl
      v v.2.1 _ HB Hmax tS (tS - 80) htArm (by simp; omega)
      (fun c ⟨⟨_, _, hxLe, _, _, _, _, hR21, _⟩, _, _, _, hHm, hFit, h1⟩ => by
        have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono hFit (by omega)
        exact ⟨by simp [SafeAll, Safe, RAMBinOp.eval, h1, hfX1],
          by simpa [execs, exec, set_regs, RAMBinOp.eval, h1] using hR21, rfl,
          fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm1
    have hBr2 := det_ite_true (.lt rD rT) (le := l2)
      (Pre := fun c2 => c2.data.regs rD < 4 ∧ c2.data.regs rT = 4 ∧
        SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c2)
      hbr2 hj2 hA (fun c2 _ ⟨hD, hT4, _⟩ => by simp [condHolds, hD, hT4]) (fun _ _ ⟨_, _, hP⟩ => hP)
    have hBr1 := det_ite_false (.lt rD rI) (lt := l0)
      (Pre := fun c1 => 2 ≤ c1.data.regs rD ∧ c1.data.regs rD < 4 ∧ c1.data.regs rI = 2 ∧
        c1.data.regs rT = 4 ∧
        SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c1)
      hbr1 hj1 hBr2 (fun c1 _ ⟨hDlo, _, hI, _, _⟩ => by simp [condHolds, hI]; omega)
      (fun _ _ ⟨_, hDhi, _, hT4, hP⟩ => ⟨hDhi, hT4, hP⟩)
    exact hClose hBr1 (fun c hc hq => ⟨hq.2.1 ▸ hLo, hq.2.1 ▸ hHi, hq.2.2.1, hq.2.2.2.1, hMidPre c hc hq⟩)
      (fun _ hP => by
        rw [smRT_arm1_encode, ← hEnc] at hP
        exact serNatPost_goto _ (serNatPost_goto_src (serNatPost_goto_src hP))) (by simp; omega)
  rcases q with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | p_cr)
  · exact hArm0Run (by dsimp only [idxQ, smQTagLay, smQenc, TagLay.idx]; omega) rfl
  · exact hArm0Run (by dsimp only [idxQ, smQTagLay, smQenc, TagLay.idx]; omega) rfl
  · exact hArm1Run (by dsimp only [idxQ, smQTagLay, smQenc, TagLay.idx]; omega)
      (by dsimp only [idxQ, smQTagLay, smQenc, TagLay.idx]; omega) rfl
  · exact hArm1Run (by dsimp only [idxQ, smQTagLay, smQenc, TagLay.idx]; omega)
      (by dsimp only [idxQ, smQTagLay, smQenc, TagLay.idx]; omega) rfl
  · have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) [] ≤
        smRTFlatConst ℓ Pt := (le_max_right _ _).trans (le_max_right _ _)
    have hmap : (e2eSessionCodec ℓ Pt).rdec (.inr p_cr) v = v.2.2 := by
      rcases v with ⟨_, _, _ | _⟩ <;> rfl
    have htArm : 2 * (5 + (48 * (((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec
        (tyFlat_noTbl _ rfl)).encode v.2.2).length +
        flatTimeConst (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS - 80 := by
      rw [smRT_arm2_encode]; unfold smRTFitsTS at hvT; rw [hmap] at hvT
      change 2 * (64 + 48 * (BitCodec.encode v.2.2).length + smRTFlatConst ℓ Pt) ≤ tS at hvT; omega
    obtain ⟨gA, hA⟩ := arm_proj_serNat (spec := spec) hw0
      [.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE, .load regX regX]
      (.opt GhostStT) rfl v v.2.2 _ HB Hmax tS (tS - 80) htArm (by simp; omega)
      (fun c ⟨⟨_, _, hxLe, _, _, _, hp2Le, _, hR22⟩, _, _, _, hHm, hFit, h1⟩ => by
        have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono hFit (by omega)
        have hfP2 : Fits w (c.data.mem (c.data.regs regX + 1) + 1) := fits_mono hFit (by omega)
        have hne1 : rONE ≠ regX := by decide
        exact ⟨by simp [SafeAll, Safe, exec, set_regs, set_mem, RAMBinOp.eval, hne1, h1, hfX1, hfP2],
          by simpa [execs, exec, set_regs, set_mem, RAMBinOp.eval, hne1, h1] using hR22,
          by simp [execs, exec, set_mem], fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm2
    have hBr2 := det_ite_false (.lt rD rT) (lt := l1)
      (Pre := fun c2 => c2.data.regs rD = 4 ∧ c2.data.regs rT = 4 ∧
        SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c2)
      hbr2 hj2 hA (fun c2 _ ⟨hD, hT4, _⟩ => by simp [condHolds, hD, hT4]) (fun _ _ ⟨_, _, hP⟩ => hP)
    have hBr1 := det_ite_false (.lt rD rI) (lt := l0)
      (Pre := fun c1 => c1.data.regs rD = 4 ∧ c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧
        SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1) c1)
      hbr1 hj1 hBr2 (fun c1 _ ⟨hD, hI, _, _⟩ => by simp [condHolds, hD, hI])
      (fun _ _ ⟨hD, _, hT4, hP⟩ => ⟨hD, hT4, hP⟩)
    exact hClose hBr1 (fun c hc hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, hMidPre c hc hq⟩)
      (fun _ ⟨p1, p2, p3, p4, p5, p6, p7⟩ => by
        rw [smRT_arm2_encode] at p1
        exact serNatPost_goto _ (serNatPost_goto _ ⟨by change _ = _; rw [hmap]; exact p1, p2, p3, p4, p5, p6, p7⟩))
      (by simp; omega)

private theorem lawful_of_addSigma_left {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [BitCodec (Σ q : G₁.Domain, G₁.Range q)] [BitCodec (Σ q : G₂.Domain, G₂.Range q)]
    (h : LawfulBitCodec (Σ q : (G₁ + G₂).Domain, (G₁ + G₂).Range q)) :
    LawfulBitCodec (Σ q : G₁.Domain, G₁.Range q) := by
  intro ⟨q, r⟩ rest
  have h0 := h ⟨.inl q, r⟩ rest
  change ((BitCodec.decode (α := Σ q : G₁.Domain, G₁.Range q)
      (BitCodec.encode (⟨q, r⟩ : Σ q, G₁.Range q) ++ rest)).map
        (fun (a, tail) => (Sum.inl (β := Σ q : G₂.Domain, G₂.Range q) a, tail)) >>= fun (s, tail) =>
      match s with
      | .inl ⟨q₁, r₁⟩ => some (Sigma.mk (β := (G₁ + G₂).Range) (.inl q₁) r₁, tail)
      | .inr ⟨q₂, r₂⟩ => some (Sigma.mk (β := (G₁ + G₂).Range) (.inr q₂) r₂, tail)) =
    some (Sigma.mk (β := (G₁ + G₂).Range) (.inl q) r, rest) at h0
  rcases hdec : BitCodec.decode (α := Σ q : G₁.Domain, G₁.Range q)
      (BitCodec.encode (⟨q, r⟩ : Σ q, G₁.Range q) ++ rest) with _ | ⟨⟨q', r'⟩, tail⟩ <;>
    simp [hdec] at h0
  rcases h0 with ⟨⟨rfl, hr⟩, rfl⟩; cases hr; rfl

private theorem lawful_of_addSigma_right {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [BitCodec (Σ q : G₁.Domain, G₁.Range q)] [BitCodec (Σ q : G₂.Domain, G₂.Range q)]
    (h : LawfulBitCodec (Σ q : (G₁ + G₂).Domain, (G₁ + G₂).Range q)) :
    LawfulBitCodec (Σ q : G₂.Domain, G₂.Range q) := by
  intro ⟨q, r⟩ rest
  have h0 := h ⟨.inr q, r⟩ rest
  change ((BitCodec.decode (α := Σ q : G₂.Domain, G₂.Range q)
      (BitCodec.encode (⟨q, r⟩ : Σ q, G₂.Range q) ++ rest)).map
        (fun (b, tail) => (Sum.inr (α := Σ q : G₁.Domain, G₁.Range q) b, tail)) >>= fun (s, tail) =>
      match s with
      | .inl ⟨q₁, r₁⟩ => some (Sigma.mk (β := (G₁ + G₂).Range) (.inl q₁) r₁, tail)
      | .inr ⟨q₂, r₂⟩ => some (Sigma.mk (β := (G₁ + G₂).Range) (.inr q₂) r₂, tail)) =
    some (Sigma.mk (β := (G₁ + G₂).Range) (.inr q) r, rest) at h0
  rcases hdec : BitCodec.decode (α := Σ q : G₂.Domain, G₂.Range q)
      (BitCodec.encode (⟨q, r⟩ : Σ q, G₂.Range q) ++ rest) with _ | ⟨⟨q', r'⟩, tail⟩ <;>
    simp [hdec] at h0
  rcases h0 with ⟨⟨rfl, hr⟩, rfl⟩; cases hr; rfl

private theorem lawful_of_addDomain_left {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [BitCodec G₁.Domain] [BitCodec G₂.Domain]
    (h : LawfulBitCodec (G₁ + G₂).Domain) : LawfulBitCodec G₁.Domain := fun q rest => by
  have h0 := h (.inl q) rest
  change (BitCodec.decode (α := G₁.Domain) (BitCodec.encode q ++ rest)).map
      (fun (a, tail) => (Sum.inl (β := G₂.Domain) a, tail)) = some (.inl q, rest) at h0
  rcases hdec : BitCodec.decode (α := G₁.Domain) (BitCodec.encode q ++ rest) with _ | ⟨q', tail⟩ <;>
    simp [hdec] at h0
  obtain ⟨rfl, rfl⟩ := h0; rfl

private theorem lawful_of_addDomain_right {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [BitCodec G₁.Domain] [BitCodec G₂.Domain]
    (h : LawfulBitCodec (G₁ + G₂).Domain) : LawfulBitCodec G₂.Domain := fun q rest => by
  have h0 := h (.inr q) rest
  change (BitCodec.decode (α := G₂.Domain) (BitCodec.encode q ++ rest)).map
      (fun (b, tail) => (Sum.inr (α := G₁.Domain) b, tail)) = some (.inr q, rest) at h0
  rcases hdec : BitCodec.decode (α := G₂.Domain) (BitCodec.encode q ++ rest) with _ | ⟨q', tail⟩ <;>
    simp [hdec] at h0
  obtain ⟨rfl, rfl⟩ := h0; rfl

private theorem lawful_of_singleSigma {Q R : Type} [BitCodec Q] [BitCodec R] (q₀ : Q) (hQ : LawfulBitCodec Q)
    (h : LawfulBitCodec (Σ q : (Q →ₒ R).Domain, (Q →ₒ R).Range q)) : LawfulBitCodec R := by
  intro r rest
  have h0 := h ⟨q₀, r⟩ rest
  change (BitCodec.decode (α := Q × R) ((BitCodec.encode q₀ ++ BitCodec.encode r) ++ rest)).map
      (fun ((q', r'), tail) => (Sigma.mk (β := (Q →ₒ R).Range) q' r', tail)) =
    some (Sigma.mk (β := (Q →ₒ R).Range) q₀ r, rest) at h0
  rw [List.append_assoc] at h0
  change (do
    let (a, r1) ← BitCodec.decode (α := Q) (BitCodec.encode q₀ ++ (BitCodec.encode r ++ rest))
    let (b, r2) ← BitCodec.decode (α := R) r1
    pure ((a, b), r2)).map
      (fun ((q', r'), tail) => (Sigma.mk (β := (Q →ₒ R).Range) q' r', tail)) =
    some (Sigma.mk (β := (Q →ₒ R).Range) q₀ r, rest) at h0
  rw [hQ q₀ (BitCodec.encode r ++ rest)] at h0
  simp only [Option.bind_eq_bind, Option.bind_some] at h0
  rcases hdec : BitCodec.decode (α := R) (BitCodec.encode r ++ rest) with _ | ⟨r', tail⟩
  · simp [hdec] at h0
  · simp [hdec] at h0; obtain ⟨rfl, rfl⟩ := h0; rfl

private theorem lawful_sessG_range {ℓ : ℕ} (q : (SessG ℓ).Domain) :
    @LawfulBitCodec ((SessG ℓ).Range q) (OracleRangeCodec.codec (G := SessG ℓ) q) := by
  have hD := lawful_sessG_domain ℓ
  have hS := lawful_sessG_sigma ℓ
  have hDl2 := lawful_of_addDomain_left (lawful_of_addDomain_left hD)
  have hSl2 := lawful_of_addSigma_left (lawful_of_addSigma_left hS)
  have hArm0 : LawfulBitCodec (Option Bytes) :=
    lawfulBitCodec_option (lawfulBitCodec_list (lawfulBitCodec_bitVec 8))
  have hArm2 : LawfulBitCodec (Option (RecvResult (Plain ℓ))) :=
    lawful_of_singleSigma (CryptoGames.Party.A, [])
      (lawful_of_addDomain_right hDl2) (lawful_of_addSigma_right hSl2)
  have hArm4 : LawfulBitCodec (Option (GhostState Bytes)) :=
    lawful_of_singleSigma CryptoGames.Party.A (lawful_of_addDomain_right hD) (lawful_of_addSigma_right hS)
  rcases q with ((((_ | _) | _) | _) | _)
  · exact hArm0
  · exact hArm0
  · exact hArm2
  · exact hArm2
  · exact hArm4

/-- Native `gameOf (SessG ℓ)` decodes `(OracleRangeCodec.codec (G := SessG ℓ) q).encode
((e2eSessionCodec ℓ Pt).rdec q v)` back to `(e2eSessionCodec ℓ Pt).rdec q v`. -/
theorem smRT_decR {ℓ : ℕ} {Pt : Type} (q : (SessG ℓ).Domain) (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) :
    (gameOf (SessG ℓ)).decR q
      ((OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v)) =
      (e2eSessionCodec ℓ Pt).rdec q v :=
  (@nativeWire_decodeOut_encode ((SessG ℓ).Range q) (OracleRangeCodec.codec (G := SessG ℓ) q)
    (lawful_sessG_range q) (OracleRangeCodec.dflt q) ((e2eSessionCodec ℓ Pt).rdec q v)).1

/-- **Complete table-free `CodecCode` for `e2eSessionCodec ℓ Pt` (`SessG ℓ`)** at `nativeRC`. -/
@[expose] def sessPhaseCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw0 : 0 < w) (FB tD tS : ℕ) : CodecCode (atomicSig ℓ Pt) where
  des
    | .unit, o => unitPhaseDesCode ℓ Pt w hw0 o
    | .bool, o => boolPhaseDesCode ℓ Pt w hw0 o
    | .sum _ _, o => smQTPhaseDesCode ℓ Pt w hw0 o
    | _, _ => []
  ser
    | .unit, o => unitPhaseSerCode ℓ Pt w o
    | .bool, o => boolPhaseSerCode ℓ Pt w o
    | .prod _ _, o => smRTSerCode ℓ Pt w FB o
    | _, _ => []
  desLen
    | .unit => unitPhaseDesLen ℓ Pt w hw0
    | .bool => boolPhaseDesLen ℓ Pt w hw0
    | .sum _ _ => smQTPhaseDesLen ℓ Pt w hw0
    | _ => 0
  serLen
    | .unit => unitPhaseSerLen ℓ Pt w
    | .bool => boolPhaseSerLen ℓ Pt w
    | .prod _ _ => smRTSerLen ℓ Pt w
    | _ => 0
  tD := tD
  tS := tS
  des_length
    | .unit, o => unitPhaseDesCode_length ℓ Pt w hw0 o
    | .bool, o => boolPhaseDesCode_length ℓ Pt w hw0 o
    | .sum _ _, o => smQTPhaseDesCode_length ℓ Pt w hw0 o
    | .base _, _ | .nat, _ | .opt _, _ | .prod _ _, _ | .list _, _ | .tbl _, _ => rfl
  ser_length
    | .unit, o => unitPhaseSerCode_length ℓ Pt w o
    | .bool, o => boolPhaseSerCode_length ℓ Pt w o
    | .prod _ _, o => smRTSerCode_length ℓ Pt w FB o
    | .base _, _ | .nat, _ | .opt _, _ | .sum _ _, _ | .list _, _ | .tbl _, _ => rfl

end SessionPhaseCodecs

end Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
