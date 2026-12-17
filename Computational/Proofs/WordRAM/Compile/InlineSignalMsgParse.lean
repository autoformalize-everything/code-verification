/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Macro-free `.signalMsgParse` & `.isValidSignalWire` entries (`InlineSignalMsgParse`, lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  B U8 U32 PK signalHdrT signalParsedT)
open _root_.CryptoGames.LibsignalSession (SignalMessage)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp Repr)
open Compose (FinPost)
open ExprCompile (Gen codeUn)
open CodeSizeCompile (SmallF SmallP smallP_append wideSum_of_smallP FinW genW_un)
open CodeSizeDepth (genW_mono_L)
open MacroWord.Nav (fits_mono)
open MacroWord.Ser (sEnc)
open MacroExt (opReq)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Touched.Basic (GenOKT InlineOp.OKT InlineTbl.OKT)
open Templates.BitCopy (u2)
open Templates.SpqrAssemble (DetTB detTAt_intro csym_reg_keep detTAt_csym_end sTB sTBe)
open Templates.SignalMsgParse (tryFrom_subslice_bounds smParseBlock smParseBlock_length
  sp_smParseBlock smParseBlock_detTB)
open Templates.SignalMsgOut (rAcc smOutBound smOutVal smOut sp_smOut smOut_none_detTB smOut_some_detTB)
open CompileRegimeInline (unaryDetTB_both)

@[expose] def isValidSignalWireStore (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u2 dst, .bin .add u2 regFp u2, .store u2 rAcc]
@[expose] def isValidSignalWireFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  smParseBlock w dst oF ++ isValidSignalWireStore dst
@[expose] def signalMsgParseFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  smParseBlock w dst oF ++ smOut w dst (oF + 543)

@[simp] private theorem isValidSignalWireFin_length (w dst oF : Nat) :
    (isValidSignalWireFin w dst oF).length = 546 := by simp [isValidSignalWireFin, isValidSignalWireStore]
@[simp] private theorem signalMsgParseFin_length (w dst oF : Nat) :
    (signalMsgParseFin w dst oF).length = 922 := by simp [signalMsgParseFin]

@[expose] def isValidSignalWireX (body : List (BitVec 8)) : Nat := 43 * body.length + 1000
@[expose] def signalMsgParseX (body : List (BitVec 8)) : Nat :=
  match SignalMessage.tryFrom protoSignalCodec body with
  | .ok m => 43 * body.length + smOutBound m.ciphertext.length m.pqRatchet.length
      (if m.addresses.isSome then 1 else 0) (match m.addresses with | some a => a.length | none => 0) + 1000
  | .error _ => 43 * body.length + 1000

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private abbrev SmPre (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w hb dst room xB : Nat)
    (body : List (BitVec 8)) (c : RAMCfg numRegs) : Prop :=
  (c.data.regs regFp + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
    Fits w (c.data.regs regHp + xB)) ∧
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp) c.data.mem
    (.base (.bytes 32)) body (c.data.mem (c.data.regs regFp + (dst + 1)))

private theorem isValidSignalWireFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (hb dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (isValidSignalWireFin w dst oF)) :
    DetTB (spec := spec) w M p oF 546 (SmPre ℓ Pt w hb dst room (isValidSignalWireX body) body)
      (fun c c' => c'.queries = c.queries ∧
        FinPost (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) .bool hb dst
          (isValidSignalWireX body) ((atomicPureOps ℓ Pt).eval .isValidSignalWire body) c c')
      (isValidSignalWireX body) (fun c => c.data.regs regHp + isValidSignalWireX body) := by
  have hbS : BlockAt p (oF + 543) (isValidSignalWireStore dst) := by simpa only [smParseBlock_length] using hblk.right
  refine detTAt_intro fun c ⟨⟨hdr, _, hbh, hfit⟩, _, _, hBlob⟩ => ?_
  set q0 := c.queries; set fp := c.data.regs regFp; set hp := c.data.regs regHp
  set m0 := c.data.mem; set x := m0 (fp + (dst + 1)); let Bnd := hp + isValidSignalWireX body
  refine sTB (smParseBlock_detTB (fp := fp) (q0 := q0) (B := Bnd) dst oF hblk.left hw (by omega)
      hBlob (fits_mono hfit (by unfold isValidSignalWireX; omega))
      (by dsimp only [Bnd]; unfold isValidSignalWireX; omega))
    ⟨rfl, rfl, rfl, by show m0 (fp + dst + 1) = x; rw [Nat.add_assoc], fun _ _ => rfl⟩
    (fun c1 ⟨hq1, hfp1, hhp1, _, _, hlow1, hpost⟩ => ?_) rfl (by omega) (by unfold isValidSignalWireX; omega)
  refine detTAt_csym_end hbS (by csym_run_d isValidSignalWireStore)
    (by csym_safe [hfp1]) (by csym_touch [hfp1]) (fun c2 hq2 hr2 hm2 => ?_)
    rfl (by omega) (by unfold isValidSignalWireX; omega)
  csym_eval [hfp1] at hm2
  have hhp2 : c2.data.regs regHp = hp := (csym_reg_keep hr2 regHp).trans hhp1
  refine ⟨hq2.trans hq1, (csym_reg_keep hr2 regFp).trans hfp1, by rw [hhp2], by rw [hhp2]; omega,
    fun a ha hne => by rw [hm2, Function.update_of_ne hne]; exact hlow1 a ha, ?_⟩
  show c2.data.mem (fp + dst) = if (SignalMessage.tryFrom protoSignalCodec body).isOk then 1 else 0
  rw [hm2, Function.update_self]
  rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m <;> rw [htry] at hpost
  · exact hpost
  · exact hpost.2.1

private theorem signalMsgParseFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (body : List (BitVec 8)) (hb dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (signalMsgParseFin w dst oF)) :
    DetTB (spec := spec) w M p oF 922 (SmPre ℓ Pt w hb dst room (signalMsgParseX body) body)
      (fun c c' => c'.queries = c.queries ∧
        FinPost (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.opt signalParsedT) hb dst
          (signalMsgParseX body) ((atomicPureOps ℓ Pt).eval .signalMsgParse body) c c')
      (signalMsgParseX body) (fun c => c.data.regs regHp + signalMsgParseX body) := by
  have hbOut : BlockAt p (oF + 543) (smOut w dst (oF + 543)) := by simpa only [smParseBlock_length] using hblk.right
  refine detTAt_intro fun c ⟨⟨hdr, _, hbh, hfit⟩, _, _, hBlob⟩ => ?_
  set q0 := c.queries; set fp := c.data.regs regFp; set hp := c.data.regs regHp
  set m0 := c.data.mem; set x := m0 (fp + (dst + 1)); let Bnd := hp + signalMsgParseX body
  have hXge : 43 * body.length + 1000 ≤ signalMsgParseX body := by
    unfold signalMsgParseX; cases SignalMessage.tryFrom protoSignalCodec body <;> dsimp only <;> omega
  have hfBody : Fits w (9 * body.length + 1) := fits_mono hfit (by omega)
  refine sTB (smParseBlock_detTB (fp := fp) (q0 := q0) (B := Bnd) dst oF hblk.left hw (by omega)
      hBlob (fits_mono hfit (by omega)) (by dsimp only [Bnd]; omega))
    ⟨rfl, rfl, rfl, by show m0 (fp + dst + 1) = x; rw [Nat.add_assoc], fun _ _ => rfl⟩
    (fun c1 ⟨hq1, hfp1, hhp1, _, _, hlow1, hpost⟩ => ?_) rfl (by omega) (by omega)
  rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m <;> rw [htry] at hpost
  · have heval_err : (atomicPureOps ℓ Pt).eval .signalMsgParse body = none := by
      change (match SignalMessage.tryFrom protoSignalCodec body with | .ok _ => _ | .error _ => none) = none
      rw [htry]
    exact sTBe (smOut_none_detTB ℓ Pt dst (oF + 543) hb fp hp q0 Bnd m0 (by omega) hbOut (by omega)
        (fits_mono hfit (by omega)) (by dsimp only [Bnd]; omega))
      ⟨hq1, hfp1, hhp1, hpost, hlow1⟩
      (fun _ ⟨hq', hfp', hhp', hmem', hR⟩ => by
        rw [heval_err]; exact ⟨hq', hfp', by rw [hhp'], by rw [hhp']; omega, hmem', hR⟩) rfl rfl (by omega)
  · obtain ⟨_, hrA, h101, _, h103, h105, _, ⟨rkPos, _, h109, _, _, _, hrk, _, hm_pk⟩, _,
      ⟨ctPos, ctLen, h118, h119, _, hct, hm_ct⟩, ⟨pqPos, pqLen, h121, h122, _, hpq, hm_pq⟩,
      ⟨addrOk, addrPos, addrLen, h123, h124, h125, had_ok, _, had_le, hm_ad⟩, h126⟩ := hpost
    have haddrOk : addrOk = 0 ∨ addrOk = 1 := by omega
    have hbnd_eq : smOutBound m.ciphertext.length m.pqRatchet.length
        (if m.addresses.isSome then 1 else 0) (match m.addresses with | some a => a.length | none => 0) =
        smOutBound ctLen pqLen addrOk addrLen := by
      rw [show m.ciphertext.length = ctLen by rw [hm_ct, List.length_take, List.length_drop]; omega,
        show m.pqRatchet.length = pqLen by rw [hm_pq, List.length_take, List.length_drop]; omega, hm_ad]
      rcases haddrOk with rfl | rfl
      · simp [smOutBound]
      · simp only [↓reduceIte, Option.isSome_some, List.length_take, List.length_drop, smOutBound]; omega
    have heval_eq : (atomicPureOps ℓ Pt).eval .signalMsgParse body =
        some (smOutVal ℓ Pt body m.messageVersion m.counter m.previousCounter rkPos hrk ctPos ctLen
          pqPos pqLen addrOk addrPos addrLen) := by
      change AtomicPureOp.eval ℓ Pt .signalMsgParse body = _; simp only [AtomicPureOp.eval, htry, smOutVal]
      have hpk_eq : m.senderRatchetKey = ⟨⟨(body.drop (rkPos + 1)).take 32,
          by rw [List.length_take, List.length_drop]; omega⟩⟩ := by rw [hm_pk]
      rw [hpk_eq, hm_ct, hm_pq, hm_ad]
    have hle_X : smOutBound ctLen pqLen addrOk addrLen ≤ signalMsgParseX body := by
      simp only [signalMsgParseX, htry, hbnd_eq]; omega
    exact sTBe (smOut_some_detTB ℓ Pt body m.messageVersion m.counter m.previousCounter rkPos ctPos
        ctLen pqPos pqLen addrOk addrPos addrLen hrk hct hpq haddrOk (fun _ => had_le) dst
        (oF + 543) hb fp hp x q0 Bnd m0 hw hbOut (by omega) hbh hBlob hfBody
        (fits_mono hfit (by omega)) (by dsimp only [Bnd]; omega))
      ⟨hq1, hfp1, hhp1, hrA, hlow1, h101, h103, h105, h109, h118, h119, h121, h122, h123, h124, h125, h126⟩
      (fun _ ⟨hq', hfp', hhp1', hhp2', hmem', hR⟩ => by
        rw [heval_eq]; exact ⟨hq', hfp', hhp1', le_trans hhp2' (by omega), hmem', hR⟩)
      rfl rfl (by simp only [signalMsgParseX, htry, hbnd_eq]; omega)

end Det

section Table

variable (ℓ : Nat) (Pt : Type)
local notation "sE" => @sEnc (atomicSig ℓ Pt) _
local notation "AOp" => atomicPureOps ℓ Pt

@[expose] def codeIsValidSignalWire (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => isValidSignalWireFin w dst oF)
@[expose] def codeSignalMsgParse (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => signalMsgParseFin w dst oF)
@[expose] def isValidSignalWireOp (w : Nat) : InlineOp AOp .isValidSignalWire where
  code := codeIsValidSignalWire w; len := (· + 546); req := opReq; x := isValidSignalWireX
@[expose] def signalMsgParseOp (w : Nat) : InlineOp AOp .signalMsgParse where
  code := codeSignalMsgParse w; len := (· + 922); req := opReq; x := signalMsgParseX

private theorem isValid_both [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (isValidSignalWireOp ℓ Pt w).OK w sE B ∧ InlineOp.OKT w sE B (isValidSignalWireOp ℓ Pt w) :=
  unaryDetTB_both (isValidSignalWireFin w) 546 (isValidSignalWireFin_length w) isValidSignalWireX
    fun _ dst room oF hb body hrm hblk => isValidSignalWireFin_detTB ℓ Pt body hb dst room oF hrm hw hblk

private theorem parse_both [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (signalMsgParseOp ℓ Pt w).OK w sE B ∧ InlineOp.OKT w sE B (signalMsgParseOp ℓ Pt w) :=
  unaryDetTB_both (signalMsgParseFin w) 922 (signalMsgParseFin_length w) signalMsgParseX
    fun _ dst room oF hb body hrm hblk => signalMsgParseFin_detTB ℓ Pt body hb dst room oF hrm hw hblk

theorem gen_isValidSignalWire_OKT [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w) (a : Expr AOp Γ ((AOp).dom .isValidSignalWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOKT w M sE B ga la ra Xa a) :
    GenOKT w M sE B (codeIsValidSignalWire w ga la) (la + 546) (opReq ra)
      (fun ρ => Xa ρ + isValidSignalWireX (a.eval ρ)) (Expr.op (O := AOp) .isValidSignalWire a) :=
  (isValid_both ℓ Pt w B hw).2 M a ga la ra Xa hA

theorem gen_signalMsgParse_OKT [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w) (a : Expr AOp Γ ((AOp).dom .signalMsgParse))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOKT w M sE B ga la ra Xa a) :
    GenOKT w M sE B (codeSignalMsgParse w ga la) (la + 922) (opReq ra)
      (fun ρ => Xa ρ + signalMsgParseX (a.eval ρ)) (Expr.op (O := AOp) .signalMsgParse a) :=
  (parse_both ℓ Pt w B hw).2 M a ga la ra Xa hA

theorem isValidSignalWireOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w sE B (isValidSignalWireOp ℓ Pt w) := (isValid_both ℓ Pt w B hw).2
theorem signalMsgParseOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w sE B (signalMsgParseOp ℓ Pt w) := (parse_both ℓ Pt w B hw).2

@[expose] def atomicSignalMsgParseTbl (w : Nat) : InlineTbl AOp
  | .signalMsgParse => some (signalMsgParseOp ℓ Pt w)
  | .isValidSignalWire => some (isValidSignalWireOp ℓ Pt w)
  | _ => none

theorem atomicSignalMsgParseTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicSignalMsgParseTbl ℓ Pt w).OK w sE B := fun o _ h => by
  cases o with
  | signalMsgParse => cases h; exact (parse_both ℓ Pt w B hw).1
  | isValidSignalWire => cases h; exact (isValid_both ℓ Pt w B hw).1
  | _ => cases h

theorem atomicSignalMsgParseTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w sE B (atomicSignalMsgParseTbl ℓ Pt w) := fun o _ h => by
  cases o with
  | signalMsgParse => cases h; exact (parse_both ℓ Pt w B hw).2
  | isValidSignalWire => cases h; exact (isValid_both ℓ Pt w B hw).2
  | _ => cases h

theorem atomicSignalMsgParseTbl_covers_signalMsgParse (w : Nat) :
    (atomicSignalMsgParseTbl ℓ Pt w).Covers .signalMsgParse := Option.some_ne_none _
theorem atomicSignalMsgParseTbl_covers_isValidSignalWire (w : Nat) :
    (atomicSignalMsgParseTbl ℓ Pt w).Covers .isValidSignalWire := Option.some_ne_none _

set_option linter.unusedSimpArgs false in
private theorem signalMsgParseX_le_ioW (body : List (BitVec 8))
    (s : (o : AtomicPureOp) → ((AOp).dom o).denote → Nat)
    (hs : (AOp).ioW .signalMsgParse body ≤ s .signalMsgParse body) :
    signalMsgParseX body ≤ 1377 * (AOp).cost .signalMsgParse + 1377 * s .signalMsgParse body := by
  rw [show (AOp).cost .signalMsgParse = ℓ / 32 + 18 from rfl]
  rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m
  · have hio : body.length / 32 + 1 ≤ (AOp).ioW .signalMsgParse body := by
      unfold Ops.ioW; simp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, htry, Ty.io, atomicSig, AtomicSort.io]; omega
    simp only [signalMsgParseX, htry]; omega
  · obtain ⟨hct_le, hpq_le, had_le⟩ := tryFrom_subslice_bounds htry
    have hct_tk : (m.ciphertext.take body.length).length = m.ciphertext.length := by rw [List.length_take]; omega
    have hpq_tk : (m.pqRatchet.take body.length).length = m.pqRatchet.length := by rw [List.length_take]; omega
    rcases had : m.addresses with _ | a
    · have hio : (body.length / 32 + 1) + (m.ciphertext.length / 32 + 1) + (m.pqRatchet.length / 32 + 1) ≤
          (AOp).ioW .signalMsgParse body := by
        unfold Ops.ioW; simp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, htry, had,
          Option.map_none, B, signalParsedT, signalHdrT, U8, PK, U32, Ty.io, atomicSig, AtomicSort.io, hct_tk, hpq_tk]; omega
      simp only [signalMsgParseX, smOutBound, htry, had, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]; omega
    · have ha_le := had_le a had; have ha_tk : (a.take body.length).length = a.length := by rw [List.length_take]; omega
      have hio : (body.length / 32 + 1) + (m.ciphertext.length / 32 + 1) + (m.pqRatchet.length / 32 + 1) +
          (a.length / 32 + 1) ≤ (AOp).ioW .signalMsgParse body := by
        unfold Ops.ioW; simp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, htry, had,
          Option.map_some, B, signalParsedT, signalHdrT, U8, PK, U32, Ty.io, atomicSig, AtomicSort.io, hct_tk, hpq_tk, ha_tk]; omega
      simp only [signalMsgParseX, smOutBound, htry, had, Option.isSome_some, ↓reduceIte]; omega

theorem atomicSignalMsgParseTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((AOp).dom o).denote → Nat)
    (hs_parse : ∀ v, (AOp).ioW .signalMsgParse v ≤ s .signalMsgParse v)
    (hs_valid : ∀ v, (AOp).ioW .isValidSignalWire v ≤ s .isValidSignalWire v) :
    TblBnd (atomicSignalMsgParseTbl ℓ Pt w) (fun o v => 1377 * (AOp).cost o + 1377 * s o v) 7 922 N (fun _ => 0) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | signalMsgParse =>
      cases h; exact ⟨fun v => signalMsgParseX_le_ioW ℓ Pt v s (hs_parse v),
        fun _ => by show max 2 (_ + 1) ≤ _ + 7; omega, fun _ => le_rfl,
        fun _ _ _ _ hA => genW_mono_L (genW_un hA (fun _ dst oF hd ho =>
          ⟨signalMsgParseFin_length .., Nat.le_of_eq (wideSum_of_smallP (by omega) (smallP_append.mpr
            ⟨sp_smParseBlock (by omega) hwN (by omega) (by omega), sp_smOut (by omega) hwN (by omega) (by omega)⟩))⟩) le_rfl) (by omega)⟩
    | isValidSignalWire =>
      cases h; exact ⟨fun v => by
          have hio : v.length / 32 + 1 ≤ (AOp).ioW .isValidSignalWire v := by unfold Ops.ioW; simp only [Ty.io, AtomicSort.io]; omega
          have := hs_valid v; show isValidSignalWireX v ≤ 1377 * (ℓ / 32 + 18) + 1377 * s _ v
          unfold isValidSignalWireX; omega,
        fun _ => by show max 2 (_ + 1) ≤ _ + 7; omega, fun _ => by show _ + 546 ≤ _ + 922; omega,
        fun _ _ _ _ hA => genW_mono_L (genW_un hA (fun _ dst oF hd ho =>
          ⟨isValidSignalWireFin_length .., Nat.le_of_eq (wideSum_of_smallP (by omega) (smallP_append.mpr
            ⟨sp_smParseBlock (by omega) hwN (by omega) (by omega),
             by simp only [isValidSignalWireStore, SmallP, SmallF, and_true]; omega⟩))⟩) le_rfl) (by omega)⟩
    | _ => cases h

end Table
end Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
