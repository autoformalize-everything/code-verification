/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Logic.Core
public import ProofLib.Logic.Hoare
public import ProofLib.Logic.ABI
public import ProofLib.Object.StaticTypes
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow

/-!
# Stage-2a `EdwardsBasepointTable::mul + EdwardsPoint::compress` Sequence Spec (`Stage2aEdwardsSeq`)

Proves the pure `AtomSep` `Reaches` transition for the heap-free 4-instruction
`mul_base + compress` sequence appearing twice inside
`PrivateKey::calculate_signature_for_multipart_message::<Coins>`:

```armasm
pc0 + 0x00: bl   <&Scalar as Mul<&EdwardsBasepointTable>>::mul  ; sret = sp + tmpOff
pc0 + 0x04: add  x8, sp, #outOff                                ; sret = sp + outOff
pc0 + 0x08: add  x0, sp, #tmpOff                                ; self = sp + tmpOff
pc0 + 0x0c: bl   EdwardsPoint::compress
```

Eliminates the existentially quantified intermediate 160-byte projective `Ed51Point` at
`sp + tmpOff` internally (demoting it back to `ptsToUninit (sp + tmpOff) 160`), yielding the
canonical 32-byte compressed point `encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)` at
`sp + outOff` using only `EdwardsLoadedCtx pl` (40 atoms, a strict subset of Stage 1's
`Curve25519LoadedCtx pl`) plus the 16-byte instruction slice at `pc0`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage2aEdwardsSeq

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  align4_add4 align4_add8 align4_add_mul4 bupd_frame_l bupd_frame_r bupd_intro bupd_mono codeAt
  codeAt_append evalAddSubImmPure evalPureInstr? pers_dup ptsTo ptsToUninit
  ptsTo_uninit_of_full pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_mono sepExists_elim
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (EdPoint edBasepoint edSmul encodeEd leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes edwardsCompressSpec length_ed51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableInnerSym edwardsCompressSym edwardsScalarMulBasepointTableSpec
  edwardsScalarMulBasepointTableSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsContracts EdwardsLoadedCtx EdwardsPlacement edwards_holds
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow (fe51_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow (fe51_pow2k_atom_ok fe51_pow22501_atom_ok)

private theorem iterFpSq_ed_eq :
    ∀ k x,
      LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow.iterFpSq k x =
        LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs.iterFpSq k x
  | 0, _ => rfl
  | k + 1, _ => iterFpSq_ed_eq k _

private theorem pow2kSpec_ed_eq (dst src : BitVec 64) (dIn : Dfrac)
    (fe : LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base.Fe51) (k : Nat) :
    LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow.fe51Pow2kSpec dst src dIn fe k =
      LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs.fe51Pow2kSpec dst src dIn fe k := by
  unfold LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow.fe51Pow2kSpec
    LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs.fe51Pow2kSpec
  simp only [iterFpSq_ed_eq]

/-! ## 1. Little-Endian Word Decoding & 4-Instruction Sequence Checker -/

/-- Pack 4 bytes in little-endian order into a 32-bit AArch64 instruction word. -/
@[expose] def packLeWord32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b3 ++ b2 ++ b1 ++ b0

/-- Extract the 4-byte little-endian word at byte offset `off` in `bs` (returning `0#32` if OOB). -/
@[expose] def leWord32At (bs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  packLeWord32
    (bs.getD off 0#8)
    (bs.getD (off + 1) 0#8)
    (bs.getD (off + 2) 0#8)
    (bs.getD (off + 3) 0#8)

private theorem leBytes32_packLeWord32 (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (packLeWord32 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  unfold leBytes32 packLeWord32
  have h0 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have h1 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (8 + i < 8) by omega, ↓reduceIte,
      show 8 + i - 8 = i by omega]
  have h2 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega,
      ↓reduceIte, show 16 + i - 8 - 8 = i by omega]
  have h3 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega,
      show ¬ (24 + i - 8 - 8 < 8) by omega, ↓reduceIte, show 24 + i - 8 - 8 - 8 = i by omega]
  simp only [h0, h1, h2, h3]

/-- Computable verifier for the 16-byte AArch64 instruction sequence at `pc0`:
    1. `pc0 + 0`:  `bl mulAddr`
    2. `pc0 + 4`:  `add x8, sp, #outOff`
    3. `pc0 + 8`:  `add x0, sp, #tmpOff`
    4. `pc0 + 12`: `bl compressAddr` -/
@[expose] def checkEdwardsMulCompressSeq16
    (mulAddr compressAddr pc0 : BitVec 64) (tmpOff outOff : Nat)
    (slice : List (BitVec 8)) : Bool :=
  (slice.length == 16) &&
  decide (pc0.toNat % 4 = 0) &&
  decide (tmpOff < 4096) &&
  decide (outOff < 4096) &&
  (Arm64.decode (leWord32At slice 0) == some (.bl (mulAddr - pc0))) &&
  (Arm64.decode (leWord32At slice 4) ==
    some (.addSubImm .W64 .ADD Reg.x8 Reg.sp (BitVec.ofNat 12 outOff) false)) &&
  (Arm64.decode (leWord32At slice 8) ==
    some (.addSubImm .W64 .ADD Reg.x0 Reg.sp (BitVec.ofNat 12 tmpOff) false)) &&
  (Arm64.decode (leWord32At slice 12) == some (.bl (compressAddr - (pc0 + 12#64))))

private theorem slice16_eq_four_leBytes32 {slice : List (BitVec 8)} (hlen : slice.length = 16) :
    slice =
      leBytes32 (leWord32At slice 0) ++
      leBytes32 (leWord32At slice 4) ++
      leBytes32 (leWord32At slice 8) ++
      leBytes32 (leWord32At slice 12) := by
  rcases slice with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
    _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11,
    _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  dsimp only [leWord32At, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rw [leBytes32_packLeWord32, leBytes32_packLeWord32, leBytes32_packLeWord32, leBytes32_packLeWord32]
  rfl

private theorem codeAt_split16 {pc0 : BitVec 64} {slice : List (BitVec 8)} (hlen : slice.length = 16) :
    codeAt pc0 slice =
      (codeAt pc0 (leBytes32 (leWord32At slice 0)) ∗
       codeAt (pc0 + 4#64) (leBytes32 (leWord32At slice 4)) ∗
       codeAt (pc0 + 8#64) (leBytes32 (leWord32At slice 8)) ∗
       codeAt (pc0 + 12#64) (leBytes32 (leWord32At slice 12))) := by
  conv => lhs; rw [slice16_eq_four_leBytes32 hlen]
  simp only [List.append_assoc]
  rw [codeAt_append (by simp)]
  rw [codeAt_append (by simp)]
  rw [codeAt_append (by simp)]
  simp only [AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. Pure Arithmetic & Scalar Helpers -/

private theorem zeroExtend_ofNat12_eq {n : Nat} (hn : n < 4096) :
    (BitVec.ofNat 12 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h12 : n % 2 ^ 12 = n := Nat.mod_eq_of_lt (by omega)
  have h64 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [h12, h64]

private theorem evalPure_add_x8_sp (pc : BitVec 64) {off : Nat} (hoff : off < 4096)
    (rb : MachineRegs) :
    evalPureInstr? pc (.addSubImm .W64 .ADD Reg.x8 Reg.sp (BitVec.ofNat 12 off) false) rb =
      some (pc + 4#64, { rb with x8 := rb.sp + BitVec.ofNat 64 off }) := by
  dsimp only [evalPureInstr?, evalAddSubImmPure]
  rw [zeroExtend_ofNat12_eq hoff]
  rfl

private theorem evalPure_add_x0_sp (pc : BitVec 64) {off : Nat} (hoff : off < 4096)
    (rb : MachineRegs) :
    evalPureInstr? pc (.addSubImm .W64 .ADD Reg.x0 Reg.sp (BitVec.ofNat 12 off) false) rb =
      some (pc + 4#64, { rb with x0 := rb.sp + BitVec.ofNat 64 off }) := by
  dsimp only [evalPureInstr?, evalAddSubImmPure]
  rw [zeroExtend_ofNat12_eq hoff]
  rfl

private theorem calleeSaved_with_x8_right {pre post : MachineRegs} (v : BitVec 64)
    (h : CalleeSavedPreserved pre post) :
    CalleeSavedPreserved pre { post with x8 := v } := by
  cases h; constructor <;> assumption

private theorem calleeSaved_with_x0_right {pre post : MachineRegs} (v : BitVec 64)
    (h : CalleeSavedPreserved pre post) :
    CalleeSavedPreserved pre { post with x0 := v } := by
  cases h; constructor <;> assumption

private theorem natToLeBytes_length (n k : Nat) :
    (VerifiedLibraries.Common.natToLeBytes n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ m _ => simp [VerifiedLibraries.Common.natToLeBytes]

/-- Length of canonical Ed25519 point encoding (`encodeEd P`) is always 32 bytes. -/
theorem encodeEd_length (P : EdPoint) : (encodeEd P).length = 32 :=
  natToLeBytes_length 32 _

private theorem leBytesToNat_cons (b : BitVec 8) (rest : List (BitVec 8)) :
    leBytesToNat (b :: rest) = leBytesToNat rest * 256 + b.toNat := rfl

private theorem leBytesToNat_lt_pow :
    ∀ (bs : List (BitVec 8)), leBytesToNat bs < 256 ^ bs.length
  | [] => by simp [leBytesToNat]
  | b :: rest => by
    have ih := leBytesToNat_lt_pow rest
    have hb : b.toNat < 256 := b.isLt
    rw [leBytesToNat_cons]
    simp only [List.length_cons, Nat.pow_succ]
    omega

private theorem leBytesToNat_append (xs ys : List (BitVec 8)) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + 256 ^ xs.length * leBytesToNat ys := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons b rest ih =>
    rw [List.cons_append, leBytesToNat_cons, leBytesToNat_cons, ih]
    simp only [List.length_cons, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (leBytesToNat ys) 256, ← Nat.mul_assoc,
      Nat.add_right_comm]

/-- Single-byte high-bit check (`byte[31] < 0x80`) suffices for `leBytesToNat sBytes < 2 ^ 255`. -/
theorem leBytesToNat_lt_two_pow_255_of_msb {sBytes : List (BitVec 8)}
    (hlen : sBytes.length = 32)
    (hmsb : (sBytes.getD 31 0#8).toNat < 128) :
    leBytesToNat sBytes < 2 ^ 255 := by
  have hsplit : sBytes = sBytes.take 31 ++ sBytes.drop 31 := (List.take_append_drop 31 sBytes).symm
  have htake_len : (sBytes.take 31).length = 31 := by simp [hlen]
  have hdrop_len : (sBytes.drop 31).length = 1 := by simp [hlen]
  obtain ⟨lastB, hdrop_eq⟩ : ∃ b, sBytes.drop 31 = [b] := by
    cases hd : sBytes.drop 31 with
    | nil => rw [hd] at hdrop_len; cases hdrop_len
    | cons b rest =>
      rw [hd] at hdrop_len
      cases rest with
      | nil => exact ⟨b, rfl⟩
      | cons _ _ => simp at hdrop_len
  have hlast_eq : lastB = sBytes.getD 31 0#8 := by
    have hget : sBytes[31]'(by omega) = lastB := by
      have h1 : (sBytes.drop 31)[0]'(by rw [hdrop_eq]; simp) = sBytes[31]'(by omega) := by
        simp [List.getElem_drop]
      rw [← h1]
      simp [hdrop_eq]
    rw [← hget]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 31 < sBytes.length)]
  have hlo : leBytesToNat (sBytes.take 31) < 256 ^ 31 := by
    have h := leBytesToNat_lt_pow (sBytes.take 31)
    rwa [htake_len] at h
  have hhi : leBytesToNat (sBytes.drop 31) = lastB.toNat := by
    rw [hdrop_eq]
    simp [leBytesToNat]
  rw [hsplit, leBytesToNat_append, htake_len, hhi, hlast_eq]
  have hpow1 : 256 ^ 31 = 2 ^ 248 := by decide
  have hpow2 : 2 ^ 255 = 2 ^ 248 * 128 := by decide
  rw [hpow1, hpow2]
  omega

/-! ## 3. Core 4-Instruction Sequence `Reaches` Theorem -/

/-- Pure `AtomSep` `Reaches` theorem for the 4-instruction heap-free
    `EdwardsBasepointTable::mul + EdwardsPoint::compress` sequence at `pc0 → pc0 + 16#64`:
    requires only `EdwardsLoadedCtx pl` (40 atoms) and `codeAt pc0 slice` (16 bytes), eliminating
    the intermediate 160-byte `Ed51Point` internally and writing the canonical 32-byte encoding
    `encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)` to `rb0.sp + outOff`. -/
theorem reaches_edwards_mul_base_compress_seq
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {pc0 scalarPtr : BitVec 64} {tmpOff outOff cap : Nat}
    {dqScalar : Dfrac} {slice sBytes : List (BitVec 8)} {rb0 : MachineRegs}
    (hpl : EdwardsPlacement pl)
    (hctx_ed : ctx ⊢ EdwardsLoadedCtx pl)
    (hctx_code : ctx ⊢ codeAt pc0 slice)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym)
      pc0 tmpOff outOff slice = true)
    (hsp16 : rb0.sp.toNat % 16 = 0)
    (hcap : 1696 ≤ cap)
    (hx8 : rb0.x8 = rb0.sp + BitVec.ofNat 64 tmpOff)
    (hx0 : rb0.x0 = scalarPtr)
    (hx1 : rb0.x1 = pl.symAddr ed25519BasepointTableInnerSym)
    (hsLen : sBytes.length = 32)
    (hsLt : leBytesToNat sBytes < 2 ^ 255)
    (htmpBnd : (rb0.sp + BitVec.ofNat 64 tmpOff).toNat + 160 ≤ 2 ^ 64)
    (houtBnd : (rb0.sp + BitVec.ofNat 64 outOff).toNat + 32 ≤ 2 ^ 64)
    (hscalarBnd : scalarPtr.toNat + 32 ≤ 2 ^ 64) :
    Reaches onExit pc0
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit (rb0.sp + BitVec.ofNat 64 tmpOff) 160 ∗
        ptsToUninit (rb0.sp + BitVec.ofNat 64 outOff) 32 ∗
        ptsTo scalarPtr dqScalar sBytes)
      (fun pc' => ∃ₛ rb',
        ⌜pc' = pc0 + 16#64 ∧ CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb0.sp cap ∗
        ptsToUninit (rb0.sp + BitVec.ofNat 64 tmpOff) 160 ∗
        ptsTo (rb0.sp + BitVec.ofNat 64 outOff) .full
          (encodeEd (edSmul (leBytesToNat sBytes) edBasepoint)) ∗
        ptsTo scalarPtr dqScalar sBytes) := by
  unfold checkEdwardsMulCompressSeq16 at hseq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hseq
  obtain ⟨⟨⟨⟨⟨⟨⟨hslen, hpc_al⟩, htmpLt⟩, houtLt⟩, hdec0⟩, hdec1⟩, hdec2⟩, hdec3⟩ := hseq
  have hcode_split :
      ctx ⊢ (codeAt pc0 (leBytes32 (leWord32At slice 0)) ∗
             codeAt (pc0 + 4#64) (leBytes32 (leWord32At slice 4)) ∗
             codeAt (pc0 + 8#64) (leBytes32 (leWord32At slice 8)) ∗
             codeAt (pc0 + 12#64) (leBytes32 (leWord32At slice 12))) := by
    rw [← codeAt_split16 hslen]
    exact hctx_code
  have hc0 : ctx ⊢ codeAt pc0 (leBytes32 (leWord32At slice 0)) :=
    Entails.trans hcode_split (sepConj_elim_left _ _)
  have hc1 : ctx ⊢ codeAt (pc0 + 4#64) (leBytes32 (leWord32At slice 4)) :=
    Entails.trans hcode_split (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hc2 : ctx ⊢ codeAt (pc0 + 8#64) (leBytes32 (leWord32At slice 8)) :=
    Entails.trans hcode_split
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hc3 : ctx ⊢ codeAt (pc0 + 12#64) (leBytes32 (leWord32At slice 12)) :=
    Entails.trans hcode_split
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
  let tmpPtr : BitVec 64 := rb0.sp + BitVec.ofNat 64 tmpOff
  let outPtr : BitVec 64 := rb0.sp + BitVec.ofNat 64 outOff
  let tableAddr : BitVec 64 := pl.symAddr ed25519BasepointTableInnerSym
  let targetP : EdPoint := edSmul (leBytesToNat sBytes) edBasepoint
  have htable_eq : tableAddr = pl.atomAddr
      LibsignalBinary.Generated.Crypto.rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id :=
    hpl.sym_bp_table_inner
  have hed : EdwardsContracts pl := edwards_holds hpl
    (fun {onExit} outPtr ptrA ptrB dqA dqB a b =>
      fe51_mul_atom_ok onExit pl outPtr ptrA ptrB dqA dqB a b)
    (fun {onExit} outPtr inPtr dqIn fe k =>
      pow2kSpec_ed_eq outPtr inPtr dqIn fe k ▸ fe51_pow2k_atom_ok onExit pl outPtr inPtr dqIn fe k)
    (fun {onExit} outPtr inPtr dqIn fe =>
      fe51_pow22501_atom_ok onExit pl outPtr inPtr dqIn fe
        hpl.field51.ven_pow22501 hpl.field51.sym_mul hpl.field51.sym_pow2k)
  have hmul_ok :
      AbiCallOk onExit (pl.symAddr edwardsScalarMulBasepointTableSym) ctx
        (edwardsScalarMulBasepointTableSpec tableAddr tmpPtr scalarPtr dqScalar sBytes) .sysv := by
    rw [htable_eq]
    exact hed.scalar_mul_basepoint_table_ok tmpPtr scalarPtr dqScalar sBytes hctx_ed
  -- Step 1: `bl <&Scalar as Mul<&EdwardsBasepointTable>>::mul` at `pc0`
  have hpre1 :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit tmpPtr 160 ∗ ptsToUninit outPtr 32 ∗ ptsTo scalarPtr dqScalar sBytes) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        (edwardsScalarMulBasepointTableSpec tableAddr tmpPtr scalarPtr dqScalar sBytes).pre
          { rb0 with x30 := pc0 + 4#64 } ∗
        ptsToUninit outPtr 32) := by
    dsimp only [edwardsScalarMulBasepointTableSpec]
    have hp :
        ({ rb0 with x30 := pc0 + 4#64 }.x8 = tmpPtr ∧
         { rb0 with x30 := pc0 + 4#64 }.x0 = scalarPtr ∧
         { rb0 with x30 := pc0 + 4#64 }.x1 = tableAddr ∧
         sBytes.length = 32 ∧
         leBytesToNat sBytes < 2 ^ 255 ∧
         tmpPtr.toNat + 160 ≤ 2 ^ 64 ∧
         scalarPtr.toNat + 32 ≤ 2 ^ 64) :=
      ⟨hx8, hx0, hx1, hsLen, hsLt, htmpBnd, hscalarBnd⟩
    have hrearr :
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
          ptsToUninit tmpPtr 160 ∗ ptsToUninit outPtr 32 ∗ ptsTo scalarPtr dqScalar sBytes) =
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
          (ptsToUninit tmpPtr 160 ∗ ptsTo scalarPtr dqScalar sBytes) ∗
          ptsToUninit outPtr 32) := by
      ac_rfl
    rw [hrearr]
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (pure_sepConj_intro_left hp (Entails.refl _)) (Entails.refl _))))
  refine Reaches.mono_pre hpre1 ?_
  refine AbiCallOk.step_bl hc0 hpc_al hdec0 hsp16 hcap hmul_ok fun rb1 hcs01 => ?_
  dsimp only [edwardsScalarMulBasepointTableSpec]
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  -- Open existential `out : Ed51Point` and `⌜Ed51Valid out targetP⌝`
  have hunpack1 :
      (ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
        ((∃ₛ out : Ed51Point, ⌜Ed51Valid out targetP⌝ ∗ ptsTo tmpPtr .full (ed51Bytes out)) ∗
          ptsTo scalarPtr dqScalar sBytes) ∗
        ptsToUninit outPtr 32) ⊢
      (∃ₛ out : Ed51Point, ⌜Ed51Valid out targetP⌝ ∗
        (ctx ∗ regsOwn rb1 ∗
          (StackBelow rb0.sp cap ∗ ptsTo tmpPtr .full (ed51Bytes out) ∗
            ptsToUninit outPtr 32 ∗ ptsTo scalarPtr dqScalar sBytes))) := by
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left,
        AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
        AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun out => ?_
    refine Entails.trans ?_ (sepExists_intro _ out)
    have hperm :
        (ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
          ((⌜Ed51Valid out targetP⌝ ∗ ptsTo tmpPtr .full (ed51Bytes out)) ∗
            ptsTo scalarPtr dqScalar sBytes) ∗
          ptsToUninit outPtr 32) =
        (⌜Ed51Valid out targetP⌝ ∗
          (ctx ∗ regsOwn rb1 ∗
            (StackBelow rb0.sp cap ∗ ptsTo tmpPtr .full (ed51Bytes out) ∗
              ptsToUninit outPtr 32 ∗ ptsTo scalarPtr dqScalar sBytes))) := by
      ac_rfl
    exact Entails.of_eq hperm
  refine Reaches.mono_pre hunpack1 ?_
  refine Reaches.exists_left fun out => ?_
  refine Reaches.pure_left fun hvalid => ?_
  -- Step 2: `add x8, sp, #outOff` at `pc0 + 4#64`
  have hpc4_al : (pc0 + 4#64).toNat % 4 = 0 := align4_add4 hpc_al
  refine Reaches.step_pure_in_ctx hc1 hpc4_al hdec1 (evalPure_add_x8_sp (pc0 + 4#64) houtLt rb1) ?_
  let rb2 : MachineRegs := { rb1 with x8 := rb1.sp + BitVec.ofNat 64 outOff }
  have hpc8_eq : (pc0 + 4#64) + 4#64 = pc0 + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc8_eq]
  -- Step 3: `add x0, sp, #tmpOff` at `pc0 + 8#64`
  have hpc8_al : (pc0 + 8#64).toNat % 4 = 0 := align4_add8 hpc_al
  refine Reaches.step_pure_in_ctx hc2 hpc8_al hdec2 (evalPure_add_x0_sp (pc0 + 8#64) htmpLt rb2) ?_
  let rb3 : MachineRegs := { rb2 with x0 := rb2.sp + BitVec.ofNat 64 tmpOff }
  have hpc12_eq : (pc0 + 8#64) + 4#64 = pc0 + 12#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc12_eq]
  -- Step 4: `bl EdwardsPoint::compress` at `pc0 + 12#64`
  have hpc12_al : (pc0 + 12#64).toNat % 4 = 0 := align4_add_mul4 hpc_al 3
  have hsp3_eq : rb3.sp = rb0.sp := hsp1
  have hsp3_16 : rb3.sp.toNat % 16 = 0 := by rw [hsp3_eq]; exact hsp16
  have hcap_comp : (edwardsCompressSpec outPtr tmpPtr .full out targetP).stackNeed ≤ cap := by
    dsimp only [edwardsCompressSpec]; omega
  have hcomp_ok :
      AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
        (edwardsCompressSpec outPtr tmpPtr .full out targetP) .sysv :=
    hed.compress_ok outPtr tmpPtr .full out targetP hctx_ed
  have hpre4 :
      (ctx ∗ regsOwn rb3 ∗
        (StackBelow rb0.sp cap ∗ ptsTo tmpPtr .full (ed51Bytes out) ∗
          ptsToUninit outPtr 32 ∗ ptsTo scalarPtr dqScalar sBytes)) ⊢
      (ctx ∗ regsOwn rb3 ∗ StackBelow rb3.sp cap ∗
        (edwardsCompressSpec outPtr tmpPtr .full out targetP).pre { rb3 with x30 := (pc0 + 12#64) + 4#64 } ∗
        ptsTo scalarPtr dqScalar sBytes) := by
    dsimp only [edwardsCompressSpec]
    rw [hsp3_eq]
    have hp4 :
        ({ rb3 with x30 := (pc0 + 12#64) + 4#64 }.x8 = outPtr ∧
         { rb3 with x30 := (pc0 + 12#64) + 4#64 }.x0 = tmpPtr ∧
         Ed51Valid out targetP ∧
         outPtr.toNat + 32 ≤ 2 ^ 64 ∧
         tmpPtr.toNat + 160 ≤ 2 ^ 64) :=
      ⟨by change rb1.sp + BitVec.ofNat 64 outOff = outPtr; rw [hsp1],
       by change rb1.sp + BitVec.ofNat 64 tmpOff = tmpPtr; rw [hsp1],
       hvalid, houtBnd, htmpBnd⟩
    have hrearr4 :
        (ctx ∗ regsOwn rb3 ∗
          (StackBelow rb0.sp cap ∗ ptsTo tmpPtr .full (ed51Bytes out) ∗
            ptsToUninit outPtr 32 ∗ ptsTo scalarPtr dqScalar sBytes)) =
        (ctx ∗ regsOwn rb3 ∗ StackBelow rb0.sp cap ∗
          (ptsToUninit outPtr 32 ∗ ptsTo tmpPtr .full (ed51Bytes out)) ∗
          ptsTo scalarPtr dqScalar sBytes) := by
      ac_rfl
    rw [hrearr4]
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (pure_sepConj_intro_left hp4 (Entails.refl _)) (Entails.refl _))))
  refine Reaches.mono_pre hpre4 ?_
  refine AbiCallOk.step_bl hc3 hpc12_al hdec3 hsp3_16 hcap_comp hcomp_ok fun rb4 hcs34 => ?_
  dsimp only [edwardsCompressSpec]
  have hpc16_eq : (pc0 + 12#64) + 4#64 = pc0 + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hcs03 : CalleeSavedPreserved rb0 rb3 :=
    calleeSaved_with_x0_right _ (calleeSaved_with_x8_right _ hcs01)
  have hcs04 : CalleeSavedPreserved rb0 rb4 := hcs03.trans hcs34
  rw [hsp3_eq, hpc16_eq]
  -- Demote `ptsTo tmpPtr .full (ed51Bytes out)` to `|==> ptsToUninit tmpPtr 160` and finish!
  have hdemote :
      (ctx ∗ regsOwn rb4 ∗ StackBelow rb0.sp cap ∗
        (ptsTo outPtr .full (encodeEd targetP) ∗ ptsTo tmpPtr .full (ed51Bytes out)) ∗
        ptsTo scalarPtr dqScalar sBytes) ⊢
      |==> (∃ₛ rb',
        ⌜pc0 + 16#64 = pc0 + 16#64 ∧ CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗
        StackBelow rb0.sp cap ∗
        ptsToUninit tmpPtr 160 ∗
        ptsTo outPtr .full (encodeEd targetP) ∗
        ptsTo scalarPtr dqScalar sBytes) := by
    have hdrop_ctx :
        (ctx ∗ regsOwn rb4 ∗ StackBelow rb0.sp cap ∗
          (ptsTo outPtr .full (encodeEd targetP) ∗ ptsTo tmpPtr .full (ed51Bytes out)) ∗
          ptsTo scalarPtr dqScalar sBytes) ⊢
        (ptsTo tmpPtr .full (ed51Bytes out) ∗
          (regsOwn rb4 ∗ StackBelow rb0.sp cap ∗
            ptsTo outPtr .full (encodeEd targetP) ∗
            ptsTo scalarPtr dqScalar sBytes)) := by
      refine Entails.trans (sepConj_elim_right _ _) ?_
      have hperm :
          (regsOwn rb4 ∗ StackBelow rb0.sp cap ∗
            (ptsTo outPtr .full (encodeEd targetP) ∗ ptsTo tmpPtr .full (ed51Bytes out)) ∗
            ptsTo scalarPtr dqScalar sBytes) =
          (ptsTo tmpPtr .full (ed51Bytes out) ∗
            (regsOwn rb4 ∗ StackBelow rb0.sp cap ∗
              ptsTo outPtr .full (encodeEd targetP) ∗
              ptsTo scalarPtr dqScalar sBytes)) := by
        ac_rfl
      exact Entails.of_eq hperm
    have htmp_uninit : ptsTo tmpPtr .full (ed51Bytes out) ⊢ |==> ptsToUninit tmpPtr 160 := by
      have h := ptsTo_uninit_of_full tmpPtr (ed51Bytes out)
      rwa [length_ed51Bytes] at h
    refine Entails.trans hdrop_ctx ?_
    refine Entails.trans (sepConj_mono htmp_uninit (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    refine Entails.trans ?_ (sepExists_intro _ rb4)
    refine pure_sepConj_intro_left ⟨rfl, hcs04⟩ ?_
    have hperm2 :
        (ptsToUninit tmpPtr 160 ∗
          (regsOwn rb4 ∗ StackBelow rb0.sp cap ∗
            ptsTo outPtr .full (encodeEd targetP) ∗
            ptsTo scalarPtr dqScalar sBytes)) =
        (regsOwn rb4 ∗ StackBelow rb0.sp cap ∗
          ptsToUninit tmpPtr 160 ∗
          ptsTo outPtr .full (encodeEd targetP) ∗
          ptsTo scalarPtr dqScalar sBytes) := by
      ac_rfl
    exact Entails.of_eq hperm2
  exact Reaches.bupd_left hdemote (Reaches.refl_post onExit (pc0 + 16#64)
    (fun pc' => ∃ₛ rb',
      ⌜pc' = pc0 + 16#64 ∧ CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp cap ∗
      ptsToUninit tmpPtr 160 ∗
      ptsTo outPtr .full (encodeEd targetP) ∗
      ptsTo scalarPtr dqScalar sBytes))

end Symbolic.BugInjection.Proofs.CliExec.Stage2aEdwardsSeq

end
