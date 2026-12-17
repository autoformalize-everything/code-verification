/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import GeneratedLean.VDec.MontToEdwardsDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import ProofLib.VDec.V2

/-!
# Verification of `MontgomeryPoint::to_edwards` (`MontgomeryToEdwards`)

Proves the `0-sorry` `AbiCallOk` contract `montgomery_to_edwards_atom_ok` for
`curve25519_dalek::montgomery::MontgomeryPoint::to_edwards` in `LibsignalBinary`
via `ProofLib.VDec.V2` (`GeneratedLean.VDec.MontToEdwardsDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails emp
  ptsTo ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv
  EdPoint recoverXEven decodeEdDalek natToLeBytes
)
open GeneratedLean.VDec.MontToEdwardsDecomp (
  montToEdwardsMachCFG montToEdwardsHints montToEdwardsIR montToEdwards_decompiled
  montToEdwards_ir_0 montToEdwards_ir_1 montToEdwards_ir_2 montToEdwards_ir_3
  montToEdwards_ir_4 montToEdwards_ir_5 montToEdwards_ir_6 montToEdwards_ir_7
  montToEdwards_ir_8 montToEdwards_ir_9 montToEdwards_ir_10 montToEdwards_ir_11
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (fpMul_lt)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt decodeDalekWith decodeEdDalek_eq_with decodeDalekWith_natToLeBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 fe51Bytes fe51ToFp fe51ToFp_lt Fe51Tight
  fe51One fe51One_tight fe51ToFp_one fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51ToFp_fe51Add
  fe51Sub fe51Sub_props fe51Quot fe51CanonFromWeak fe51CanonLimbs
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  fe51FromBytes fe51FromBytes_tight fe51ToFp_fe51FromBytes
  fe51MulSym fe51Pow2kSym fe51ToBytesSym subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  ab_slot_bnd fe51Bytes_eq_u64x5 fe51_split_off fe51_join_off fe51_reclaim bupd_ptsTo_uninit
  atomVeneersLoaded_of_offsets sret1_readArgs sret2_readArgs
  wpOps_call_fe51Mul wpOps_call_fe51Pow2k wpOps_call_fe51Pow22501
  wpOps_call_fe51ToBytes wpOps_call_subtleCtEq32
  uninit32_split_q4 uninit8_split_bytes_off ptsTo_join8_off ptsTo_join_q4
  lit_mask51 zext64_19 zext64_trunc32_19 bv8_eq_of_bits
  trunc8_trunc32 trunc8_zext64 trunc32_zext64
  vdec64_byte6 vdec64_byte12 vdec64_byte19 vdec64_byte25 vdec64_byte31
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 hwByte0_mask51 hwByte_shift_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (optEd51PtsTo decompressSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  decodeU255 montToEdwardsPure iterFpSq fpInv_of_pow22501
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
  fe51MinusOne fe51MinusOne_tight fe51ToFp_minusOne roData_fe51MinusOne
  edwardsDecompressSym montgomeryToEdwardsCallOffsets montgomeryToEdwardsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep (
  fe51_u128_split_off fe51_u128_join_off fe51_u128_reclaim_off fe51_u64_reclaim_off
)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
)

attribute [local irreducible] recoverXEven fpInv fpPow

/-! ## 1. Pure Birational & Sign-Bit Codec Helpers -/

private theorem fe51CanonFromWeak_of_eq_fromBytes {uFe : Fe51} {bs : List (BitVec 8)}
    (h : uFe = fe51FromBytes bs) : fe51CanonFromWeak uFe = fe51CanonLimbs uFe := by
  have hshr : ∀ x : BitVec 64, (x &&& mask51) >>> 51 = 0#64 := fun x => by dsimp only [mask51]; bv_bits
  have hand : ∀ x : BitVec 64, (x &&& mask51) &&& mask51 = x &&& mask51 := fun x => by
    rw [BitVec.and_assoc, BitVec.and_self]
  rw [h]; unfold fe51CanonLimbs fe51FromBytes fe51WeakReduce
  simp only [hshr, BitVec.zero_mul, BitVec.add_zero, hand]

private theorem p25519_lt_two_pow_255 : p25519 < 2 ^ 255 := by unfold p25519; decide
private theorem p25519_sub_one_lt : p25519 - 1 < p25519 := by unfold p25519; omega
private theorem length_natToLeBytes_32 (n : Nat) : (natToLeBytes 32 n).length = 32 := by
  unfold natToLeBytes; rw [List.length_map, List.length_range]
private theorem length_packSigned (n : Nat) (b : BitVec 8) :
    ((natToLeBytes 32 n).take 31 ++ [b]).length = 32 := by
  rw [List.length_append, List.length_take, length_natToLeBytes_32]; rfl

private theorem bv8_shl7_eq (sign : BitVec 8) :
    (sign <<< 7) = BitVec.ofNat 8 ((sign.toNat % 2) * 128) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega

private theorem bv8_or_sign_eq : ∀ x : Fin 128, ∀ s : Fin 2,
    (BitVec.ofNat 8 x.val ||| BitVec.ofNat 8 (s.val * 128)) =
      BitVec.ofNat 8 (x.val + s.val * 128) := by decide

private theorem packSignedBytes_eq_natToLeBytes {y : Nat} (hy : y < 2 ^ 255) (sign : BitVec 8) :
    (natToLeBytes 32 y).take 31 ++ [((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7)] =
      natToLeBytes 32 (y + (sign.toNat % 2) * 2 ^ 255) := by
  have hsplit (n : Nat) : natToLeBytes 32 n =
      (List.range 31).map (fun i => BitVec.ofNat 8 ((n / 256 ^ i) % 256)) ++
      [BitVec.ofNat 8 ((n / 256 ^ 31) % 256)] := by
    unfold natToLeBytes
    rw [show (32 : Nat) = 31 + 1 from rfl, List.range_succ, List.map_append, List.map_singleton]
  rw [hsplit y, hsplit (y + (sign.toNat % 2) * 2 ^ 255)]
  have hlen : ((List.range 31).map (fun i => BitVec.ofNat 8 ((y / 256 ^ i) % 256))).length = 31 := by simp
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  · apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    have hpow : 2 ^ 255 = (2 ^ (255 - 8 * (i + 1)) * 256) * 256 ^ i := by
      rw [show 256 ^ i = 2 ^ (8 * i) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul],
          show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc _ _ (256 ^ i),
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  · congr 1
    have h255 : 2 ^ 255 = 128 * 256 ^ 31 := by decide
    have hy_div : y / 256 ^ 31 < 128 := by omega
    have hs_lt : sign.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    have htop : ((y + (sign.toNat % 2) * 2 ^ 255) / 256 ^ 31) % 256 =
        y / 256 ^ 31 + (sign.toNat % 2) * 128 := by rw [h255]; omega
    rw [show (y / 256 ^ 31) % 256 = y / 256 ^ 31 by omega, htop, bv8_shl7_eq sign]
    exact bv8_or_sign_eq ⟨y / 256 ^ 31, hy_div⟩ ⟨sign.toNat % 2, hs_lt⟩

private def montToEdwardsWith (invFn : Nat → Nat) (recFn : Nat → Option Nat)
    (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (invFn (fpAdd u 1))
    montToEdwardsPure.match_1 (fun _ => Option EdPoint) (recFn y)
      (fun _ => none)
      (fun xEven =>
        let x := if sign % 2 == 1 then fpNeg xEven else xEven
        some ⟨x, y⟩)

private theorem montToEdwardsPure_eq_with (bs : List (BitVec 8)) (sign : Nat) :
    montToEdwardsPure bs sign = montToEdwardsWith fpInv recoverXEven bs sign := rfl

private theorem montToEdwardsWith_of_eq_neg_one (invFn : Nat → Nat) (recFn : Nat → Option Nat)
    (bs : List (BitVec 8)) (sign : Nat)
    (heq : (decodeU255 bs % p25519 == p25519 - 1) = true) :
    montToEdwardsWith invFn recFn bs sign = none := by
  unfold montToEdwardsWith; dsimp only []; rw [heq]; rfl

private theorem montToEdwardsPure_of_eq_neg_one (bs : List (BitVec 8)) (sign : Nat)
    (heq : (decodeU255 bs % p25519 == p25519 - 1) = true) :
    montToEdwardsPure bs sign = none := by
  rw [montToEdwardsPure_eq_with]
  exact montToEdwardsWith_of_eq_neg_one fpInv recoverXEven bs sign heq

private theorem decodeDalekWith_packSigned_eq (invFn : Nat → Nat) (recFn : Nat → Option Nat)
    (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false) :
    let y := fpMul (fpSub (decodeU255 uBytes % p25519) 1) (invFn (fpAdd (decodeU255 uBytes % p25519) 1))
    decodeDalekWith recFn ((natToLeBytes 32 y).take 31 ++ [((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7)]) =
      montToEdwardsWith invFn recFn uBytes (sign.toNat &&& 1) := by
  intro y
  have hy_p : y < p25519 := fpMul_lt _ _
  have hy_255 : y < 2 ^ 255 := Nat.lt_trans hy_p p25519_lt_two_pow_255
  have hsign_mod : (sign.toNat &&& 1) % 2 = sign.toNat % 2 := by rw [Nat.and_one_is_mod, Nat.mod_mod]
  rw [packSignedBytes_eq_natToLeBytes hy_255 sign,
      decodeDalekWith_natToLeBytes recFn _ (sign.toNat % 2) hy_p hy_255 (Nat.mod_lt _ (by decide))]
  unfold montToEdwardsWith; dsimp only; rw [hne, hsign_mod]
  simp only [Bool.false_eq_true, ↓reduceIte]; cases recFn y <;> rfl

private theorem ct_eq_minus_one_eq (uBytes uBs mBs : List (BitVec 8)) (uFe mOne : Fe51) (eqM1 : Bool)
    (huBs : uBs = natToLeBytes 32 (fe51ToFp uFe)) (hmBs : mBs = natToLeBytes 32 (fe51ToFp mOne))
    (hmOne_fp : fe51ToFp mOne = p25519 - 1) (hu_dec : fe51ToFp uFe = decodeU255 uBytes % p25519)
    (heqM1 : eqM1 = (decodeU255 uBytes % p25519 == p25519 - 1)) : (uBs == mBs) = eqM1 := by
  have hp256 : p25519 < 256 ^ 32 := by unfold p25519; decide
  rw [huBs, hmBs, hmOne_fp, heqM1, ← hu_dec]
  by_cases h : fe51ToFp uFe = p25519 - 1
  · simp [h]
  · rw [beq_false_of_ne h, Bool.eq_false_iff]; intro heq
    have ha' := leBytesToNat_natToLeBytes_of_lt (len := 32) (Nat.lt_trans (fe51ToFp_lt uFe) hp256)
    have hb' := leBytesToNat_natToLeBytes_of_lt (len := 32) (Nat.lt_trans p25519_sub_one_lt hp256)
    exact h (by rw [← ha', ← hb', beq_iff_eq.mp heq])

private theorem bias16_0_sub_one_add (x : BitVec 64) :
    x + 0x007f_ffff_ffff_fecf#64 = (x + bias16_0) - 1#64 := by
  dsimp only [bias16_0]; bv_omega

private theorem iterFpSq_mont_eq (k x : Nat) :
    EdwardsModelsDefs.iterFpSq k x = iterFpSq k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (fpSq x)

private theorem mont_pow2kSpec_eq (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat) :
    fe51Pow2kSpec dst src dq fe k = EdwardsModelsDefs.fe51Pow2kSpec dst src dq fe k := by
  dsimp only [fe51Pow2kSpec, EdwardsModelsDefs.fe51Pow2kSpec]
  congr 1; funext _ _; congr 2; funext out; rw [iterFpSq_mont_eq]

/-! ## 2. V2 Callee Contracts, Slice Loaders, & Packing Helpers -/

local elab "subst_dag" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let fvars ← g.withContext do
    let mut acc : Array Lean.FVarId := #[]
    for decl in ← Lean.getLCtx do
      let s := decl.userName.toString
      if !decl.isImplementationDetail && s.startsWith "hd" && s.length > 2 &&
          (s.drop 2).all Char.isDigit then
        acc := acc.push decl.fvarId
    return acc.reverse
  let mut curG := g
  for fv in fvars do
    if let some g' ← try Lean.Meta.subst? curG fv catch _ => pure none then curG := g'
  Lean.Elab.Tactic.replaceMainGoal [curG]

local macro "v2_call_pre" ctxH:ident "," callT:term "," bndT:term : tactic =>
  `(tactic| (
    iApply ($callT)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []
    focus (iPureIntro; exact $bndT)
    iSplitL []
    focus iExact $ctxH))

local syntax "load_u64_slice" ident "," num : tactic
local macro_rules | `(tactic| load_u64_slice $hs:ident, $n:num) => do
  let hU := Lean.mkIdent `hU; let a := Lean.mkIdent `hUa; let b := Lean.mkIdent `hUb; let c := Lean.mkIdent `hUc
  `(tactic| (
    iDestruct (Entails.of_eq $hs) with [$hU:ident] as [$a:ident [$b:ident $c:ident]]
    iterate $n v2_step_flat
    iDestruct (Entails.of_eq ($hs).symm) with [$a:ident $b:ident $c:ident] as $hU:ident))

private theorem wpTerm_condBr_eval {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {onJump : VDec.IR.BlockId → List VDec.IR.Val → SepProp} {onRet : List VDec.IR.Val → SepProp}
    {c : VDec.IR.Cond} {tT : VDec.IR.BlockId} {tA : List Nat} {fT : VDec.IR.BlockId} {fA : List Nat}
    {env : List VDec.IR.Val} {allocas : List Nat} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {onTailRet : List VDec.IR.Val → SepProp} {Δp Δs} (b : Bool)
    (hc : VDec.IR.evalCond env c = b)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (cond b (onJump tT (VDec.IR.envGetList env tA)) (onJump fT (VDec.IR.envGetList env fA)))) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg onJump onRet (.condBr c tT tA fT fA) env allocas allocaBase onTailRet) := by
  cases b
  · exact VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun ht => by rw [hc] at ht; cases ht) (fun _ => h)
  · exact VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun _ => h) (fun hf => by rw [hc] at hf; cases hf)

private abbrev toEdAtom :=
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
private abbrev mOneAtom := lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
private abbrev pow22501Atom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
private abbrev ctEqAtom :=
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev toEdCfg (pl : LinkPlacement) :=
  VDec.V2.CallCfg.ofFn pl montToEdwardsMachCFG montToEdwardsHints 2240 .sysv

private abbrev toEdCallSpec (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8) : CallSpec :=
  CallSpec.sret2 (stackNeed := 2640)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = uPtr ∧ x1.truncate 8 = sign ∧ uBytes.length = 32 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 168 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes)
    (post := fun _ _ _ =>
      optEd51PtsTo outPtr (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗ ptsTo uPtr dqU uBytes)

private abbrev decompressCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (yBytes : List (BitVec 8)) : CallSpec :=
  CallSpec.sret1 (stackNeed := 2240)
    (pre := fun sret x0 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ yBytes.length = 32 ∧
        outPtr.toNat + 168 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 168 ∗ ptsTo inPtr dqIn yBytes)
    (post := fun _ _ => optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗ ptsTo inPtr dqIn yBytes)

private theorem wpOps_call_decompress {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx] {fnAddr : BitVec 64} (dqIn : Dfrac) {yBytes : List (BitVec 8)}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 0 (CallSig.sret 1 2240 .sysv) false (cfg.symSimdSig sym).1 0 = true)
    (hd : ∀ dst src dq bs, AbiCallOk onExit fnAddr ctx (decompressSpec dst src dq bs))
    (hlen : yBytes.length = 32) :
    let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
    let inPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
    (⌜outPtr.toNat + 168 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ctx ∗
     ptsToUninit outPtr 168 ∗ ptsTo inPtr dqIn yBytes ∗
     (optEd51PtsTo outPtr (decodeEdDalek yBytes) -∗ ptsTo inPtr dqIn yBytes -∗
      VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 0 0 :: rest) env K := by
  intro outPtr inPtr
  refine Entails.trans ?_ (VDec.V2.wpOps_call_0 (decompressCallSpec outPtr inPtr dqIn yBytes) hchk)
  rw [haddr]
  have hfn : ctx ⊢ FnSpecAt onExit fnAddr (decompressCallSpec outPtr inPtr dqIn yBytes) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl)
      (hd outPtr inPtr dqIn yBytes)
    dsimp only [decompressSpec, decompressCallSpec, CallSpec.sret1]; rw [sret1_readArgs]; exact Entails.rfl
  iStart as [%hbnd [#hctx [hOut [hIn hK]]]]
  iDestruct (hfn) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, decompressCallSpec, CallSpec.sret1,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hOut hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hlen, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros [hOut hIn]; iApply hK; iFrame

private theorem toEd_relocs_mem :
    ∀ r ∈ toEdAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ montgomeryToEdwardsCallOffsets := by decide

private theorem toEd_chkShape :
    VDec.V2.checkFnCallSpecShape montToEdwardsMachCFG montToEdwardsHints montToEdwardsIR
      (CallSig.sret 2 2640 .sysv).argLocs (CallSig.sret 2 2640 .sysv).retLocs = true := by decide

private theorem ptsTo_split_u64_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hlen : bs.length = 32) (hoff : off + 8 ≤ 32) :
    ptsTo base dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq (Arm64.leBytes64 (Arm64.word64OfBytesLE bs off)) ∗
       ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8))) := by
  have h1 : bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlt1 : (bs.take off).length = off := by simp [hlen]; omega
  have hlt2 : ((bs.drop off).take 8).length = 8 := by simp [hlen]; omega
  conv => lhs; rw [h1]
  rw [AtomSep.ptsTo_append (by simp [hlt1, hlt2, hlen]; omega), hlt1,
      AtomSep.ptsTo_append (by simp [hlt2, hlen]; omega), hlt2,
      ← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo base dq _), AtomSep.sepConj_assoc]

private theorem ptsTo_split_u64_zero (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo base dq bs =
      (ptsTo base dq (Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0)) ∗ ptsTo (base + 8#64) dq (bs.drop 8)) := by
  simpa [AtomSep.ptsTo_nil, AtomSep.sepConj_emp] using ptsTo_split_u64_slice base dq bs 0 hlen (by decide)

private theorem uninit32_split_q4_off (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 32 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 8)) 8 ∗
      ptsToUninit (b + BitVec.ofNat 64 (off + 16)) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 24)) 8 := by
  have h := uninit32_split_q4 (b + BitVec.ofNat 64 off)
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem ptsTo_join_q4_168 (b : BitVec 64) (q0 q1 q2 q3 : List (BitVec 8))
    (h0 : q0.length = 8) (h1 : q1.length = 8) (h2 : q2.length = 8) (h3 : q3.length = 8) :
    ptsTo (b + 168#64) .full q0 ∗ ptsTo (b + 176#64) .full q1 ∗
      ptsTo (b + 184#64) .full q2 ∗ ptsTo (b + 192#64) .full q3 ⊢
    ptsTo (b + 168#64) .full (q0 ++ q1 ++ q2 ++ q3) := by
  have h := ptsTo_join_q4 (b + 168#64) q0 q1 q2 q3 h0 h1 h2 h3
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

local syntax "split_bytes32_168" ident : tactic
local macro_rules | `(tactic| split_bytes32_168 $hSrc:ident) => do
  let ab := Lean.mkIdent `allocaBase
  let mk (p : String) (i : Nat) := Lean.mkIdent (.mkSimple s!"{p}{i}")
  let mut cmds : Array (Lean.TSyntax `tactic) :=
    #[← `(tactic| iDestruct (uninit32_split_q4_off ($ab 0) 168) with [$hSrc:ident] as
        [$(mk "hq" 0):ident [$(mk "hq" 1):ident [$(mk "hq" 2):ident $(mk "hq" 3):ident]]])]
  for g in [:4] do
    let off := Lean.Syntax.mkNumLit (toString (168 + 8 * g)); let o := 8 * g
    cmds := cmds.push <| ← `(tactic| iDestruct (uninit8_split_bytes_off ($ab 0) $off) with [$(mk "hq" g):ident] as
      [$(mk "hb" o):ident [$(mk "hb" (o+1)):ident [$(mk "hb" (o+2)):ident [$(mk "hb" (o+3)):ident
      [$(mk "hb" (o+4)):ident [$(mk "hb" (o+5)):ident [$(mk "hb" (o+6)):ident $(mk "hb" (o+7)):ident]]]]]]])
  `(tactic| ($cmds*))

local syntax "join_bytes32_168" ident : tactic
local macro_rules | `(tactic| join_bytes32_168 $hDst:ident) => do
  let ab := Lean.mkIdent `allocaBase
  let mk (p : String) (i : Nat) := Lean.mkIdent (.mkSimple s!"{p}{i}")
  let mut cmds : Array (Lean.TSyntax `tactic) := #[]
  for g in [:4] do
    let off := Lean.Syntax.mkNumLit (toString (168 + 8 * g)); let o := 8 * g
    cmds := cmds.push <| ← `(tactic| iDestruct (ptsTo_join8_off ($ab 0) $off _ _ _ _ _ _ _ _) with
      [$(mk "hb" o):ident $(mk "hb" (o+1)):ident $(mk "hb" (o+2)):ident $(mk "hb" (o+3)):ident
       $(mk "hb" (o+4)):ident $(mk "hb" (o+5)):ident $(mk "hb" (o+6)):ident $(mk "hb" (o+7)):ident] as $(mk "hq" g):ident)
  cmds := cmds.push <| ← `(tactic| iDestruct (ptsTo_join_q4_168 ($ab 0) _ _ _ _ rfl rfl rfl rfl) with
    [$(mk "hq" 0):ident $(mk "hq" 1):ident $(mk "hq" 2):ident $(mk "hq" 3):ident] as $hDst:ident)
  `(tactic| ($cmds*))

private theorem toEd_alloca_entry_eq (b : BitVec 64) :
    ptsToUninit b 296 =
      (ptsToUninit b 168 ∗ ptsToUninit (b + 168#64) 32 ∗ ptsToUninit (b + 200#64) 16 ∗
       ptsToUninit (b + 216#64) 32 ∗ ptsToUninit (b + 248#64) 48) := by
  rw [show (296 : Nat) = 168 + (32 + (16 + (32 + 48))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem toEd_alloca_split_b5 (b : BitVec 64) :
    ptsToUninit b 296 ⊢
      (ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗ ptsToUninit (b + 32#64) 8 ∗
       ptsToUninit (b + 40#64) 40) ∗
      (ptsToUninit (b + 80#64) 16 ∗ ptsToUninit (b + 96#64) 16 ∗ ptsToUninit (b + 112#64) 8) ∗
      (ptsToUninit (b + 120#64) 16 ∗ ptsToUninit (b + 136#64) 16 ∗ ptsToUninit (b + 152#64) 8 ∗
       ptsToUninit (b + 160#64) 8) ∗
      (ptsToUninit (b + 168#64) 32 ∗ ptsToUninit (b + 200#64) 8 ∗ ptsToUninit (b + 208#64) 8 ∗
       ptsToUninit (b + 216#64) 80) := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 16 + (16 + (8 + (40 + (16 + (16 + (8 + (16 + (16 + (8 + (8 +
    (32 + (8 + (8 + 80))))))))))))) from rfl]
  iterate 14 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

private theorem toEd_alloca_rejoin_b5 (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 8 ∗ ptsToUninit (b + 168#64) 32 ∗
      ptsToUninit (b + 200#64) 8 ∗ ptsToUninit (b + 208#64) 8 ∗ ptsToUninit (b + 216#64) 40 ∗
      ptsToUninit (b + 256#64) 40 ⊢
    ptsToUninit b 296 := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 40 + (40 + (40 + (40 + (8 + (32 + (8 + (8 + (40 + 40)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem uninit40_split_32_8 (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 40 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 32 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 32)) 8 := by
  refine Entails.of_eq ?_
  rw [show (40 : Nat) = 32 + 8 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uninit168_split_8_160 (p : BitVec 64) :
    ptsToUninit p 168 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 160 := by
  refine Entails.of_eq ?_; rw [show (168 : Nat) = 8 + 160 from rfl, ptsToUninit_add (by decide)]

private theorem ubfm64_mask51 (x : BitVec 64) {r s : Nat}
    (hc : (r, s) = (3, 53) ∨ (r, s) = (6, 56) ∨ (r, s) = (1, 51) ∨ (r, s) = (12, 62)) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x r s = (x >>> r) &&& mask51 := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Arm64.evalBitfield, mask51]
private theorem bv32_zero_or_l (x : BitVec 32) : 0#32 ||| x = x := BitVec.zero_or

private theorem bfm32_seam (u v : BitVec 64) (sh l r s : Nat)
    (hc : (sh, l, r, s) = (45, 6, 26, 25) ∨ (sh, l, r, s) = (50, 1, 31, 30) ∨
          (sh, l, r, s) = (47, 4, 28, 27)) :
    (Arm64.evalBitfield .W32 .BFM (((u >>> sh).truncate 32).zeroExtend 64)
      ((v.truncate 32).zeroExtend 64) r s).truncate 8 =
      (((u &&& mask51) >>> sh) ||| ((v &&& mask51) <<< l)).truncate 8 := by
  have hne : (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false := rfl
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · apply bv8_eq_of_bits; intro b hb
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield, mask51, hne]

private theorem ubfm_byte31_sign (u4 s64 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 32 ||| (s64.truncate 32 <<< 7)).truncate 8 =
      (((u4 &&& mask51) >>> 44).truncate 8 ||| (s64.truncate 8 <<< 7)) := by
  apply bv8_eq_of_bits; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield, mask51]

private theorem pack32_bfm_eq (u0 u1 u2 u3 u4 : BitVec 64) :
    ([u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
      (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64) ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
      (u1 >>> 5).truncate 8] ++
     [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u1 >>> 45).truncate 32).zeroExtend 64) ((u2.truncate 32).zeroExtend 64) 26 25).truncate 8,
      (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
     [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u2 >>> 50).truncate 32).zeroExtend 64) ((u3.truncate 32).zeroExtend 64) 31 30).truncate 8,
      (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
     [(u3 >>> 39).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u3 >>> 47).truncate 32).zeroExtend 64) ((u4.truncate 32).zeroExtend 64) 28 27).truncate 8,
      (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
      (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8]) =
    packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ := by
  dsimp only [List.cons_append, List.nil_append, packLimbs51ToBytes32]
  simp (discharger := decide) only [← hwByte0_mask51, ← hwByte_shift_mask51, vdec64_byte6, vdec64_byte31,
    bfm32_seam u1 u2 45 6 26 25 (Or.inl rfl), bfm32_seam u2 u3 50 1 31 30 (Or.inr (Or.inl rfl)),
    bfm32_seam u3 u4 47 4 28 27 (Or.inr (Or.inr rfl))]

private theorem pack32_signed_eq (u0 u1 u2 u3 u4 s64 : BitVec 64) :
    ([u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
      (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64) ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
      (u1 >>> 5).truncate 8] ++
     [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
      (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
     [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
      (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
     [(u3 >>> 39).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
      (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
      (u4 >>> 36).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 32 ||| (s64.truncate 32 <<< 7)).truncate 8]) =
    (let c : Fe51 := ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩
     (packLimbs51ToBytes32 c).take 31 ++ [((packLimbs51ToBytes32 c).getD 31 0#8) ||| (s64.truncate 8 <<< 7)]) := by
  dsimp only [packLimbs51ToBytes32, List.take, List.getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, List.cons_append, List.nil_append]
  simp (discharger := decide) only [← hwByte0_mask51, ← hwByte_shift_mask51,
    vdec64_byte6, vdec64_byte12, vdec64_byte19, vdec64_byte25, ubfm_byte31_sign]

/-! ## 3. Public `AbiCallOk` Theorem (`montgomery_to_edwards_atom_ok`) -/

/-- `0-sorry` `AbiCallOk` contract for `MontgomeryPoint::to_edwards`. -/
theorem montgomery_to_edwards_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl)
    (hven : ∀ off ∈ montgomeryToEdwardsCallOffsets,
      pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id off = none)
    (hto_bytes_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dqIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdecomp_ok : ∀ dst src dqIn yBs,
      AbiCallOk onExit (pl.symAddr edwardsDecompressSym) ctx (decompressSpec dst src dqIn yBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id)
      ctx (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign) := by
  have hvenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded toEdAtom pl :=
    atomVeneersLoaded_of_offsets montgomeryToEdwardsCallOffsets toEd_relocs_mem hven
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr toEdAtom.id)
      (toEdCallSpec outPtr uPtr dqU uBytes sign) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack toEdAtom
      montToEdwardsMachCFG montToEdwardsHints montToEdwardsIR
      (toEdCallSpec outPtr uPtr dqU uBytes sign) 2240 hcode hvenL montToEdwards_decompiled ?_
      (hstack := by dsimp only [toEdCallSpec, CallSpec.sret2, CallSig.sret, montToEdwardsHints])
      (hnonnull := by decide) (hchkShape := toEd_chkShape)
    dsimp only [toEdCallSpec]
    v2_start as [#hctx [[%hp [hOut hU]] halloca]]
    rcases hp with ⟨rfl, rfl, harg_1, hlen, hout_al, hout_bnd, hu_bnd⟩
    have hab296 : (allocaBase 0).toNat + 296 ≤ Arm64.USER_VA_LIMIT := (hab 0 296 rfl).2
    have hchkDec : (toEdCfg pl).checkCall (some 0) 2 0 (CallSig.sret 1 2240 .sysv) false ((toEdCfg pl).symSimdSig 0).1 0 = true := rfl
    have hchkPow : (toEdCfg pl).checkCall (some 1) 3 0 (CallSig.sret 2 96 .sysv) false ((toEdCfg pl).symSimdSig 1).1 0 = true := rfl
    have hchkTB : (toEdCfg pl).checkCall (some 2) 2 0 (CallSig.sret 1 0 .sysv) false ((toEdCfg pl).symSimdSig 2).1 0 = true := rfl
    have hchkMul : (toEdCfg pl).checkCall (some 3) 3 0 (CallSig.sret 2 224 .sysv) false ((toEdCfg pl).symSimdSig 3).1 0 = true := rfl
    have hchk22501 : (toEdCfg pl).checkCall (some 4) 2 0 (CallSig.c 2 0 1040 .sysv) false ((toEdCfg pl).symSimdSig 4).1 0 = true := rfl
    have hchkCE : (toEdCfg pl).checkCall (some 5) 2 1 (CallSig.c 2 1 64 .sysv) false ((toEdCfg pl).symSimdSig 5).1 0 = true := rfl
    have haddrDec : (toEdCfg pl).symAddr 0 = pl.symAddr edwardsDecompressSym := rfl
    have haddrPow : (toEdCfg pl).symAddr 1 = pl.symAddr fe51Pow2kSym := rfl
    have haddrTB : (toEdCfg pl).symAddr 2 = pl.symAddr fe51ToBytesSym := rfl
    have haddrMul : (toEdCfg pl).symAddr 3 = pl.symAddr fe51MulSym := rfl
    have haddr22501 : (toEdCfg pl).symAddr 4 = pl.atomAddr pow22501Atom.id := BitVec.add_zero _
    have haddrCE : (toEdCfg pl).symAddr 5 = pl.atomAddr ctEqAtom.id := BitVec.add_zero _
    have haddrM1 : VDec.V2.symAddrOfSigs pl montToEdwardsMachCFG.symSigs 6 + BitVec.ofInt 64 0 =
        pl.atomAddr mOneAtom.id := by
      change pl.atomAddr mOneAtom.id + 0#64 + 0#64 = _; simp [BitVec.add_zero]
    let hpow2k' := fun dst src dIn fe k => (mont_pow2kSpec_eq dst src dIn fe k) ▸ hpow2k_ok dst src dIn fe k
    iDestruct (Entails.trans hro (roData_fe51MinusOne pl)) with [#hctx] as [%hro_p #hRoM1]
    have hro_bnd64 : (pl.atomAddr mOneAtom.id).toNat + 40 ≤ 2 ^ 64 := by
      have hU : (2 : Nat) ^ 48 ≤ 2 ^ 64 := by decide
      have := hro_p.2; dsimp only [mOneAtom]; omega
    obtain ⟨uFe, huFe_def, huFe_tight, hu_dec⟩ :
        ∃ uFe : Fe51, uFe = fe51FromBytes uBytes ∧ Fe51Tight uFe ∧ fe51ToFp uFe = decodeU255 uBytes % p25519 :=
      ⟨fe51FromBytes uBytes, rfl, fe51FromBytes_tight uBytes, by
        rw [fe51ToFp_fe51FromBytes hlen]; unfold decodeU255; rw [List.take_of_length_le (by omega)]⟩
    obtain ⟨uBs, huBs_def, huBs_len⟩ : ∃ uBs, uBs = natToLeBytes 32 (fe51ToFp uFe) ∧ uBs.length = 32 :=
      ⟨_, rfl, length_natToLeBytes_32 _⟩
    obtain ⟨mBs, hmBs_def, hmBs_len⟩ : ∃ mBs, mBs = natToLeBytes 32 (fe51ToFp fe51MinusOne) ∧ mBs.length = 32 :=
      ⟨_, rfl, length_natToLeBytes_32 _⟩
    obtain ⟨eqM1, heqM1⟩ : ∃ eqM1 : Bool, eqM1 = (decodeU255 uBytes % p25519 == p25519 - 1) := ⟨_, rfl⟩
    iDestruct (Entails.of_eq (toEd_alloca_entry_eq (allocaBase 0))) with [halloca] as [ha0 [ha168 [ha200 [ha216 ha248]]]]
    split_bytes32_168 ha168
    simp only [Nat.reduceAdd]
    -- B0..B3: load uBytes, pack uBs, compare against -1
    v2_enter_blk montToEdwards_ir_0
    have hs0 := ptsTo_split_u64_zero a1 dqU uBytes hlen
    have hs6 := ptsTo_split_u64_slice a1 dqU uBytes 6 hlen (by decide)
    have hs12 := ptsTo_split_u64_slice a1 dqU uBytes 12 hlen (by decide)
    have hs19 := ptsTo_split_u64_slice a1 dqU uBytes 19 hlen (by decide)
    have hs24 := ptsTo_split_u64_slice a1 dqU uBytes 24 hlen (by decide)
    iDestruct (Entails.of_eq hs0) with [hU] as [hU0 hU0r]; iterate 3 v2_step_flat
    iDestruct (Entails.of_eq hs0.symm) with [hU0 hU0r] as hU
    load_u64_slice hs6, 3
    load_u64_slice hs12, 3
    load_u64_slice hs19, 9
    load_u64_slice hs24, 6
    v2_steps_flat; v2_jump_fast
    v2_enter_blk montToEdwards_ir_1; v2_steps_flat; v2_jump_fast
    v2_enter_blk montToEdwards_ir_2; v2_steps_flat; v2_jump_fast
    v2_enter_blk montToEdwards_ir_3; v2_steps_flat
    join_bytes32_168 huBs
    have hul0 : (Arm64.word64OfBytesLE uBytes 0 &&& mask51) = uFe.l0 := by rw [huFe_def]; rfl
    have hul1 : ((Arm64.word64OfBytesLE uBytes 6 >>> 3) &&& mask51) = uFe.l1 := by rw [huFe_def]; rfl
    have hul2 : ((Arm64.word64OfBytesLE uBytes 12 >>> 6) &&& mask51) = uFe.l2 := by rw [huFe_def]; rfl
    have hul3 : ((Arm64.word64OfBytesLE uBytes 19 >>> 1) &&& mask51) = uFe.l3 := by rw [huFe_def]; rfl
    have hul4 : ((Arm64.word64OfBytesLE uBytes 24 >>> 12) &&& mask51) = uFe.l4 := by rw [huFe_def]; rfl
    let qu := fe51Quot uFe
    let u0 := uFe.l0 + qu * 19#64; let u1 := uFe.l1 + (u0 >>> 51)
    let u2 := uFe.l2 + (u1 >>> 51); let u3 := uFe.l3 + (u2 >>> 51); let u4 := uFe.l4 + (u3 >>> 51)
    have huBs_pack : packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ = uBs := by
      change packLimbs51ToBytes32 (fe51CanonFromWeak uFe) = uBs
      rw [fe51CanonFromWeak_of_eq_fromBytes huFe_def, ← fe51ToBytesPure,
          fe51ToBytesPure_eq_natToLeBytes huFe_tight.toWide, huBs_def]
    have huPack_ent := Entails.of_eq (congrArg (ptsTo (allocaBase 0 + 168#64) .full)
      ((pack32_bfm_eq u0 u1 u2 u3 u4).trans huBs_pack))
    conv at huPack_ent => arg 1; dsimp only [u0, u1, u2, u3, u4, qu, fe51Quot]
    subst_dag
    simp only [ubfm64_mask51 _ (Or.inl rfl), ubfm64_mask51 _ (Or.inr (Or.inl rfl)),
      ubfm64_mask51 _ (Or.inr (Or.inr (Or.inl rfl))), ubfm64_mask51 _ (Or.inr (Or.inr (Or.inr rfl))),
      lit_mask51, zext64_19, umaddl_ushr51_19, trunc8_trunc32, trunc32_zext64,
      bv32_zero_or_l, hul0, hul1, hul2, hul3, hul4]
    iDestruct (huPack_ent) with [huBs] as huBs
    rw [haddrM1]
    v2_call_pre hctx, wpOps_call_fe51ToBytes .discarded haddrTB hchkTB hto_bytes_ok fe51MinusOne_tight.toWide,
      ⟨ab_slot_bnd hab296 (off := 216) (sz := 32), hro_bnd64⟩
    iFrame [ha216]; iSplitL []; · iExact hRoM1
    iIntros hmBs _hRoDrop
    iDestruct (Entails.of_eq (congrArg (ptsTo (allocaBase 0 + 216#64) .full) hmBs_def.symm)) with [hmBs] as hmBs
    v2_steps_flat
    v2_call_pre hctx, wpOps_call_subtleCtEq32 .full .full haddrCE hchkCE hct_eq_ok huBs_len hmBs_len,
      ⟨ab_slot_bnd hab296 (off := 168) (sz := 32), ab_slot_bnd hab296 (off := 216) (sz := 32)⟩
    iFrame [huBs hmBs]
    iIntros huBs hmBs
    rw [ct_eq_minus_one_eq uBytes uBs mBs uFe fe51MinusOne eqM1 huBs_def hmBs_def
          fe51ToFp_minusOne hu_dec heqM1]
    iMod (bupd_ptsTo_uninit (allocaBase 0 + 168#64) uBs 32 huBs_len) with [huBs] as hu168
    iMod (bupd_ptsTo_uninit (allocaBase 0 + 216#64) mBs 32 hmBs_len) with [hmBs] as hu216
    iDestruct (Entails.of_eq (toEd_alloca_entry_eq (allocaBase 0)).symm) with
      [ha0 hu168 ha200 hu216 ha248] as hAlloca
    cases h_eq : eqM1
    · -- Non-singular branch (u ≠ -1): B5..B11 birational map + decompress
      have hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false := heqM1 ▸ h_eq
      v2_steps_flat
      iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
      refine wpTerm_condBr_eval true rfl ?_
      dsimp only [cond, VDec.IR.envGetList, VDec.IR.envGet, List.map]
      iDestruct (toEd_alloca_split_b5 (allocaBase 0)) with [hAlloca] as [hG1 [hG2 [hG3 hG4]]]
      iDestruct hG1 as [ha0 [ha16 [ha32 ha40]]]
      iDestruct hG2 as [ha80 [ha96 ha112]]
      iDestruct hG3 as [ha120 [ha136 [ha152 ha160]]]
      iDestruct hG4 as [ha168 [ha200 [ha208 ha216]]]
      v2_enter_blk montToEdwards_ir_5; v2_steps_flat
      obtain ⟨uMinus1, huMinus1_def⟩ : ∃ v, v = fe51Sub uFe fe51One := ⟨_, rfl⟩
      obtain ⟨uPlus1, huPlus1_def⟩ : ∃ v, v = fe51Add uFe fe51One := ⟨_, rfl⟩
      have hsub_props := huMinus1_def ▸ fe51Sub_props huFe_tight.toWide fe51One_tight.toWide
      have hadd_wide : Field51Base.Fe51Wide uPlus1 := huPlus1_def ▸ (fe51Add_wide_of_tight huFe_tight fe51One_tight).1
      have hm1 := Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full uMinus1).symm
      have hp1 := fe51_join_off (allocaBase 0) 80 uPlus1
      conv at hm1 => arg 1; rw [huMinus1_def]; dsimp only [fe51Sub, fe51One, fe51WeakReduce, Field51Base.bias16_k, mask51]; simp only [BitVec.sub_zero]
      conv at hp1 => arg 1; rw [huPlus1_def]; dsimp only [fe51Add, fe51One]; simp only [BitVec.add_zero]
      simp only [Nat.reduceAdd] at hp1
      subst_dag
      simp only [lit_mask51, bias16_0_sub_one_add, zext64_19, umaddl_ushr51_19]
      iDestruct (hm1) with [ha0_0 ha0_1 ha16_0 ha16_1 ha32] as hM1
      iDestruct (hp1) with [ha80_0 ha80_1 ha96_0 ha96_1 ha112] as hP1
      v2_call_pre hctx, wpOps_call_fe51Pow22501 .full haddr22501 hchk22501 hpow22501_ok hadd_wide,
        ⟨ab_slot_bnd hab296 (off := 216) (sz := 80), ab_slot_bnd hab296 (off := 80) (sz := 40)⟩
      iFrame [ha216 hP1]
      iIntros t19 t3 %hp22501 ht19 ht3 hP1; rcases hp22501 with ⟨ht19_t, ht3_t, ht19_fp, ht3_fp⟩
      have hab256 : allocaBase 0 + 216#64 + 40#64 = allocaBase 0 + 256#64 := by rw [BitVec.add_assoc]; rfl
      iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (fe51Bytes t3)) hab256)) with [ht3] as ht3
      iDestruct (fe51_u128_split_off (allocaBase 0) 216 .full t19) with [ht19] as [ht19q0 [ht19q1 ht19l4]]
      iDestruct (fe51_u128_split_off (allocaBase 0) 256 .full t3) with [ht3] as [ht3q0 [ht3q1 ht3l4]]
      simp only [Nat.reduceAdd]
      v2_steps_flat; v2_jump_fast
      v2_enter_blk montToEdwards_ir_6; v2_steps_flat
      have ht19_120 := fe51_u128_join_off (allocaBase 0) 120 .full t19
      have ht3_168 := fe51_u128_join_off (allocaBase 0) 168 .full t3
      have ht19_r := fe51_u128_reclaim_off (allocaBase 0) 216 t19
      have ht3_r := fe51_u128_reclaim_off (allocaBase 0) 256 t3
      simp only [Nat.reduceAdd] at ht19_120 ht3_168 ht19_r ht3_r
      iDestruct (ht19_120) with [ha120 ha136 ha152] as ht19_120
      iDestruct (ht3_168) with [ha168_0 ha168_1 ha200] as ht3_168
      iMod (ht19_r) with [ht19q0 ht19q1 ht19l4] as hu216
      iMod (ht3_r) with [ht3q0 ht3q1 ht3l4] as hu256
      v2_call_pre hctx, wpOps_call_fe51Pow2k .full 5 haddrPow hchkPow hpow2k' ht19_t.toWide,
        ⟨rfl, ab_slot_bnd hab296 (off := 216) (sz := 40), ab_slot_bnd hab296 (off := 120) (sz := 40)⟩
      iFrame [hu216 ht19_120]
      iIntros sFe %hps hS ht19_120; rcases hps with ⟨hs_t, hs_fp⟩
      v2_steps_flat
      v2_call_pre hctx, wpOps_call_fe51Mul .full .full haddrMul hchkMul hmul_ok hs_t.toWide ht3_t.toWide,
        ⟨ab_slot_bnd hab296 (off := 40) (sz := 40), ab_slot_bnd hab296 (off := 216) (sz := 40),
         ab_slot_bnd hab296 (off := 168) (sz := 40)⟩
      iFrame [ha40 hS ht3_168]
      iIntros invFe %hpinv hInv hS ht3_168; rcases hpinv with ⟨hinv_t, hinv_fp⟩
      iMod (fe51_reclaim (allocaBase 0 + 216#64) sFe) with [hS] as hu216
      v2_steps_flat
      v2_call_pre hctx, wpOps_call_fe51Mul .full .full haddrMul hchkMul hmul_ok hsub_props.1.toWide hinv_t.toWide,
        ⟨ab_slot_bnd hab296 (off := 216) (sz := 40), by simpa using ab_slot_bnd hab296 (off := 0) (sz := 40),
         ab_slot_bnd hab296 (off := 40) (sz := 40)⟩
      iFrame [hu216 hM1 hInv]
      iIntros yFe %hpy hY hM1 hInv; rcases hpy with ⟨hy_t, hy_fp⟩
      iMod (fe51_reclaim (allocaBase 0) uMinus1) with [hM1] as hu0
      iMod (fe51_reclaim (allocaBase 0 + 40#64) invFe) with [hInv] as hu40
      iMod (fe51_reclaim (allocaBase 0 + 80#64) uPlus1) with [hP1] as hu80
      iMod (fe51_reclaim (allocaBase 0 + 120#64) t19) with [ht19_120] as hu120
      iMod (fe51_reclaim (allocaBase 0 + 168#64) t3) with [ht3_168] as hu168_40
      iDestruct (uninit40_split_32_8 (allocaBase 0) 168) with [hu168_40] as [hu168 hu200]
      iDestruct (fe51_split_off (allocaBase 0) 216 yFe) with [hY] as [hy0 [hy1 [hy2 [hy3 hy4]]]]
      split_bytes32_168 hu168
      simp only [Nat.reduceAdd]
      v2_steps_flat; v2_jump_fast
      v2_enter_blk montToEdwards_ir_7; v2_steps_flat; v2_jump_fast
      v2_enter_blk montToEdwards_ir_8; v2_steps_flat; v2_jump_fast
      v2_enter_blk montToEdwards_ir_9; v2_steps_flat; v2_jump_fast
      v2_enter_blk montToEdwards_ir_10; v2_steps_flat
      join_bytes32_168 hyBs
      have hy_r := fe51_u64_reclaim_off (allocaBase 0) 216 yFe
      simp only [Nat.reduceAdd] at hy_r
      iMod (hy_r) with [hy0 hy1 hy2 hy3 hy4] as hu216
      let yVal := fpMul (fpSub (decodeU255 uBytes % p25519) 1) (fpInv (fpAdd (decodeU255 uBytes % p25519) 1))
      have hy_val_eq : fe51ToFp yFe = yVal := by
        rw [hy_fp, hsub_props.2, hinv_fp, hs_fp, iterFpSq_mont_eq, ht19_fp, ht3_fp, fpInv_of_pow22501,
            huPlus1_def, fe51ToFp_fe51Add, hu_dec, fe51ToFp_one]
        all_goals (have h1 := fe51One_tight; dsimp only [Fe51Tight] at huFe_tight h1; omega)
      obtain ⟨ySigned, hySigned_def, hySigned_len⟩ :
          ∃ ySigned : List (BitVec 8),
            ySigned = (natToLeBytes 32 yVal).take 31 ++ [((natToLeBytes 32 yVal).getD 31 0#8) ||| (sign <<< 7)] ∧
            ySigned.length = 32 := ⟨_, rfl, length_packSigned _ _⟩
      let ry := fe51WeakReduce yFe.l0 yFe.l1 yFe.l2 yFe.l3 yFe.l4
      let qy := fe51Quot ry
      let v0 := ry.l0 + qy * 19#64; let v1 := ry.l1 + (v0 >>> 51)
      let v2 := ry.l2 + (v1 >>> 51); let v3 := ry.l3 + (v2 >>> 51); let v4 := ry.l4 + (v3 >>> 51)
      have hySigned_pack :
          (let c : Fe51 := ⟨v0 &&& mask51, v1 &&& mask51, v2 &&& mask51, v3 &&& mask51, v4 &&& mask51⟩
           (packLimbs51ToBytes32 c).take 31 ++
             [((packLimbs51ToBytes32 c).getD 31 0#8) ||| (((a2.truncate 32).zeroExtend 64).truncate 8 <<< 7)]) = ySigned := by
        rw [trunc8_zext64, trunc8_trunc32, harg_1]
        change (fe51ToBytesPure yFe).take 31 ++ [((fe51ToBytesPure yFe).getD 31 0#8) ||| (sign <<< 7)] = ySigned
        rw [fe51ToBytesPure_eq_natToLeBytes hy_t.toWide, hy_val_eq, hySigned_def]
      have hyPack_ent := Entails.of_eq (congrArg (ptsTo (allocaBase 0 + 168#64) .full)
        ((pack32_signed_eq v0 v1 v2 v3 v4 ((a2.truncate 32).zeroExtend 64)).trans hySigned_pack))
      conv at hyPack_ent => arg 1; dsimp only [v0, v1, v2, v3, v4, qy, ry, fe51WeakReduce, fe51Quot]
      simp only [trunc32_zext64] at hyPack_ent
      subst_dag
      simp only [lit_mask51, zext64_trunc32_19, umaddl_ushr51_19, trunc8_trunc32, trunc32_zext64]
      iDestruct (hyPack_ent) with [hyBs] as hyBs
      v2_call_pre hctx, wpOps_call_decompress .full haddrDec hchkDec hdecomp_ok hySigned_len,
        ⟨hout_bnd, ab_slot_bnd hab296 (off := 168) (sz := 32)⟩
      iFrame [hOut hyBs]
      iIntros hOut hyBs
      iMod (bupd_ptsTo_uninit (allocaBase 0 + 168#64) ySigned 32 hySigned_len) with [hyBs] as hu168
      iDestruct (toEd_alloca_rejoin_b5 (allocaBase 0)) with
        [hu0 hu40 hu80 hu120 ha160 hu168 hu200 ha208 hu216 hu256] as hAlloca
      v2_steps_flat; v2_jump_fast
      v2_enter_blk montToEdwards_ir_11; v2_steps_flat
      have hy_bridge : decodeEdDalek ySigned = montToEdwardsPure uBytes (sign.toNat &&& 1) := by
        rw [hySigned_def, decodeEdDalek_eq_with, montToEdwardsPure_eq_with]
        exact decodeDalekWith_packSigned_eq fpInv recoverXEven uBytes sign hne
      rw [← hy_bridge]
      wp_ret
    · -- Singular branch (u = -1): return None
      have heq : (decodeU255 uBytes % p25519 == p25519 - 1) = true := heqM1 ▸ h_eq
      v2_steps_flat
      iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
      refine wpTerm_condBr_eval false rfl ?_
      dsimp only [cond, VDec.IR.envGetList, VDec.IR.envGet, List.map]
      iDestruct (uninit168_split_8_160 a0) with [hOut] as [hOut0 hOut8]
      v2_enter_blk montToEdwards_ir_4; v2_steps_flat; v2_jump_fast
      v2_enter_blk montToEdwards_ir_11; v2_steps_flat
      rw [montToEdwardsPure_of_eq_neg_one uBytes (sign.toNat &&& 1) heq]
      dsimp only [optEd51PtsTo, AtomSep.ptsToU64]
      wp_ret
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [montgomeryToEdwardsSpec, toEdCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]
  exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards
