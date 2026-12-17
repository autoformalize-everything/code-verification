/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512

/-!
# `verify_signature_for_multipart_message` Final Digest & XEdDSA Check (`Protocol.CoreVerify2b`)

Proves `0-sorry` machine-level `Reaches` continuations for the reusable epilogue (`+0x418`) and
final SHA-512 compression + XEdDSA verification equation (`+0x2d8 .. +0x438`) of
`PublicKey::verify_signature_for_multipart_message` (`P001`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify2b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  StackBelow CodeAtomLoaded bupd_mono regsOwn ptsTo ptsToUninit
  ptsToUninit_add sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (
  edOrderL leBytesToNat natToLeBytes
  EdPoint edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx
  sha512CompressSym edwardsCompressSym edwardsDoubleScalarMulSym
  scalarFromBytesModOrderSym scalarFromBytesModOrderWideSym subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  sha512StateBytes
  sha512CompressBlocksCallSpec sha512CompressBlocksCallSpec_frameX16
  sha512CompressBlocksCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  ctEqAtom subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  ctEq32Spec_frameX16 ctEq32Spec_frameX30 ct_eq_32_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (
  edCompressRelCallSpec edCompressRelCallSpec_frameX16 edCompressRelCallSpec_frameX30
  edDsmbRelCallSpec edDsmbRelCallSpec_frameX16 edDsmbRelCallSpec_frameX30
  scalarModVecCallSpec scalarModVecCallSpec_frameX16 scalarModVecCallSpec_frameX30
  scalarWideVecCallSpec scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30
  readSlice_pair32 readSlice_16 ptsTo_merge_at
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigMultipartAtom
  sha512BitLen128BE sha512BitLen128BE_length sha512StateBytes_length
  chunks128_one bitlen512_orr_eq bitlen512_extr_eq
  leBytesToNat_natToLeBytes_mod_edOrderL
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8
  reaches_bupd_frame ptsTo_demote_eq reachesAt_reg
  Simd8Eq simd_ch csp_of_keep
)

attribute [local irreducible] fpInv recoverXEven edSmul sha512CompressState

attribute [local simp]
  sha512BitLen128BE_length sha512StateBytes_length toBEBytes_8_length AtomSep.Pure.leBytes128_length
  sha512CompressBlocksCallSpec_frameX16 sha512CompressBlocksCallSpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  ctEq32Spec_frameX16 ctEq32Spec_frameX30
  edCompressRelCallSpec_frameX16 edCompressRelCallSpec_frameX30
  edDsmbRelCallSpec_frameX16 edDsmbRelCallSpec_frameX30
  scalarModVecCallSpec_frameX16 scalarModVecCallSpec_frameX30
  scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30

/-! ## 1. SIMD `REV64`, Saved-Register Frame Ownership, & Pure Byte Helpers -/

@[expose] def simdRev64Word (d : BitVec 64) : BitVec 64 :=
  0#64 ||| (((d >>> 0) &&& 0xff#64) <<< 56) ||| (((d >>> 8) &&& 0xff#64) <<< 48) |||
    (((d >>> 16) &&& 0xff#64) <<< 40) ||| (((d >>> 24) &&& 0xff#64) <<< 32) |||
    (((d >>> 32) &&& 0xff#64) <<< 24) ||| (((d >>> 40) &&& 0xff#64) <<< 16) |||
    (((d >>> 48) &&& 0xff#64) <<< 8) ||| (((d >>> 56) &&& 0xff#64) <<< 0)

@[expose] def simdRev64_128 (v : BitVec 128) : BitVec 128 :=
  Arm64.rev64 (v.extractLsb' 64 64) ++ Arm64.rev64 (v.truncate 64)

theorem simdRev64Word_fold (d : BitVec 64) :
    0#64 ||| (((d >>> 0) &&& 0xff#64) <<< 56) ||| (((d >>> 8) &&& 0xff#64) <<< 48) |||
      (((d >>> 16) &&& 0xff#64) <<< 40) ||| (((d >>> 24) &&& 0xff#64) <<< 32) |||
      (((d >>> 32) &&& 0xff#64) <<< 24) ||| (((d >>> 40) &&& 0xff#64) <<< 16) |||
      (((d >>> 48) &&& 0xff#64) <<< 8) ||| (((d >>> 56) &&& 0xff#64) <<< 0) = simdRev64Word d := rfl

theorem simdRev64Word_eq_rev64 (d : BitVec 64) : simdRev64Word d = Arm64.rev64 d := by
  unfold simdRev64Word Arm64.rev64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem simdRev64_pair_eq (v : BitVec 128) :
    Arm64.rev64 (v.extractLsb' 64 64) ++ Arm64.rev64 (v.truncate 64) = simdRev64_128 v := rfl

theorem mask64_ff_eq : (1#64 <<< 8) - 1#64 = 0xff#64 := rfl

private theorem word128_leBytes64_pair (w0 w1 : BitVec 64) :
    Arm64.word128OfBytesLE (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 0 = w1 ++ w0 := by
  rw [← AtomSep.Pure.leBytes128_append w1 w0, AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem leBytes128_simdRev64_pair (w0 w1 : BitVec 64) :
    Arm64.leBytes128 (simdRev64_128 (Arm64.word128OfBytesLE (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 0)) =
      toBEBytes 8 w0 ++ toBEBytes 8 w1 := by
  rw [word128_leBytes64_pair]
  have htr : (w1 ++ w0).truncate 64 = w0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]
  have hex : (w1 ++ w0).extractLsb' 64 64 = w1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(64 + i < 64) by omega]
  unfold simdRev64_128
  rw [htr, hex, AtomSep.Pure.leBytes128_append, leBytes64_rev64_eq_toBEBytes_8,
      leBytes64_rev64_eq_toBEBytes_8]

theorem sha512StateBytes_rev64_quad_eq (st : List.Vector (BitVec 64) 8) :
    (Arm64.leBytes128 (simdRev64_128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 0 32) 0)) ++
     Arm64.leBytes128 (simdRev64_128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 0 32) 16))) ++
    (Arm64.leBytes128 (simdRev64_128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 32 32) 0)) ++
     Arm64.leBytes128 (simdRev64_128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 32 32) 16))) =
    st.toList.flatMap (toBEBytes 8) := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  have hsb : sha512StateBytes ⟨[w0, w1, w2, w3, w4, w5, w6, w7], hl⟩ =
      ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3)) ++
      ((leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) := by
    simp [sha512StateBytes, List.append_assoc]
  rw [hsb]
  have hp_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
  have hrs0 : AtomSep.Pure.readSlice
      (((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3)) ++
       ((leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7))) 0 32 =
      (leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_zero, List.take_append_of_le_length (by simp [hp_len]),
        List.take_of_length_le (by simp [hp_len])]
  have hrs32 : AtomSep.Pure.readSlice
      (((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3)) ++
       ((leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7))) 32 32 =
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7) := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_append_of_le_length (by simp [hp_len]),
        List.drop_eq_nil_of_le (by simp [hp_len]), List.nil_append,
        List.take_of_length_le (by simp [hp_len])]
  have hw0 (a b c d : BitVec 64) :
      word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 0 =
        word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ _) 0),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hp_len]),
        List.drop_zero, List.take_append_of_le_length (by simp [hp_len]),
        List.take_of_length_le (by simp [hp_len])]
  have hw16 (a b c d : BitVec 64) :
      word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 16 =
        word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ _) 16),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hp_len]),
        List.drop_append_of_le_length (by simp [hp_len]),
        List.drop_eq_nil_of_le (by simp [hp_len]), List.nil_append,
        List.take_of_length_le (by simp [hp_len])]
  rw [hrs0, hrs32, hw0, hw16, hw0, hw16,
      leBytes128_simdRev64_pair, leBytes128_simdRev64_pair,
      leBytes128_simdRev64_pair, leBytes128_simdRev64_pair]
  change _ = [w0, w1, w2, w3, w4, w5, w6, w7].flatMap (toBEBytes 8)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

scoped macro "norm_rev64" : tactic =>
  `(tactic| simp only [Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, List.range',
      List.forIn_cons, List.forIn_nil, List.forIn'_cons, List.forIn'_nil,
      Id.run, Pure.pure, Bind.bind, pure, bind, mask64_ff_eq,
      simdRev64Word_fold, simdRev64Word_eq_rev64, simdRev64_pair_eq])

scoped macro "step_simd " hcs:ident hsimd:ident : term =>
  `(simd_ch $hcs ⟨$hsimd.1, $hsimd.2.1, $hsimd.2.2.1, $hsimd.2.2.2.1,
    $hsimd.2.2.2.2.1, $hsimd.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.2⟩)

scoped macro "keep_simd " hsimd:ident : term =>
  `(⟨$hsimd.1, $hsimd.2.1, $hsimd.2.2.1, $hsimd.2.2.2.1,
    $hsimd.2.2.2.2.1, $hsimd.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.2⟩)

theorem intro_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {r : MachineRegs} [LibsignalBinary.Proofs.Protocol.CryptoHmacInit.FindRegsOwn P r]
    {post : BitVec 64 → SepProp}
    (h : let _rbCur := r; Reaches onExit pc P post) :
    Reaches onExit pc P post := h

/-- Saved callee-saved GPRs + `(x29, x30)` at `[sp + 1152 .. sp + 1248)` (`sp = rbOrig.sp - 1248`). -/
@[expose] def VerifySigSavedRegs (sp : BitVec 64) (rbOrig : MachineRegs) : SepProp :=
  ptsTo (sp + 1152#64) .full (leBytes64 rbOrig.x29 ++ leBytes64 rbOrig.x30) ∗
  ptsTo (sp + 1168#64) .full (leBytes64 rbOrig.x28 ++ leBytes64 rbOrig.x27) ∗
  ptsTo (sp + 1184#64) .full (leBytes64 rbOrig.x26 ++ leBytes64 rbOrig.x25) ∗
  ptsTo (sp + 1200#64) .full (leBytes64 rbOrig.x24 ++ leBytes64 rbOrig.x23) ∗
  ptsTo (sp + 1216#64) .full (leBytes64 rbOrig.x22 ++ leBytes64 rbOrig.x21) ∗
  ptsTo (sp + 1232#64) .full (leBytes64 rbOrig.x20 ++ leBytes64 rbOrig.x19)

theorem fp1152_sub144 (sp : BitVec 64) : (sp + 1152#64) - 144#64 = sp + 1008#64 := by bv_omega

theorem reaches_eq_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (h : A = B) (heq : P = (A ∗ R)) (hcont : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post := by
  rw [heq, h]; exact hcont

theorem uninit_split_at (sp : BitVec 64) (off m n : Nat)
    (hbnd : sp.toNat + (off + m + n) ≤ 2 ^ 64) :
    ptsToUninit (sp + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (sp + BitVec.ofNat 64 off) m ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + m)) n) := by
  have ha : sp + BitVec.ofNat 64 (off + m) =
      (sp + BitVec.ofNat 64 off) + BitVec.ofNat 64 m := by bv_omega
  rw [ha, ptsToUninit_add (addr := sp + BitVec.ofNat 64 off) (m := m) (n := n) (by bv_omega)]

theorem uninit_split_to (sp : BitVec 64) (off m off2 n tot : Nat)
    (hoff2 : off + m = off2) (htot : m + n = tot)
    (hbnd : sp.toNat + (off + tot) ≤ 2 ^ 64) :
    ptsToUninit (sp + BitVec.ofNat 64 off) tot =
      (ptsToUninit (sp + BitVec.ofNat 64 off) m ∗
       ptsToUninit (sp + BitVec.ofNat 64 off2) n) := by
  subst hoff2; subst htot; exact uninit_split_at sp off m n (by omega)

scoped macro "split_uninit " sp:ident off:num m:num n:num : tactic => do
  let off2 := Lean.Syntax.mkNumLit (toString (off.getNat + m.getNat))
  let tot := Lean.Syntax.mkNumLit (toString (m.getNat + n.getNat))
  `(tactic| sep_rw [Entails.of_eq (uninit_split_to $sp $off $m $off2 $n $tot rfl rfl (by omega))])

scoped macro "merge_uninit " sp:ident off:num m:num n:num : tactic => do
  let off2 := Lean.Syntax.mkNumLit (toString (off.getNat + m.getNat))
  let tot := Lean.Syntax.mkNumLit (toString (m.getNat + n.getNat))
  `(tactic| refine reaches_eq_frame (uninit_split_to $sp $off $m $off2 $n $tot rfl rfl
      (by omega)).symm (by sep_perm) ?_)

theorem merge_all1152 (sp : BitVec 64) (hbnd : sp.toNat + 1152 ≤ 2 ^ 64) :
    (ptsToUninit sp 4 ∗ ptsToUninit (sp + 4#64) 4 ∗ ptsToUninit (sp + 8#64) 8 ∗
     ptsToUninit (sp + 16#64) 384 ∗ ptsToUninit (sp + 400#64) 160 ∗
     ptsToUninit (sp + 560#64) 208 ∗ ptsToUninit (sp + 768#64) 32 ∗
     ptsToUninit (sp + 800#64) 160 ∗ ptsToUninit (sp + 960#64) 32 ∗
     ptsToUninit (sp + 992#64) 16 ∗ ptsToUninit (sp + 1008#64) 32 ∗
     ptsToUninit (sp + 1040#64) 32 ∗ ptsToUninit (sp + 1072#64) 32 ∗
     ptsToUninit (sp + 1104#64) 32 ∗ ptsToUninit (sp + 1136#64) 16) =
    ptsToUninit sp 1152 := by
  have h0 : sp = sp + 0#64 := (BitVec.add_zero sp).symm
  conv_lhs => enter [1, 1]; rw [h0]
  repeat rw [← sepConj_assoc]
  rw [← uninit_split_at sp 0 4 4 (by omega),
      ← uninit_split_at sp 0 8 8 (by omega),
      ← uninit_split_at sp 0 16 384 (by omega),
      ← uninit_split_at sp 0 400 160 (by omega),
      ← uninit_split_at sp 0 560 208 (by omega),
      ← uninit_split_at sp 0 768 32 (by omega),
      ← uninit_split_at sp 0 800 160 (by omega),
      ← uninit_split_at sp 0 960 32 (by omega),
      ← uninit_split_at sp 0 992 16 (by omega),
      ← uninit_split_at sp 0 1008 32 (by omega),
      ← uninit_split_at sp 0 1040 32 (by omega),
      ← uninit_split_at sp 0 1072 32 (by omega),
      ← uninit_split_at sp 0 1104 32 (by omega),
      ← uninit_split_at sp 0 1136 16 (by omega), ← h0]

theorem demote_full_frame_1248 (sp : BitVec 64) (rbOrig : MachineRegs)
    (hbnd : sp.toNat + 1248 ≤ 2 ^ 64) :
    (ptsToUninit sp 1152 ∗ VerifySigSavedRegs sp rbOrig) ⊢ |==> ptsToUninit sp 1248 := by
  set base := sp + 1152#64
  have hbase_bnd : base.toNat + 96 ≤ 2 ^ 64 := by dsimp [base]; bv_omega
  have hl16 (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
  have hm_saved : VerifySigSavedRegs sp rbOrig =
      ptsTo base .full
        (((((leBytes64 rbOrig.x29 ++ leBytes64 rbOrig.x30) ++
            (leBytes64 rbOrig.x28 ++ leBytes64 rbOrig.x27)) ++
           (leBytes64 rbOrig.x26 ++ leBytes64 rbOrig.x25)) ++
          (leBytes64 rbOrig.x24 ++ leBytes64 rbOrig.x23)) ++
         (leBytes64 rbOrig.x22 ++ leBytes64 rbOrig.x21) ++
         (leBytes64 rbOrig.x20 ++ leBytes64 rbOrig.x19)) := by
    unfold VerifySigSavedRegs
    have ha1 : sp + 1168#64 = base + 16#64 := by dsimp [base]; bv_omega
    have ha2 : sp + 1184#64 = base + 32#64 := by dsimp [base]; bv_omega
    have ha3 : sp + 1200#64 = base + 48#64 := by dsimp [base]; bv_omega
    have ha4 : sp + 1216#64 = base + 64#64 := by dsimp [base]; bv_omega
    have ha5 : sp + 1232#64 = base + 80#64 := by dsimp [base]; bv_omega
    rw [ha1, ha2, ha3, ha4, ha5, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ptsTo_merge_at base .full _ _ 16 rfl (by rw [hl16]; omega),
        ptsTo_merge_at base .full _ _ 32 (by simp [hl16]) (by rw [hl16]; omega),
        ptsTo_merge_at base .full _ _ 48 (by simp [hl16]) (by rw [hl16]; omega),
        ptsTo_merge_at base .full _ _ 64 (by simp [hl16]) (by rw [hl16]; omega),
        ptsTo_merge_at base .full _ _ 80 (by simp [hl16]) (by rw [hl16]; omega)]
  rw [hm_saved]
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_demote_eq base _ (n := 96) (by simp [hl16]))) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_))
  rw [← ptsToUninit_add (addr := sp) (m := 1152) (n := 96) (by omega)]

theorem merge_4x32 (base : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8))
    (h0 : b0.length = 32) (h1 : b1.length = 32) (h2 : b2.length = 32) (h3 : b3.length = 32)
    (hbnd : base.toNat + 128 ≤ 2 ^ 64) :
    (ptsTo base .full b0 ∗ ptsTo (base + 32#64) .full b1 ∗
     ptsTo (base + 64#64) .full b2 ∗ ptsTo (base + 96#64) .full b3) =
    ptsTo base .full (b0 ++ b1 ++ b2 ++ b3) := by
  rw [← sepConj_assoc, ← sepConj_assoc,
      ptsTo_merge_at base .full b0 b1 32 h0 (by omega),
      ptsTo_merge_at base .full (b0 ++ b1) b2 64 (by simp [h0, h1]) (by omega),
      ptsTo_merge_at base .full (b0 ++ b1 ++ b2) b3 96 (by simp [h0, h1, h2]) (by omega)]

theorem cat4_32_eq {bs : List (BitVec 8)} (h : bs.length = 128) :
    bs.take 32 ++ (bs.drop 32).take 32 ++ (bs.drop 64).take 32 ++ (bs.drop 96).take 32 = bs := by
  have hc1 : bs.take 32 ++ (bs.drop 32).take 32 = bs.take 64 := by
    have htd := List.take_append_drop 32 (bs.take 64); rw [List.take_take, List.drop_take] at htd; exact htd
  have hc2 : bs.take 64 ++ (bs.drop 64).take 32 = bs.take 96 := by
    have htd := List.take_append_drop 64 (bs.take 96); rw [List.take_take, List.drop_take] at htd; exact htd
  have hc3 : bs.take 96 ++ (bs.drop 96).take 32 = bs := by
    rw [List.take_of_length_le (by simp [h] : (bs.drop 96).length ≤ 32), List.take_append_drop]
  rw [hc1, hc2, hc3]

private theorem cat3_32_16_eq {pref112 : List (BitVec 8)} (_h : pref112.length = 112)
    (tail16 : List (BitVec 8)) :
    (pref112.take 96).take 32 ++ ((pref112.take 96).drop 32).take 32 ++
      ((pref112.take 96).drop 64).take 32 ++ (pref112.drop 96 ++ tail16) =
    pref112 ++ tail16 := by
  have h1 : (pref112.take 96).take 32 = pref112.take 32 := List.take_take
  have h2 : ((pref112.take 96).drop 32).take 32 = (pref112.drop 32).take 32 := by
    rw [List.drop_take]; simp [List.take_take]
  have h3 : ((pref112.take 96).drop 64).take 32 = (pref112.drop 64).take 32 := by
    rw [List.drop_take]; simp [List.take_take]
  have hc1 : pref112.take 32 ++ (pref112.drop 32).take 32 = pref112.take 64 := by
    have htd := List.take_append_drop 32 (pref112.take 64); rw [List.take_take, List.drop_take] at htd; exact htd
  have hc2 : pref112.take 64 ++ (pref112.drop 64).take 32 = pref112.take 96 := by
    have htd := List.take_append_drop 64 (pref112.take 96); rw [List.take_take, List.drop_take] at htd; exact htd
  rw [h1, h2, h3, hc1, hc2, ← List.append_assoc, List.take_append_drop]

@[local simp] private theorem writeSlice_length_eq (bs v : List (BitVec 8)) (off : Nat) :
    (AtomSep.Pure.writeSlice bs off v).length =
      min off bs.length + v.length + (bs.length - (off + v.length)) := by
  unfold AtomSep.Pure.writeSlice; simp [Nat.add_assoc]

private theorem writeSlice_sClamped_eq {sigBs : List (BitVec 8)} (hs : sigBs.length = 64)
    (b : BitVec 8) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice (List.replicate 32 0#8) 31 [b])
        0 (Arm64.leBytes128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice sigBs 32 16) 0)))
      15 (Arm64.leBytes128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice sigBs 47 16) 0)) =
    (sigBs.drop 32).take 31 ++ [b] := by
  rw [readSlice_16 32 (by omega), readSlice_16 47 (by omega)]
  set p0 := (sigBs.drop 32).take 16
  set p1 := (sigBs.drop 47).take 16
  have hp0 : p0.length = 16 := by simp [p0, hs]
  have hp1 : p1.length = 16 := by simp [p1, hs]
  unfold AtomSep.Pure.writeSlice
  have hw1 : (List.replicate 32 0#8).take 31 ++ [b] ++ (List.replicate 32 0#8).drop (31 + [b].length) =
      List.replicate 31 0#8 ++ [b] := by simp
  have hw2 : (List.replicate 31 0#8 ++ [b]).take 0 ++ p0 ++
      (List.replicate 31 0#8 ++ [b]).drop (0 + p0.length) =
      p0 ++ (List.replicate 15 0#8 ++ [b]) := by
    rw [hp0, List.take_zero, List.nil_append, Nat.zero_add,
        List.drop_append_of_le_length (by simp)]; simp
  have htake15 : (p0 ++ (List.replicate 15 0#8 ++ [b])).take 15 = (sigBs.drop 32).take 15 := by
    rw [List.take_append_of_le_length (by omega)]; simp [p0, List.take_take]
  have hdrop31 : (p0 ++ (List.replicate 15 0#8 ++ [b])).drop (15 + p1.length) = [b] := by
    rw [hp1, show (15 : Nat) + 16 = 31 from rfl,
        ← List.append_assoc, List.drop_append_of_le_length (by simp [hp0])]; simp [hp0]
  rw [hw1, hw2, htake15, hdrop31]
  have htd := List.take_append_drop 15 ((sigBs.drop 32).take 31)
  rw [List.take_take, show min 15 31 = 15 from rfl,
      List.drop_take, List.drop_drop, show (32 : Nat) + 15 = 47 from rfl,
      show (31 : Nat) - 15 = 16 from rfl] at htd
  rw [htd]

theorem buf128_byte127_eq {rem bufPad : List (BitVec 8)} {pos : Nat}
    (hpos : pos < 128) (hrem : rem.length = pos) (hpad : bufPad.length = 127 - pos) :
    (AtomSep.Pure.readSlice (((rem ++ bufPad ++ [BitVec.ofNat 8 pos]).drop 96).take 32) 31 1)[0]?.getD 0#8 =
      BitVec.ofNat 8 pos := by
  set pref127 := rem ++ bufPad
  have hp127 : pref127.length = 127 := by simp [pref127, hrem, hpad]; omega
  unfold AtomSep.Pure.readSlice
  rw [List.take_of_length_le (by simp [pref127, hrem, hpad]; omega :
        ((pref127 ++ [BitVec.ofNat 8 pos]).drop 96).length ≤ 32),
      List.drop_drop, show (96 : Nat) + 31 = pref127.length by omega,
      List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rfl

private theorem w8_clamp7f_trunc (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b &&& 0x7f#32)) =
    b &&& 0x7f#8 := by
  ext i hi; simp

/-! ## 2. Reusable Early-False Epilogue (`+0x418`) -/

set_option maxHeartbeats 400000 in
theorem verify_sig_epilogue_418_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Rkeep : SepProp} [SepPersistent ctx] (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl)
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hsimd : Simd8Eq rb rbOrig) :
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x418#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 1248#64) 8192 ∗
       ptsToUninit (rbOrig.sp - 1248#64) 1152 ∗
       VerifySigSavedRegs (rbOrig.sp - 1248#64) rbOrig ∗ Rkeep)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
        ctx ∗ regsOwn rb' ∗ StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = 0#64⌝ ∗ Rkeep) := by
  have hsp_lt := rbOrig.sp.isLt
  have hsp_al1 : ((rbOrig.sp - 1248#64) + 1152#64).toNat % 16 = 0 := by bv_omega
  have hrb : { rb with sp := rbOrig.sp - 1248#64 } = rb := by cases rb; subst hsp_rb; rfl
  rw [← hrb]; unfold VerifySigSavedRegs
  sym_block to 0x438
  refine reaches_bupd_frame (demote_full_frame_1248 (rbOrig.sp - 1248#64) rbOrig (by bv_omega))
    (by unfold VerifySigSavedRegs; sep_perm) ?_
  sym_stack_free; sym_step
  refine reachesAt_reg ?_ (by sep_frame)
  exact csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd

/-! ## 3. Final SHA-512 Compression + XEdDSA Equation (`+0x2d8 .. +0x438`) -/

set_option maxHeartbeats 400000 in
private theorem verify_sig_from_3b0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Rkeep : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (sigPtr : BitVec 64) (dqSig : Dfrac) (sigBs digBs : List (BitVec 8))
    (Apt : EdPoint) (negPt : List.Vector (BitVec 8) 160)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hRepNeg : Rep negPt (edNeg Apt))
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64)
    (hx23 : rb.x23 = (rbOrig.sp - 1248#64) + 800#64)
    (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64)
    (hsimd : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    let hNat := leBytesToNat digBs % edOrderL
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let sNat := leBytesToNat sClamped % edOrderL
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x3b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 8192 ∗ ptsToUninit sp 4 ∗
       ptsTo (sp + 4#64) .full (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) ∗
       ptsTo (sp + 8#64) .full (leBytes64 sigPtr) ∗ ptsToUninit (sp + 16#64) 384 ∗
       ptsTo (sp + 400#64) .full negPt.toList ∗ ptsToUninit (sp + 560#64) 208 ∗
       ptsTo (sp + 768#64) .full (natToLeBytes 32 hNat) ∗
       ptsTo (sp + 800#64) .full (List.replicate 32 0#8) ∗
       ptsToUninit (sp + 832#64) 16 ∗ ptsToUninit (sp + 848#64) 16 ∗
       ptsToUninit (sp + 864#64) 16 ∗ ptsToUninit (sp + 880#64) 16 ∗
       ptsToUninit (sp + 896#64) 16 ∗ ptsToUninit (sp + 912#64) 16 ∗
       ptsToUninit (sp + 928#64) 64 ∗ ptsToUninit (sp + 992#64) 16 ∗
       ptsToUninit (sp + 1008#64) 32 ∗ ptsToUninit (sp + 1040#64) 32 ∗
       ptsToUninit (sp + 1072#64) 32 ∗ ptsToUninit (sp + 1104#64) 32 ∗
       ptsToUninit (sp + 1136#64) 16 ∗
       VerifySigSavedRegs sp rbOrig ∗ ptsTo sigPtr dqSig sigBs ∗ Rkeep)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ regsOwn rb' ∗ StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) ==
                      sigBs.take 32 then 1#64 else 0#64⌝ ∗
        ptsTo sigPtr dqSig sigBs ∗ Rkeep) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hcode_cteq : ctx ⊢ CodeAtomLoaded ctEqAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v3d4 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x3d4
  have v3e8 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x3e8
  have v3f4 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x3f4
  have v400 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x400
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_al1 : (sp + 1152#64).toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with sp := sp, x23 := sp + 800#64, x29 := sp + 1152#64 } = rb := by
    dsimp only [sp]; cases rb; subst hsp_rb hx23 hx29; rfl
  rw [← hrb]
  sym_block to 0x3d4
  rw [w8_clamp7f_trunc, writeSlice_sClamped_eq hsig64, fp1152_sub144]
  set sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
  have hscl32 : sClamped.length = 32 := by simp [sClamped, hsig64]
  let sClampedVec : List.Vector (BitVec 8) 32 := ⟨sClamped, hscl32⟩
  have h800_32 : (sp + 800#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1008_32 : (sp + 1008#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [show sClamped = sClampedVec.toList from rfl]
  sym_call (hscalarMod (sp + 800#64) (sp + 1008#64) sClampedVec)
  rw [show sClampedVec.toList = sClamped from rfl]
  have hsimd := step_simd hcs hsimd
  split_uninit sp 928 32 32
  merge_uninit sp 800 32 16
  merge_uninit sp 800 48 16
  merge_uninit sp 800 64 16
  merge_uninit sp 800 80 16
  merge_uninit sp 800 96 16
  merge_uninit sp 800 112 16
  merge_uninit sp 800 128 32
  sym_block to 0x3e8
  rw [fp1152_sub144]
  let hScalarVec : List.Vector (BitVec 8) 32 :=
    ⟨natToLeBytes 32 (leBytesToNat digBs % edOrderL), by simp [natToLeBytes]⟩
  let sScalarVec : List.Vector (BitVec 8) 32 :=
    ⟨natToLeBytes 32 (leBytesToNat sClampedVec.toList % edOrderL), by simp [natToLeBytes]⟩
  obtain ⟨hh_eq, hh_255⟩ := leBytesToNat_natToLeBytes_mod_edOrderL (leBytesToNat digBs)
  obtain ⟨hs_eq, hs_255⟩ := leBytesToNat_natToLeBytes_mod_edOrderL (leBytesToNat sClamped)
  have hh_lt : leBytesToNat hScalarVec.toList < 2 ^ 255 := hh_255
  have hs_lt : leBytesToNat sScalarVec.toList < 2 ^ 255 := hs_255
  have h400_al : (sp + 400#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h400_bnd : (sp + 400#64).toNat + 160 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h800_al : (sp + 800#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h800_160 : (sp + 800#64).toNat + 160 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [show natToLeBytes 32 (leBytesToNat digBs % edOrderL) = hScalarVec.toList from rfl,
      show natToLeBytes 32 (leBytesToNat sClamped % edOrderL) = sScalarVec.toList from rfl]
  sym_call (hdsmb (sp + 768#64) (sp + 400#64) (sp + 1008#64) (sp + 800#64)
    .full .full .full hScalarVec negPt (edNeg Apt) sScalarVec)
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨rPt, hRepR⟩
  change Rep rPt (edAdd (edSmul (leBytesToNat (natToLeBytes 32 (leBytesToNat digBs % edOrderL))) (edNeg Apt))
    (edSmul (leBytesToNat (natToLeBytes 32 (leBytesToNat sClamped % edOrderL))) edBasepoint)) at hRepR
  rw [hh_eq, hs_eq] at hRepR
  set Rcheck := edAdd (edSmul (leBytesToNat digBs % edOrderL) (edNeg Apt))
    (edSmul (leBytesToNat sClamped % edOrderL) edBasepoint)
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1008#64) _ (by simp [sScalarVec, natToLeBytes] : sScalarVec.toList.length = 32)) (by sep_perm) ?_
  sym_block to 0x3f4
  rw [fp1152_sub144]
  sym_call (hcompress (sp + 800#64) (sp + 1008#64) .full rPt Rcheck)
  have hsimd := step_simd hcs hsimd
  have hsig_split : ptsTo sigPtr dqSig sigBs =
      (ptsTo sigPtr dqSig (sigBs.take 32) ∗ ptsTo (sigPtr + 32#64) dqSig (sigBs.drop 32)) := by
    rw [ptsTo_merge_at sigPtr dqSig (sigBs.take 32) (sigBs.drop 32) 32
      (by simp [hsig64]) (by simp [hsig64]; omega), List.take_append_drop]
  sep_rw [Entails.of_eq hsig_split]
  sym_block to 0x400
  rw [fp1152_sub144]
  have henc32 : (encodeEd Rcheck).length = 32 := by unfold encodeEd; simp [natToLeBytes]
  have hcapR32 : (sigBs.take 32).length = 32 := by simp [hsig64]
  have hsig32_bnd : sigPtr.toNat + 32 ≤ 2 ^ 64 := by omega
  sym_call (ct_eq_32_atom_ok (sp + 1008#64) sigPtr .full dqSig (encodeEd Rcheck) (sigBs.take 32)
    hpl hcode_cteq hbb)
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨hct_ret⟩
  refine reaches_eq_frame hsig_split.symm (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 4#64)
    (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 8#64) (leBytes64 sigPtr) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 400#64) _ negPt.toList_length) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 768#64) _ (by simp [hScalarVec, natToLeBytes] : hScalarVec.toList.length = 32)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 800#64) _ rPt.toList_length) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1008#64) _ henc32) (by sep_perm) ?_
  refine reaches_eq_frame (merge_all1152 sp (by omega)) (by sep_perm) ?_
  unfold VerifySigSavedRegs
  sym_block to 0x40c
  sym_step
  sym_block to 0x438
  refine reaches_bupd_frame (demote_full_frame_1248 sp rbOrig (by dsimp [sp]; bv_omega))
    (by unfold VerifySigSavedRegs; sep_perm) ?_
  dsimp only [sp]; sym_stack_free; sym_step
  refine reachesAt_reg ?_ ?_
  · exact csp_of_keep (by bv_omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd
  · rw [hct_ret]; cases (encodeEd Rcheck == sigBs.take 32) <;> sep_frame

set_option maxHeartbeats 400000 in
private theorem verify_sig_from_328_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Rkeep : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (sigPtr : BitVec 64) (dqSig : Dfrac) (sigBs : List (BitVec 8))
    (Apt : EdPoint) (negPt : List.Vector (BitVec 8) 160)
    (stFin : List.Vector (BitVec 64) 8)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hRepNeg : Rep negPt (edNeg Apt))
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hx20 : rb.x20 = (rbOrig.sp - 1248#64) + 928#64)
    (hx23 : rb.x23 = (rbOrig.sp - 1248#64) + 800#64) (hx25 : rb.x25 = 0#64)
    (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64)
    (hsimd : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    let hNat := leBytesToNat (stFin.toList.flatMap (toBEBytes 8)) % edOrderL
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let sNat := leBytesToNat sClamped % edOrderL
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x328#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 8192 ∗ ptsToUninit sp 4 ∗
       ptsTo (sp + 4#64) .full (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) ∗
       ptsTo (sp + 8#64) .full (leBytes64 sigPtr) ∗ ptsToUninit (sp + 16#64) 384 ∗
       ptsTo (sp + 400#64) .full negPt.toList ∗ ptsToUninit (sp + 560#64) 240 ∗
       ptsToUninit (sp + 800#64) 128 ∗
       ptsTo (sp + 928#64) .full (sha512StateBytes stFin) ∗ ptsToUninit (sp + 992#64) 16 ∗
       ptsToUninit (sp + 1008#64) 128 ∗ ptsToUninit (sp + 1136#64) 16 ∗
       VerifySigSavedRegs sp rbOrig ∗ ptsTo sigPtr dqSig sigBs ∗ Rkeep)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ regsOwn rb' ∗ StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) ==
                      sigBs.take 32 then 1#64 else 0#64⌝ ∗
        ptsTo sigPtr dqSig sigBs ∗ Rkeep) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v3ac := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x3ac
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with
      sp := sp, x20 := sp + 928#64, x23 := sp + 800#64,
      x25 := 0#64, x29 := sp + 1152#64 } = rb := by
    dsimp only [sp]
    cases rb; subst hsp_rb hx20 hx23 hx25 hx29; rfl
  rw [← hrb]
  have ha1040 : sp + 1040#64 = (sp + 1008#64) + 32#64 := by dsimp [sp]; bv_omega
  split_uninit sp 800 16 112
  split_uninit sp 816 16 96
  split_uninit sp 832 16 80
  split_uninit sp 848 16 64
  split_uninit sp 864 16 48
  split_uninit sp 880 16 32
  split_uninit sp 896 16 16
  split_uninit sp 912 15 1
  split_uninit sp 1008 32 96
  split_uninit sp 1040 32 64
  split_uninit sp 1072 32 32
  sym_block to 0x348
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 927#64) [BitVec.truncate 8 0#64] (n := 1) rfl) (by sep_perm) ?_
  merge_uninit sp 912 15 1
  sym_block to 0x3a4
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1008#64) (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1040#64) (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  sym_block to 0x3ac
  norm_rev64
  set digBs := stFin.toList.flatMap (toBEBytes 8)
  have hdig64 : digBs.length = 64 := by
    dsimp only [digBs]; rw [← sha512StateBytes_rev64_quad_eq]; simp [AtomSep.Pure.leBytes128_length]
  have hm_dig64 :
      (ptsTo (sp + 1008#64) .full
         (leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 0 32) 0)) ++
          leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 0 32) 16))) ∗
       ptsTo (sp + 1040#64) .full
         (leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 32 32) 0)) ++
          leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 32 32) 16)))) =
      ptsTo (sp + 1008#64) .full digBs := by
    rw [ha1040, ptsTo_merge_at (sp + 1008#64) .full _ _ 32
      (by simp [AtomSep.Pure.leBytes128_length])
      (by simp [AtomSep.Pure.leBytes128_length]; dsimp [sp]; bv_omega),
      sha512StateBytes_rev64_quad_eq]
  refine reaches_eq_frame hm_dig64 (by sep_perm) ?_
  split_uninit sp 560 208 32
  let digVec : List.Vector (BitVec 8) 64 := ⟨digBs, hdig64⟩
  rw [fp1152_sub144]
  have h768_bnd : (sp + 768#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1008_64 : (sp + 1008#64).toNat + 64 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [show digBs = digVec.toList from rfl]
  sym_call (hscalarWide (sp + 1008#64) (sp + 768#64) .full digVec)
  rw [show digVec.toList = digBs from rfl]
  have hsimd := step_simd hcs hsimd
  have hm800_z32 :
      (ptsTo (sp + 800#64) .full (leBytes128 0#128) ∗
       ptsTo (sp + 816#64) .full (leBytes128 0#128)) =
      ptsTo (sp + 800#64) .full (List.replicate 32 0#8) := by
    have ha : sp + 816#64 = (sp + 800#64) + 16#64 := by dsimp [sp]; bv_omega
    rw [ha, ptsTo_merge_at (sp + 800#64) .full _ _ 16 rfl (by dsimp [sp]; bv_omega)]; rfl
  refine reaches_eq_frame hm800_z32 (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 832#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 848#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 864#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 880#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 896#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 912#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 928#64) _ (sha512StateBytes_length stFin)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1008#64) digBs hdig64) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1072#64) (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1104#64) (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  split_uninit sp 1008 32 32
  apply intro_cur_regs; intro rbCur
  exact Reaches.conseq (Entails.of_eq (by dsimp only [rbCur]; sep_perm)) (fun _ => Entails.rfl)
    (verify_sig_from_3b0_ok rbOrig rbCur sigPtr dqSig sigBs digBs Apt negPt
      hpl hcore hscalarMod hdsmb hcompress hbb
      h1248 hsp16 hsig64 hsig_bnd hRepNeg rfl rfl rfl (keep_simd hsimd))

set_option maxHeartbeats 400000 in
theorem verify_sig_from_2d8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx sha512Inv Rkeep : SepProp} [SepPersistent ctx] {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (rbOrig rb : MachineRegs) (sigPtr : BitVec 64) (dqSig : Dfrac) (sigBs : List (BitVec 8))
    (Apt : EdPoint) (negPt : List.Vector (BitVec 8) 160)
    (stPre : List.Vector (BitVec 64) 8) (pref112 : List (BitVec 8)) (nblk pos : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (h1248 : 1248 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hsig64 : sigBs.length = 64) (hsig_bnd : sigPtr.toNat + 64 ≤ 2 ^ 64)
    (hRepNeg : Rep negPt (edNeg Apt)) (hpref112 : pref112.length = 112)
    (hpos128 : pos < 128) (hnblk_lt : nblk < 2 ^ 64)
    (hsp_rb : rb.sp = rbOrig.sp - 1248#64) (hx20 : rb.x20 = (rbOrig.sp - 1248#64) + 928#64)
    (hx22 : rb.x22 = (BitVec.ofNat 8 pos).zeroExtend 64)
    (hx23 : rb.x23 = (rbOrig.sp - 1248#64) + 800#64) (hx25 : rb.x25 = 0#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 nblk) (hx29 : rb.x29 = (rbOrig.sp - 1248#64) + 1152#64)
    (hsimd : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 1248#64
    let stFin := sha512CompressState stPre (pref112 ++ sha512BitLen128BE (128 * nblk + pos))
    let hNat := leBytesToNat (stFin.toList.flatMap (toBEBytes 8)) % edOrderL
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let sNat := leBytesToNat sClamped % edOrderL
    Reaches onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id + 0x2d8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 8192 ∗ ptsToUninit sp 4 ∗
       ptsTo (sp + 4#64) .full (leBytes32 ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32)) ∗
       ptsTo (sp + 8#64) .full (leBytes64 sigPtr) ∗ ptsToUninit (sp + 16#64) 384 ∗
       ptsTo (sp + 400#64) .full negPt.toList ∗ ptsToUninit (sp + 560#64) 240 ∗
       ptsTo (sp + 800#64) .full pref112 ∗ ptsToUninit (sp + 912#64) 16 ∗
       ptsTo (sp + 928#64) .full (sha512StateBytes stPre) ∗ ptsToUninit (sp + 992#64) 16 ∗
       ptsToUninit (sp + 1008#64) 128 ∗ ptsToUninit (sp + 1136#64) 16 ∗
       VerifySigSavedRegs sp rbOrig ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ ctx ∗ regsOwn rb' ∗ StackBelow rbOrig.sp (1248 + 8192) ∗
        ⌜rb'.x0 = if encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) ==
                      sigBs.take 32 then 1#64 else 0#64⌝ ∗
        ptsTo sigPtr dqSig sigBs ∗ sha512Inv ∗ Rkeep) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v324 := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x324
  have v3ac := hpl.no_veneers publicKeyVerifySigMultipartAtom.id 0x3ac
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 1248#64
  have hsp_1248 : sp.toNat + 1248 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with
      sp := sp, x20 := sp + 928#64, x22 := (BitVec.ofNat 8 pos).zeroExtend 64,
      x23 := sp + 800#64, x25 := 0#64, x26 := BitVec.ofNat 64 nblk,
      x29 := sp + 1152#64 } = rb := by
    dsimp only [sp]
    cases rb; subst hsp_rb hx20 hx22 hx23 hx25 hx26 hx29; rfl
  rw [← hrb]
  have hpref_split : ptsTo (sp + 800#64) .full pref112 =
      (ptsTo (sp + 800#64) .full (pref112.take 96) ∗ ptsTo (sp + 896#64) .full (pref112.drop 96)) := by
    have ha : sp + 896#64 = (sp + 800#64) + 96#64 := by dsimp [sp]; bv_omega
    rw [ha, ptsTo_merge_at (sp + 800#64) .full (pref112.take 96) (pref112.drop 96) 96
      (by simp [hpref112]) (by simp [hpref112]; dsimp [sp]; bv_omega), List.take_append_drop]
  sep_rw [Entails.of_eq hpref_split]
  split_uninit sp 912 8 8
  split_uninit sp 1008 32 96
  split_uninit sp 1040 32 64
  split_uninit sp 1072 32 32
  sym_block to 0x314
  have htr_extr : BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 nblk) >>> 54) =
      BitVec.extractLsb' 54 64 (0#64 ++ BitVec.ofNat 64 nblk) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      htr_extr, bitlen512_extr_eq hnblk_lt hpos128, bitlen512_orr_eq hpos128,
      leBytes64_rev64_eq_toBEBytes_8, leBytes64_rev64_eq_toBEBytes_8]
  have hm_tail32 :
      (ptsTo (sp + 896#64) .full (pref112.drop 96) ∗
       ptsTo (sp + 912#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((8 * (128 * nblk + pos)) / 2 ^ 64))) ∗
       ptsTo (sp + 920#64) .full (toBEBytes 8 (BitVec.ofNat 64 (8 * (128 * nblk + pos))))) =
      ptsTo (sp + 896#64) .full (pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos)) := by
    unfold sha512BitLen128BE
    have ha1 : sp + 912#64 = (sp + 896#64) + 16#64 := by dsimp [sp]; bv_omega
    have ha2 : sp + 920#64 = (sp + 896#64) + 24#64 := by dsimp [sp]; bv_omega
    rw [ha1, ha2, ← sepConj_assoc,
        ptsTo_merge_at (sp + 896#64) .full (pref112.drop 96) _ 16
          (by simp [hpref112]) (by simp [toBEBytes_8_length]; dsimp [sp]; bv_omega),
        ptsTo_merge_at (sp + 896#64) .full _ _ 24 (by simp [hpref112, toBEBytes_8_length])
          (by simp [toBEBytes_8_length]; dsimp [sp]; bv_omega), List.append_assoc]
  refine reaches_eq_frame hm_tail32 (by sep_perm) ?_
  sym_block to 0x324
  set blkFin := pref112 ++ sha512BitLen128BE (128 * nblk + pos)
  have hblkFin_len : blkFin.length = 128 := by simp [blkFin, hpref112]
  have hpair32_tail :
      leBytes128 (word128OfBytesLE (pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos)) 0) ++
        leBytes128 (word128OfBytesLE (pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos)) 16) =
      pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos) := by
    have hl : (pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos)).length = 32 := by simp [hpref112]
    have hd : ((pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos)).drop 16).length ≤ 16 := by simp [hl]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_zero, List.take_of_length_le hd, List.take_append_drop]
  rw [readSlice_pair32 64 (by simp [hpref112]), readSlice_pair32 0 (by simp [hpref112]),
      readSlice_pair32 32 (by simp [hpref112]),
      AtomSep.Pure.readSlice_zero_exact (by simp [sha512BitLen128BE, toBEBytes_8_length] :
        (sha512BitLen128BE (128 * nblk + pos)).length = 16),
      hpair32_tail, List.drop_zero]
  have ha1040 : sp + 1040#64 = (sp + 1008#64) + 32#64 := by dsimp [sp]; bv_omega
  have ha1072 : sp + 1072#64 = (sp + 1008#64) + 64#64 := by dsimp [sp]; bv_omega
  have ha1104 : sp + 1104#64 = (sp + 1008#64) + 96#64 := by dsimp [sp]; bv_omega
  rw [ha1040, ha1072, ha1104]
  refine reaches_eq_frame (merge_4x32 (sp + 1008#64)
    ((pref112.take 96).take 32) (((pref112.take 96).drop 32).take 32)
    (((pref112.take 96).drop 64).take 32) (pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos))
    (by simp [hpref112]) (by simp [hpref112]) (by simp [hpref112])
    (by simp [hpref112]) (by dsimp [sp]; bv_omega)) (by sep_perm) ?_
  rw [cat3_32_16_eq hpref112, fp1152_sub144]
  have h928_al : (sp + 928#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h928_bnd : (sp + 928#64).toNat + 64 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1008_bnd : (sp + 1008#64).toNat + 128 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  sym_call (hsha512 (sp + 928#64) (sp + 1008#64) .full stPre 1 blkFin)
  have hsimd := step_simd hcs hsimd
  rw [chunks128_one hblkFin_len, List.foldl_cons, List.foldl_nil]
  set stFin := sha512CompressState stPre blkFin
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 800#64) _ (by simp [hpref112] : (pref112.take 96).length = 96)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 896#64) _ (by simp [hpref112] :
    (pref112.drop 96 ++ sha512BitLen128BE (128 * nblk + pos)).length = 32)) (by sep_perm) ?_
  merge_uninit sp 800 96 32
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 1008#64) blkFin hblkFin_len) (by sep_perm) ?_
  apply intro_cur_regs; intro rbMid
  exact Reaches.conseq (Entails.of_eq (by dsimp only [rbMid]; sep_perm))
    (fun _ => AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => Entails.of_eq (by sep_perm)))
    (verify_sig_from_328_ok (Rkeep := sha512Inv ∗ Rkeep) rbOrig rbMid sigPtr dqSig sigBs Apt negPt stFin
      hpl hcore hscalarWide hscalarMod hdsmb hcompress hbb
      h1248 hsp16 hsig64 hsig_bnd hRepNeg
      (by simp only [rbMid, sp])
      (by simp only [rbMid, sp])
      (by simp only [rbMid, sp])
      (by simp only [rbMid])
      (by simp only [rbMid, sp])
      (by simpa only [rbMid] using keep_simd hsimd))

end LibsignalBinary.Proofs.Protocol.CoreVerify2b
