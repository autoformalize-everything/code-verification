/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttA
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1

/-!
# ML-KEM-768 Decapsulation Re-encryption Noise Sampling & `NTT` (`Decaps768ReencNoise`)

Proves `step_reenc_noise` (`+0x70ec .. +0x9a8c` of `decapsulate_compressed_key`), covering
`SHAKE256` PRF expansion for nonces `0..6`, `rHat[0..2]` `cbd2` + forward binomial `NTT`,
`e1[0..2]` `cbd2`, and `e2` `cbd2` + stack spill (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoise

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow
  bupd_frame_r ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add regsOwn
)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RelocSite RODataAtomLoaded relocSiteAt
)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 polyNtt samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List keccakSponge)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCbdCtx
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom
  reaches_with_subCtx poly16ToBytes vec32ToBytes vec32SlotsFrom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice with_decaps_subAtom with_decaps_subAtomRel
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (
  ctx_decapsNeon ctx_roCbd ctx_zetas cbd2CstSlots
  step_decaps_memset_uninit step_decaps_keccak2_1f step_decaps_keccak2_1f_single
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttA (nttABaseRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNtt (step_rhat_cbd2_ntt_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1 (
  step_e1_cbd2_loop step_e2_cbd2_and_spill)

/-! ## 1. Stack Splitting, Byte-Slice, Reclamation, & `.rodata` Sub-Placement Helpers -/

private theorem shake256List_length (n : Nat) (msg : List (BitVec 8)) : (shake256List n msg).length = n := by
  simp [shake256List, keccakSponge]

private theorem sp_uninit_split (sp : BitVec 64) (m n k : Nat) (hnk : n + k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 m) (n + k) =
      (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗ ptsToUninit (sp + BitVec.ofNat 64 (m + n)) k) := by
  rw [ptsToUninit_add hnk, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem sp_split (sp : BitVec 64) (m n k mn nk : Nat)
    (hmn : m + n = mn := by decide) (hnk_eq : n + k = nk := by decide) (hnk : n + k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 m) nk =
      (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗ ptsToUninit (sp + BitVec.ofNat 64 mn) k) := by
  subst hmn hnk_eq; rw [ptsToUninit_add hnk, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem sp_off_bnd {sp : BitVec 64} {off len : Nat}
    (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) (hlen : 0 < len := by decide) (hle : off + len ≤ 0x6560 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : sp.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 by apply List.take_of_length_le; simp [hbs], List.take_append_drop]

private theorem coins_pair_sp (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) dq coins =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE coins 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE coins 16))) := by
  conv => lhs; rw [← leBytes128_pair_32 hcoins, ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem coins_msg33_sp (sp : BitVec 64) (off : Nat) {coins : List (BitVec 8)}
    (b : BitVec 8) (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE coins 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE coins 16)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) = ptsTo (sp + BitVec.ofNat 64 off) .full (coins ++ [b]) := by
  conv => rhs; rw [ptsTo_append (by simp [hcoins])]
  rw [hcoins, BitVec.add_assoc, ← BitVec.ofNat_add, coins_pair_sp sp off .full hcoins]; sep_perm

private theorem slicePair_sp (sp : BitVec 64) (off : Nat) (p0 p1 : BitVec 64)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 33#64) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 33#64)) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (keccakSlicePairBytes p0 (coins.length + 1) p1 (coins.length + 1)) := by
  rw [hcoins]; unfold keccakSlicePairBytes
  have h64_len : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => AtomSep.length_leBytes64 _
  rw [ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len])]
  simp only [List.length_append, h64_len, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm

private theorem oct_128_bytes {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    leBytes128 (word128OfBytesLE bs 0) ++ (leBytes128 (word128OfBytesLE bs 16) ++
    (leBytes128 (word128OfBytesLE bs 32) ++ (leBytes128 (word128OfBytesLE bs 48) ++
    (leBytes128 (word128OfBytesLE bs 64) ++ (leBytes128 (word128OfBytesLE bs 80) ++
    (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))))) = bs := by
  repeat rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  apply List.ext_getElem; · simp [hbs]
  intro idx h1 _
  simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, hbs] at h1 ⊢
  split_ifs <;> simp [List.getElem_take, List.getElem_drop] <;> congr 1 <;> omega

private theorem oct_128_ptsTo (sp : BitVec 64) (off : Nat) (dq : Dfrac) {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    ptsTo (sp + BitVec.ofNat 64 off) dq bs =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) dq (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 48)) dq (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) dq (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 80)) dq (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) dq (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 112)) dq (leBytes128 (word128OfBytesLE bs 112))) := by
  conv => lhs; rw [← oct_128_bytes hbs]
  repeat rw [ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_eq (x y : BitVec 64) : Add.add x y = x + y := rfl
local macro "norm_sp" : tactic =>
  `(tactic| ((try simp only [bv64_add_eq]); (try simp only [BitVec.add_assoc]); (try simp only [← BitVec.ofNat_add]); (try simp only [Nat.reduceAdd])))

private theorem rw_sep_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp} (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by norm_sp; sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact Entails.refl _)) hcont

private theorem forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post)
    (hp : P ⊢ ptsTo addr .full bs ∗ R := by norm_sp; sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (hp.trans (Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ _))) hcont

private theorem forget_zero8_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (off : Nat) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 off) 128 ∗ R) post)
    (hp : P ⊢
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 48)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 80)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 112)) .full (leBytes128 0#128)) ∗ R := by
      (try simp only [Nat.reduceAdd]); sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  have hz (k : Nat) (h : word128OfBytesLE (List.replicate 128 0#8) k = 0#128 := by decide) := h
  have ho := (oct_128_ptsTo sp off .full (bs := List.replicate 128 0#8) (by simp)).symm
  rw [hz 0, hz 16, hz 32, hz 48, hz 64, hz 80, hz 96, hz 112] at ho
  refine rw_sep_at ho ?_ hp
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 off) (bs := List.replicate 128 0#8) ?_
  simpa using hcont

private theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp} (hp : P ⊢ regsOwn rb ∗ R)
    (hcont : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hp (hcont rb rfl)

private theorem mono_step {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    {post : BitVec 64 → SepProp} (h : Reaches onExit pc Q post) (hent : P ⊢ Q) : Reaches onExit pc P post :=
  Reaches.mono_pre hent h

private theorem dataBytes_congr_pl {atom : ObjDataAtom} (pl pl' : LinkPlacement)
    {base : BitVec 64} (hnorel : atom.relocs = []) :
    ∀ (fuel off : Nat) (a s : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes atom pl base fuel off a s =
        AtomSep.ObjLink.dataAtomRealizesBytes atom pl' base fuel off a s := by
  intro fuel; induction fuel with
  | zero => intros; rfl
  | succ _ ih =>
    intro off a s; unfold AtomSep.ObjLink.dataAtomRealizesBytes
    split_ifs <;> simp only [relocSiteAt, hnorel, List.find?_nil, ih (off + 1)]

private theorem roData_shiftPlSub {atom : ObjDataAtom} {pl : LinkPlacement} {idx : Nat} {parentId : AtomId} {start : Nat}
    (hnorel : atom.relocs = [] := by rfl) (hne : (atom.id == subRelId idx) = false := by rfl) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (shiftPlSub pl (subRelId idx) parentId start) := by
  have haddr : (shiftPlSub pl (subRelId idx) parentId start).atomAddr atom.id = pl.atomAddr atom.id := by
    simp [shiftPlSub, beq_eq_false_iff_ne.mp hne]
  unfold RODataAtomLoaded AtomSep.ObjLink.dataAtomRealizesSlice; simp only [haddr]
  congr 1; funext slice; rw [dataBytes_congr_pl pl (shiftPlSub pl (subRelId idx) parentId start) hnorel]

private theorem cbdRo_shiftPlSub (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ Decaps768RodataCbdCtx (shiftPlSub pl (subRelId 610) decapsulateNeonAtom.id 0x7240) := by
  have h := ctx_roCbd pl; unfold Decaps768RodataCbdCtx at h ⊢
  repeat rw [← roData_shiftPlSub (pl := pl) (idx := 610) (parentId := decapsulateNeonAtom.id) (start := 0x7240)]
  exact h

private theorem ctx_code_zetas (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateNeonAtom pl ∗ RODataAtomLoaded zetasAtom pl := by
  conv => lhs; rw [AtomSep.pers_dup (Decaps768LoadedCtx pl)]
  exact AtomSep.sepConj_mono (ctx_decapsNeon pl) (ctx_zetas pl)

/-! ## 2. Sub-Atom Slices (`+0x70ec..+0x746c`, `+0x8a30..+0x8c3c`, `+0x92e4..+0x9358`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem win_subslice_eq {xs win sub : List (BitVec 8)} {base wlen off len : Nat}
    (hwin : win = (xs.drop base).take wlen) (hbnd : off + len ≤ wlen)
    (hsub : sub = (win.drop off).take len) :
    sub = (xs.drop (base + off)).take len := by
  rw [hsub, hwin, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem win_call26_word {xs win : List (BitVec 8)} {base wlen off : Nat}
    (hwin : win = (xs.drop base).take wlen) (hbnd : off + 4 ≤ wlen)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off win) &&& 0xfc000000#32 = 0x94000000#32) :
    word32OfBytesLE xs (base + off) &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake : (xs.drop (base + off)).take 4 = (win.drop off).take 4 := by
    rw [hwin, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hw4 : ∀ (ys : List (BitVec 8)) (k : Nat), word32OfBytesLE ys k = word32OfBytesLE ((ys.drop k).take 4) 0 := by
    intro ys k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw4 xs (base + off), htake, ← hw4 win off,
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (word128OfBytesLE bs 0)

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗
             vec16N sp (off + 16) (fun k => f (k + 1)) n

private theorem reaches_uninitSlots16_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post) :
    Reaches onExit pc (uninitSlots sp off 16 n ∗ P) post := by
  induction n generalizing off P with
  | zero => exact h (fun _ => 0#128)
  | succ m ih =>
    dsimp only [uninitSlots]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
      (reaches_uninit16_to_vec fun v =>
        Reaches.mono_pre (by sep_perm)
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P) fun f =>
            Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
              (h (fun k => match k with | 0 => v | k' + 1 => f k'))))

private def reencWin1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x70ec 0x0380
private theorem reencWin1_eq : reencWin1 = (decapsulateNeonAtom.bytes.drop 0x70ec).take 0x0380 := fast_slice_eq rfl rfl
private def reencWin2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8a30 0x020c
private theorem reencWin2_eq : reencWin2 = (decapsulateNeonAtom.bytes.drop 0x8a30).take 0x020c := fast_slice_eq rfl rfl
private def reencWin3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x92e4 0x0078
private theorem reencWin3_eq : reencWin3 = (decapsulateNeonAtom.bytes.drop 0x92e4).take 0x0078 := fast_slice_eq rfl rfl

private def rhatPreBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x70ec 0x0038
private theorem rhatPre_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 341 rhatPreBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x70ec#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x70ec) (len := 0x0038)
    (win_subslice_eq reencWin1_eq (off := 0) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private def rhatPrf01Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x7128 0x00e0
private theorem rhatPrf01_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 342 rhatPrf01Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x7128#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x7128) (len := 0x00e0)
    (win_subslice_eq reencWin1_eq (off := 0x3c) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private def rhatPrf2Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x720c 0x0030
private theorem rhatPrf2_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 343 rhatPrf2Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x720c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x720c) (len := 0x0030)
    (win_subslice_eq reencWin1_eq (off := 0x120) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private def rhatRoBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x7240 0x022c
private def rhatRoRelocs : List RelocSite := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x7240 0x022c
private theorem rhatRo_sub (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtomRel 610 rhatRoBytes rhatRoRelocs) (shiftPlSub pl (subRelId 610) decapsulateNeonAtom.id 0x7240) :=
  codeAtomLoaded_subslice (idx := 610) (start := 0x7240) (len := 0x022c)
    (win_subslice_eq reencWin1_eq (off := 0x154) (by decide) (fast_slice_eq rfl rfl)) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega)
    (by decide) (by decide) (by decide) (by decide)
private def e1PreBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8a30 0x0018
private theorem e1Pre_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 344 e1PreBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8a30#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x8a30) (len := 0x0018)
    (win_subslice_eq reencWin2_eq (off := 0) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private def e1Prf34Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8a4c 0x00f0
private theorem e1Prf34_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 345 e1Prf34Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8a4c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x8a4c) (len := 0x00f0)
    (win_subslice_eq reencWin2_eq (off := 0x1c) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private def e1Prf5Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8b40 0x002c
private theorem e1Prf5_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 346 e1Prf5Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8b40#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x8b40) (len := 0x002c)
    (win_subslice_eq reencWin2_eq (off := 0x110) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private def e1CopyBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8b70 0x00cc
private theorem e1Copy_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 347 e1CopyBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8b70#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x8b70) (len := 0x00cc)
    (win_subslice_eq reencWin2_eq (off := 0x140) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private def e2Prf6Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x92e4 0x0074
private theorem e2Prf6_sub (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 348 e2Prf6Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x92e4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x92e4) (len := 0x0074)
    (win_subslice_eq reencWin3_eq (off := 0) (by decide) (fast_slice_eq rfl rfl)) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

/-! ## 3. Glue Segment Proofs (`+0x70ec..+0x746c`, `+0x8a30..+0x8c3c`, `+0x92e4..+0x935c`) -/

section CallWords
set_option maxHeartbeats 800000
private theorem hw_0x7124 : word32OfBytesLE decapsulateNeonAtom.bytes 0x7124 &&& 0xfc000000#32 = 0x94000000#32 := win_call26_word reencWin1_eq (off := 0x38) (by decide) rfl
private theorem hw_0x7208 : word32OfBytesLE decapsulateNeonAtom.bytes 0x7208 &&& 0xfc000000#32 = 0x94000000#32 := win_call26_word reencWin1_eq (off := 0x11c) (by decide) rfl
private theorem hw_0x723c : word32OfBytesLE decapsulateNeonAtom.bytes 0x723c &&& 0xfc000000#32 = 0x94000000#32 := win_call26_word reencWin1_eq (off := 0x150) (by decide) rfl
private theorem hw_0x8a48 : word32OfBytesLE decapsulateNeonAtom.bytes 0x8a48 &&& 0xfc000000#32 = 0x94000000#32 := win_call26_word reencWin2_eq (off := 0x18) (by decide) rfl
private theorem hw_0x8b3c : word32OfBytesLE decapsulateNeonAtom.bytes 0x8b3c &&& 0xfc000000#32 = 0x94000000#32 := win_call26_word reencWin2_eq (off := 0x10c) (by decide) rfl
private theorem hw_0x8b6c : word32OfBytesLE decapsulateNeonAtom.bytes 0x8b6c &&& 0xfc000000#32 = 0x94000000#32 := win_call26_word reencWin2_eq (off := 0x13c) (by decide) rfl
private theorem hw_0x9358 : word32OfBytesLE decapsulateNeonAtom.bytes 0x9358 &&& 0xfc000000#32 = 0x94000000#32 := win_call26_word reencWin3_eq (off := 0x74) (by decide) rfl
private theorem hrel_0x7124 : relocSiteAt decapsulateNeonAtom.relocs 0x7124 = some { offset := 0x7124, kind := .call26, target := .sym "memset" false, addend := 0 } := rfl
private theorem hrel_0x7208 : relocSiteAt decapsulateNeonAtom.relocs 0x7208 = some { offset := 0x7208, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := rfl
private theorem hrel_0x723c : relocSiteAt decapsulateNeonAtom.relocs 0x723c = some { offset := 0x723c, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := rfl
private theorem hrel_0x8a48 : relocSiteAt decapsulateNeonAtom.relocs 0x8a48 = some { offset := 0x8a48, kind := .call26, target := .sym "memset" false, addend := 0 } := rfl
private theorem hrel_0x8b3c : relocSiteAt decapsulateNeonAtom.relocs 0x8b3c = some { offset := 0x8b3c, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := rfl
private theorem hrel_0x8b6c : relocSiteAt decapsulateNeonAtom.relocs 0x8b6c = some { offset := 0x8b6c, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := rfl
private theorem hrel_0x9358 : relocSiteAt decapsulateNeonAtom.relocs 0x9358 = some { offset := 0x9358, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := rfl
end CallWords

section GlueProofs
set_option diagnostics false
attribute [local irreducible] Decaps768LoadedCtx shake256List

local macro "reg_eq" h:ident : tactic =>
  `(tactic| ((conv => lhs; rw [$h:ident]); (try dsimp only); (try simp only [bv64_add_eq]); (try simp only [BitVec.add_assoc]); try rfl))

/-- `+0x70ec -> +0x7240`: copies `rCoins` to `sp + 0x4b30..0x4b50`, zeroes `0x4b60 (0x600)`, and computes `prf0..2`. -/
private theorem step_reenc_rhat_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {rCoins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr19 : rb.x19 = sp + 0x2ed0#64) (hr22 : rb.x22 = pl.atomAddr zetasAtom.id)
    (hr29 : rb.x29 = sp + 0x6500#64) (hrc : rCoins.length = 32)
    (hNext : ∀ rbK : MachineRegs,
      rbK.sp = sp → rbK.x19 = sp + 0x2ed0#64 → rbK.x22 = pl.atomAddr zetasAtom.id →
      rbK.x23 = sp + 0x4b60#64 → rbK.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x7240#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp cap ∗ ptsTo (sp + 0x1230#64) .full rCoins ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo (sp + 0x4b30#64) .full (leBytes128 (word128OfBytesLE rCoins 0)) ∗
          ptsTo (sp + 0x4b40#64) .full (leBytes128 (word128OfBytesLE rCoins 16)) ∗
          ptsTo (sp + 0x4b50#64) .full [0#8] ∗ ptsToUninit (sp + 0x4b51#64) 15 ∗
          ptsToUninit (sp + 0x4b60#64) 0x600 ∗ ptsTo (sp + 0x5160#64) .full (shake256List 128 (rCoins ++ [2#8])) ∗
          ptsToUninit (sp + 0x51e0#64) 0x580 ∗ ptsToUninit (sp + 0x5800#64) 0x180 ∗
          ptsTo (sp + 0x6000#64) .full (shake256List 128 (rCoins ++ [1#8])) ∗ ptsToUninit (sp + 0x6080#64) 0x2d0 ∗
          ptsTo (sp + 0x6350#64) .full (shake256List 128 (rCoins ++ [0#8])) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x70ec#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ ptsTo (sp + 0x1230#64) .full rCoins ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsToUninit (sp + 0x4b30#64) 0x30 ∗
        ptsToUninit (sp + 0x4b60#64) 0x600 ∗ ptsToUninit (sp + 0x5160#64) 0x600 ∗
        ptsToUninit (sp + 0x5800#64) 0x180 ∗ ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ R) post := by
  rw [show rb = { rb with sp := sp, x19 := sp + 0x2ed0#64, x22 := pl.atomAddr zetasAtom.id, x29 := sp + 0x6500#64 } by cases rb; simp_all]
  rw [show (0x30 : Nat) = 16 + (16 + (1 + 15)) from rfl,
      sp_uninit_split sp 0x4b30 16 32, sp_uninit_split sp 0x4b40 16 16, sp_uninit_split sp 0x4b50 1 15]
  refine with_decaps_subAtom (start := 0x70ec) (len := 0x0038) (endOff := 0x7124) (rhatPre_sub pl) (by decide) fun _ exitSub => ?_
  decaps_fast_steps to 0x0038
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb0 hr0 => ?_
  have hx0_m : rb0.x0 = sp + 0x4b60#64 := by reg_eq hr0
  have hx2_m : rb0.x2 = 0x600#64 := by reg_eq hr0
  have hsp_m : rb0.sp = sp := by reg_eq hr0
  refine mono_step
    (step_decaps_memset_uninit hpl (off := 0x7124) (hw := hw_0x7124) (nextOff := 0x7128) (rb := rb0) (cap := cap)
      (hrel := hrel_0x7124) (htgt := rfl) (hkind := rfl) (hadd := rfl) (hnext := rfl)
      (hsp := by rw [hsp_m]; exact hsp) (hdst_bnd := by rw [hx0_m, hx2_m]; exact sp_off_bnd (off := 0x4b60) (len := 0x600) hsp_hi)
      (hcont := fun rbM hcsM _ => ?_))
    (by rw [← hx0_m, ← hsp_m, show (0x600 : Nat) = rb0.x2.toNat by rw [hx2_m]; rfl]; sep_cancel; exact Entails.refl _)
  rw [hsp_m, hx0_m, show rb0.x2.toNat = 0x600 by rw [hx2_m]; rfl]
  refine forget_ptsTo_at (addr := sp + 0x4b60#64) (bs := List.replicate 0x600 (rb0.x1.truncate 8)) ?_
  rw [List.length_replicate]
  have hM_sp : rbM.sp = sp := hcsM.sp_eq.trans hsp_m
  have hM_19 : rbM.x19 = sp + 0x2ed0#64 := hcsM.x19_eq.trans (by reg_eq hr0)
  have hM_22 : rbM.x22 = pl.atomAddr zetasAtom.id := hcsM.x22_eq.trans (by reg_eq hr0)
  have hM_23 : rbM.x23 = sp + 0x4b60#64 := hcsM.x23_eq.trans (by reg_eq hr0)
  have hM_29 : rbM.x29 = sp + 0x6500#64 := hcsM.x29_eq.trans (by reg_eq hr0)
  rw [show rbM = { rbM with sp := sp, x19 := sp + 0x2ed0#64, x22 := pl.atomAddr zetasAtom.id, x23 := sp + 0x4b60#64, x29 := sp + 0x6500#64 } by cases rbM; simp_all]
  rw [show (0x200 : Nat) = 8 + (8 + (8 + (8 + 480))) from rfl,
      sp_uninit_split sp 0x2ed0 8 504, sp_uninit_split sp 0x2ed8 8 496,
      sp_uninit_split sp 0x2ee0 8 488, sp_uninit_split sp 0x2ee8 8 480,
      show (0x600 : Nat) = 128 + 0x580 from rfl, sp_uninit_split sp 0x5160 128 0x580,
      ptsToUninit_eq_uninitSlots sp 0x5160 16 8 (by decide),
      show (0x3d0 : Nat) = 128 + (0x190 + (128 + (0xc0 + 128))) from rfl,
      sp_uninit_split sp 0x6000 128 0x350, sp_uninit_split sp 0x6080 0x190 0x1c0,
      sp_uninit_split sp 0x6210 128 0x140, sp_uninit_split sp 0x6290 0xc0 128,
      ptsToUninit_eq_uninitSlots sp 0x6000 16 8 (by decide), ptsToUninit_eq_uninitSlots sp 0x6350 16 8 (by decide),
      show (128 : Nat) = 32 + (1 + (32 + (1 + (32 + (1 + 29))))) from rfl,
      sp_uninit_split sp 0x6210 32 96, ptsToUninit_eq_uninitSlots sp 0x6210 16 2 (by decide), sp_uninit_split sp 0x6230 1 95,
      sp_uninit_split sp 0x6231 32 63, ptsToUninit_eq_uninitSlots sp 0x6231 16 2 (by decide), sp_uninit_split sp 0x6251 1 62,
      sp_uninit_split sp 0x6252 32 30, ptsToUninit_eq_uninitSlots sp 0x6252 16 2 (by decide), sp_uninit_split sp 0x6272 1 29]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x5160) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6000) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6350) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6210) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6231) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6252) (n := 2) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine mono_step (with_decaps_subAtom (start := 0x7128) (len := 0x00e0) (endOff := 0x7208) (rhatPrf01_sub pl) (by decide) fun _ exitSub1 => ?_) (by sep_cancel; exact Entails.refl _)
  decaps_fast_steps to 0x00e0
  refine exitSub1 _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb1 hr1 => ?_
  refine forget_zero8_sp sp 0x6350 ?_; refine forget_zero8_sp sp 0x6000 ?_; refine forget_zero8_sp sp 0x5160 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x6210 0#8 hrc) ?_; refine rw_sep_at (coins_msg33_sp sp 0x6231 1#8 hrc) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x6252 2#8 hrc) ?_
  refine rw_sep_at (slicePair_sp sp 0x2ed0 (sp + 0x6210#64) (sp + 0x6231#64) hrc) ?_
  have hx0_k : rb1.x0 = sp + 0x2ed0#64 := by reg_eq hr1
  have hx1_k : rb1.x1 = sp + 0x6350#64 := by reg_eq hr1
  have hx3_k : rb1.x3 = sp + 0x6000#64 := by reg_eq hr1
  have hsp_k : rb1.sp = sp := by reg_eq hr1
  have hm0 : (rCoins ++ [0#8]).length = 33 := by simp [hrc]
  have hm1 : (rCoins ++ [1#8]).length = 33 := by simp [hrc]
  have hm2 : (rCoins ++ [2#8]).length = 33 := by simp [hrc]
  refine mono_step
    (step_decaps_keccak2_1f hpl hk .full .full .full (sp + 0x6210#64) (sp + 0x6231#64) (rCoins ++ [0#8]) (rCoins ++ [1#8])
      (off := 0x7208) (hw := hw_0x7208) (nextOff := 0x720c) (rb := rb1) (cap := cap) (hrel := hrel_0x7208)
      (htgt := rfl) (hkind := rfl) (hadd := rfl) (hnext := rfl) (hsp := by rw [hsp_k]; exact hsp) (hcap := hcap) (hx2 := by reg_eq hr1) (hx4 := by reg_eq hr1)
      (hlen_eq := by simp) (hlen_lt := by simp [hrc])
      (hp0_bnd := by rw [hm0]; exact sp_off_bnd (off := 0x6210) (len := 33) hsp_hi) (hp1_bnd := by rw [hm1]; exact sp_off_bnd (off := 0x6231) (len := 33) hsp_hi)
      (hcont := fun rbK1 hcs1 => ?_))
    (by rw [← hx0_k, ← hx1_k, ← hx3_k, ← hsp_k, show rCoins.length + 1 = (rCoins ++ [0#8]).length by simp,
          show (rCoins ++ [0#8]).length = (rCoins ++ [1#8]).length by simp]; sep_cancel; exact Entails.refl _)
  rw [hsp_k, hx0_k, hx1_k, hx3_k]
  refine forget_ptsTo_at (addr := sp + 0x2ed0#64) (bs := keccakSlicePairBytes (sp + 0x6210#64) (rCoins ++ [0#8]).length (sp + 0x6231#64) (rCoins ++ [1#8]).length) ?_
  rw [keccakSlicePairBytes_length, show (480 : Nat) = 96 + 384 from rfl, sp_uninit_split sp 0x2ef0 96 384]
  refine rw_sep_at (sp_uninit_split sp 0x2ed0 32 96).symm ?_
  have hK1_sp : rbK1.sp = sp := hcs1.sp_eq.trans hsp_k
  have hK1_19 : rbK1.x19 = sp + 0x2ed0#64 := hcs1.x19_eq.trans (by reg_eq hr1)
  have hK1_20 : rbK1.x20 = 33#64 := hcs1.x20_eq.trans (by reg_eq hr1)
  have hK1_21 : rbK1.x21 = sp + 0x6252#64 := hcs1.x21_eq.trans (by reg_eq hr1)
  have hK1_22 : rbK1.x22 = pl.atomAddr zetasAtom.id := hcs1.x22_eq.trans (by reg_eq hr1)
  have hK1_23 : rbK1.x23 = sp + 0x4b60#64 := hcs1.x23_eq.trans (by reg_eq hr1)
  have hK1_29 : rbK1.x29 = sp + 0x6500#64 := hcs1.x29_eq.trans (by reg_eq hr1)
  rw [show rbK1 = { rbK1 with sp := sp, x19 := sp + 0x2ed0#64, x20 := 33#64, x21 := sp + 0x6252#64, x22 := pl.atomAddr zetasAtom.id, x23 := sp + 0x4b60#64, x29 := sp + 0x6500#64 } by cases rbK1; simp_all]
  rw [show (0x180 : Nat) = 8 + (8 + (8 + (8 + 352))) from rfl,
      sp_uninit_split sp 0x5800 8 376, sp_uninit_split sp 0x5808 8 368,
      sp_uninit_split sp 0x5810 8 360, sp_uninit_split sp 0x5818 8 352]
  refine mono_step (with_decaps_subAtom (start := 0x720c) (len := 0x0030) (endOff := 0x723c) (rhatPrf2_sub pl) (by decide) fun _ exitSub2 => ?_) (by sep_cancel; exact Entails.refl _)
  decaps_fast_steps to 0x0030
  refine exitSub2 _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb2 hr2 => ?_
  refine rw_sep_at (slicePair_sp sp 0x5800 (sp + 0x6252#64) (sp + 0x6252#64) hrc) ?_
  have hx0_2 : rb2.x0 = sp + 0x5800#64 := by reg_eq hr2
  have hx1_2 : rb2.x1 = sp + 0x5160#64 := by reg_eq hr2
  have hx3_2 : rb2.x3 = sp + 0x2ed0#64 := by reg_eq hr2
  have hsp_2 : rb2.sp = sp := by reg_eq hr2
  refine mono_step
    (step_decaps_keccak2_1f_single hpl hk .full .full (sp + 0x6252#64) (rCoins ++ [2#8])
      (off := 0x723c) (hw := hw_0x723c) (nextOff := 0x7240) (rb := rb2) (cap := cap) (hrel := hrel_0x723c)
      (htgt := rfl) (hkind := rfl) (hadd := rfl) (hnext := rfl) (hsp := by rw [hsp_2]; exact hsp) (hcap := hcap) (hx2 := by reg_eq hr2) (hx4 := by reg_eq hr2)
      (hlen_lt := by simp [hrc]) (hp_bnd := by rw [hm2]; exact sp_off_bnd (off := 0x6252) (len := 33) hsp_hi)
      (hcont := fun rbK2 hcs2 => ?_))
    (by rw [← hx0_2, ← hx1_2, ← hx3_2, ← hsp_2, show rCoins.length + 1 = (rCoins ++ [2#8]).length by simp]; sep_cancel; exact Entails.refl _)
  rw [hsp_2, hx0_2, hx1_2, hx3_2]
  refine forget_ptsTo_at (addr := sp + 0x5800#64) (bs := keccakSlicePairBytes (sp + 0x6252#64) (rCoins ++ [2#8]).length (sp + 0x6252#64) (rCoins ++ [2#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x2ed0#64) (bs := shake256List 128 (rCoins ++ [2#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x6210#64) (bs := rCoins ++ [0#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x6231#64) (bs := rCoins ++ [1#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x6252#64) (bs := rCoins ++ [2#8]) ?_
  rw [keccakSlicePairBytes_length, shake256List_length, hm0, hm1, hm2]
  refine rw_sep_at (sp_uninit_split sp 0x5800 32 352).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x2ed0 128 384).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x6252 33 29).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x6231 33 62).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x6210 33 95).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x6210 128 0xc0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x6080 0x190 0x140).symm ?_
  exact Reaches.mono_pre (by norm_sp; sep_cancel)
    (hNext rbK2 (hcs2.sp_eq.trans hsp_2) (hcs2.x19_eq.trans (by reg_eq hr2))
      (hcs2.x22_eq.trans (by reg_eq hr2)) (hcs2.x23_eq.trans (by reg_eq hr2)) (hcs2.x29_eq.trans (by reg_eq hr2)))

/-- `+0x7240 -> +0x746c`: copies `prf0..2` to `sp + 0x5800..0x5980`, spills 22 `.rodata` `cbd2`
constants to `sp + 0x7f0..0x950`, and initializes `nttABaseRegs` for `step_rhat_cbd2_ntt_loop`. -/
private theorem step_reenc_rodata_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0) (hrsp : rb.sp = sp) (hr19 : rb.x19 = sp + 0x2ed0#64)
    (hr22 : rb.x22 = pl.atomAddr zetasAtom.id) (hr23 : rb.x23 = sp + 0x4b60#64) (hr29 : rb.x29 = sp + 0x6500#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x746c#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn { nttABaseRegs rbS sp (sp + 0x5800#64) (sp + 0x4b70#64) (pl.atomAddr zetasAtom.id) with x17 := 0#64 } ∗
          cbd2CstSlots sp ∗ ptsToUninit (sp + 0x5160#64) 128 ∗
          ptsTo (sp + 0x5800#64) .full prf0 ∗ ptsTo (sp + 0x5880#64) .full prf1 ∗ ptsTo (sp + 0x5900#64) .full prf2 ∗
          ptsToUninit (sp + 0x6000#64) 128 ∗ ptsToUninit (sp + 0x6350#64) 128 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x7240#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ ptsToUninit (sp + 0x7f0#64) 0x160 ∗ ptsTo (sp + 0x5160#64) .full prf2 ∗
        ptsToUninit (sp + 0x5800#64) 0x180 ∗ ptsTo (sp + 0x6000#64) .full prf1 ∗ ptsTo (sp + 0x6350#64) .full prf0 ∗ R) post := by
  rw [show rb = { rb with sp := sp, x19 := sp + 0x2ed0#64, x22 := pl.atomAddr zetasAtom.id, x23 := sp + 0x4b60#64, x29 := sp + 0x6500#64 } by cases rb; simp_all]
  refine with_decaps_subAtomRel (idx := 610) (start := 0x7240) (len := 0x022c) (endOff := 0x746c)
    (rhatRo_sub pl) (cbdRo_shiftPlSub pl) (by decide) fun exitSub => ?_
  rw [ptsToUninit_eq_uninitSlots sp 0x7f0 16 22 (by decide), ptsToUninit_eq_uninitSlots sp 0x5800 16 24 (by decide),
      oct_128_ptsTo sp 0x5160 .full hp2, oct_128_ptsTo sp 0x6000 .full hp1, oct_128_ptsTo sp 0x6350 .full hp0]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x7f0) (n := 22) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x5800) (n := 24) fun _ => ?_)
  dsimp only [vec16N, Decaps768RodataCbdCtx, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  decaps_fast_steps to 0x022c
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5800 .full hp0).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x5880 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5900 .full hp2).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x5160 .full hp2).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x6000 .full hp1).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x6350 .full hp0).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x5160#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x6000#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := sp + 0x6350#64) (bs := prf0) ?_
  rw [hp0, hp1, hp2]
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbEnd hrEnd => ?_
  have hrOut : rbEnd =
      { nttABaseRegs rbEnd sp (sp + 0x5800#64) (sp + 0x4b70#64) (pl.atomAddr zetasAtom.id) with x17 := 0#64 } := by
    rw [hrEnd]; dsimp only [nttABaseRegs]
  refine Reaches.mono_pre ?_ (hNext rbEnd)
  rw [← hrOut]; dsimp only [cbd2CstSlots]; sep_cancel

/-- `+0x8a30 -> +0x8c3c`: zeroes `0x5160 (0x600)`, computes `prf3..5`, copies to `0x5800..0x5980`, sets `e1` GPRs. -/
private theorem step_reenc_e1_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {rCoins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr22 : rb.x22 = pl.atomAddr zetasAtom.id) (hr29 : rb.x29 = sp + 0x6500#64) (hrc : rCoins.length = 32)
    (hNext : ∀ rbE : MachineRegs,
      rbE.sp = sp → rbE.x8 = 0#64 → rbE.x9 = sp + 0x5800#64 → rbE.x19 = sp + 0x5160#64 →
      rbE.x20 = sp + 0x2ed0#64 → rbE.x22 = pl.atomAddr zetasAtom.id → rbE.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbE ∗ StackBelow sp cap ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo (sp + 0x4b30#64) .full (leBytes128 (word128OfBytesLE rCoins 0)) ∗
          ptsTo (sp + 0x4b40#64) .full (leBytes128 (word128OfBytesLE rCoins 16)) ∗
          ptsToUninit (sp + 0x5160#64) 0x600 ∗ ptsToUninit (sp + 0x5760#64) 0x80 ∗
          ptsTo (sp + 0x5800#64) .full (shake256List 128 (rCoins ++ [3#8])) ∗
          ptsTo (sp + 0x5880#64) .full (shake256List 128 (rCoins ++ [4#8])) ∗
          ptsTo (sp + 0x5900#64) .full (shake256List 128 (rCoins ++ [5#8])) ∗
          ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x8a30#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsTo (sp + 0x4b30#64) .full (leBytes128 (word128OfBytesLE rCoins 0)) ∗
        ptsTo (sp + 0x4b40#64) .full (leBytes128 (word128OfBytesLE rCoins 16)) ∗
        ptsToUninit (sp + 0x5160#64) 0x600 ∗ ptsToUninit (sp + 0x5760#64) 0x80 ∗
        ptsToUninit (sp + 0x5800#64) 0x180 ∗ ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ R) post := by
  rw [show rb = { rb with sp := sp, x22 := pl.atomAddr zetasAtom.id, x29 := sp + 0x6500#64 } by cases rb; simp_all]
  refine with_decaps_subAtom (start := 0x8a30) (len := 0x0018) (endOff := 0x8a48) (e1Pre_sub pl) (by decide) fun _ exitSub0 => ?_
  decaps_fast_steps to 0x0018
  refine exitSub0 _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb0 hr0 => ?_
  have hx0_m : rb0.x0 = sp + 0x5160#64 := by reg_eq hr0
  have hx2_m : rb0.x2 = 0x600#64 := by reg_eq hr0
  have hsp_m : rb0.sp = sp := by reg_eq hr0
  refine mono_step
    (step_decaps_memset_uninit hpl (off := 0x8a48) (hw := hw_0x8a48) (nextOff := 0x8a4c) (rb := rb0) (cap := cap)
      (hrel := hrel_0x8a48) (htgt := rfl) (hkind := rfl) (hadd := rfl) (hnext := rfl)
      (hsp := by rw [hsp_m]; exact hsp) (hdst_bnd := by rw [hx0_m, hx2_m]; exact sp_off_bnd (off := 0x5160) (len := 0x600) hsp_hi)
      (hcont := fun rbM hcsM _ => ?_))
    (by rw [← hx0_m, ← hsp_m, show (0x600 : Nat) = rb0.x2.toNat by rw [hx2_m]; rfl]; sep_cancel; exact Entails.refl _)
  rw [hsp_m, hx0_m, show rb0.x2.toNat = 0x600 by rw [hx2_m]; rfl]
  refine forget_ptsTo_at (addr := sp + 0x5160#64) (bs := List.replicate 0x600 (rb0.x1.truncate 8)) ?_
  rw [List.length_replicate]
  have hM_sp : rbM.sp = sp := hcsM.sp_eq.trans hsp_m
  have hM_19 : rbM.x19 = sp + 0x5160#64 := hcsM.x19_eq.trans (by reg_eq hr0)
  have hM_22 : rbM.x22 = pl.atomAddr zetasAtom.id := hcsM.x22_eq.trans (by reg_eq hr0)
  have hM_29 : rbM.x29 = sp + 0x6500#64 := hcsM.x29_eq.trans (by reg_eq hr0)
  rw [show rbM = { rbM with sp := sp, x19 := sp + 0x5160#64, x22 := pl.atomAddr zetasAtom.id, x29 := sp + 0x6500#64 } by cases rbM; simp_all]
  rw [show (0x200 : Nat) = 8 + (8 + (8 + (8 + 480))) from rfl,
      sp_uninit_split sp 0x2ed0 8 504, sp_uninit_split sp 0x2ed8 8 496,
      sp_uninit_split sp 0x2ee0 8 488, sp_uninit_split sp 0x2ee8 8 480,
      show (0x80 : Nat) = 32 + (1 + (32 + (1 + (32 + (1 + 29))))) from rfl,
      sp_uninit_split sp 0x5760 32 96, ptsToUninit_eq_uninitSlots sp 0x5760 16 2 (by decide), sp_uninit_split sp 0x5780 1 95,
      sp_uninit_split sp 0x5781 32 63, ptsToUninit_eq_uninitSlots sp 0x5781 16 2 (by decide), sp_uninit_split sp 0x57a1 1 62,
      sp_uninit_split sp 0x57a2 32 30, ptsToUninit_eq_uninitSlots sp 0x57a2 16 2 (by decide), sp_uninit_split sp 0x57c2 1 29,
      show (0x3d0 : Nat) = 128 + (0x190 + (128 + (0xc0 + 128))) from rfl,
      sp_uninit_split sp 0x6000 128 0x350, sp_uninit_split sp 0x6080 0x190 0x1c0,
      sp_uninit_split sp 0x6210 128 0x140, sp_uninit_split sp 0x6290 0xc0 128,
      ptsToUninit_eq_uninitSlots sp 0x6000 16 8 (by decide),
      ptsToUninit_eq_uninitSlots sp 0x6210 16 8 (by decide), ptsToUninit_eq_uninitSlots sp 0x6350 16 8 (by decide)]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x5760) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x5781) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x57a2) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6000) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6210) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x6350) (n := 8) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine mono_step (with_decaps_subAtom (start := 0x8a4c) (len := 0x00f0) (endOff := 0x8b3c) (e1Prf34_sub pl) (by decide) fun _ exitSub1 => ?_) (by sep_cancel; exact Entails.refl _)
  decaps_fast_steps to 0x00f0
  refine exitSub1 _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb1 hr1 => ?_
  refine forget_zero8_sp sp 0x6210 ?_; refine forget_zero8_sp sp 0x6350 ?_; refine forget_zero8_sp sp 0x6000 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x5760 3#8 hrc) ?_; refine rw_sep_at (coins_msg33_sp sp 0x5781 4#8 hrc) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x57a2 5#8 hrc) ?_
  refine rw_sep_at (slicePair_sp sp 0x2ed0 (sp + 0x5760#64) (sp + 0x5781#64) hrc) ?_
  have hx0_k : rb1.x0 = sp + 0x2ed0#64 := by reg_eq hr1
  have hx1_k : rb1.x1 = sp + 0x6210#64 := by reg_eq hr1
  have hx3_k : rb1.x3 = sp + 0x6350#64 := by reg_eq hr1
  have hsp_k : rb1.sp = sp := by reg_eq hr1
  have hm3 : (rCoins ++ [3#8]).length = 33 ∧ (rCoins ++ [4#8]).length = 33 ∧ (rCoins ++ [5#8]).length = 33 := by simp [hrc]
  refine mono_step
    (step_decaps_keccak2_1f hpl hk .full .full .full (sp + 0x5760#64) (sp + 0x5781#64) (rCoins ++ [3#8]) (rCoins ++ [4#8])
      (off := 0x8b3c) (hw := hw_0x8b3c) (nextOff := 0x8b40) (rb := rb1) (cap := cap) (hrel := hrel_0x8b3c)
      (htgt := rfl) (hkind := rfl) (hadd := rfl) (hnext := rfl) (hsp := by rw [hsp_k]; exact hsp) (hcap := hcap) (hx2 := by reg_eq hr1) (hx4 := by reg_eq hr1)
      (hlen_eq := by simp) (hlen_lt := by simp [hrc])
      (hp0_bnd := by rw [hm3.1]; exact sp_off_bnd (off := 0x5760) (len := 33) hsp_hi)
      (hp1_bnd := by rw [hm3.2.1]; exact sp_off_bnd (off := 0x5781) (len := 33) hsp_hi)
      (hcont := fun rbK1 hcs1 => ?_))
    (by rw [← hx0_k, ← hx1_k, ← hx3_k, ← hsp_k, show rCoins.length + 1 = (rCoins ++ [3#8]).length by simp,
          show (rCoins ++ [3#8]).length = (rCoins ++ [4#8]).length by simp]; sep_cancel; exact Entails.refl _)
  rw [hsp_k, hx0_k, hx1_k, hx3_k]
  refine forget_ptsTo_at (addr := sp + 0x2ed0#64) (bs := keccakSlicePairBytes (sp + 0x5760#64) (rCoins ++ [3#8]).length (sp + 0x5781#64) (rCoins ++ [4#8]).length) ?_
  rw [keccakSlicePairBytes_length, show (480 : Nat) = 96 + 384 from rfl, sp_uninit_split sp 0x2ef0 96 384]
  refine rw_sep_at (sp_uninit_split sp 0x2ed0 32 96).symm ?_
  have hK1_sp : rbK1.sp = sp := hcs1.sp_eq.trans hsp_k
  have hK1_19 : rbK1.x19 = sp + 0x5160#64 := hcs1.x19_eq.trans (by reg_eq hr1)
  have hK1_20 : rbK1.x20 = sp + 0x2ed0#64 := hcs1.x20_eq.trans (by reg_eq hr1)
  have hK1_21 : rbK1.x21 = 33#64 := hcs1.x21_eq.trans (by reg_eq hr1)
  have hK1_22 : rbK1.x22 = pl.atomAddr zetasAtom.id := hcs1.x22_eq.trans (by reg_eq hr1)
  have hK1_23 : rbK1.x23 = sp + 0x57a2#64 := hcs1.x23_eq.trans (by reg_eq hr1)
  have hK1_29 : rbK1.x29 = sp + 0x6500#64 := hcs1.x29_eq.trans (by reg_eq hr1)
  rw [show rbK1 = { rbK1 with sp := sp, x19 := sp + 0x5160#64, x20 := sp + 0x2ed0#64, x21 := 33#64, x22 := pl.atomAddr zetasAtom.id, x23 := sp + 0x57a2#64, x29 := sp + 0x6500#64 } by cases rbK1; simp_all]
  rw [show (0x180 : Nat) = 8 + (8 + (8 + (8 + 352))) from rfl,
      sp_uninit_split sp 0x5800 8 376, sp_uninit_split sp 0x5808 8 368,
      sp_uninit_split sp 0x5810 8 360, sp_uninit_split sp 0x5818 8 352]
  refine mono_step (with_decaps_subAtom (start := 0x8b40) (len := 0x002c) (endOff := 0x8b6c) (e1Prf5_sub pl) (by decide) fun _ exitSub2 => ?_) (by sep_cancel; exact Entails.refl _)
  decaps_fast_steps to 0x002c
  refine exitSub2 _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb2 hr2 => ?_
  refine rw_sep_at (slicePair_sp sp 0x5800 (sp + 0x57a2#64) (sp + 0x57a2#64) hrc) ?_
  have hx0_2 : rb2.x0 = sp + 0x5800#64 := by reg_eq hr2
  have hx1_2 : rb2.x1 = sp + 0x6000#64 := by reg_eq hr2
  have hx3_2 : rb2.x3 = sp + 0x2ed0#64 := by reg_eq hr2
  have hsp_2 : rb2.sp = sp := by reg_eq hr2
  refine mono_step
    (step_decaps_keccak2_1f_single hpl hk .full .full (sp + 0x57a2#64) (rCoins ++ [5#8])
      (off := 0x8b6c) (hw := hw_0x8b6c) (nextOff := 0x8b70) (rb := rb2) (cap := cap) (hrel := hrel_0x8b6c)
      (htgt := rfl) (hkind := rfl) (hadd := rfl) (hnext := rfl) (hsp := by rw [hsp_2]; exact hsp) (hcap := hcap) (hx2 := by reg_eq hr2) (hx4 := by reg_eq hr2)
      (hlen_lt := by simp [hrc]) (hp_bnd := by rw [hm3.2.2]; exact sp_off_bnd (off := 0x57a2) (len := 33) hsp_hi)
      (hcont := fun rbK2 hcs2 => ?_))
    (by rw [← hx0_2, ← hx1_2, ← hx3_2, ← hsp_2, show rCoins.length + 1 = (rCoins ++ [5#8]).length by simp]; sep_cancel; exact Entails.refl _)
  rw [hsp_2, hx0_2, hx1_2, hx3_2]
  refine forget_ptsTo_at (addr := sp + 0x5800#64) (bs := keccakSlicePairBytes (sp + 0x57a2#64) (rCoins ++ [5#8]).length (sp + 0x57a2#64) (rCoins ++ [5#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x2ed0#64) (bs := shake256List 128 (rCoins ++ [5#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5760#64) (bs := rCoins ++ [3#8]) ?_; refine forget_ptsTo_at (addr := sp + 0x5781#64) (bs := rCoins ++ [4#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x57a2#64) (bs := rCoins ++ [5#8]) ?_; rw [keccakSlicePairBytes_length, shake256List_length, hm3.1, hm3.2.1, hm3.2.2]
  refine rw_sep_at (sp_uninit_split sp 0x5800 32 352).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x2ed0 128 384).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x57a2 33 29).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x5781 33 62).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5760 33 95).symm ?_
  have hK2_sp : rbK2.sp = sp := hcs2.sp_eq.trans hsp_2
  have hK2_19 : rbK2.x19 = sp + 0x5160#64 := hcs2.x19_eq.trans (by reg_eq hr2)
  have hK2_20 : rbK2.x20 = sp + 0x2ed0#64 := hcs2.x20_eq.trans (by reg_eq hr2)
  have hK2_22 : rbK2.x22 = pl.atomAddr zetasAtom.id := hcs2.x22_eq.trans (by reg_eq hr2)
  have hK2_29 : rbK2.x29 = sp + 0x6500#64 := hcs2.x29_eq.trans (by reg_eq hr2)
  rw [show rbK2 = { rbK2 with sp := sp, x19 := sp + 0x5160#64, x20 := sp + 0x2ed0#64, x22 := pl.atomAddr zetasAtom.id, x29 := sp + 0x6500#64 } by cases rbK2; simp_all]
  generalize hp3_def : shake256List 128 (rCoins ++ [3#8]) = prf3
  generalize hp4_def : shake256List 128 (rCoins ++ [4#8]) = prf4
  generalize hp5_def : shake256List 128 (rCoins ++ [5#8]) = prf5
  have hp3 : prf3.length = 128 := hp3_def ▸ shake256List_length _ _
  have hp4 : prf4.length = 128 := hp4_def ▸ shake256List_length _ _
  have hp5 : prf5.length = 128 := hp5_def ▸ shake256List_length _ _
  rw [ptsToUninit_eq_uninitSlots sp 0x5800 16 24 (by decide),
      oct_128_ptsTo sp 0x6210 .full hp3, oct_128_ptsTo sp 0x6350 .full hp4, oct_128_ptsTo sp 0x6000 .full hp5]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x5800) (n := 24) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine mono_step (with_decaps_subAtom (start := 0x8b70) (len := 0x00cc) (endOff := 0x8c3c) (e1Copy_sub pl) (by decide) fun _ exitSub3 => ?_) (by sep_cancel; exact Entails.refl _)
  decaps_fast_steps to 0x00cc
  refine exitSub3 _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5800 .full hp3).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x5880 .full hp4).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5900 .full hp5).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x6210 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x6350 .full hp4).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x6000 .full hp5).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x6210#64) (bs := prf3) ?_; refine forget_ptsTo_at (addr := sp + 0x6350#64) (bs := prf4) ?_
  refine forget_ptsTo_at (addr := sp + 0x6000#64) (bs := prf5) ?_; rw [hp3, hp4, hp5]
  refine rw_sep_at (sp_uninit_split sp 0x6290 0xc0 128).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x6210 128 0x140).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x6080 0x190 0x1c0).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x6000 128 0x350).symm ?_
  subst hp3_def hp4_def hp5_def
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbE hrE => ?_
  exact Reaches.mono_pre (by norm_sp; sep_cancel)
    (hNext rbE (by reg_eq hrE) (by reg_eq hrE) (by reg_eq hrE) (by reg_eq hrE) (by reg_eq hrE) (by reg_eq hrE) (by reg_eq hrE))

/-- `+0x92e4 -> +0x935c`: writes `6#8` at `sp + 0x4b50`, computes `prf6` at `0x5800`, and reclaims `0x4b30, 0x6000, 0x2ed0`. -/
private theorem step_reenc_e2_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {rCoins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr22 : rb.x22 = pl.atomAddr zetasAtom.id) (hr29 : rb.x29 = sp + 0x6500#64) (hrc : rCoins.length = 32)
    (hNext : ∀ rb6 : MachineRegs,
      rb6.sp = sp → rb6.x19 = sp + 0x2ed0#64 → rb6.x22 = pl.atomAddr zetasAtom.id → rb6.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb6 ∗ StackBelow sp cap ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsToUninit (sp + 0x4b30#64) 0x30 ∗ ptsTo (sp + 0x5800#64) .full (shake256List 128 (rCoins ++ [6#8])) ∗
          ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x92e4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsTo (sp + 0x4b30#64) .full (leBytes128 (word128OfBytesLE rCoins 0)) ∗
        ptsTo (sp + 0x4b40#64) .full (leBytes128 (word128OfBytesLE rCoins 16)) ∗
        ptsTo (sp + 0x4b50#64) .full [0#8] ∗ ptsToUninit (sp + 0x4b51#64) 15 ∗
        ptsToUninit (sp + 0x5800#64) 128 ∗ ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ R) post := by
  rw [show rb = { rb with sp := sp, x22 := pl.atomAddr zetasAtom.id, x29 := sp + 0x6500#64 } by cases rb; simp_all]
  rw [show (0x200 : Nat) = 128 + 384 from rfl, sp_uninit_split sp 0x2ed0 128 384,
      ptsToUninit_eq_uninitSlots sp 0x5800 16 8 (by decide),
      show (0x3d0 : Nat) = 8 + (8 + (8 + (8 + 944))) from rfl,
      sp_uninit_split sp 0x6000 8 968, sp_uninit_split sp 0x6008 8 960,
      sp_uninit_split sp 0x6010 8 952, sp_uninit_split sp 0x6018 8 944]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x5800) (n := 8) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine mono_step (with_decaps_subAtom (start := 0x92e4) (len := 0x0074) (endOff := 0x9358) (e2Prf6_sub pl) (by decide) fun _ exitSub => ?_) (by sep_cancel; exact Entails.refl _)
  decaps_fast_steps to 0x0074
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb0 hr0 => ?_
  refine forget_zero8_sp sp 0x5800 ?_; refine rw_sep_at (coins_msg33_sp sp 0x4b30 6#8 hrc) ?_
  refine rw_sep_at (slicePair_sp sp 0x6000 (sp + 0x4b30#64) (sp + 0x4b30#64) hrc) ?_
  have hx0_k : rb0.x0 = sp + 0x6000#64 := by reg_eq hr0
  have hx1_k : rb0.x1 = sp + 0x5800#64 := by reg_eq hr0
  have hx3_k : rb0.x3 = sp + 0x2ed0#64 := by reg_eq hr0
  have hsp_k : rb0.sp = sp := by reg_eq hr0
  have hm6 : (rCoins ++ [6#8]).length = 33 := by simp [hrc]
  refine mono_step
    (step_decaps_keccak2_1f_single hpl hk .full .full (sp + 0x4b30#64) (rCoins ++ [6#8])
      (off := 0x9358) (hw := hw_0x9358) (nextOff := 0x935c) (rb := rb0) (cap := cap) (hrel := hrel_0x9358)
      (htgt := rfl) (hkind := rfl) (hadd := rfl) (hnext := rfl) (hsp := by rw [hsp_k]; exact hsp) (hcap := hcap) (hx2 := by reg_eq hr0) (hx4 := by reg_eq hr0)
      (hlen_lt := by simp [hrc]) (hp_bnd := by rw [hm6]; exact sp_off_bnd (off := 0x4b30) (len := 33) hsp_hi)
      (hcont := fun rb6 hcs6 => ?_))
    (by rw [← hx0_k, ← hx1_k, ← hx3_k, ← hsp_k, show rCoins.length + 1 = (rCoins ++ [6#8]).length by simp]; sep_cancel; exact Entails.refl _)
  rw [hsp_k, hx0_k, hx1_k, hx3_k]
  refine forget_ptsTo_at (addr := sp + 0x6000#64) (bs := keccakSlicePairBytes (sp + 0x4b30#64) (rCoins ++ [6#8]).length (sp + 0x4b30#64) (rCoins ++ [6#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x2ed0#64) (bs := shake256List 128 (rCoins ++ [6#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x4b30#64) (bs := rCoins ++ [6#8]) ?_; rw [keccakSlicePairBytes_length, shake256List_length, hm6]
  refine rw_sep_at (sp_uninit_split sp 0x6000 32 944).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x2ed0 128 384).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x4b30 33 15).symm ?_
  exact Reaches.mono_pre (by norm_sp; sep_cancel)
    (hNext rb6 (hcs6.sp_eq.trans hsp_k) (hcs6.x19_eq.trans (by reg_eq hr0))
      (hcs6.x22_eq.trans (by reg_eq hr0)) (hcs6.x29_eq.trans (by reg_eq hr0)))

end GlueProofs

/-! ## 4. Top-Level Re-encryption Noise Sampling & `NTT` Theorem (`+0x70ec -> +0x9a8c`) -/

section TopIrred
set_option diagnostics false
attribute [local irreducible] Decaps768LoadedCtx cbd2CstSlots CodeAtomLoaded RODataAtomLoaded shake256List neonPolyNttBinomial16 neonCbd2Poly16 polyNtt samplePolyCbd2
local macro "sep_frame_refl" : tactic => `(tactic| (sep_cancel; exact Entails.refl _))

/-- Full re-encryption noise sampling & `NTT` block (`+0x70ec -> +0x9a8c`):
samples `rHat[0..2]` (`cbd2` + forward binomial `NTT` at `sp + 0x4b60, 0x4d60, 0x4f60`),
`e1[0..2]` (`cbd2` at `sp + 0x5160, 0x5360, 0x5560`), and `e2` (`cbd2` spilled across
`sp + 0x590 .. 0x7b0`), reclaiming all temporary stack buffers. -/
theorem step_reenc_noise {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {rCoins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr19 : rb.x19 = sp + 0x2ed0#64)
    (hr22 : rb.x22 = pl.atomAddr zetasAtom.id) (hr29 : rb.x29 = sp + 0x6500#64) (hrc : rCoins.length = 32)
    (hNext : ∀ rb' : MachineRegs,
      let prf := fun (i : Nat) => shake256List 128 (rCoins ++ [BitVec.ofNat 8 i])
      let rHat0 : Poly16 := neonPolyNttBinomial16 (neonCbd2Poly16 (prf 0))
      let rHat1 : Poly16 := neonPolyNttBinomial16 (neonCbd2Poly16 (prf 1))
      let rHat2 : Poly16 := neonPolyNttBinomial16 (neonCbd2Poly16 (prf 2))
      let e1_0 : Poly16 := neonCbd2Poly16 (prf 3)
      let e1_1 : Poly16 := neonCbd2Poly16 (prf 4)
      let e1_2 : Poly16 := neonCbd2Poly16 (prf 5)
      let e2 : Poly16 := neonCbd2Poly16 (prf 6)
      rb'.sp = sp → rb'.x0 = sp + 0x5800#64 → rb'.x1 = 0#64 → rb'.x2 = 0x600#64 →
      rb'.x19 = 0x600#64 → rb'.x20 = sp + 0x5800#64 →
      rb'.x22 = pl.atomAddr zetasAtom.id → rb'.x29 = sp + 0x6500#64 →
      PolyBounded16 1664 rHat0 → PolyRepresents rHat0 (polyNtt (samplePolyCbd2 (prf 0))) →
      PolyBounded16 1664 rHat1 → PolyRepresents rHat1 (polyNtt (samplePolyCbd2 (prf 1))) →
      PolyBounded16 1664 rHat2 → PolyRepresents rHat2 (polyNtt (samplePolyCbd2 (prf 2))) →
      PolyBounded16 2 e1_0 → PolyRepresents e1_0 (samplePolyCbd2 (prf 3)) →
      PolyBounded16 2 e1_1 → PolyRepresents e1_1 (samplePolyCbd2 (prf 4)) →
      PolyBounded16 2 e1_2 → PolyRepresents e1_2 (samplePolyCbd2 (prf 5)) →
      PolyBounded16 2 e2 → PolyRepresents e2 (samplePolyCbd2 (prf 6)) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9a8c#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗
          ptsTo (sp + 0x240#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) ∗
          ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
          ptsTo (sp + 0x1230#64) .full rCoins ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
          ptsToUninit (sp + 0x7b0#64) 0x1a0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsToUninit (sp + 0x4b30#64) 0x30 ∗
          ptsTo (sp + 0x4b60#64) .full (poly16ToBytes rHat0) ∗ ptsTo (sp + 0x4d60#64) .full (poly16ToBytes rHat1) ∗
          ptsTo (sp + 0x4f60#64) .full (poly16ToBytes rHat2) ∗ ptsTo (sp + 0x5160#64) .full (poly16ToBytes e1_0) ∗
          ptsTo (sp + 0x5360#64) .full (poly16ToBytes e1_1) ∗ ptsTo (sp + 0x5560#64) .full (poly16ToBytes e1_2) ∗
          ptsToUninit (sp + 0x5760#64) 0x80 ∗ ptsToUninit (sp + 0x5800#64) 0x180 ∗
          ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x70ec#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
        ptsTo (sp + 0x240#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) ∗
        ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
        ptsTo (sp + 0x1230#64) .full rCoins ∗ ptsToUninit (sp + 0x590#64) 0x3c0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsToUninit (sp + 0x4b30#64) 0x30 ∗ ptsToUninit (sp + 0x4b60#64) 0x600 ∗ ptsToUninit (sp + 0x5160#64) 0x600 ∗
        ptsToUninit (sp + 0x5760#64) 0x80 ∗ ptsToUninit (sp + 0x5800#64) 0x180 ∗
        ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post := by
  rw [sp_split sp 0x590 0xc0 0x300 0x650 0x3c0, sp_split sp 0x650 0x1a0 0x160 0x7f0 0x300]
  refine mono_step (step_reenc_rhat_prf hpl hk rb hsp hsp_hi hcap hrsp hr19 hr22 hr29 hrc
    fun rbK hK_sp hK_19 hK_22 hK_23 hK_29 => ?_) (by sep_frame_refl)
  refine mono_step (step_reenc_rodata_setup (pl := pl) (prf0 := shake256List 128 (rCoins ++ [0#8]))
    (prf1 := shake256List 128 (rCoins ++ [1#8])) (prf2 := shake256List 128 (rCoins ++ [2#8]))
    rbK hsp hK_sp hK_19 hK_22 hK_23 hK_29
    (shake256List_length _ _) (shake256List_length _ _) (shake256List_length _ _) fun rbS => ?_) (by sep_frame_refl)
  refine rw_sep_at (sp_split sp 0x5160 128 0x580 0x51e0 0x600).symm ?_
  refine rw_sep_at (sp_split sp 0x6080 0x2d0 128 0x6350 0x350).symm ?_; refine rw_sep_at (sp_split sp 0x6000 128 0x350 0x6080 0x3d0).symm ?_
  rw [sp_split sp 0x4b60 0x200 0x400 0x4d60 0x600, sp_split sp 0x4d60 0x200 0x200 0x4f60 0x400]
  refine mono_step (reaches_with_subCtx (ctx_code_zetas pl) ?_) (by sep_frame_refl)
  refine mono_step (step_rhat_cbd2_ntt_loop (pl0 := pl) (prf0 := shake256List 128 (rCoins ++ [0#8]))
    (prf1 := shake256List 128 (rCoins ++ [1#8])) (prf2 := shake256List 128 (rCoins ++ [2#8]))
    rbS hsp hsp_hi hpl.zetas_bound rfl
    (shake256List_length _ _) (shake256List_length _ _) (shake256List_length _ _)
    fun rbR hR_sp hR_22 hR_29 hbR0 hrR0 hbR1 hrR1 hbR2 hrR2 => ?_) (by sep_frame_refl)
  refine forget_ptsTo_at (addr := sp + 0x5800#64) (bs := shake256List 128 (rCoins ++ [0#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5880#64) (bs := shake256List 128 (rCoins ++ [1#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5900#64) (bs := shake256List 128 (rCoins ++ [2#8])) ?_; rw [shake256List_length, shake256List_length, shake256List_length]
  refine rw_sep_at (sp_split sp 0x5880 128 128 0x5900 256).symm ?_; refine rw_sep_at (sp_split sp 0x5800 128 256 0x5880 0x180).symm ?_
  refine mono_step (step_reenc_e1_prf hpl hk rbR hsp hsp_hi hcap hR_sp hR_22 hR_29 hrc
    fun rbE hE_sp hE_8 hE_9 hE_19 hE_20 hE_22 hE_29 => ?_) (by sep_frame_refl)
  rw [sp_split sp 0x5160 0x200 0x400 0x5360 0x600, sp_split sp 0x5360 0x200 0x200 0x5560 0x400]
  refine mono_step (reaches_with_subCtx (ctx_decapsNeon pl) ?_) (by sep_frame_refl)
  refine mono_step (step_e1_cbd2_loop (pl := pl) (prf3 := shake256List 128 (rCoins ++ [3#8]))
    (prf4 := shake256List 128 (rCoins ++ [4#8])) (prf5 := shake256List 128 (rCoins ++ [5#8]))
    rbE hsp hE_sp hE_8 hE_9 hE_19 hE_20 (shake256List_length _ _) (shake256List_length _ _) (shake256List_length _ _)
    fun rbE' hbE0 hrE0 hbE1 hrE1 hbE2 hrE2 => ?_) (by sep_frame_refl)
  refine forget_ptsTo_at (addr := sp + 0x5800#64) (bs := shake256List 128 (rCoins ++ [3#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5880#64) (bs := shake256List 128 (rCoins ++ [4#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5900#64) (bs := shake256List 128 (rCoins ++ [5#8])) ?_; rw [shake256List_length, shake256List_length, shake256List_length]
  refine rw_sep_at (sp_split sp 0x5880 128 128 0x5900 256).symm ?_
  refine mono_step (step_reenc_e2_prf hpl hk { rbE with
      x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64, x12 := sp + 0x5980#64,
      x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64, pstate := rbE'.pstate, fpsr := rbE'.fpsr, simd := rbE'.simd }
    hsp hsp_hi hcap hE_sp hE_22 hE_29 hrc fun rb6 h6_sp h6_19 h6_22 h6_29 => ?_) (by sep_frame_refl)
  refine mono_step (reaches_with_subCtx (ctx_decapsNeon pl) ?_) (by sep_frame_refl)
  refine mono_step (step_e2_cbd2_and_spill (pl := pl) (prf6 := shake256List 128 (rCoins ++ [6#8]))
    rb6 hsp h6_sp h6_19 (shake256List_length _ _) fun rbSp hbE2' hrE2' => ?_) (by sep_frame_refl)
  refine forget_ptsTo_at (addr := sp + 0x5800#64) (bs := shake256List 128 (rCoins ++ [6#8])) ?_
  rw [shake256List_length]; refine rw_sep_at (sp_split sp 0x5800 128 256 0x5880 0x180).symm ?_
  exact mono_step (hNext { rb6 with
      x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64, x8 := 0x200#64, x9 := sp + 0x57e0#64,
      x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64, x19 := 0x600#64, x20 := sp + 0x5800#64,
      pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd }
    h6_sp rfl rfl rfl rfl rfl h6_22 h6_29 hbR0 hrR0 hbR1 hrR1 hbR2 hrR2 hbE0 hrE0 hbE1 hrE1 hbE2 hrE2 hbE2' hrE2')
    (by dsimp only [poly16ToBytes]; sep_cancel)

end TopIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoise
