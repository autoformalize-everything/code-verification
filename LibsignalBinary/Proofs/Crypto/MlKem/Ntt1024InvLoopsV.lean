/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice

/-!
# Kyber-1024 Shared `v` `InvNTT` Loops (`len = 2`, `len = 4`) (`Ntt1024InvLoopsV`)

Proves the byte-identical 16-iteration `len = 2` (`subAtom 4000`) and `len = 4` (`subAtom 4001`)
`invert_ntt_montgomery` NEON loops and lifts them across all three `v` sites (`enc`, `dec`, `dec1`)
in `LibsignalBinary`, plus shared 16-iteration loop and subslice lifting combinators reused by
`Ntt1024InvLoopsDecU` and `Ntt1024InvLoops`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV

open Arm64 (word32OfBytesLE word64OfBytesLE leBytes32 leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Reaches MachineRegs regsOwn ptsToU32 ptsToU64 ptsToU128 sepConj sepConj_assoc sepConj_comm
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom
  kyberEncapsNeonAtom_bytes_len kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom zetaAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyPairRange polyVecSlots loopPairInv polyPairRange_snoc polyPairRange_uncons
  loopPairInv_zero loopPairInv_sixteen
  tbl_zetaAtom_layer2 tbl_zetaAtom_layer4
  invNttLayer2VecPair_eq_asm invNttLayer4VecPair_eq_asm
  polyVec128_neonInvNttStage16_len2 polyVec128_neonInvNttStage16_len4
)

/-! ## 0. `.rodata` Extractions, Arithmetic Helpers, `subAtom` CPS Lifting & Generic Loop Driver -/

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

private theorem zetaAtom_slice64_eq {off : Nat}
    (heq : ((zetaAtom.bytes.drop off).take 8) = leBytes64 (word64OfBytesLE zetaAtom.bytes off))
    (hbnd : off + 8 ≤ zetaAtom.size) (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        (word64OfBytesLE zetaAtom.bytes off) := by
  have h := AtomSep.ObjLink.roDataAtomLoaded_extract_slice (atom := zetaAtom) (pl := pl)
    hbnd rfl zetaAtom_bytes_len
  rw [heq] at h; exact h

theorem zetaAtom_ptsToU64 (pl : LinkPlacement) {iter : Nat} (hiter : iter < 16) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter)) .discarded
        (word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)) :=
  zetaAtom_slice64_eq
    (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [zetaAtom_bytes_len]; omega)).symm
    (by change 248 - 8 * iter + 8 ≤ 256; omega) pl

private theorem zetaAtom_slice32_eq {off : Nat}
    (heq : ((zetaAtom.bytes.drop off).take 4) = leBytes32 (word32OfBytesLE zetaAtom.bytes off))
    (hbnd : off + 4 ≤ zetaAtom.size) (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        (word32OfBytesLE zetaAtom.bytes off) := by
  have h := AtomSep.ObjLink.roDataAtomLoaded_extract_slice (atom := zetaAtom) (pl := pl)
    hbnd rfl zetaAtom_bytes_len
  rw [heq] at h; exact h

theorem zetaAtom_ptsToU32 (pl : LinkPlacement) {iter : Nat} (hiter : iter < 16) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter)) .discarded
        (word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)) :=
  zetaAtom_slice32_eq
    (AtomSep.Pure.leBytes32_word32OfBytesLE (by rw [zetaAtom_bytes_len]; omega)).symm
    (by change 124 - 4 * iter + 4 ≤ 256; omega) pl

theorem inv_addr16 (base : BitVec 64) (iter : Nat) :
    base + BitVec.ofNat 64 (32 * iter + 16) = (base + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem inv_neg16 (iter : Nat) (_hiter : iter < 16) :
    BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) = BitVec.ofNat 64 (32 * iter) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

theorem inv_step32 (iter : Nat) :
    BitVec.ofNat 64 (32 * iter) + 32#64 = BitVec.ofNat 64 (32 * (iter + 1)) := by
  rw [← BitVec.ofNat_add, show 32 * iter + 32 = 32 * (iter + 1) by omega]

theorem inv_step32_16a (base : BitVec 64) (iter : Nat) :
    (base + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 = base + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]

theorem inv_step32_16b (iter : Nat) :
    BitVec.ofNat 64 (32 * iter + 16 + 32) = BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
  rw [show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]

theorem inv_sub8a (iter : Nat) (hiter : iter < 16) :
    BitVec.ofNat 64 (248 - 8 * iter) - 8#64 = BitVec.ofNat 64 (248 - 8 * (iter + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem inv_sub8b (iter : Nat) (hiter : iter < 16) :
    BitVec.ofNat 64 (248 - 8 * iter + 18446744073709551608) = BitVec.ofNat 64 (248 - 8 * (iter + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

theorem inv_sub4a (iter : Nat) (hiter : iter < 16) :
    BitVec.ofNat 64 (124 - 4 * iter) - 4#64 = BitVec.ofNat 64 (124 - 4 * (iter + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem inv_sub4b (iter : Nat) (hiter : iter < 16) :
    BitVec.ofNat 64 (124 - 4 * iter + 18446744073709551612) = BitVec.ofNat 64 (124 - 4 * (iter + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

theorem inv_ne_512_eq {iter : Nat} (hiter : iter < 16) :
    (BitVec.ofNat 64 (32 * (iter + 1)) != 512#64) = decide (iter + 1 < 16) := by
  rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
      iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨
      iter = 14 ∨ iter = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inv_ne_120_eq {iter : Nat} (hiter : iter < 16) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (248 - 8 * (iter + 1))) 120#64) =
      decide (iter + 1 < 16) := by
  rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
      iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨
      iter = 14 ∨ iter = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inv_ne_60_eq {iter : Nat} (hiter : iter < 16) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (124 - 4 * (iter + 1))) 60#64) =
      decide (iter + 1 < 16) := by
  rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
      iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨
      iter = 14 ∨ iter = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inv_bne_120_eq {iter : Nat} (hiter : iter < 16) :
    (BitVec.ofNat 64 (248 - 8 * (iter + 1)) != 120#64) = decide (iter + 1 < 16) := by
  rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
      iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨
      iter = 14 ∨ iter = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inv_bne_60_eq {iter : Nat} (hiter : iter < 16) :
    (BitVec.ofNat 64 (124 - 4 * (iter + 1)) != 60#64) = decide (iter + 1 < 16) := by
  rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
      iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨
      iter = 14 ∨ iter = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inv_mem_u64 (pl : LinkPlacement) (base : BitVec 64) (src dst : Poly16)
    {iter : Nat} (hiter : iter < 16) (R : SepProp) :
    (ptsToU128 (base + BitVec.ofNat 64 (32 * iter)) .full
        (PolyVec128 dst ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (base + BitVec.ofNat 64 (32 * iter + 16)) .full
        (PolyVec128 dst ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter)) .discarded
        (word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)) ∗
      RODataAtomLoaded zetaAtom pl ∗
      polyPairRange base .full dst 0 iter ∗
      polyPairRange base .full src (iter + 1) (15 - iter) ∗ R) =
    (RODataAtomLoaded zetaAtom pl ∗ loopPairInv base .full src dst (iter + 1) ∗ R) := by
  have hdrop := (AtomSep.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)).symm
  rw [← sepConj_assoc (ptsToU64 _ _ _) (RODataAtomLoaded zetaAtom pl), hdrop]
  dsimp only [loopPairInv]
  rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc]
  sep_perm

theorem inv_mem_u32 (pl : LinkPlacement) (base : BitVec 64) (src dst : Poly16)
    {iter : Nat} (hiter : iter < 16) (R : SepProp) :
    (ptsToU128 (base + BitVec.ofNat 64 (32 * iter)) .full
        (PolyVec128 dst ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (base + BitVec.ofNat 64 (32 * iter + 16)) .full
        (PolyVec128 dst ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter)) .discarded
        (word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)) ∗
      RODataAtomLoaded zetaAtom pl ∗
      polyPairRange base .full dst 0 iter ∗
      polyPairRange base .full src (iter + 1) (15 - iter) ∗ R) =
    (RODataAtomLoaded zetaAtom pl ∗ loopPairInv base .full src dst (iter + 1) ∗ R) := by
  have hdrop := (AtomSep.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)).symm
  rw [← sepConj_assoc (ptsToU32 _ _ _) (RODataAtomLoaded zetaAtom pl), hdrop]
  dsimp only [loopPairInv]
  rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc]
  sep_perm

/-- Lifts a relocation-free `subAtom` CPS proof onto `CodeAtomLoaded bigAtom pl` while preserving
    `CodeAtomLoaded bigAtom pl` for the continuation. -/
theorem reaches_cps_subslice_noRelocs
    {onExit : ProcessOutcome → Prop}
    {bigAtom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {totalLen idx start len endOff : Nat} {bs : List (BitVec 8)}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : bigAtom.bytes.length = totalLen)
    (hbs : bs = (bigAtom.bytes.drop start).take len := by decide +kernel)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max bigAtom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hend : start + len = endOff := by decide)
    (hrel : bigAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel)
    (hcps : ∀ (plCode : LinkPlacement),
      (∀ (Q : SepProp),
        Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded bigAtom pl ∗ Q) post →
        Reaches onExit (plCode.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs) plCode ∗ Q ∗ CodeAtomLoaded bigAtom pl) post) →
      Reaches onExit (plCode.atomAddr (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs) plCode ∗ P ∗ CodeAtomLoaded bigAtom pl) post) :
    Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded bigAtom pl ∗ P) post := by
  have hsub := codeAtomLoaded_subslice_noRelocs (atom := bigAtom) (pl := pl) (idx := idx)
    halen hbs hlen4 hstart4 halign hbnd hrel
  have hpre : (CodeAtomLoaded bigAtom pl ∗ P) ⊢
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) ∗
        P ∗ CodeAtomLoaded bigAtom pl) := by
    rw [AtomSep.pers_dup_left (CodeAtomLoaded bigAtom pl) P]
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hsub)) ?_
    exact AtomSep.Entails.of_eq (by
      rw [sepConj_comm (CodeAtomLoaded bigAtom pl), sepConj_assoc])
  refine Reaches.mono_pre hpre ?_
  refine hcps (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) (fun Q hQ => ?_)
  have hpc1 : (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc1]
  have hdrop : (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) ∗
        Q ∗ CodeAtomLoaded bigAtom pl) ⊢
      (CodeAtomLoaded bigAtom pl ∗ Q) := by
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    exact AtomSep.Entails.of_eq (sepConj_comm Q (CodeAtomLoaded bigAtom pl))
  exact Reaches.mono_pre hdrop hQ

theorem lift_invLoop_subslice
    {onExit : ProcessOutcome → Prop}
    {bigAtom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {totalLen idx start len endOff : Nat} {bs : List (BitVec 8)}
    {A B C R : SepProp} {post : BitVec 64 → SepProp}
    (halen : bigAtom.bytes.length = totalLen)
    (hbs : bs = (bigAtom.bytes.drop start).take len := by decide +kernel)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max bigAtom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide) (hend : start + len = endOff := by decide)
    (hrel : bigAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel)
    (hrun : ∀ (plCode : LinkPlacement),
      (∀ (A' B' C' : SepProp),
        Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded bigAtom pl ∗ A' ∗ B' ∗ C' ∗ R) post →
        Reaches onExit (plCode.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs) plCode ∗ A' ∗ B' ∗ C' ∗
            (R ∗ CodeAtomLoaded bigAtom pl)) post) →
      Reaches onExit (plCode.atomAddr (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs) plCode ∗ A ∗ B ∗ C ∗
          (R ∗ CodeAtomLoaded bigAtom pl)) post) :
    Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded bigAtom pl ∗ A ∗ B ∗ C ∗ R) post := by
  refine reaches_cps_subslice_noRelocs (idx := idx) halen hbs hlen4 hstart4 halign hbnd hend hrel
    (fun plCode hback => ?_)
  rw [show (A ∗ B ∗ C ∗ R) ∗ CodeAtomLoaded bigAtom pl =
        A ∗ B ∗ C ∗ (R ∗ CodeAtomLoaded bigAtom pl) by simp only [sepConj_assoc]]
  refine hrun plCode (fun A' B' C' hQ => ?_)
  rw [show CodeAtomLoaded (subAtom idx bs) plCode ∗ A' ∗ B' ∗ C' ∗
          (R ∗ CodeAtomLoaded bigAtom pl) =
        CodeAtomLoaded (subAtom idx bs) plCode ∗ (A' ∗ B' ∗ C' ∗ R) ∗
          CodeAtomLoaded bigAtom pl by simp only [sepConj_assoc]]
  exact hback _ hQ

private theorem step_invLoop16_go
    {onExit : ProcessOutcome → Prop} {pcLoop pcExit : BitVec 64}
    {C PreMem R : SepProp} {base : BitVec 64} {src dst : Poly16}
    {post : BitVec 64 → SepProp}
    {Pres : MachineRegs → MachineRegs → Prop}
    {Const : MachineRegs → Prop} {Var Extra : Nat → MachineRegs → Prop}
    (htrans : ∀ a b c, Pres a b → Pres b c → Pres a c)
    (hconst : ∀ a b, Pres a b → Const a → Const b)
    (hstep : ∀ iter, iter < 16 → ∀ rb, Const rb → Var iter rb →
      (∀ rb', Pres rb rb' → Var (iter + 1) rb' → Extra iter rb' →
        Reaches onExit (if iter + 1 < 16 then pcLoop else pcExit)
          (C ∗ regsOwn rb' ∗ PreMem ∗ loopPairInv base .full src dst (iter + 1) ∗ R) post) →
      Reaches onExit pcLoop
        (C ∗ regsOwn rb ∗ PreMem ∗ loopPairInv base .full src dst iter ∗ R) post)
    (rem : Nat) :
    ∀ iter, iter + rem = 16 → 0 < rem → ∀ rb0 rb, Pres rb0 rb → Const rb → Var iter rb →
    (∀ rb', Pres rb0 rb' → Var 16 rb' → Extra 15 rb' →
      Reaches onExit pcExit
        (C ∗ regsOwn rb' ∗ PreMem ∗ loopPairInv base .full src dst 16 ∗ R) post) →
    Reaches onExit pcLoop
      (C ∗ regsOwn rb ∗ PreMem ∗ loopPairInv base .full src dst iter ∗ R) post := by
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem' ih =>
    intro iter hrem _ rb0 rb hp0 hc hv hdone
    refine hstep iter (by omega) rb hc hv (fun rb1 hp1 hv1 he1 => ?_)
    have hp01 := htrans _ _ _ hp0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hdone rb1 hp01 hv1 he1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      exact ih (iter + 1) (by omega) hpos' rb0 rb1 hp01 (hconst _ _ hp1 hc) hv1 hdone

theorem step_invLoop16
    {onExit : ProcessOutcome → Prop} {pcLoop pcExit : BitVec 64}
    {C PreMem R : SepProp} {base : BitVec 64} {src dst : Poly16}
    {post : BitVec 64 → SepProp}
    {Pres : MachineRegs → MachineRegs → Prop}
    {Const : MachineRegs → Prop} {Var Extra : Nat → MachineRegs → Prop}
    (hrefl : ∀ r, Pres r r)
    (htrans : ∀ a b c, Pres a b → Pres b c → Pres a c)
    (hconst : ∀ a b, Pres a b → Const a → Const b)
    (hstep : ∀ iter, iter < 16 → ∀ rb, Const rb → Var iter rb →
      (∀ rb', Pres rb rb' → Var (iter + 1) rb' → Extra iter rb' →
        Reaches onExit (if iter + 1 < 16 then pcLoop else pcExit)
          (C ∗ regsOwn rb' ∗ PreMem ∗ loopPairInv base .full src dst (iter + 1) ∗ R) post) →
      Reaches onExit pcLoop
        (C ∗ regsOwn rb ∗ PreMem ∗ loopPairInv base .full src dst iter ∗ R) post)
    {rb : MachineRegs} (hc0 : Const rb) (hv0 : Var 0 rb)
    (hnext : ∀ rb', Pres rb rb' → Var 16 rb' → Extra 15 rb' →
      Reaches onExit pcExit
        (C ∗ regsOwn rb' ∗ PreMem ∗ polyVecSlots base .full dst ∗ R) post) :
    Reaches onExit pcLoop
      (C ∗ regsOwn rb ∗ PreMem ∗ polyVecSlots base .full src ∗ R) post := by
  rw [← loopPairInv_zero base .full src dst]
  refine step_invLoop16_go htrans hconst hstep 16 0 rfl (by decide) rb rb (hrefl rb) hc0 hv0
    (fun rb' hp hv he => ?_)
  rw [loopPairInv_sixteen]; exact hnext rb' hp hv he

/-! ## 1. Shared `v` `len = 2` Loop (`subAtom 4000`, `enc +0x9028` = `dec +0xc984` = `dec1 +0x1e9c`) -/

@[expose] def invVL2Atom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4000 (lit_slice_bytes% kyberEncapsNeonAtom 0x9028 0x70)
theorem invVL2Atom_len : invVL2Atom.bytes.length = 0x70 := by decide +kernel
theorem invVL2Atom_norel : invVL2Atom.relocs = [] := rfl
theorem invVL2Atom_align : Nat.max invVL2Atom.align 4 % 4 = 0 := rfl

@[expose] def InvVL2RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧
  rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧ rb.simd.v0 = rb0.simd.v0 ∧
  rb.simd.v1 = rb0.simd.v1 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧
  rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧
  rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧
  rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧
  rb.simd.v31 = rb0.simd.v31
theorem InvVL2RegsPreserved_refl (rb : MachineRegs) : InvVL2RegsPreserved rb rb := by simp [InvVL2RegsPreserved]
theorem InvVL2RegsPreserved_trans {a b c : MachineRegs} (h1 : InvVL2RegsPreserved a b) (h2 : InvVL2RegsPreserved b c) :
    InvVL2RegsPreserved a c := by simp only [InvVL2RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem invVL2Atom_spec
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (plCode.atomAddr invVL2Atom.id + 0x70#64)
        (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (plCode.atomAddr invVL2Atom.id)
      (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  refine step_invLoop16 InvVL2RegsPreserved_refl (fun _ _ _ => InvVL2RegsPreserved_trans)
    (Const := fun r => r.x10 = vBase ∧ r.x11.truncate 16 = 20159#16 ∧ r.x12.truncate 16 = 62209#16 ∧
      r.x13.truncate 16 = 3329#16 ∧ r.simd.v0 = dup8x16 1024#16 ∧ r.simd.v1 = dup8x16 0xf2ff#16 ∧
      r.simd.v16 = 0x01000100050405040302030207060706#128)
    (Var := fun i r => r.x8 = BitVec.ofNat 64 (32 * i) ∧
      r.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * i))
    (Extra := fun i r => r.x14 = vBase + BitVec.ofNat 64 (32 * i))
    (fun _ _ hp hc => by simp only [InvVL2RegsPreserved] at hp; simp [hp, hc])
    (fun iter hiter rb ⟨hx10, hw11, hw12, hw13, hv0, hv1, hv16⟩ ⟨hx8, hx9⟩ hstep => ?_)
    ⟨hx10, hw11, hw12, hw13, hv0, hv1, hv16⟩ ⟨hx8, hx9⟩
    (fun rb' hp ⟨hx8', hx9'⟩ hx14' => hnext rb' hp hx8' hx9' hx14')
  rw [(BitVec.add_zero (plCode.atomAddr invVL2Atom.id)).symm]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, inv_addr16 vBase iter,
      AtomSep.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)]
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16 ⊢
  subst hx8; subst hx9; subst hx10; subst hv0; subst hv1; subst hv16
  sym_inv_seg invVL2Atom invVL2Atom_len invVL2Atom_norel invVL2Atom_align to 0x6c
  have hasm := invNttLayer2VecPair_eq_asm
    (PolyVec128 dot ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 dot ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (127 - 4 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len2 hdot hiter; dsimp only at hpv
  simp only [hw11, hw12, hw13, tbl_zetaAtom_layer2 hiter, inv_step32 iter, inv_sub8b iter hiter]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, ← inv_addr16 _ iter, inv_mem_u64 pl _ dot _ hiter R]
  sym_branch hbne
  · rw [inv_ne_512_eq hiter, decide_eq_true_eq] at hbne
    simp only [hbne, ↓reduceIte] at hstep; rw [BitVec.add_zero]
    exact hstep _ (by simp [InvVL2RegsPreserved]) ⟨rfl, rfl⟩ rfl
  · rw [inv_ne_512_eq hiter, decide_eq_false_iff_not] at hbne
    simp only [hbne, ↓reduceIte] at hstep
    exact hstep _ (by simp [InvVL2RegsPreserved]) ⟨rfl, rfl⟩ rfl

theorem encVL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9098#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9028#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  refine lift_invLoop_subslice kyberEncapsNeonAtom_bytes_len (bs := invVL2Atom.bytes)
    (hbs := fast_slice_eq rfl rfl)
    (idx := 4000) (start := 0x9028) (len := 0x70) (endOff := 0x9098) (hrun := fun plCode hback => ?_)
  exact invVL2Atom_spec onExit plCode pl vBase dot hdot rb _ post hx8 hx9 hx10 hw11 hw12 hw13
    hv0 hv1 hv16 (fun rb' hp hx8' hx9' hx14' => hback _ _ _ (hnext rb' hp hx8' hx9' hx14'))

theorem decVL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc9f4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc984#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  refine lift_invLoop_subslice kyberDecapsNeonAtom_bytes_len (bs := invVL2Atom.bytes)
    (hbs := fast_slice_eq rfl rfl)
    (idx := 4000) (start := 0xc984) (len := 0x70) (endOff := 0xc9f4) (hrun := fun plCode hback => ?_)
  exact invVL2Atom_spec onExit plCode pl vBase dot hdot rb _ post hx8 hx9 hx10 hw11 hw12 hw13
    hv0 hv1 hv16 (fun rb' hp hx8' hx9' hx14' => hback _ _ _ (hnext rb' hp hx8' hx9' hx14'))

theorem dec1VL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f0c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1e9c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  refine lift_invLoop_subslice kyberDecapsNeonAtom_bytes_len (bs := invVL2Atom.bytes)
    (hbs := fast_slice_eq rfl rfl)
    (idx := 4000) (start := 0x1e9c) (len := 0x70) (endOff := 0x1f0c) (hrun := fun plCode hback => ?_)
  exact invVL2Atom_spec onExit plCode pl vBase dot hdot rb _ post hx8 hx9 hx10 hw11 hw12 hw13
    hv0 hv1 hv16 (fun rb' hp hx8' hx9' hx14' => hback _ _ _ (hnext rb' hp hx8' hx9' hx14'))

/-! ## 2. Shared `v` `len = 4` Loop (`subAtom 4001`, `enc +0x90c0` = `dec +0xca1c` = `dec1 +0x1f40`) -/

@[expose] def invVL4Atom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4001 (lit_slice_bytes% kyberEncapsNeonAtom 0x90c0 0x58)
theorem invVL4Atom_len : invVL4Atom.bytes.length = 0x58 := by decide +kernel
theorem invVL4Atom_norel : invVL4Atom.relocs = [] := rfl
theorem invVL4Atom_align : Nat.max invVL4Atom.align 4 % 4 = 0 := rfl

@[expose] def InvVL4RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x10 = rb0.x10 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧
  rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧ rb.simd.v0 = rb0.simd.v0 ∧
  rb.simd.v1 = rb0.simd.v1 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
  rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v17 = rb0.simd.v17 ∧
  rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧
  rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧
  rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvVL4RegsPreserved_refl (rb : MachineRegs) : InvVL4RegsPreserved rb rb := by simp [InvVL4RegsPreserved]
theorem InvVL4RegsPreserved_trans {a b c : MachineRegs} (h1 : InvVL4RegsPreserved a b) (h2 : InvVL4RegsPreserved b c) :
    InvVL4RegsPreserved a c := by simp only [InvVL4RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem invVL4Atom_spec
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (plCode.atomAddr invVL4Atom.id + 0x58#64)
        (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (plCode.atomAddr invVL4Atom.id)
      (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  refine step_invLoop16 InvVL4RegsPreserved_refl (fun _ _ _ => InvVL4RegsPreserved_trans)
    (Const := fun r => r.x10 = vBase ∧ r.simd.v0 = dup8x16 62209#16 ∧ r.simd.v1 = dup8x16 3329#16 ∧
      r.simd.v7 = 0x01000100010001000302030203020302#128)
    (Var := fun i r => r.x8 = BitVec.ofNat 64 (32 * i) ∧
      r.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * i))
    (Extra := fun i r => r.x11 = vBase + BitVec.ofNat 64 (32 * i))
    (fun _ _ hp hc => by simp only [InvVL4RegsPreserved] at hp; simp [hp, hc])
    (fun iter hiter rb ⟨hx10, hv0, hv1, hv7⟩ ⟨hx8, hx9⟩ hstep => ?_)
    ⟨hx10, hv0, hv1, hv7⟩ ⟨hx8, hx9⟩
    (fun rb' hp ⟨hx8', hx9'⟩ hx11' => hnext rb' hp hx8' hx9' hx11')
  rw [(BitVec.add_zero (plCode.atomAddr invVL4Atom.id)).symm]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, inv_addr16 vBase iter,
      AtomSep.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)]
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hx8 hx9 hx10 hv0 hv1 hv7 ⊢
  subst hx8; subst hx9; subst hx10; subst hv0; subst hv1; subst hv7
  sym_inv_seg invVL4Atom invVL4Atom_len invVL4Atom_norel invVL4Atom_align to 0x54
  have hasm := invNttLayer4VecPair_eq_asm
    (PolyVec128 p1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (63 - 2 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len4 hp1 hiter; dsimp only at hpv
  simp only [tbl_zetaAtom_layer4 hiter, inv_step32 iter, inv_sub4b iter hiter]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, ← inv_addr16 _ iter, inv_mem_u32 pl _ p1 _ hiter R]
  sym_branch hbne
  · rw [inv_ne_512_eq hiter, decide_eq_true_eq] at hbne
    simp only [hbne, ↓reduceIte] at hstep; rw [BitVec.add_zero]
    exact hstep _ (by simp [InvVL4RegsPreserved]) ⟨rfl, rfl⟩ rfl
  · rw [inv_ne_512_eq hiter, decide_eq_false_iff_not] at hbne
    simp only [hbne, ↓reduceIte] at hstep
    exact hstep _ (by simp [InvVL4RegsPreserved]) ⟨rfl, rfl⟩ rfl

theorem encVL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9118#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x90c0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  refine lift_invLoop_subslice kyberEncapsNeonAtom_bytes_len (bs := invVL4Atom.bytes)
    (hbs := fast_slice_eq rfl rfl)
    (idx := 4001) (start := 0x90c0) (len := 0x58) (endOff := 0x9118) (hrun := fun plCode hback => ?_)
  exact invVL4Atom_spec onExit plCode pl vBase p1 hp1 rb _ post hx8 hx9 hx10 hv0 hv1 hv7
    (fun rb' hp hx8' hx9' hx11' => hback _ _ _ (hnext rb' hp hx8' hx9' hx11'))

theorem decVL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xca74#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xca1c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  refine lift_invLoop_subslice kyberDecapsNeonAtom_bytes_len (bs := invVL4Atom.bytes)
    (hbs := fast_slice_eq rfl rfl)
    (idx := 4001) (start := 0xca1c) (len := 0x58) (endOff := 0xca74) (hrun := fun plCode hback => ?_)
  exact invVL4Atom_spec onExit plCode pl vBase p1 hp1 rb _ post hx8 hx9 hx10 hv0 hv1 hv7
    (fun rb' hp hx8' hx9' hx11' => hback _ _ _ (hnext rb' hp hx8' hx9' hx11'))

theorem dec1VL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f40#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  refine lift_invLoop_subslice kyberDecapsNeonAtom_bytes_len (bs := invVL4Atom.bytes)
    (hbs := fast_slice_eq rfl rfl)
    (idx := 4001) (start := 0x1f40) (len := 0x58) (endOff := 0x1f98) (hrun := fun plCode hback => ?_)
  exact invVL4Atom_spec onExit plCode pl vBase p1 hp1 rb _ post hx8 hx9 hx10 hv0 hv1 hv7
    (fun rb' hp hx8' hx9' hx11' => hback _ _ _ (hnext rb' hp hx8' hx9' hx11'))

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV
