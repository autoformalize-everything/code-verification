/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# ARMv8 Hardware AES-256 Block Operations (`LibsignalBinary.Proofs.Crypto.Aes.Armv8Block`)

Layout-generic `AbiCallOk` contracts for `encrypt::<15>`, `decrypt::<15>`,
`decrypt_par::<15, U17>` (disjoint and in-place), and FIPS 197 corollaries.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Armv8Block

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  CodeAtomLoaded regsOwn StackBelow ptsToU128 Entails
)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  evalAesOp_aesd_comm armv8ExpandKey armv8InvExpandedKeys armv8Encrypt15 armv8Decrypt15
  armv8DecryptPar17 roundKeys15At blocks17At
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  armv8Encrypt15_bytesToKey32 armv8Decrypt15_bytesToKey32 armv8DecryptPar17_bytesToKey32
)

attribute [local irreducible] evalAesOp

/-- Short alias for the monomorphized `aes::armv8::encdec::encrypt::<15>` code atom. -/
abbrev armv8Encrypt15Atom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the monomorphized `aes::armv8::encdec::decrypt::<15>` code atom. -/
abbrev armv8Decrypt15Atom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the monomorphized `aes::armv8::encdec::decrypt_par::<15, U17>` code atom. -/
abbrev armv8DecryptPar17Atom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtom
#derive_code_word_tree armv8DecryptPar17Atom

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  rw [show (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) by sep_perm]
  exact Reaches.pure_left h

/-! ## 1. `encrypt::<15>` & `decrypt::<15>` (`39` Insns Each) -/

/-- Disjoint `inPtr` / `outPtr` AAPCS64 contract for `aes::armv8::encdec::encrypt::<15>`. -/
@[expose] def armv8Encrypt15DisjointSpec (ekPtr inPtr outPtr : BitVec 64)
    (dqEk dqIn : Dfrac) (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ekPtr ∧ rb.x1 = inPtr ∧ rb.x2 = outPtr⌝ ∗
    (roundKeys15At ekPtr dqEk ek ∗ ptsToU128 inPtr dqIn blk ∗ ptsToU128 outPtr .full oldOut)
  post := fun _ _ =>
    roundKeys15At ekPtr dqEk ek ∗ ptsToU128 inPtr dqIn blk ∗
    ptsToU128 outPtr .full (armv8Encrypt15 ek blk)

/-- In-place (`inPtr = outPtr = blkPtr`) AAPCS64 contract for `aes::armv8::encdec::encrypt::<15>`. -/
@[expose] def armv8Encrypt15InPlaceSpec (ekPtr blkPtr : BitVec 64)
    (dqEk : Dfrac) (ek : Vector (BitVec 128) 15) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At ekPtr dqEk ek ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At ekPtr dqEk ek ∗ ptsToU128 blkPtr .full (armv8Encrypt15 ek blk)

/-- Disjoint `inPtr` / `outPtr` AAPCS64 contract for `aes::armv8::encdec::decrypt::<15>`. -/
@[expose] def armv8Decrypt15DisjointSpec (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = inPtr ∧ rb.x2 = outPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ ptsToU128 inPtr dqIn blk ∗ ptsToU128 outPtr .full oldOut)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ ptsToU128 inPtr dqIn blk ∗
    ptsToU128 outPtr .full (armv8Decrypt15 dk blk)

/-- In-place (`inPtr = outPtr = blkPtr`) AAPCS64 contract for `aes::armv8::encdec::decrypt::<15>`. -/
@[expose] def armv8Decrypt15InPlaceSpec (dkPtr blkPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ ptsToU128 blkPtr .full (armv8Decrypt15 dk blk)

local macro "prove_block15_disj" spec:ident : tactic =>
  `(tactic| (
    apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [$spec:ident, roundKeys15At]
    refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
    subst hx0 hx1 hx2; sym_steps; sym_ret))

local macro "prove_block15_inplace" spec:ident : tactic =>
  `(tactic| (
    apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [$spec:ident, roundKeys15At]
    refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
    have _hx2' : rb.x2 = rb.x1 := hx2.trans hx1.symm
    subst hx0 hx1; sym_steps; sym_ret))

/-- `armv8Encrypt15Atom` satisfies `armv8Encrypt15DisjointSpec` (`0-sorry`). -/
theorem armv8_encrypt15_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr inPtr outPtr : BitVec 64) (dqEk dqIn : Dfrac)
    (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id)
      (CodeAtomLoaded armv8Encrypt15Atom pl)
      (armv8Encrypt15DisjointSpec ekPtr inPtr outPtr dqEk dqIn ek blk oldOut) := by
  prove_block15_disj armv8Encrypt15DisjointSpec

/-- `armv8Encrypt15Atom` satisfies `armv8Encrypt15InPlaceSpec` (`0-sorry`). -/
theorem armv8_encrypt15_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id)
      (CodeAtomLoaded armv8Encrypt15Atom pl)
      (armv8Encrypt15InPlaceSpec ekPtr blkPtr dqEk ek blk) := by
  prove_block15_inplace armv8Encrypt15InPlaceSpec

/-- `armv8Decrypt15Atom` satisfies `armv8Decrypt15DisjointSpec` (`0-sorry`). -/
theorem armv8_decrypt15_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl)
      (armv8Decrypt15DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blk oldOut) := by
  prove_block15_disj armv8Decrypt15DisjointSpec

/-- `armv8Decrypt15Atom` satisfies `armv8Decrypt15InPlaceSpec` (`0-sorry`). -/
theorem armv8_decrypt15_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (dk : Vector (BitVec 128) 15) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl)
      (armv8Decrypt15InPlaceSpec dkPtr blkPtr dqDk dk blk) := by
  prove_block15_inplace armv8Decrypt15InPlaceSpec

/-! ## 2. `aes::armv8::encdec::decrypt_par::<15, U17>` (`503` Insns) -/

/-- Disjoint `inPtr` / `outPtr` AAPCS64 contract for `aes::armv8::encdec::decrypt_par::<15, U17>`. -/
@[expose] def armv8DecryptPar17DisjointSpec (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15)
    (blks oldOut : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = inPtr ∧ rb.x2 = outPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗ blocks17At outPtr .full oldOut)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗
    blocks17At outPtr .full (armv8DecryptPar17 dk blks)

/-- In-place (`inPtr = outPtr = bufPtr`) AAPCS64 contract for `decrypt_par::<15, U17>`. -/
@[expose] def armv8DecryptPar17InPlaceSpec (dkPtr bufPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full blks)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full (armv8DecryptPar17 dk blks)

private def parRound1 (rk b : BitVec 128) : BitVec 128 :=
  evalAesOp .AESIMC 0#128 (evalAesOp .AESD b rk)

private def parRound1Vec (rk : BitVec 128) (s : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => parRound1 rk s[i.val]

private def parRound2 (rk0 rk1 : BitVec 128) (s : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => parRound1 rk1 (parRound1 rk0 s[i.val])

private theorem parRound2_eq_comp (rk0 rk1 : BitVec 128) (s : Vector (BitVec 128) 17) :
    parRound1Vec rk1 (parRound1Vec rk0 s) = parRound2 rk0 rk1 s := by
  apply Vector.ext; intro i hi; simp only [parRound1Vec, parRound2, Vector.getElem_ofFn]

private def parFinal3 (rk12 rk13 rk14 : BitVec 128) (s : Vector (BitVec 128) 17) :
    Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => rk14 ^^^ evalAesOp .AESD (parRound1 rk12 s[i.val]) rk13

private theorem parFinal3_chain_eq (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) :
    parFinal3 dk[12] dk[13] dk[14]
      (parRound2 dk[10] dk[11] (parRound2 dk[8] dk[9] (parRound2 dk[6] dk[7]
        (parRound2 dk[4] dk[5] (parRound2 dk[2] dk[3] (parRound2 dk[0] dk[1] blks)))))) =
    armv8DecryptPar17 dk blks := by
  apply Vector.ext; intro i hi
  simp only [parFinal3, parRound2, parRound1, armv8DecryptPar17,
    Vector.getElem_ofFn, Vector.getElem_map]
  simp only [evalAesOp_aesd_comm _ dk[0], evalAesOp_aesd_comm _ dk[1],
    evalAesOp_aesd_comm _ dk[2], evalAesOp_aesd_comm _ dk[3], evalAesOp_aesd_comm _ dk[4],
    evalAesOp_aesd_comm _ dk[5], evalAesOp_aesd_comm _ dk[6], evalAesOp_aesd_comm _ dk[7],
    evalAesOp_aesd_comm _ dk[8], evalAesOp_aesd_comm _ dk[9], evalAesOp_aesd_comm _ dk[10],
    evalAesOp_aesd_comm _ dk[11], evalAesOp_aesd_comm _ dk[12], evalAesOp_aesd_comm _ dk[13]]; rfl

private structure Par17Lanes (rb0 : MachineRegs) (dkPtr outPtr : BitVec 64)
    (s : Vector (BitVec 128) 17) (rb : MachineRegs) : Prop where
  (cs : AtomSep.CalleeSavedPreserved rb0 rb) (x30 : rb.x30 = rb0.x30)
  (x0 : rb.x0 = dkPtr) (x2 : rb.x2 = outPtr)
  (l0 : rb.simd.v2 = s[0]) (l1 : rb.simd.v1 = s[1]) (l2 : rb.simd.v0 = s[2])
  (l3 : rb.simd.v24 = s[3]) (l4 : rb.simd.v23 = s[4]) (l5 : rb.simd.v20 = s[5])
  (l6 : rb.simd.v21 = s[6]) (l7 : rb.simd.v22 = s[7]) (l8 : rb.simd.v19 = s[8])
  (l9 : rb.simd.v18 = s[9]) (l10 : rb.simd.v17 = s[10]) (l11 : rb.simd.v16 = s[11])
  (l12 : rb.simd.v7 = s[12]) (l13 : rb.simd.v6 = s[13]) (l14 : rb.simd.v3 = s[14])
  (l15 : rb.simd.v4 = s[15]) (l16 : rb.simd.v5 = s[16])

private theorem par17_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (A ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

private theorem par17_cs_trans {a b c : MachineRegs}
    (h1 : AtomSep.CalleeSavedPreserved a b) (h2 : AtomSep.CalleeSavedPreserved b c) :
    AtomSep.CalleeSavedPreserved a c := by
  cases h1; cases h2; constructor <;> simp [*]

private abbrev par17LanesSimd (rb : MachineRegs) (s : Vector (BitVec 128) 17) : AtomSep.SimdRegs :=
  { rb.simd with
    v2 := s[0], v1 := s[1], v0 := s[2], v24 := s[3], v23 := s[4], v20 := s[5],
    v21 := s[6], v22 := s[7], v19 := s[8], v18 := s[9], v17 := s[10], v16 := s[11],
    v7 := s[12], v6 := s[13], v3 := s[14], v4 := s[15], v5 := s[16] }

private theorem par17Lanes_eta {rb0 rb : MachineRegs} {dkPtr outPtr : BitVec 64}
    {s : Vector (BitVec 128) 17} (h : Par17Lanes rb0 dkPtr outPtr s rb) :
    rb = { rb with x0 := dkPtr, x2 := outPtr, x30 := rb0.x30, simd := par17LanesSimd rb s } := by
  rcases h with ⟨_, hx30, hx0, hx2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  cases rb; cases ‹AtomSep.SimdRegs›
  dsimp only [par17LanesSimd] at hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  subst hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; rfl

private theorem par17Lanes_eta_v27_v26 {rb0 rb : MachineRegs} {dkPtr outPtr : BitVec 64}
    {s : Vector (BitVec 128) 17} {k27 k26 : BitVec 128}
    (hl : Par17Lanes rb0 dkPtr outPtr s rb) (hv27 : rb.simd.v27 = k27) (hv26 : rb.simd.v26 = k26) :
    rb = { rb with
      x0 := dkPtr, x2 := outPtr, x30 := rb0.x30,
      simd := { par17LanesSimd rb s with v27 := k27, v26 := k26 } } := by
  cases hv27; cases hv26; exact par17Lanes_eta hl

private theorem par17Lanes_eta_v27 {rb0 rb : MachineRegs} {dkPtr outPtr : BitVec 64}
    {s : Vector (BitVec 128) 17} {k27 : BitVec 128}
    (hl : Par17Lanes rb0 dkPtr outPtr s rb) (hv27 : rb.simd.v27 = k27) :
    rb = { rb with
      x0 := dkPtr, x2 := outPtr, x30 := rb0.x30,
      simd := { par17LanesSimd rb s with v27 := k27 } } := by
  cases hv27; exact par17Lanes_eta hl

local macro "par17_round_step" hl:ident "," heta:ident "," off:num "," lanePred:term ","
    rbN:ident "," hrbN:ident "," hlanes:ident : tactic =>
  `(tactic| (
    rw [$heta:ident]; dsimp only [par17LanesSimd]; sym_steps to $off:num
    refine par17_bind_regs fun $rbN:ident $hrbN:ident => ?_
    have $hlanes:ident : $lanePred $rbN:ident := by
      refine ⟨par17_cs_trans ($hl:ident).cs (by rw [$hrbN:ident, $heta:ident]; constructor <;> rfl),
        by rw [$hrbN:ident], by rw [$hrbN:ident], by rw [$hrbN:ident],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals rw [$hrbN:ident]; simp [parRound2, parRound1Vec, parRound1]))

private theorem par17_seg0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr inPtr outPtr : BitVec 64} {dqDk dqIn : Dfrac}
    {dk : Vector (BitVec 128) 15} {blks : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hx0 : rb0.x0 = dkPtr) (hx1 : rb0.x1 = inPtr) (hx2 : rb0.x2 = outPtr)
    (hcont : ∀ rb1, Par17Lanes rb0 dkPtr outPtr (parRound2 dk[0] dk[1] blks) rb1 →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x138#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb1 ∗
          roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb0 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗ R) post := by
  have hrb0 : rb0 = { rb0 with x0 := dkPtr, x1 := inPtr, x2 := outPtr } := by
    cases rb0; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  rw [hrb0]; dsimp only [roundKeys15At, blocks17At]; sym_steps to 0x138
  refine par17_bind_regs fun rb1 hrb1 => ?_
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound2 dk[0] dk[1] blks) rb1 := by
    rw [hrb1, hrb0]
    refine ⟨by constructor <;> rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [parRound2, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb1 hlanes)
  dsimp only [roundKeys15At, blocks17At]; sep_perm

private def par17Mid720 (rb : MachineRegs) (dkPtr outPtr x30 : BitVec 64)
    (dk : Vector (BitVec 128) 15) (s : Vector (BitVec 128) 17) : MachineRegs :=
  { rb with
    x0 := dkPtr, x2 := outPtr, x30 := x30,
    simd :=
      { rb.simd with
        v2 := dk[14] ^^^ evalAesOp .AESD (parRound1 dk[12] s[0]) dk[13],
        v1 := dk[14] ^^^ evalAesOp .AESD (parRound1 dk[12] s[1]) dk[13],
        v0 := dk[14] ^^^ evalAesOp .AESD (parRound1 dk[12] s[2]) dk[13],
        v24 := evalAesOp .AESD (parRound1 dk[12] s[3]) dk[13],
        v23 := parRound1 dk[12] s[4], v20 := parRound1 dk[12] s[5],
        v21 := evalAesOp .AESD (parRound1 dk[12] s[6]) dk[13],
        v22 := evalAesOp .AESD (parRound1 dk[12] s[7]) dk[13],
        v19 := parRound1 dk[12] s[8], v18 := parRound1 dk[12] s[9],
        v17 := parRound1 dk[12] s[10],
        v16 := s[11], v7 := s[12], v6 := s[13], v3 := s[14], v4 := s[15], v5 := s[16],
        v25 := dk[12], v26 := dk[13], v27 := dk[14] } }

private theorem par17_seg6b {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac} {dk : Vector (BitVec 128) 15}
    {s oldOut : Vector (BitVec 128) 17} {Extra : SepProp} {rb0 rb6 rb6m : MachineRegs}
    (hl : Par17Lanes rb0 dkPtr outPtr s rb6)
    (hmid : rb6m = par17Mid720 rb6 dkPtr outPtr rb0.x30 dk s) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x720#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6m ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At outPtr .full oldOut ∗
        StackBelow rb0.sp 0 ∗ Extra)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          (roundKeys15At dkPtr dqDk dk ∗ Extra ∗
           blocks17At outPtr .full (parFinal3 dk[12] dk[13] dk[14] s))) := by
  have _hcs := hl.cs; rw [hmid]; dsimp only [par17Mid720, blocks17At]
  simp only [parFinal3, parRound1, Vector.getElem_ofFn]; sym_steps; sym_ret

private theorem par17_chain_a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac} {dk : Vector (BitVec 128) 15}
    {s : Vector (BitVec 128) 17} {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb1 : MachineRegs} (hl1 : Par17Lanes rb0 dkPtr outPtr s rb1)
    (hcont : ∀ rb5,
      Par17Lanes rb0 dkPtr outPtr
        (parRound2 dk[8] dk[9] (parRound2 dk[6] dk[7] (parRound2 dk[4] dk[5] (parRound2 dk[2] dk[3] s)))) rb5 →
      rb5.simd.v27 = dk[10] → rb5.simd.v26 = dk[11] →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x58c#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb5 ∗ roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x138#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb1 ∗ roundKeys15At dkPtr dqDk dk ∗ R) post := by
  dsimp only [roundKeys15At]
  have he1 := par17Lanes_eta hl1
  par17_round_step hl1, he1, 0x24c, Par17Lanes rb0 dkPtr outPtr (parRound2 dk[2] dk[3] s), rb2, hrb2, hl2
  clear he1 hrb2 hl1
  have he2 := par17Lanes_eta hl2
  par17_round_step hl2, he2, 0x360,
    Par17Lanes rb0 dkPtr outPtr (parRound2 dk[4] dk[5] (parRound2 dk[2] dk[3] s)), rb3, hrb3, hl3
  clear he2 hrb3 hl2
  have he3 := par17Lanes_eta hl3
  par17_round_step hl3, he3, 0x474,
    Par17Lanes rb0 dkPtr outPtr (parRound2 dk[6] dk[7] (parRound2 dk[4] dk[5] (parRound2 dk[2] dk[3] s))),
    rb4, hrb4, hl4
  clear he3 hrb4 hl3
  have he4 := par17Lanes_eta hl4
  par17_round_step hl4, he4, 0x58c,
    Par17Lanes rb0 dkPtr outPtr
      (parRound2 dk[8] dk[9] (parRound2 dk[6] dk[7] (parRound2 dk[4] dk[5] (parRound2 dk[2] dk[3] s)))),
    rb5, hrb5, hl5
  refine Reaches.mono_pre ?_ (hcont rb5 hl5 (by rw [hrb5]) (by rw [hrb5]))
  dsimp only [roundKeys15At]; sep_perm

private theorem par17_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac} {dk : Vector (BitVec 128) 15}
    {blks oldOut : Vector (BitVec 128) 17} {Extra : SepProp}
    {rb0 rb1 : MachineRegs} (hl1 : Par17Lanes rb0 dkPtr outPtr (parRound2 dk[0] dk[1] blks) rb1) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x138#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb1 ∗
        roundKeys15At dkPtr dqDk dk ∗
        (blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0 ∗ Extra))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          (roundKeys15At dkPtr dqDk dk ∗ Extra ∗
           blocks17At outPtr .full (armv8DecryptPar17 dk blks))) := by
  rw [← parFinal3_chain_eq dk blks]
  refine par17_chain_a hl1 fun rb5 hl5 hv27_5 hv26_5 => ?_
  set s5 := parRound2 dk[8] dk[9] (parRound2 dk[6] dk[7]
    (parRound2 dk[4] dk[5] (parRound2 dk[2] dk[3] (parRound2 dk[0] dk[1] blks))))
  dsimp only [roundKeys15At]
  have he5 := par17Lanes_eta_v27_v26 hl5 hv27_5 hv26_5
  par17_round_step hl5, he5, 0x618, Par17Lanes rb0 dkPtr outPtr (parRound1Vec dk[10] s5), rb5m, hrb5m, hl5m
  have hv27m : rb5m.simd.v27 = dk[14] := by rw [hrb5m]
  have hv26m : rb5m.simd.v26 = dk[11] := by rw [hrb5m]
  clear he5 hrb5m hl5 hv27_5 hv26_5
  have he5m := par17Lanes_eta_v27_v26 hl5m hv27m hv26m
  par17_round_step hl5m, he5m, 0x6a0,
    Par17Lanes rb0 dkPtr outPtr (parRound1Vec dk[11] (parRound1Vec dk[10] s5)), rb6, hrb6, hl6
  have hv27_6 : rb6.simd.v27 = dk[14] := by rw [hrb6]
  clear he5m hrb6 hl5m hv27m hv26m
  rw [parRound2_eq_comp] at hl6
  rw [par17Lanes_eta_v27 hl6 hv27_6]; dsimp only [par17LanesSimd]; sym_steps to 0x720
  refine par17_bind_regs fun rb6m hmid =>
    Reaches.mono_pre (by dsimp only [roundKeys15At]; sep_perm)
      (par17_seg6b (dqDk := dqDk) (oldOut := oldOut) hl6 hmid)

/-- `armv8DecryptPar17Atom` satisfies `armv8DecryptPar17DisjointSpec` (`0-sorry`). -/
theorem armv8_decrypt_par17_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blks oldOut : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl)
      (armv8DecryptPar17DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blks oldOut) := by
  apply AbiCallOk.of_exact_stack; intro rb0 _hsp; dsimp only [armv8DecryptPar17DisjointSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  refine Reaches.mono_pre ?_ (par17_seg0 (dqDk := dqDk) (dqIn := dqIn) (dk := dk) (blks := blks)
    (R := blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0) rb0 hx0 hx1 hx2 fun rb1 hl1 =>
      Reaches.mono_pre (by sep_perm) (Reaches.mono_post
        (fun _ => AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm))
        (par17_chain_ok (dqDk := dqDk) (Extra := blocks17At inPtr dqIn blks) (oldOut := oldOut) hl1)))
  sep_perm

/-- `armv8DecryptPar17Atom` satisfies `armv8DecryptPar17InPlaceSpec` (`0-sorry`). -/
theorem armv8_decrypt_par17_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl)
      (armv8DecryptPar17InPlaceSpec dkPtr bufPtr dqDk dk blks) := by
  apply AbiCallOk.of_exact_stack; intro rb0 _hsp; dsimp only [armv8DecryptPar17InPlaceSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  refine Reaches.mono_pre ?_ (par17_seg0 (dqDk := dqDk) (dqIn := .full) (dk := dk) (blks := blks)
    (R := StackBelow rb0.sp 0 ∗ AtomSep.emp) rb0 hx0 hx1 hx2 fun rb1 hl1 =>
      Reaches.mono_pre (by sep_perm) (Reaches.mono_post
        (fun _ => AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm))
        (par17_chain_ok (dqDk := dqDk) (Extra := AtomSep.emp) (oldOut := blks) hl1)))
  sep_perm

/-! ## 3. FIPS 197 `CryptoGames.AES256` Corollaries -/

/-- FIPS 197 `aes256Enc` corollary for in-place `encrypt::<15>` (`keyBytes.length = 32`). -/
theorem armv8_encrypt15_aes256Enc_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) (CodeAtomLoaded armv8Encrypt15Atom pl)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
          (roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full blk)
        post := fun _ _ => roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗
          ptsToU128 blkPtr .full
            (CryptoGames.AES256.aes256Enc (CryptoGames.HKDF.bytesToKey32 keyBytes) blk) } := by
  rw [← armv8Encrypt15_bytesToKey32 hkey]
  exact armv8_encrypt15_inplace_atom_ok onExit pl ekPtr blkPtr dqEk (armv8ExpandKey keyBytes) blk

/-- FIPS 197 `aes256Dec` corollary for in-place `decrypt::<15>` (`keyBytes.length = 32`). -/
theorem armv8_decrypt15_aes256Dec_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id) (CodeAtomLoaded armv8Decrypt15Atom pl)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
          (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            ptsToU128 blkPtr .full blk)
        post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          ptsToU128 blkPtr .full
            (CryptoGames.AES256.aes256Dec (CryptoGames.HKDF.bytesToKey32 keyBytes) blk) } := by
  rw [← armv8Decrypt15_bytesToKey32 hkey]
  exact armv8_decrypt15_inplace_atom_ok onExit pl dkPtr blkPtr dqDk
    (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blk

/-- FIPS 197 `aes256Dec` corollary for in-place 17-block `decrypt_par::<15, U17>`. -/
theorem armv8_decrypt_par17_aes256Dec_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id) (CodeAtomLoaded armv8DecryptPar17Atom pl)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
          (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            blocks17At bufPtr .full blks)
        post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          blocks17At bufPtr .full
            (blks.map (CryptoGames.AES256.aes256Dec (CryptoGames.HKDF.bytesToKey32 keyBytes))) } := by
  rw [← armv8DecryptPar17_bytesToKey32 hkey]
  exact armv8_decrypt_par17_inplace_atom_ok onExit pl dkPtr bufPtr dqDk
    (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blks

end LibsignalBinary.Proofs.Crypto.Aes.Armv8Block
