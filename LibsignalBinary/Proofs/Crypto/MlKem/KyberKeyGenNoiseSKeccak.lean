/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# `sHat` `SHAKE-256(sigma ‖ [0..3])` & `.rodata` Spill Setup (`KyberKeyGenNoiseSKeccak`)

Proves `kg_noiseS_keccak_ok : KgNoiseSKeccakSpec` (`+0x376c .. +0x3b4c` of `kyberKeyGenNeonAtom`):
- Carves a single `0x3e0`-byte region slice (`b10RegionBytes`) out of `kyberKeyGenNeonAtom` so all
  sub-atom byte equalities and `call26` opcode checks evaluate on 992 bytes.
- `step_s_prf` (`+0x376c → +0x38bc`): steps `+0x376c..+0x3884` (`sym_block`), dispatches
  `keccak2_136_1f` (`+0x3884`, nonces `0, 1`), steps `+0x3888..+0x38b8` (`sym_block`), and
  dispatches `keccak2_136_1f` (`+0x38b8`, nonces `2, 3`), leaving `sigma` at `sp + 0x5210` and
  the 4 × 128-B PRF buffers at `sp + {0x5ab0, 0x5b30, 0x61d0, 0x0950}`.
- `step_s_rodata` (`+0x38bc → +0x3b4c`): steps the relocated sub-atom (`decaps_fast_steps`) copying
  `prf0..3` to `kgNoiseS4Bufs sp sigma` (`[sp+0x5250..0x5450)`), spilling all 24 `.rodata.cst16`
  shuffle vectors to `kgCbd2CstSlots sp`, and initializing `KgSLoopInv` + `x1 = 0`,
  `x4 = sp + 0x5250`, `x9 = (sp + 0x21d0) + 16`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSKeccak

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow AbiCallOk
  ptsTo ptsToUninit regsOwn
)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RelocSite RODataAtomLoaded relocSiteAt
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
  cst16_off2960Atom cst16_off2970Atom cst16_off2980Atom cst16_off2990Atom
  cst16_off29a0Atom cst16_off29b0Atom cst16_off29c0Atom cst16_off29d0Atom
  cst16_off29e0Atom cst16_off29f0Atom cst16_off2a00Atom cst16_off2a10Atom
  cst16_off2a20Atom cst16_off2a30Atom cst16_off2a40Atom cst16_off2a50Atom
  cst16_off2a60Atom cst16_off2a70Atom cst16_off2a80Atom cst16_off2a90Atom
  cst16_off2aa0Atom cst16_off2ab0Atom cst16_off2ac0Atom cst16_off2ad0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  zetaAtom uninitSlots16 ptsToUninit_eq_uninitSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (step_call26_fast)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (
  csRegs csRegs_eq_of_preserved
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup (
  sp_uninit_split sigma_pair_sp sigma_msg33_sp slicePair_sp oct_128_ptsTo
  rw_sep_at bind_regs_at forget_ptsTo_at forget_zero8_sp
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice
  shiftPlSub_atomAddr_ne shiftPlSub_resolve_atom_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  KyberKeyGenCbdRoCtxA KyberKeyGenCbdRoCtxB kgCbd2CstSlots
  ctx_kyberKeyGenNeon ctx_keccak ctx_cbdRoA ctx_cbdRoB
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSLoopHdrOff KgSLoopInv kgNoiseS4Bufs KgNoiseSKeccakSpec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. Tight Region Slice, Sub-Atoms, & Context Combinators -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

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

private def b10RegionBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x376c 0x03e0

private theorem b10RegionBytes_eq :
    b10RegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x376c).take 0x03e0 :=
  fast_slice_eq rfl rfl

private theorem b10RegionBytes_len : b10RegionBytes.length = 0x03e0 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem kg_drop_take_of_region (rel len : Nat) (h : rel + len ≤ 0x03e0 := by decide) :
    (kyberKeyGenNeonAtom.bytes.drop (0x376c + rel)).take len =
      (b10RegionBytes.drop rel).take len := by
  rw [b10RegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem kg_call26_of_region {rel : Nat} (h : rel + 4 ≤ 0x03e0 := by decide)
    (hw : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes rel b10RegionBytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x376c + rel) &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake : (b10RegionBytes.drop rel).take 4 = (kyberKeyGenNeonAtom.bytes.drop (0x376c + rel)).take 4 :=
    (kg_drop_take_of_region rel 4 h).symm
  have hword : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hword kyberKeyGenNeonAtom.bytes (0x376c + rel), ← htake, ← hword b10RegionBytes rel,
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact hw

private def sPrf01Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x376c 0x0118

private theorem sPrf01Bytes_eq :
    sPrf01Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x376c).take 0x0118 := by
  rw [show (0x376c : Nat) = 0x376c + 0 from rfl, kg_drop_take_of_region 0 0x0118 (by decide)]
  exact fast_slice_eq rfl rfl

private theorem sPrf01_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 9101 sPrf01Bytes)
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x376c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0118) sPrf01Bytes_eq (by decide) (by decide) (by decide)
    (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide)

private def sPrf23Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x3888 0x0030

private theorem sPrf23Bytes_eq :
    sPrf23Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x3888).take 0x0030 := by
  rw [show (0x3888 : Nat) = 0x376c + 0x011c from rfl,
      kg_drop_take_of_region 0x011c 0x0030 (by decide)]
  exact fast_slice_eq rfl rfl

private theorem sPrf23_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 9102 sPrf23Bytes)
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x3888#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0030) sPrf23Bytes_eq (by decide) (by decide) (by decide)
    (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide)

private def sRoBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x38bc 0x0290

private theorem sRoBytes_eq :
    sRoBytes = (kyberKeyGenNeonAtom.bytes.drop 0x38bc).take 0x0290 := by
  rw [show (0x38bc : Nat) = 0x376c + 0x0150 from rfl,
      kg_drop_take_of_region 0x0150 0x0290 (by decide)]
  exact fast_slice_eq rfl rfl

private def sRoRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x38bc 0x0290

private theorem sRo_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtomRel 9103 sRoBytes sRoRelocs)
        (shiftPlSub pl (subRelId 9103) kyberKeyGenNeonAtom.id 0x38bc) :=
  codeAtomLoaded_subslice (idx := 9103) (start := 0x38bc) (len := 0x0290)
    sRoBytes_eq (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [kyberKeyGenNeonAtom_len]; omega)
    (by decide) (by decide) (by decide) (by decide)

private theorem hw_0x3884 :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x3884 &&& 0xfc000000#32 = 0x94000000#32 :=
  kg_call26_of_region (rel := 0x0118)

private theorem hw_0x38b8 :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x38b8 &&& 0xfc000000#32 = 0x94000000#32 :=
  kg_call26_of_region (rel := 0x014c)

private theorem kg_sp_off_bnd {sp : BitVec 64} {off len : Nat}
    (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hlen : 0 < len := by decide) (hle : off + len ≤ 0x6400 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : sp.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private def keepKgCtx (pl : LinkPlacement) : SepProp :=
  KyberKeyGenLoadedCtx pl

section OpaqueCtx
attribute [local irreducible] keepKgCtx

private theorem with_kg_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)))
    (hend : start + len = endOff := by decide)
    (hstep : ∀ plSub : LinkPlacement,
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtom idx bs) plSub ∗ keepKgCtx pl ∗ Q) →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 endOff)
          (KyberKeyGenLoadedCtx pl ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit (plSub.atomAddr (subAtom idx bs).id + 0#64)
        (CodeAtomLoaded (subAtom idx bs) plSub ∗ keepKgCtx pl ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)
      (KyberKeyGenLoadedCtx pl ∗ R) post := by
  let plSub := shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)
  have hdup : (KyberKeyGenLoadedCtx pl ∗ R) ⊢
      CodeAtomLoaded (subAtom idx bs) plSub ∗ keepKgCtx pl ∗ R := by
    unfold keepKgCtx
    conv => lhs; rw [AtomSep.pers_dup (KyberKeyGenLoadedCtx pl), AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono (Entails.trans (ctx_kyberKeyGenNeon pl) hSub) (Entails.refl _)
  refine Reaches.mono_pre hdup ?_
  have h0 : plSub.atomAddr (subAtom idx bs).id + 0#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start := by
    change (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start) + 0#64 = _
    exact BitVec.add_zero _
  rw [← h0]
  refine hstep plSub fun P Q hPQ hcont => ?_
  have hpc : plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepKgCtx
  exact AtomSep.sepConj_elim_right _ _

private theorem with_kg_subAtomRel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    {subCtx R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) kyberKeyGenNeonAtom.id start))
    (hCtx : KyberKeyGenLoadedCtx pl ⊢ subCtx)
    (hend : start + len = endOff := by decide)
    (hstep :
      let plSub := shiftPlSub pl (subRelId idx) kyberKeyGenNeonAtom.id start
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ keepKgCtx pl ∗ Q) →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 endOff)
          (KyberKeyGenLoadedCtx pl ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit
        ((shiftPlSub pl (subRelId idx) kyberKeyGenNeonAtom.id start).atomAddr
          (subAtomRel idx bs rels).id + 0#64)
        (CodeAtomLoaded (subAtomRel idx bs rels)
          (shiftPlSub pl (subRelId idx) kyberKeyGenNeonAtom.id start) ∗
          subCtx ∗ keepKgCtx pl ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)
      (KyberKeyGenLoadedCtx pl ∗ R) post := by
  let plSub := shiftPlSub pl (subRelId idx) kyberKeyGenNeonAtom.id start
  have hdup : (KyberKeyGenLoadedCtx pl ∗ R) ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ subCtx ∗ keepKgCtx pl ∗ R := by
    unfold keepKgCtx
    conv =>
      lhs
      rw [AtomSep.pers_dup (KyberKeyGenLoadedCtx pl), AtomSep.pers_dup (KyberKeyGenLoadedCtx pl)]
    have h1 := Entails.trans (ctx_kyberKeyGenNeon pl) hSub
    refine Entails.trans
      (AtomSep.sepConj_mono
        (AtomSep.sepConj_mono (AtomSep.sepConj_mono h1 hCtx) (Entails.refl _)) (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hdup ?_
  have ha : plSub.atomAddr (subAtomRel idx bs rels).id =
      pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start := by
    simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
  rw [show pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start =
      plSub.atomAddr (subAtomRel idx bs rels).id + 0#64 by rw [ha, BitVec.add_zero]]
  refine hstep fun P Q hPQ hcont => ?_
  rw [show plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len =
      pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 endOff by
        rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, hend]]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepKgCtx; exact AtomSep.sepConj_elim_right _ _

end OpaqueCtx

private theorem step_kg_keccak2_1f {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {off : Nat} {r : RelocSite}
    {P Frame : SepProp} {rb : MachineRegs} {sp : BitVec 64} {cap : Nat}
    {descPtr p0 p1 out1 out2 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off = some r)
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0) (hcap : 1136 ≤ cap)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = 128#64)
    (hx3 : rb.x3 = out2) (hx4 : rb.x4 = 128#64)
    (hlen_eq : msg0.length = msg1.length) (hlen_lt : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hkind : r.kind = .call26 := by decide +kernel) (hadd : r.addend = 0 := by decide +kernel)
    (htgt : r.target = .atom keccak2_136_1fAtom.id 0 := by decide +kernel)
    (hw0 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hp : P ⊢ (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
      ptsTo descPtr .full (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
      ptsToUninit out1 128 ∗ ptsToUninit out2 128) ∗ Frame)
    (hcont : ∀ rb' : MachineRegs,
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (KyberKeyGenLoadedCtx pl ∗ regsOwn (csRegs rb rb') ∗ StackBelow sp cap ∗
         (ptsTo descPtr .full (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
          ptsTo out1 .full (shake256List 128 msg0) ∗
          ptsTo out2 .full (shake256List 128 msg1)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off) P post := by
  refine Reaches.mono_pre hp ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]; subst hrb_sp
  refine step_call26_fast (Frame := Frame)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full p0 p1 msg0 msg1)
    (ctx_kyberKeyGenNeon pl) hrel hven (by rw [htgt]; simp [LinkPlacement.targetBase])
    (AbiCallOk.mono_ctx (ctx_keccak pl) (hk.keccak2_136_1f_ok onExit 128 .full .full .full p0 p1 msg0 msg1))
    hkind hadd (by rw [htgt]; rfl) hw0 (by decide +kernel) hsp hcap ?_ (fun rb' hcs => ?_)
  · dsimp only [keccak2_136_1fSpec]; rw [hx0, hx1, hx3, AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left ⟨Or.inr rfl, hx2, hx4, hlen_eq, hlen_lt, hp0_bnd, hp1_bnd⟩
        Entails.rfl))
  · dsimp only [keccak2_136_1fSpec]; rw [hx0, hx1, hx3, csRegs_eq_of_preserved hcs]
    exact Reaches.mono_pre (by sep_frame) (hcont rb')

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

private theorem roData_shiftPlSub {atom : ObjDataAtom} {pl : LinkPlacement}
    {idx : Nat} {parentId : AtomId} {start : Nat}
    (hnorel : atom.relocs = [] := by rfl) (hne : (atom.id == subRelId idx) = false := by rfl) :
    RODataAtomLoaded atom pl =
      RODataAtomLoaded atom (shiftPlSub pl (subRelId idx) parentId start) := by
  have haddr : (shiftPlSub pl (subRelId idx) parentId start).atomAddr atom.id = pl.atomAddr atom.id := by
    simp [shiftPlSub, beq_eq_false_iff_ne.mp hne]
  unfold RODataAtomLoaded AtomSep.ObjLink.dataAtomRealizesSlice; simp only [haddr]
  congr 1; funext slice
  rw [dataBytes_congr_pl pl (shiftPlSub pl (subRelId idx) parentId start) hnorel]

private theorem cbdRoAB_shiftPlSub (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢
      KyberKeyGenCbdRoCtxA (shiftPlSub pl (subRelId 9103) kyberKeyGenNeonAtom.id 0x38bc) ∗
      KyberKeyGenCbdRoCtxB (shiftPlSub pl (subRelId 9103) kyberKeyGenNeonAtom.id 0x38bc) := by
  conv => lhs; rw [AtomSep.pers_dup (KyberKeyGenLoadedCtx pl)]
  have hA := ctx_cbdRoA pl
  have hB := ctx_cbdRoB pl
  unfold KyberKeyGenCbdRoCtxA at hA ⊢
  unfold KyberKeyGenCbdRoCtxB at hB ⊢
  repeat rw [← roData_shiftPlSub (pl := pl) (idx := 9103) (parentId := kyberKeyGenNeonAtom.id) (start := 0x38bc)]
  exact AtomSep.sepConj_mono hA hB

private theorem cst16_kg_w128_eq :
    word128OfBytesLE cst16_off2ad0Atom.bytes 0 = 0x07060706030203020504050401000100#128 ∧
    word128OfBytesLE cst16_off2ac0Atom.bytes 0 = 0x03020302030203020100010001000100#128 ∧
    word128OfBytesLE cst16_off2ab0Atom.bytes 0 = 0xfffefffe1f1e0f0efffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off2aa0Atom.bytes 0 = 0xfffefffefffefffefffefffe1f1e0f0e#128 ∧
    word128OfBytesLE cst16_off2a90Atom.bytes 0 = 0xfffefffefffefffe1f1e0f0efffefffe#128 ∧
    word128OfBytesLE cst16_off2a80Atom.bytes 0 = 0xfffefffefffefffefffefffe1d1c0d0c#128 ∧
    word128OfBytesLE cst16_off2a70Atom.bytes 0 = 0xfffefffefffefffe1d1c0d0cfffefffe#128 ∧
    word128OfBytesLE cst16_off2a60Atom.bytes 0 = 0x1b1a0b0afffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off2a50Atom.bytes 0 = 0xfffefffefffefffefffefffe1b1a0b0a#128 ∧
    word128OfBytesLE cst16_off2a40Atom.bytes 0 = 0x19180908fffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off2a30Atom.bytes 0 = 0xfffefffefffefffe19180908fffefffe#128 ∧
    word128OfBytesLE cst16_off2a20Atom.bytes 0 = 0xfffefffe17160706fffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off2a10Atom.bytes 0 = 0xfffefffefffefffefffefffe17160706#128 ∧
    word128OfBytesLE cst16_off2a00Atom.bytes 0 = 0x15140504fffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off29f0Atom.bytes 0 = 0xfffefffefffefffefffefffe15140504#128 ∧
    word128OfBytesLE cst16_off29d0Atom.bytes 0 = 0x13120302fffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off29a0Atom.bytes 0 = 0xfffefffefffefffe11100100fffefffe#128 ∧
    word128OfBytesLE cst16_off2990Atom.bytes 0 = 0xffffff03ffffff02ffffff01ffffff00#128 ∧
    word128OfBytesLE cst16_off2980Atom.bytes 0 = 0xffffff07ffffff06ffffff05ffffff04#128 ∧
    word128OfBytesLE cst16_off2970Atom.bytes 0 = 0xffffff0bffffff0affffff09ffffff08#128 ∧
    word128OfBytesLE cst16_off2960Atom.bytes 0 = 0xffffff0fffffff0effffff0dffffff0c#128 ∧
    word128OfBytesLE cst16_off29e0Atom.bytes 0 = 0xfffefffe13120302fffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off29c0Atom.bytes 0 = 0xfffefffe11100100fffefffefffefffe#128 ∧
    word128OfBytesLE cst16_off29b0Atom.bytes 0 = 0x11100100fffefffefffefffefffefffe#128 := by
  decide +kernel

/-! ## 2. `sHat` PRF Expansion (`+0x376c → +0x38bc`) & `.rodata` Spill Setup (`+0x38bc → +0x3b4c`) -/

section SetupProof
attribute [local irreducible] KyberKeyGenLoadedCtx shake256List

local macro "reg_eq" h:ident : tactic =>
  `(tactic| (rw [$h:ident]; try simp only [
    show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl,
    show ∀ a b : BitVec 64, Sub.sub a b = a - b from fun _ _ => rfl,
    BitVec.ofNat_eq_ofNat, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]; try rfl))

private theorem step_s_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {sigma : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr24 : rb.x24 = sp + 0x61d0#64)
    (hr25 : rb.x25 = sp + 0x5bd0#64) (hr29 : rb.x29 = sp + 0x63a0#64)
    (hsig : sigma.length = 32)
    (hNext : ∀ rbK : MachineRegs,
      rbK.sp = sp → rbK.x20 = sp + 0x0950#64 →
      rbK.x24 = sp + 0x61d0#64 → rbK.x29 = sp + 0x63a0#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x38bc#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp cap ∗
         ptsTo (sp + 0x0950#64) .full (shake256List 128 (sigma ++ [3#8])) ∗
         ptsTo (sp + 0x51f0#64) .full sigma ∗
         ptsTo (sp + 0x5210#64) .full sigma ∗
         ptsToUninit (sp + 0x5250#64) 0x0020 ∗
         ptsTo (sp + 0x5ab0#64) .full (shake256List 128 (sigma ++ [0#8])) ∗
         ptsTo (sp + 0x5b30#64) .full (shake256List 128 (sigma ++ [1#8])) ∗
         ptsToUninit (sp + 0x5bd0#64) 0x0084 ∗
         ptsTo (sp + 0x61d0#64) .full (shake256List 128 (sigma ++ [2#8])) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x376c#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
       ptsToUninit (sp + 0x0950#64) 0x0080 ∗
       ptsTo (sp + 0x51f0#64) .full sigma ∗
       ptsToUninit (sp + 0x5210#64) 0x0020 ∗
       ptsToUninit (sp + 0x5250#64) 0x0020 ∗
       ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗
       ptsToUninit (sp + 0x5b30#64) 0x0080 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x0084 ∗
       ptsToUninit (sp + 0x61d0#64) 0x0080 ∗ R) post := by
  rw [show rb =
      { rb with sp := sp, x24 := sp + 0x61d0#64, x25 := sp + 0x5bd0#64, x29 := sp + 0x63a0#64 } by
      cases rb; simp_all]
  have hu_5bd0 : ptsToUninit (sp + 0x5bd0#64) 0x0084 =
      (ptsToUninit (sp + 0x5bd0#64) 16 ∗ ptsToUninit (sp + 0x5be0#64) 16 ∗
       ptsToUninit (sp + 0x5bf0#64) 1 ∗ ptsToUninit (sp + 0x5bf1#64) 16 ∗
       ptsToUninit (sp + 0x5c01#64) 16 ∗ ptsToUninit (sp + 0x5c11#64) 1 ∗
       ptsToUninit (sp + 0x5c12#64) 16 ∗ ptsToUninit (sp + 0x5c22#64) 16 ∗
       ptsToUninit (sp + 0x5c32#64) 1 ∗ ptsToUninit (sp + 0x5c33#64) 16 ∗
       ptsToUninit (sp + 0x5c43#64) 16 ∗ ptsToUninit (sp + 0x5c53#64) 1) := by
    rw [show (0x0084 : Nat) =
          16 + (16 + (1 + (16 + (16 + (1 + (16 + (16 + (1 + (16 + (16 + 1)))))))))) from rfl,
        sp_uninit_split sp 0x5bd0 16 116, sp_uninit_split sp 0x5be0 16 100,
        sp_uninit_split sp 0x5bf0 1 99, sp_uninit_split sp 0x5bf1 16 83,
        sp_uninit_split sp 0x5c01 16 67, sp_uninit_split sp 0x5c11 1 66,
        sp_uninit_split sp 0x5c12 16 50, sp_uninit_split sp 0x5c22 16 34,
        sp_uninit_split sp 0x5c32 1 33, sp_uninit_split sp 0x5c33 16 17,
        sp_uninit_split sp 0x5c43 16 1]
  have hu_5250 : ptsToUninit (sp + 0x5250#64) 0x0020 =
      (ptsToUninit (sp + 0x5250#64) 8 ∗ ptsToUninit (sp + 0x5258#64) 8 ∗
       ptsToUninit (sp + 0x5260#64) 8 ∗ ptsToUninit (sp + 0x5268#64) 8) := by
    rw [show (0x0020 : Nat) = 8 + (8 + (8 + 8)) from rfl,
        sp_uninit_split sp 0x5250 8 24, sp_uninit_split sp 0x5258 8 16,
        sp_uninit_split sp 0x5260 8 8]
  rw [sigma_pair_sp sp 0x51f0 .full hsig,
      show (0x0020 : Nat) = 16 + 16 from rfl, sp_uninit_split sp 0x5210 16 16,
      show (16 + 16 : Nat) = 0x0020 from rfl, hu_5250,
      ptsToUninit_eq_uninitSlots16 sp 0x0950 8 (by decide),
      ptsToUninit_eq_uninitSlots16 sp 0x5ab0 8 (by decide),
      ptsToUninit_eq_uninitSlots16 sp 0x5b30 8 (by decide),
      ptsToUninit_eq_uninitSlots16 sp 0x61d0 8 (by decide),
      hu_5bd0]
  dsimp only [uninitSlots16]
  refine with_kg_subAtom (start := 0x376c) (len := 0x0118) (endOff := 0x3884)
    (sPrf01_sub pl) (by decide) fun _ exitSub1 => ?_
  sym_block to 0x0118
  refine exitSub1 _ _ (by sep_cancel; exact Entails.refl _) ?_
  simp only [
    show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 from rfl,
    show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).truncate 8 = 1#8 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8 = 2#8 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).truncate 8 = 3#8 from rfl]
  refine forget_zero8_sp sp 0x0950 ?_
  refine forget_zero8_sp sp 0x5ab0 ?_
  refine forget_zero8_sp sp 0x5b30 ?_
  refine forget_zero8_sp sp 0x61d0 ?_
  refine rw_sep_at (sigma_pair_sp sp 0x51f0 .full hsig).symm ?_
  refine rw_sep_at (sigma_pair_sp sp 0x5210 .full hsig).symm ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x5bd0 0#8 hsig) ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x5bf1 1#8 hsig) ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x5c12 2#8 hsig) ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x5c33 3#8 hsig) ?_
  refine rw_sep_at (slicePair_sp sp 0x5250 (sp + 0x5bd0#64) (sp + 0x5bf1#64) hsig) ?_
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rb1 hr1 => ?_
  have hm0 : (sigma ++ [0#8]).length = 33 := by simp [hsig]
  have hm1 : (sigma ++ [1#8]).length = 33 := by simp [hsig]
  have hm2 : (sigma ++ [2#8]).length = 33 := by simp [hsig]
  have hm3 : (sigma ++ [3#8]).length = 33 := by simp [hsig]
  have hx0_1 : rb1.x0 = sp + 0x5250#64 := by reg_eq hr1
  have hx1_1 : rb1.x1 = sp + 0x5ab0#64 := by reg_eq hr1
  have hx2_1 : rb1.x2 = 128#64 := by reg_eq hr1
  have hx3_1 : rb1.x3 = sp + 0x5b30#64 := by reg_eq hr1
  have hx4_1 : rb1.x4 = 128#64 := by reg_eq hr1
  have hsp_1 : rb1.sp = sp := by reg_eq hr1
  have hlen01 : (sigma ++ [0#8]).length = (sigma ++ [1#8]).length := by simp
  rw [show keccakSlicePairBytes (sp + 0x5bd0#64) (sigma ++ [0#8]).length
        (sp + 0x5bf1#64) (sigma ++ [0#8]).length =
      keccakSlicePairBytes (sp + 0x5bd0#64) (sigma ++ [0#8]).length
        (sp + 0x5bf1#64) (sigma ++ [1#8]).length by rw [hlen01]]
  refine step_kg_keccak2_1f hk (off := 0x3884)
    (descPtr := sp + 0x5250#64) (p0 := sp + 0x5bd0#64) (p1 := sp + 0x5bf1#64)
    (out1 := sp + 0x5ab0#64) (out2 := sp + 0x5b30#64)
    (msg0 := sigma ++ [0#8]) (msg1 := sigma ++ [1#8])
    rfl (hpl.veneerAt_none (off := 0x3884)) hsp_1 hsp hcap
    hx0_1 hx1_1 hx2_1 hx3_1 hx4_1 hlen01 (by simp [hsig])
    (by rw [hm0]; exact kg_sp_off_bnd (off := 0x5bd0) (len := 33) hsp_hi)
    (by rw [hm1]; exact kg_sp_off_bnd (off := 0x5bf1) (len := 33) hsp_hi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hw_0x3884
    (by sep_cancel; exact Entails.refl _) fun rbK1 => ?_
  refine forget_ptsTo_at
    (addr := sp + 0x5250#64)
    (bs := keccakSlicePairBytes (sp + 0x5bd0#64) (sigma ++ [0#8]).length
      (sp + 0x5bf1#64) (sigma ++ [1#8]).length) ?_
  rw [keccakSlicePairBytes_length, hu_5250]
  have hK1_sp : (csRegs rb1 rbK1).sp = sp := by dsimp [csRegs]; exact hsp_1
  have hK1_19 : (csRegs rb1 rbK1).x19 = 33#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_20 : (csRegs rb1 rbK1).x20 = sp + 0x5c12#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_21 : (csRegs rb1 rbK1).x21 = sp + 0x5c33#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_24 : (csRegs rb1 rbK1).x24 = sp + 0x61d0#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_29 : (csRegs rb1 rbK1).x29 = sp + 0x63a0#64 := by dsimp [csRegs]; reg_eq hr1
  generalize hrbM : csRegs rb1 rbK1 = rbM at hK1_sp hK1_19 hK1_20 hK1_21 hK1_24 hK1_29 ⊢
  rw [show rbM =
      { rbM with sp := sp, x19 := 33#64, x20 := sp + 0x5c12#64, x21 := sp + 0x5c33#64,
                 x24 := sp + 0x61d0#64, x29 := sp + 0x63a0#64 } by
      cases rbM; simp_all]
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm _ (KyberKeyGenLoadedCtx pl),
      AtomSep.sepConj_assoc]
  refine with_kg_subAtom (start := 0x3888) (len := 0x0030) (endOff := 0x38b8)
    (sPrf23_sub pl) (by decide) fun _ exitSub2 => ?_
  sym_block to 0x0030
  refine exitSub2 _ _ (by sep_cancel; exact Entails.refl _) ?_
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 from rfl]
  refine rw_sep_at (slicePair_sp sp 0x5250 (sp + 0x5c12#64) (sp + 0x5c33#64) hsig) ?_
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rb2 hr2 => ?_
  have hx0_2 : rb2.x0 = sp + 0x5250#64 := by reg_eq hr2
  have hx1_2 : rb2.x1 = sp + 0x61d0#64 := by reg_eq hr2
  have hx2_2 : rb2.x2 = 128#64 := by reg_eq hr2
  have hx3_2 : rb2.x3 = sp + 0x0950#64 := by reg_eq hr2
  have hx4_2 : rb2.x4 = 128#64 := by reg_eq hr2
  have hsp_2 : rb2.sp = sp := by reg_eq hr2
  have hlen02 : (sigma ++ [0#8]).length = (sigma ++ [2#8]).length := by simp
  have hlen23 : (sigma ++ [2#8]).length = (sigma ++ [3#8]).length := by simp
  rw [show keccakSlicePairBytes (sp + 0x5c12#64) (sigma ++ [0#8]).length
        (sp + 0x5c33#64) (sigma ++ [0#8]).length =
      keccakSlicePairBytes (sp + 0x5c12#64) (sigma ++ [2#8]).length
        (sp + 0x5c33#64) (sigma ++ [3#8]).length by rw [hlen02, hlen23]]
  refine step_kg_keccak2_1f hk (off := 0x38b8)
    (descPtr := sp + 0x5250#64) (p0 := sp + 0x5c12#64) (p1 := sp + 0x5c33#64)
    (out1 := sp + 0x61d0#64) (out2 := sp + 0x0950#64)
    (msg0 := sigma ++ [2#8]) (msg1 := sigma ++ [3#8])
    rfl (hpl.veneerAt_none (off := 0x38b8)) hsp_2 hsp hcap
    hx0_2 hx1_2 hx2_2 hx3_2 hx4_2 hlen23 (by simp [hsig])
    (by rw [hm2]; exact kg_sp_off_bnd (off := 0x5c12) (len := 33) hsp_hi)
    (by rw [hm3]; exact kg_sp_off_bnd (off := 0x5c33) (len := 33) hsp_hi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hw_0x38b8
    (by sep_cancel; exact Entails.refl _) fun rbK2 => ?_
  refine forget_ptsTo_at
    (addr := sp + 0x5250#64)
    (bs := keccakSlicePairBytes (sp + 0x5c12#64) (sigma ++ [2#8]).length
      (sp + 0x5c33#64) (sigma ++ [3#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x5bd0#64) (bs := sigma ++ [0#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x5bf1#64) (bs := sigma ++ [1#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x5c12#64) (bs := sigma ++ [2#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x5c33#64) (bs := sigma ++ [3#8]) ?_
  rw [keccakSlicePairBytes_length, hm0, hm1, hm2, hm3]
  refine rw_sep_at (sp_uninit_split sp 0x5c12 33 33).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5bf1 33 66).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5bd0 33 99).symm ?_
  refine Reaches.mono_pre ?_
    (hNext (csRegs rb2 rbK2)
      (by dsimp [csRegs]; exact hsp_2)
      (by dsimp [csRegs]; reg_eq hr2)
      (by dsimp [csRegs]; reg_eq hr2)
      (by dsimp [csRegs]; reg_eq hr2))
  sep_cancel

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

private theorem reaches_ptsToUninit_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post)
    (hb : 16 * n ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 off) (16 * n) ∗ P) post := by
  induction n generalizing off P with
  | zero =>
    simpa only [Nat.mul_zero, AtomSep.ptsToUninit_zero, vec16N] using h (fun _ => 0#128)
  | succ m ih =>
    have hsplit : ptsToUninit (sp + BitVec.ofNat 64 off) (16 * (m + 1)) =
        (ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗
         ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) (16 * m)) := by
      rw [show 16 * (m + 1) = 16 + 16 * m by omega, AtomSep.ptsToUninit_add (by omega),
          BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hsplit]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
      (reaches_uninit16_to_vec fun v =>
        Reaches.mono_pre (by sep_perm)
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P)
            (fun f =>
              Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
                (h (fun k => match k with | 0 => v | k' + 1 => f k')))
            (by omega)))

set_option maxHeartbeats 400000 in
private theorem step_s_rodata {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0)
    (hrsp : rb.sp = sp) (hr20 : rb.x20 = sp + 0x0950#64)
    (hr24 : rb.x24 = sp + 0x61d0#64) (hr29 : rb.x29 = sp + 0x63a0#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128)
    (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hNext : ∀ rbS : MachineRegs,
      KgSLoopInv sp (pl.atomAddr zetaAtom.id) rbS →
      rbS.x1 = 0#64 → rbS.x4 = sp + 0x5250#64 →
      rbS.x9 = (sp + 0x21d0#64) + 16#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rbS ∗ kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x5250#64) .full prf0 ∗ ptsTo (sp + 0x52d0#64) .full prf1 ∗
         ptsTo (sp + 0x5350#64) .full prf2 ∗ ptsTo (sp + 0x53d0#64) .full prf3 ∗
         ptsToUninit (sp + 0x0950#64) 0x0080 ∗
         ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗
         ptsToUninit (sp + 0x5b30#64) 0x0080 ∗
         ptsToUninit (sp + 0x61d0#64) 0x0080 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x38bc#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x0660#64) 0x0020 ∗ ptsToUninit (sp + 0x07f0#64) 0x0160 ∗
       ptsTo (sp + 0x0950#64) .full prf3 ∗
       ptsToUninit (sp + 0x5250#64) 0x0200 ∗
       ptsTo (sp + 0x5ab0#64) .full prf0 ∗
       ptsTo (sp + 0x5b30#64) .full prf1 ∗
       ptsTo (sp + 0x61d0#64) .full prf2 ∗ R) post := by
  rw [show rb =
      { rb with sp := sp, x20 := sp + 0x0950#64,
                x24 := sp + 0x61d0#64, x29 := sp + 0x63a0#64 } by
      cases rb; simp_all]
  refine with_kg_subAtomRel (idx := 9103) (start := 0x38bc) (len := 0x0290) (endOff := 0x3b4c)
    (sRo_sub pl) (cbdRoAB_shiftPlSub pl) (by decide) fun exitSub => ?_
  rw [show (0x0020 : Nat) = 16 * 2 from rfl,
      show (0x0160 : Nat) = 16 * 22 from rfl,
      show (0x0200 : Nat) = 16 * 32 from rfl]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_ptsToUninit_to_vec16N (off := 0x0660) (n := 2) fun f0 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_ptsToUninit_to_vec16N (off := 0x07f0) (n := 22) fun f1 =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_ptsToUninit_to_vec16N (off := 0x5250) (n := 32) fun f2 => ?_)))
  rw [oct_128_ptsTo sp 0x0950 .full hp3,
      oct_128_ptsTo sp 0x5ab0 .full hp0,
      oct_128_ptsTo sp 0x5b30 .full hp1,
      oct_128_ptsTo sp 0x61d0 .full hp2]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat,
    KyberKeyGenCbdRoCtxA, KyberKeyGenCbdRoCtxB]
  decaps_fast_steps to 0x0290
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  obtain ⟨h2ad0, h2ac0, h2ab0, h2aa0, h2a90, h2a80, h2a70, h2a60, h2a50, h2a40, h2a30, h2a20,
    h2a10, h2a00, h29f0, h29d0, h29a0, h2990, h2980, h2970, h2960, h29e0, h29c0, h29b0⟩ :=
    cst16_kg_w128_eq
  simp only [h2ad0, h2ac0, h2ab0, h2aa0, h2a90, h2a80, h2a70, h2a60, h2a50, h2a40, h2a30, h2a20,
    h2a10, h2a00, h29f0, h29d0, h29a0, h2990, h2980, h2970, h2960, h29e0, h29c0, h29b0]
  refine rw_sep_at (oct_128_ptsTo sp 0x5250 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x52d0 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5350 .full hp2).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x53d0 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x0950 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5ab0 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5b30 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x61d0 .full hp2).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x0950#64) (bs := prf3) ?_
  refine forget_ptsTo_at (addr := sp + 0x5ab0#64) (bs := prf0) ?_
  refine forget_ptsTo_at (addr := sp + 0x5b30#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := sp + 0x61d0#64) (bs := prf2) ?_
  rw [hp0, hp1, hp2, hp3]
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rbEnd hrEnd => ?_
  have hz0 := shiftPlSub_atomAddr_ne pl (subRelId 9103) kyberKeyGenNeonAtom.id zetaAtom.id 0x38bc (by decide)
  have hz_res := shiftPlSub_resolve_atom_zero pl (subRelId 9103) kyberKeyGenNeonAtom.id zetaAtom.id 0x38bc (by decide)
  have hinv : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rbEnd := by
    rw [hrEnd]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simpa only [hz0, hz_res], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : rbEnd.x1 = 0#64 := by rw [hrEnd]
  have hx4 : rbEnd.x4 = sp + 0x5250#64 := by
    rw [hrEnd]; change (sp + 20480#64) + 592#64 = sp + 0x5250#64; rw [BitVec.add_assoc]; rfl
  have hx9 : rbEnd.x9 = (sp + 0x21d0#64) + 16#64 := by
    rw [hrEnd]; change ((sp + 8192#64) + 464#64) + 16#64 = (sp + 0x21d0#64) + 16#64
    rw [BitVec.add_assoc sp 8192#64 464#64]; rfl
  refine Reaches.mono_pre ?_ (hNext rbEnd hinv hx1 hx4 hx9)
  dsimp only [kgCbd2CstSlots]; sep_cancel

/-- Discharges `KgNoiseSKeccakSpec` (`+0x376c → +0x3b4c`). -/
theorem kg_noiseS_keccak_ok : KgNoiseSKeccakSpec := by
  constructor
  intro _onExit _pl hpl hk sp remCap sigma rb1 R post hsig hsp16 hsp_bnd hrem
    hrb_sp hrb_fp hrb_x24 hrb_x25 hcont
  have hlow : ptsToUninit (sp + 0x0040#64) 0x2990 =
      (ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0660#64) 0x0020 ∗
       ptsToUninit (sp + 0x0680#64) 0x0170 ∗ ptsToUninit (sp + 0x07f0#64) 0x0160 ∗
       ptsToUninit (sp + 0x0950#64) 0x0080 ∗ ptsToUninit (sp + 0x09d0#64) 0x1800 ∗
       ptsToUninit (sp + 0x21d0#64) 0x0800) := by
    rw [show (0x2990 : Nat) =
          0x0620 + (0x0020 + (0x0170 + (0x0160 + (0x0080 + (0x1800 + 0x0800))))) from rfl,
        sp_uninit_split sp 0x0040 0x0620 0x2370, sp_uninit_split sp 0x0660 0x0020 0x2350,
        sp_uninit_split sp 0x0680 0x0170 0x21e0, sp_uninit_split sp 0x07f0 0x0160 0x2080,
        sp_uninit_split sp 0x0950 0x0080 0x2000, sp_uninit_split sp 0x09d0 0x1800 0x0800]
  have hhi : ptsToUninit (sp + 0x5210#64) 0x1150 =
      (ptsToUninit (sp + 0x5210#64) 0x0020 ∗ ptsToUninit (sp + 0x5230#64) 0x0020 ∗
       ptsToUninit (sp + 0x5250#64) 0x0020 ∗ ptsToUninit (sp + 0x5270#64) 0x01e0 ∗
       ptsToUninit (sp + 0x5450#64) 0x0660 ∗ ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗
       ptsToUninit (sp + 0x5b30#64) 0x0080 ∗ ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x0084 ∗ ptsToUninit (sp + 0x5c54#64) 0x057c ∗
       ptsToUninit (sp + 0x61d0#64) 0x0080 ∗ ptsToUninit (sp + 0x6250#64) 0x0110) := by
    rw [show (0x1150 : Nat) =
          0x0020 + (0x0020 + (0x0020 + (0x01e0 + (0x0660 + (0x0080 + (0x0080 +
            (0x0020 + (0x0084 + (0x057c + (0x0080 + 0x0110)))))))))) from rfl,
        sp_uninit_split sp 0x5210 0x0020 0x1130, sp_uninit_split sp 0x5230 0x0020 0x1110,
        sp_uninit_split sp 0x5250 0x0020 0x10f0, sp_uninit_split sp 0x5270 0x01e0 0x0f10,
        sp_uninit_split sp 0x5450 0x0660 0x08b0, sp_uninit_split sp 0x5ab0 0x0080 0x0830,
        sp_uninit_split sp 0x5b30 0x0080 0x07b0, sp_uninit_split sp 0x5bb0 0x0020 0x0790,
        sp_uninit_split sp 0x5bd0 0x0084 0x070c, sp_uninit_split sp 0x5c54 0x057c 0x0190,
        sp_uninit_split sp 0x61d0 0x0080 0x0110]
  rw [hlow, hhi]
  refine Reaches.mono_pre (by sep_perm)
    (step_s_prf hpl hk rb1 hsp16 hsp_bnd hrem hrb_sp hrb_x24 hrb_x25 hrb_fp hsig
      (R := ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0660#64) 0x0020 ∗
        ptsToUninit (sp + 0x0680#64) 0x0170 ∗ ptsToUninit (sp + 0x07f0#64) 0x0160 ∗
        ptsToUninit (sp + 0x09d0#64) 0x1800 ∗ ptsToUninit (sp + 0x21d0#64) 0x0800 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0020 ∗ ptsToUninit (sp + 0x5230#64) 0x0020 ∗
        ptsToUninit (sp + 0x5270#64) 0x01e0 ∗ ptsToUninit (sp + 0x5450#64) 0x0660 ∗
        ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5c54#64) 0x057c ∗
        ptsToUninit (sp + 0x6250#64) 0x0110 ∗ R)
      fun rbK hspK h20K h24K h29K => ?_)
  refine rw_sep_at (sp_uninit_split sp 0x5250 0x0020 0x01e0).symm ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_s_rodata rbK hsp16 hspK h20K h24K h29K
      (shake256List_length 128 (sigma ++ [0#8]))
      (shake256List_length 128 (sigma ++ [1#8]))
      (shake256List_length 128 (sigma ++ [2#8]))
      (shake256List_length 128 (sigma ++ [3#8]))
      (R := StackBelow sp remCap ∗
        ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
        ptsToUninit (sp + 0x09d0#64) 0x1800 ∗ ptsToUninit (sp + 0x21d0#64) 0x0800 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0020 ∗ ptsTo (sp + 0x51f0#64) .full sigma ∗
        ptsTo (sp + 0x5210#64) .full sigma ∗ ptsToUninit (sp + 0x5230#64) 0x0020 ∗
        ptsToUninit (sp + 0x5450#64) 0x0660 ∗ ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
        ptsToUninit (sp + 0x5bd0#64) 0x0084 ∗ ptsToUninit (sp + 0x5c54#64) 0x057c ∗
        ptsToUninit (sp + 0x6250#64) 0x0110 ∗ R)
      fun rb0 hinv hx1 hx4 hx9 => ?_)
  refine forget_ptsTo_at (addr := sp + 0x51f0#64) (bs := sigma) ?_
  rw [hsig]
  refine rw_sep_at (sp_uninit_split sp 0x51d0 0x0020 0x0020).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x0950 0x0080 0x1800).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x61d0 0x0080 0x0110).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5c54 0x057c 0x0190).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5bd0 0x0084 0x070c).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5bb0 0x0020 0x0790).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5b30 0x0080 0x07b0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5ab0 0x0080 0x0830).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x5450 0x0660 0x08b0).symm ?_
  have htake : sigma.take 32 = sigma := List.take_of_length_le hsig.le
  refine Reaches.mono_pre ?_ (hcont rb0 hinv hx1 hx4 hx9)
  unfold kgNoiseS4Bufs
  dsimp only
  rw [htake]
  sep_perm

end SetupProof

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSKeccak
