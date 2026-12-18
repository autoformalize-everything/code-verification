/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine

/-!
# `SampleNTT` `rej_uniform` Unified Sub-Atom & Multi-Chunk Stepper (`SampleNttLoopRejEncDec`)

Unified `AutoRejEngine`-backed sub-atom definitions, all 8 triples (`t = 0..7`), single-chunk
`step_rej_chunk_ed`, and multi-chunk `step_rej_chunks_ed` for Incremental ML-KEM-768
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec

export LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine (orr_11_eq_add_11)

open Arm64 (PState)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 parseRej12Triple parseRej12Triple_length_le_2 parseRej12Chunk24
  packHalfwordsLE rejWriteCandidates rejChunkStepPure rejChunksFoldPure
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine (
  orr_11_eq_add_11 rawD1_64 bv64_lsl1_ofNat bv64_add_ofNat bv64_add1_ofNat bv64_sub1_succ
  trunc16_d1 trunc16_d2 rejWrite_triple_step parseTriple_len_step
  decompose_chunk24 ptr_advance_24 merge_8_triples_write merge_8_triples_len
  step_strh_imm0_gen step_strh_reg_gen close_rej_step_gen step_rej_chunks_gen
  rej_d1_lt_of_ule_true rej_d1_not_lt_of_ule_false rej_d1_not_lt_of_hi_true rej_d1_lt_of_hi_false
  rej_d1_not_lt_of_uge_true rej_d1_lt_of_uge_false
  rej_d2_lt_of_ule_true rej_d2_not_lt_of_ule_false rej_d2_not_lt_of_hi_true rej_d2_lt_of_hi_false
  rej_d2_not_lt_of_uge_true rej_d2_lt_of_uge_false rej_d2_lt_of_ult_true rej_d2_not_lt_of_ult_false
)

/-! ## 1. Sub-Atom Definitions & Register Frame -/

abbrev encapsulate1SerializedAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom

abbrev decapsulateNeonAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom

/-- Relocation-free `772`-byte (`193`-instruction) `rej_uniform` slice shared across `encapsulate1` and `decapsulate_compressed_key`. -/
@[expose] def rejEncDecBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
    0x21fc 0x304

/-- Relocation-free `772`-byte `rej_uniform` sub-atom (`idx = 101`). -/
@[expose] def rejEncDecSubAtom : CodeAtom := subAtom 101 rejEncDecBytes
#derive_code_word_tree rejEncDecSubAtom

theorem rejEncDecSubAtom_bytes_len : rejEncDecSubAtom.bytes.length = 772 := by decide +kernel
private theorem e1_len : encapsulate1SerializedAtom.bytes.length = 31732 := by decide +kernel
private theorem dec_len : decapsulateNeonAtom.bytes.length = 56724 := by decide +kernel

theorem codeAtomLoaded_rejE1_init (pl : LinkPlacement) :
    CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [e1_len]; omega) (by decide +kernel)

theorem codeAtomLoaded_rejE1_extra (pl : LinkPlacement) :
    CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [e1_len]; omega) (by decide +kernel)

theorem codeAtomLoaded_rejDec_init (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [dec_len]; omega) (by decide +kernel)

theorem codeAtomLoaded_rejDec_extra (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [dec_len]; omega) (by decide +kernel)

/-- Register state inside `rejEncDecSubAtom`, preserving `x2..x11`, `x19..x30`, `sp`, `fpsr`, `simd`. -/
@[expose] def rejEncDecRegs (rb0 : MachineRegs) (x12 x13 x14 x15 x16 x17 x0 x1 x18 : BitVec 64)
    (pst : PState) : MachineRegs :=
  { rb0 with
    x0 := x0, x1 := x1, x12 := x12, x13 := x13, x14 := x14,
    x15 := x15, x16 := x16, x17 := x17, x18 := x18, pstate := pst }

/-! ## 2. Per-Triple Lemmas (`t = 0..7`) via `AutoRejEngine` -/

set_option maxRecDepth 200000 in
private theorem step_triple0_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled : Nat} {rem x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)}
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hhws : hws.length = 272)
    (hnext : ∀ (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs0 := parseRej12Triple b0 b1 b2
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x70#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 cs0.length) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled cs0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x18#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem x16 x17 x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_t0 rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x17 .x18

set_option maxRecDepth 200000 in
private theorem step_triple1_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} {rem x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 2) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b3 b4 b5
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x1b0#64 else 0x98#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x70#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_t1 rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x0 .x18 b3 b4 b5 0x18c 0x84 0x1a4 0x1a8 0x1b0 0x94 0x80 (rawD1_64 b3 b4) x1 (BitVec.zeroExtend 64 b4)

set_option maxRecDepth 200000 in
private theorem step_triple2_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 4) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b6 b7 b8
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x1e8#64 else 0xc0#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x1b0#64 else 0x98#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x0 .x18 b6 b7 b8 0x1c4 0xac 0x1dc 0x1e0 0x1e8 0xbc 0xa8 0x1c0 (rawD1_64 b6 b7) x1 (BitVec.zeroExtend 64 b7)

set_option maxRecDepth 200000 in
private theorem step_triple3_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 6) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b9 b10 b11
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x220#64 else 0xe8#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x1e8#64 else 0xc0#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x0 .x18 b9 b10 b11 0x1fc 0xd4 0x214 0x218 0x220 0xe4 0xd0 0x1f8 (rawD1_64 b9 b10) x1 (BitVec.zeroExtend 64 b10)

set_option maxRecDepth 200000 in
private theorem step_triple4_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 8) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b12 b13 b14
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x258#64 else 0x110#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x220#64 else 0xe8#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x0 .x18 b12 b13 b14 0x234 0xfc 0x24c 0x250 0x258 0x10c 0xf8 0x230 (rawD1_64 b12 b13) x1 (BitVec.zeroExtend 64 b13)

set_option maxRecDepth 200000 in
private theorem step_triple5_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 10) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b15 b16 b17
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x290#64 else 0x138#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x258#64 else 0x110#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x1 .x18 b15 b16 b17 0x270 0x128 0x284 0x288 0x290 0x134 0x124 0x26c (BitVec.zeroExtend 64 b17) (rawD1_64 b15 b16) (BitVec.zeroExtend 64 b16)

set_option maxRecDepth 200000 in
private theorem step_triple6_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 12) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b18 b19 b20
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x2c8#64 else 0x160#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x290#64 else 0x138#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_mid rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x1 .x18 b18 b19 b20 0x2a8 0x150 0x2bc 0x2c0 0x2c8 0x15c 0x14c 0x2a4 (BitVec.zeroExtend 64 b20) (rawD1_64 b18 b19) (BitVec.zeroExtend 64 b19)

set_option maxRecDepth 200000 in
private theorem step_triple7_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled acc : Nat} (alt : Bool) {rem x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 14) (hhws : hws.length = 272)
    (hnext : ∀ (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b21 b22 b23
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x2c8#64 else 0x160#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rej_prove_t7 rejEncDecSubAtom rejEncDecSubAtom_bytes_len rejEncDecRegs .x16 .x17 .x1 .x18 (BitVec.zeroExtend 64 b23) (rawD1_64 b21 b22) (BitVec.zeroExtend 64 b22)

/-! ## 3. Core Body, Single-Chunk & Multi-Chunk Steppers -/

private theorem step_rej_body_018_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled : Nat} {rem x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hhws : hws.length = 272) (hchunk : chunk24.length = 24)
    (hnext : ∀ (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Chunk24 chunk24
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            rem (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 cs.length) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x18#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          rem x16 x17 x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hdec := decompose_chunk24 hchunk
  generalize hb0 : chunk24.getD 0 0#8 = b0 at hdec; generalize hb1 : chunk24.getD 1 0#8 = b1 at hdec
  generalize hb2 : chunk24.getD 2 0#8 = b2 at hdec; generalize hb3 : chunk24.getD 3 0#8 = b3 at hdec
  generalize hb4 : chunk24.getD 4 0#8 = b4 at hdec; generalize hb5 : chunk24.getD 5 0#8 = b5 at hdec
  generalize hb6 : chunk24.getD 6 0#8 = b6 at hdec; generalize hb7 : chunk24.getD 7 0#8 = b7 at hdec
  generalize hb8 : chunk24.getD 8 0#8 = b8 at hdec; generalize hb9 : chunk24.getD 9 0#8 = b9 at hdec
  generalize hb10 : chunk24.getD 10 0#8 = b10 at hdec; generalize hb11 : chunk24.getD 11 0#8 = b11 at hdec
  generalize hb12 : chunk24.getD 12 0#8 = b12 at hdec; generalize hb13 : chunk24.getD 13 0#8 = b13 at hdec
  generalize hb14 : chunk24.getD 14 0#8 = b14 at hdec; generalize hb15 : chunk24.getD 15 0#8 = b15 at hdec
  generalize hb16 : chunk24.getD 16 0#8 = b16 at hdec; generalize hb17 : chunk24.getD 17 0#8 = b17 at hdec
  generalize hb18 : chunk24.getD 18 0#8 = b18 at hdec; generalize hb19 : chunk24.getD 19 0#8 = b19 at hdec
  generalize hb20 : chunk24.getD 20 0#8 = b20 at hdec; generalize hb21 : chunk24.getD 21 0#8 = b21 at hdec
  generalize hb22 : chunk24.getD 22 0#8 = b22 at hdec; generalize hb23 : chunk24.getD 23 0#8 = b23 at hdec
  subst hdec
  have hc0 := parseRej12Triple_length_le_2 b0 b1 b2; have hc1 := parseRej12Triple_length_le_2 b3 b4 b5
  have hc2 := parseRej12Triple_length_le_2 b6 b7 b8; have hc3 := parseRej12Triple_length_le_2 b9 b10 b11
  have hc4 := parseRej12Triple_length_le_2 b12 b13 b14; have hc5 := parseRej12Triple_length_le_2 b15 b16 b17
  have hc6 := parseRej12Triple_length_le_2 b18 b19 b20
  refine step_triple0_ed rb0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs hhws (fun _ _ _ _ => ?_)
  refine step_triple1_ed rb0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs hc0 (by simp [hhws]) (fun a1 _ _ _ _ => ?_)
  refine step_triple2_ed rb0 (alt := a1) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a2 _ _ _ _ => ?_)
  refine step_triple3_ed rb0 (alt := a2) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a3 _ _ _ _ => ?_)
  refine step_triple4_ed rb0 (alt := a3) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a4 _ _ _ _ => ?_)
  refine step_triple5_ed rb0 (alt := a4) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a5 _ _ _ _ => ?_)
  refine step_triple6_ed rb0 (alt := a5) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun a6 _ _ _ _ => ?_)
  refine step_triple7_ed rb0 (alt := a6) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hs (by omega) (by simp [hhws]) (fun _ _ _ _ => ?_)
  dsimp only; rw [merge_8_triples_write, merge_8_triples_len]; exact hnext _ _ _ _

private theorem step_tail_004_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {s' rem : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws' : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrem : rem < 21)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      Reaches onExit
        (if rem = 0 then pl.atomAddr rejEncDecSubAtom.id - 0x2c#64 else pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 s') slotPtr ((chunkPtr + 24#64) + 11#64)
            (BitVec.ofNat 64 rem) wbase' acc' x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE hws') ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x4#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 s') slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x16 x17 x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws') ∗ R) post := by
  unfold rejEncDecRegs; sym_chunk_steps to 0xc; sym_branch hbr
  · have hrem0 : rem = 0 := by
      have hv := congrArg BitVec.toNat (eq_of_beq hbr); simp only [BitVec.toNat_ofNat] at hv; omega
    subst hrem0
    refine close_rej_step_gen (by simp only [↓reduceIte]) rfl
      (by dsimp only [rejEncDecRegs]; rw [bv64_sub1_succ 0, ptr_advance_24]) (hnext _ _ _ _ _ _)
  · have hrem_ne : rem ≠ 0 := fun h0 => by subst h0; exact ne_of_beq_false hbr rfl
    refine close_rej_step_gen (by simp only [hrem_ne, ↓reduceIte]) rfl
      (by dsimp only [rejEncDecRegs]; rw [bv64_sub1_succ, ptr_advance_24]) (hnext _ _ _ _ _ _)

/-- Single 24-byte `rej_uniform` chunk step from `+0x010`. -/
theorem step_rej_chunk_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {chunk24 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272) (hchunk : chunk24.length = 24)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunkStepPure sampled hws chunk24
      Reaches onExit
        (if rem = 0 then pl.atomAddr rejEncDecSubAtom.id - 0x2c#64 else pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res.1) slotPtr ((chunkPtr + 24#64) + 11#64)
            (BitVec.ofNat 64 rem) wbase' acc' x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x16 x17 x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  unfold rejEncDecRegs; sym_chunk_steps to 0x14; sym_branch hbr
  · have hge : ¬ (sampled < 256) := fun hlt => by
      have h1 : (256#64).toNat ≤ (BitVec.ofNat 64 sampled).toNat := BitVec.le_def.mp (of_decide_eq_true hbr)
      simp only [BitVec.toNat_ofNat] at h1; omega
    refine close_rej_step_gen rfl rfl rfl (step_tail_004_ed rb0 hrem (fun wb ac u0 u1 u2 pst' => ?_))
    simpa only [rejChunkStepPure, hge, ↓reduceIte] using hnext wb ac u0 u1 u2 pst'
  · have hs : sampled < 256 := by
      have h1 : (BitVec.ofNat 64 sampled).toNat < (256#64).toNat := BitVec.lt_def.mp (BitVec.not_le.mp (of_decide_eq_false hbr))
      simp only [BitVec.toNat_ofNat] at h1; omega
    refine close_rej_step_gen rfl rfl rfl (step_rej_body_018_ed rb0 hs hhws hchunk (fun _ _ _ _ => ?_))
    dsimp only; unfold rejEncDecRegs; sym_chunk_steps to 0x4
    have hadd_s : BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length + BitVec.ofNat 64 sampled =
        BitVec.ofNat 64 (sampled + (parseRej12Chunk24 chunk24).length) := by
      rw [BitVec.add_comm, bv64_add_ofNat]
    refine close_rej_step_gen rfl rfl (by dsimp only [rejEncDecRegs]; rw [hadd_s])
      (step_tail_004_ed rb0 hrem (fun wb ac u0 u1 u2 pst' => ?_))
    simpa only [rejChunkStepPure, hs, ↓reduceIte] using hnext wb ac u0 u1 u2 pst'

/-- Multi-chunk `rej_uniform` loop stepping `rem + 1` consecutive 24-byte chunks (`21` or `7`). -/
theorem step_rej_chunks_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr bufPtr : BitVec 64}
    (rem : Nat) {sampled : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id - 0x2c#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64)
            0#64 wbase' acc' x0' x1' x18' pst') ∗
          ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) x16 x17 x0 x1 x18 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post :=
  step_rej_chunks_gen rejEncDecSubAtom (rejEncDecRegs rb0)
    (fun hs_le' hrem' hhws' hchk' hcont' => step_rej_chunk_ed rb0 hs_le' hrem' hhws' hchk' hcont')
    rem hs_le hrem hhws hbuf hbuf64 hnext

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
