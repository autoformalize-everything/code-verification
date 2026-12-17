/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import

/-!
# Shared Callee Contracts, Slot Predicates, & Jump Offsets for `spqr::send::<Coins>` (`Cli.SpqrSendCutPoints`)

Defines the supplementary callee contracts (`CliSpqrSendArmsExtraDeps`), 64-bit `PolyEncoderTag64Own`
specs, AAPCS64 callee-saved frame predicates (`SimdCalleeSaved`, `SavedCalleeRegsOwn`), `0x0c00` slot
representations (`MsgSlotAt0c00`, `OptEsSlotAt0c00`), and arm entry jump-table offsets (`armEntryOffset`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendCutPoints

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder EncodingError Chunk EpochSecret Message States
  spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (
  mlkemPk1Sym mlkemPk2Sym mlkemPk1Spec mlkemPk2Spec
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrKeysSampledSendHdrChunkSym spqrCt1SampledSendCt1ChunkSym
  spqrPolyEncoderNextChunkSym spqrPolyEncoderEncodeBytesSym
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  PolyDecoderOwn PolyEncoderErrOwn ChunkOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (sendChunkSingleSpec)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_ptsToU64)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  PolyEncoderBodyOwn relocatable_polyEncoderBodyOwn
)

/-! ## 1. Supplementary `.rodata`, `pk1`/`pk2`, & 64-Bit `PolyEncoderTag64Own` Callee Specs -/

/-- `33`-byte HKDF info slice `"Signal_PQCKA_V1_MLKEM768:SCKA Key"` referenced at `0x062c..0x0630`
of `spqrSendCoinsAtom`. -/
abbrev sckaKeyInfoAtom := lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom

/-- Result envelope of `PolyEncoder::encode_bytes` with 64-bit `PolyEncoderTag64Own` discriminant
(`0#64` / `1#64` vs `Err` `2#64`). -/
@[expose] def PolyEncoderEncodeResTag64Own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except EncodingError PolyEncoder) : SepProp :=
  match res with
  | .ok enc => PolyEncoderTag64Own block ptr .full enc
  | .error (.polynomialError err) => PolyEncoderErrOwn ptr err
  | .error _ => ⌜False⌝

/-- `Relocatable` instance for `0x190`-byte `PolyEncoderTag64Own` (`8`-byte u64 tag + `0x188`-byte body). -/
theorem relocatable_polyEncoderTag64Own (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x190 (fun p => PolyEncoderTag64Own block p .full enc) := by
  let tag : BitVec 64 := match enc.s with | .points _ => 0#64 | .polys _ => 1#64
  refine Relocatable.congr (fun p hp => ⟨?_, ?_⟩)
    (Relocatable.seq (relocatable_ptsToU64 tag) (relocatable_polyEncoderBodyOwn block enc))
  · cases hs : enc.s <;> {
      unfold PolyEncoderTag64Own PolyEncoderBodyOwn
      simp only [tag, hs, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 384#64 = 392#64 from rfl,
        show (8#64 : BitVec 64) + 388#64 = 396#64 from rfl]
      rw [AtomSep.sepConj_comm (ptsToU64 p .full _), AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro pad1
      rw [AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; intro ⟨_, hp1⟩
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨hp, hp1⟩ (by sep_perm) }
  · cases hs : enc.s <;> {
      unfold PolyEncoderTag64Own PolyEncoderBodyOwn
      simp only [tag, hs, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 384#64 = 392#64 from rfl,
        show (8#64 : BitVec 64) + 388#64 = 396#64 from rfl]
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro ⟨_, hp1⟩
      have hbnd : (p + 8#64).toNat + 392 ≤ 2 ^ 64 := by bv_omega
      refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ pad1))
      exact Entails.trans (by sep_perm)
        (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hbnd, hp1⟩ Entails.rfl)) }

/-- `<PolyEncoder as Encoder>::encode_bytes` contract preserving 64-bit `PolyEncoderTag64Own`. -/
@[expose] def polyEncoderEncodeBytesTag64CallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧
      PolyEncoder.encodeBytes msg = .ok res ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x190 ∗
    ptsTo msgPtr dqMsg msg ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PolyEncoderEncodeResTag64Own block sretPtr res ∗
      ptsTo msgPtr dqMsg msg ∗
      heap physAfter slotsAfter

#derive_abi_frames polyEncoderEncodeBytesTag64CallSpec

/-- `<PolyEncoder as Encoder>::next_chunk` contract preserving 64-bit `PolyEncoderTag64Own`. -/
@[expose] def polyEncoderNextChunkTag64PtrSpec (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := nextChunkStack
  pre := fun rb =>
    ⌜rb.x0 = encPtr ∧ rb.x8 = chunkPtr ∧
      encPtr.toNat % 8 = 0 ∧ encPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 0x22 ≤ 2 ^ 64⌝ ∗
    PolyEncoderTag64Own block encPtr .full enc ∗
    ptsToUninit chunkPtr 0x22 ∗
    extraPre
  post := fun _ _ =>
    PolyEncoderTag64Own block encPtr .full enc' ∗
    ChunkOwn chunkPtr .full chunk ∗
    extraPost

#derive_abi_frames polyEncoderNextChunkTag64PtrSpec

/-- `sendChunkBraidSpec` variant preserving 64-bit `PolyEncoderTag64Own` at offset `0` (`Ct1Sampled`). -/
@[expose] def sendChunkBraidTag64Spec (block : BitVec 64 → Nat → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := frameSz + nextChunkStack
  pre := fun rb =>
    let stateSz := 0x190 + ucSz + 0x190
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + stateSz ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (stateSz + 0x22) ≤ 2 ^ 64⌝ ∗
    PolyEncoderTag64Own block selfPtr .full enc ∗
    UcOwn (selfPtr + 0x190#64) ∗
    PolyDecoderOwn block (selfPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ptsToUninit sretPtr (stateSz + 0x22) ∗
    extraPre
  post := fun _ _ =>
    let stateSz := 0x190 + ucSz + 0x190
    ptsToUninit selfPtr stateSz ∗
    PolyEncoderTag64Own block sretPtr .full enc' ∗
    UcOwn (sretPtr + 0x190#64) ∗
    PolyDecoderOwn block (sretPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ChunkOwn (sretPtr + BitVec.ofNat 64 stateSz) .full chunk ∗
    extraPost

#derive_abi_frames sendChunkBraidTag64Spec

/-- Supplementary callee hypotheses for `spqr::send::<Coins>` (`sckaKeyInfoAtom`, `pk1`, `pk2`,
`KeysSampled::send_hdr_chunk` at `0x68`, and 64-bit `PolyEncoderTag64Own` preservation). -/
structure CliSpqrSendArmsExtraDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (B : CliSpqrSendBudgets) (allowMlKem : Prop := True) : Prop where
  ctx_scka_info : ctx ⊢ RODataAtomLoaded sckaKeyInfoAtom pl
  mlkem_pk1_ok : allowMlKem → AbiCallOk onExit (pl.symAddr mlkemPk1Sym) ctx mlkemPk1Spec
  mlkem_pk2_ok : allowMlKem → AbiCallOk onExit (pl.symAddr mlkemPk2Sym) ctx mlkemPk2Spec
  keys_sampled_send_hdr_chunk_68_ok :
    ∀ (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
      Relocatable 0x68 TailOwn → (∃ len, len ≤ 1152 ∧ EncWF len enc) →
      PolyEncoder.nextChunk enc = .ok (enc', chunk) →
      AbiCallOk onExit (pl.symAddr spqrKeysSampledSendHdrChunkSym) ctx
        (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  ct1_sampled_send_ct1_chunk_tag64_ok :
    ∀ (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat),
      Relocatable 0x80 UcOwn → (∃ len, len ≤ 1152 ∧ EncWF len enc) →
      PolyEncoder.nextChunk enc = .ok (enc', chunk) →
      AbiCallOk onExit (pl.symAddr spqrCt1SampledSendCt1ChunkSym) ctx
        (sendChunkBraidTag64Spec m.Block 0x80 64 UcOwn selfPtr sretPtr enc enc' dec chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  poly_encode_bytes_tag64_ok :
    ∀ (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
      (res : Except EncodingError PolyEncoder) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
        (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
          (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)
  poly_next_chunk_tag64_ok :
    ∀ (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
      (∃ len, len ≤ 1152 ∧ EncWF len enc) → PolyEncoder.nextChunk enc = .ok (enc', chunk) →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)

/-! ## 2. Callee-Saved SIMD, Saved GPR Frame, `0x0c00` Slots, & Arm Entry Offsets -/

/-- AAPCS64 callee-saved lower-64-bit SIMD invariant (`d8..d15` preserved relative to `rb0`). -/
@[expose] def SimdCalleeSaved (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem simdCalleeSaved_refl (rb0 : MachineRegs) : SimdCalleeSaved rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdCalleeSaved_of_call {rb0 rb1 rb2 : MachineRegs}
    (h1 : SimdCalleeSaved rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    SimdCalleeSaved rb0 rb2 :=
  ⟨h2.d8_eq.trans h1.1, h2.d9_eq.trans h1.2.1, h2.d10_eq.trans h1.2.2.1,
   h2.d11_eq.trans h1.2.2.2.1, h2.d12_eq.trans h1.2.2.2.2.1,
   h2.d13_eq.trans h1.2.2.2.2.2.1, h2.d14_eq.trans h1.2.2.2.2.2.2.1,
   h2.d15_eq.trans h1.2.2.2.2.2.2.2⟩

/-- `96`-byte callee-saved GPR + FP/LR save area at `sp1 = rb0.sp - 0x60#64` (`sp + 0x1f20#64`). -/
@[expose] def SavedCalleeRegsOwn (sp1 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToU64 sp1 .full rb0.x29 ∗
  ptsToU64 (sp1 + 0x08#64) .full rb0.x30 ∗
  ptsToU64 (sp1 + 0x10#64) .full rb0.x28 ∗
  ptsToU64 (sp1 + 0x18#64) .full rb0.x27 ∗
  ptsToU64 (sp1 + 0x20#64) .full rb0.x26 ∗
  ptsToU64 (sp1 + 0x28#64) .full rb0.x25 ∗
  ptsToU64 (sp1 + 0x30#64) .full rb0.x24 ∗
  ptsToU64 (sp1 + 0x38#64) .full rb0.x23 ∗
  ptsToU64 (sp1 + 0x40#64) .full rb0.x22 ∗
  ptsToU64 (sp1 + 0x48#64) .full rb0.x21 ∗
  ptsToU64 (sp1 + 0x50#64) .full rb0.x20 ∗
  ptsToU64 (sp1 + 0x58#64) .full rb0.x19

/-- `38`-byte stack slot `[sp + 0x550 .. sp + 0x576)` + `(x22 = epoch, w24 = tag)` representing
`sOut.msg` at `0x0c00`. -/
@[expose] def MsgSlotAt0c00 (sp x22 x24 : BitVec 64) (msg : Message spqrPolyApi) : SepProp :=
  ⌜x22 = msg.epoch⌝ ∗
  match msg.payload with
  | .none => ⌜x24.truncate 8 = 0#8⌝ ∗ ptsToUninit (sp + 0x550#64) 38
  | .hdr c =>
    ⌜x24.truncate 8 = 1#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ek c =>
    ⌜x24.truncate 8 = 2#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ekCt1Ack c =>
    ⌜x24.truncate 8 = 3#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ct1Ack _ => ⌜x24.truncate 8 = 4#8⌝ ∗ ptsToUninit (sp + 0x550#64) 38
  | .ct1 c =>
    ⌜x24.truncate 8 = 5#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ct2 c =>
    ⌜x24.truncate 8 = 6#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4

/-- `16`-byte stack slot `[sp + 0x580 .. sp + 0x590)` + `(x21 = cap or -1, x27 = ptr)` representing
`sOut.key : Option EpochSecret` at `0x0c00`. -/
@[expose] def OptEsSlotAt0c00 (block : BitVec 64 → Nat → SepProp)
    (sp x21 x27 : BitVec 64) (optEs : Option EpochSecret) : SepProp :=
  match optEs with
  | none => ⌜x21 = vecNoneNicheWord⌝ ∗ ptsToUninit (sp + 0x580#64) 16
  | some es =>
    ∃ₛ cap : Nat,
      ⌜x21 = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
        x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sp + 0x580#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (sp + 0x588#64) .full es.epoch ∗
      (if cap = 0 then emp
       else ptsTo x27 .full es.secret ∗
         ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block x27 cap)

/-- Jump-table target offset (`br x10` at `0x0174`) for each of the 11 runtime `States` variants. -/
@[expose] def armEntryOffset {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → BitVec 64
  | .keysUnsampled _ => 0x0178#64
  | .keysSampled _ => 0x04bc#64
  | .headerSent _ => 0x03c4#64
  | .ct1Received _ => 0x0414#64
  | .ekSentCt1Received _ => 0x03a0#64
  | .noHeaderReceived _ => 0x0508#64
  | .headerReceived _ => 0x0524#64
  | .ct1Sampled _ => 0x046c#64
  | .ekReceivedCt1Sampled _ => 0x09a0#64
  | .ct1Acknowledged _ => 0x03bc#64
  | .ct2Sampled _ => 0x0948#64

end LibsignalBinary.Proofs.Cli.SpqrSendCutPoints
