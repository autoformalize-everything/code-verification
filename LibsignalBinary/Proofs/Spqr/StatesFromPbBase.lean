/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::from_pb` Shared Placement, Dependencies, & Helpers (`StatesFromPbBase`)

Shared atom abbreviations, `SpqrStatesFromPbPlacement`, `SpqrStatesFromPbCodeCtx`,
`SpqrStatesFromPbDeps`, heap/stack budget bounds, and separation-logic combinators for
`unchunked::{Ct1Sent, EkSentCt1Received}::from_pb` and `States::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_elim pure_sepConj_elim_left pure_sepConj_intro_left assert_pure_left
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r pers_dup
  ptsTo_nil ptsTo_append ptsTo_halve ptsTo_agree ptsTo_uninit_of_full
  ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Point Poly SortedSetPt PolynomialError
  PolyEncoder ProtoPolynomialEncoder PolyDecoder ProtoPolynomialDecoder
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  V1State spqrAuthApi
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrStatesFromPbSym extMemcpySym vecNoneNicheWord
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  AuthenticatorOwn ProtoAuthenticatorOwn
  PointOwn PolyOwn PointSliceOwn PolySliceOwn
  PolyEncoderOwn ProtoPolyEncoderOwn
  SortedSetPtOwn SortedSetSliceOwn PolyDecoderOwn ProtoPolyDecoderOwn
  spqrErrorTag SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own UnchunkedCt1SentOwn UnchunkedEkSentOwn
  dropGlueSpec polyEncoderFromPbCallSpec polyDecoderFromPbCallSpec authFromPbCallSpec
)
open LibsignalBinary.Generated.Spqr (
  rNvMs0_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct9serializeNtB7_7Ct1Sent7from_pbAtom
  rNvMs1_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek9serializeNtB7_17EkSentCt1Received7from_pbAtom
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtom
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtom
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtom
)

/-! ## 1. Atom Abbreviations, Placement, & Persistent Code/ROData Context -/

abbrev ct1SentFromPbAtom :=
  rNvMs0_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct9serializeNtB7_7Ct1Sent7from_pbAtom
abbrev ekSentCt1RecvFromPbAtom :=
  rNvMs1_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek9serializeNtB7_17EkSentCt1Received7from_pbAtom
abbrev statesFromPbAtom :=
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtom
abbrev statesFromPbJtAtom :=
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtom

abbrev polyEncoderFromPbAtom :=
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtom
abbrev polyDecoderFromPbAtom :=
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtom
abbrev authFromPbAtom :=
  rNvMNtNtCs9vWyNfiRYgx_4spqr13authenticator9serializeNtB4_13Authenticator7from_pbAtom

abbrev dropGluePoly16Atom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
abbrev dropGluePolyEncoderAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtom
abbrev dropGlueProtoPolyEncoderAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom
abbrev dropGlueCt1SentAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtom
abbrev dropGlueEkSentAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtom
abbrev dropGluePbCt1SentEkRecvAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtom

/-- All reachable `.call26` offsets in `statesFromPbAtom`. -/
@[expose] def statesFromPbCallOffsets : List Nat :=
  [0xb4, 0xc0, 0xd4, 0x150, 0x164, 0x178, 0x18c, 0x1d0, 0x260, 0x274, 0x288, 0x338, 0x3d4, 0x3f4,
   0x428, 0x4f4, 0x500, 0x518, 0x574, 0x588, 0x5f4, 0x618, 0x62c, 0x690, 0x69c, 0x6b4, 0x7ac, 0x7b8,
   0x7cc, 0x7f8, 0x824, 0x838, 0x84c, 0x860, 0x874, 0x8c4, 0x964, 0xaf8, 0xbb0, 0xd50, 0xd5c, 0xd70,
   0xdc0, 0xe64, 0xec8, 0xed4, 0xee8, 0xf10, 0xf28, 0xf40, 0xf6c, 0xfcc, 0xff0, 0x1004, 0x1034,
   0x105c, 0x1088, 0x1094, 0x10a8, 0x10cc, 0x1110, 0x112c, 0x1158, 0x1194, 0x11b0, 0x11e8, 0x1210,
   0x1224, 0x1268, 0x1294, 0x12dc, 0x12f0, 0x1304, 0x1318, 0x1468, 0x1484, 0x14bc, 0x14c8, 0x14dc,
   0x1504, 0x1510, 0x1524, 0x1544, 0x1568, 0x15b4, 0x15cc, 0x1618, 0x163c, 0x1678, 0x168c, 0x16a0,
   0x16b4, 0x16d4, 0x16e0, 0x16f4, 0x1718, 0x1730, 0x1770, 0x18c0, 0x18dc, 0x1a2c, 0x1a64, 0x1a88,
   0x1aa4, 0x1ad4, 0x1b0c, 0x1b34, 0x1b5c, 0x1b70, 0x1b84, 0x1b98, 0x1bac, 0x1be8, 0x1c04, 0x1c2c,
   0x1c44, 0x1c80, 0x1cd4, 0x1d14, 0x1e70, 0x1fe0, 0x1ff4, 0x2010, 0x2024, 0x2038, 0x2060, 0x2074,
   0x2088, 0x209c, 0x20b0, 0x20d8, 0x20e4, 0x20f8, 0x2110, 0x211c, 0x2130, 0x214c, 0x2158, 0x216c,
   0x2190, 0x21a8, 0x2258, 0x2278, 0x22a0, 0x22b4, 0x22c8, 0x2308, 0x2368, 0x23c4, 0x2514, 0x2548,
   0x2568, 0x25a8, 0x27e8, 0x283c, 0x2858, 0x28a0, 0x28b4, 0x28c8, 0x28e4, 0x290c, 0x291c, 0x2930,
   0x2944, 0x2958, 0x296c, 0x2980, 0x299c, 0x29a8, 0x29bc, 0x29f8, 0x2a0c, 0x2a64, 0x2a84, 0x2a98, 0x2aac,
   0x2acc, 0x2ae0, 0x2af8, 0x2b0c, 0x2b18, 0x2b20, 0x2b3c, 0x2b50, 0x2b64, 0x2b78, 0x2b8c, 0x2b9c, 0x2ba4]

/-- Symbol-binding and veneer-absence invariants for `Ct1Sent::from_pb`,
`EkSentCt1Received::from_pb`, and exported `States::from_pb` (`spqrStatesFromPbSym`). -/
structure SpqrStatesFromPbPlacement (pl : LinkPlacement) : Prop where
  sym_states_from_pb :
    pl.symAddr spqrStatesFromPbSym = pl.atomAddr statesFromPbAtom.id := by decide
  ven_ct1_sent :
    ∀ off ∈ [0x58, 0xc4, 0xe8, 0x110, 0x124, 0x138, 0x14c, 0x170, 0x1ac],
      pl.veneerAt ct1SentFromPbAtom.id off = none := by decide
  ven_ek_sent_ct1 :
    ∀ off ∈ [0x4c, 0x9c, 0xd4, 0xe8, 0xfc, 0x124, 0x144],
      pl.veneerAt ekSentCt1RecvFromPbAtom.id off = none := by decide
  ven_states_from_pb :
    ∀ off ∈ statesFromPbCallOffsets,
      pl.veneerAt statesFromPbAtom.id off = none := by decide

/-- Persistent `.text` and `.rodata` bundle for `StatesFromPb*`. -/
@[expose] def SpqrStatesFromPbCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded ct1SentFromPbAtom pl ∗
  CodeAtomLoaded ekSentCt1RecvFromPbAtom pl ∗
  CodeAtomLoaded statesFromPbAtom pl ∗
  RODataAtomLoaded statesFromPbJtAtom pl

instance instSepPersistentSpqrStatesFromPbCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrStatesFromPbCodeCtx pl) := by
  unfold SpqrStatesFromPbCodeCtx
  infer_instance

/-! ## 2. Allocation Budgets & Parameterized Dependency Bundle (`SpqrStatesFromPbDeps`) -/

@[expose] def optAllocPhysCost (req : Nat) : Nat := if req = 0 then 0 else mallocPhysCost req
@[expose] def optAllocSlotsCost (req : Nat) : Nat := if req = 0 then 0 else mallocSlotsCost req
@[expose] def inlineAuthPhysCost (a : ProtoAuthenticator) : Nat :=
  optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length
@[expose] def inlineAuthSlotsCost (a : ProtoAuthenticator) : Nat :=
  optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length

@[expose] def OptAuthMaxOk : Option ProtoAuthenticator → Prop
  | none => True
  | some a => a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ

/-- `MAX_MALLOC_REQ` bound on any `ProtoAuthenticator` embedded inside `pb : V1State`. -/
@[expose] def V1StateAuthMaxOk (pb : V1State) : Prop :=
  match pb.innerState with
  | none => True
  | some (.keysUnsampled v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.keysSampled v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.headerSent v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.ct1Received v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.ekSentCt1Received v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.noHeaderReceived v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.headerReceived v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.ct1Sampled v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.ekReceivedCt1Sampled v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.ct1Acknowledged v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth
  | some (.ct2Sampled v) => match v.uc with | none => True | some u => OptAuthMaxOk u.auth

/-- Any positive allocation whose `mallocPhysCost` fits within `physAvail ≤ MAX_MALLOC_REQ`
automatically satisfies `req ≤ MAX_MALLOC_REQ`. -/
theorem req_le_max_of_phys_avail {req physAvail : Nat}
    (hcost : mallocPhysCost req ≤ physAvail)
    (hbound : req ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    req ≤ MAX_MALLOC_REQ := by
  rcases hbound with h | hpa
  · exact h
  · unfold mallocPhysCost at hcost
    by_cases hlt : req < MMAP_THRESHOLD
    · unfold MMAP_THRESHOLD at hlt; unfold MAX_MALLOC_REQ; omega
    · simp only [hlt, ↓reduceIte] at hcost
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hcost
      omega

/-- Parameterized runtime, sibling `from_pb`, and `drop_glue` contracts for `StatesFromPb*`. -/
structure SpqrStatesFromPbDeps (F : ShaCompress)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  allocSN : Nat
  deallocSN : Nat
  authPhysNeed : ProtoAuthenticator → Nat
  authSlotsNeed : ProtoAuthenticator → Nat
  authStackNeed : Nat
  auth_phys_ge : ∀ a : ProtoAuthenticator, inlineAuthPhysCost a ≤ authPhysNeed a := by
    intro _; omega
  encPhysNeed : ProtoPolynomialEncoder → Nat
  encSlotsNeed : ProtoPolynomialEncoder → Nat
  encStackNeed : Nat
  decPhysNeed : ProtoPolynomialDecoder → Nat
  decSlotsNeed : ProtoPolynomialDecoder → Nat
  decStackNeed : Nat
  dropPoly16SN : Nat
  dropPolyEncSN : Nat
  dropProtoEncSN : Nat
  dropCt1SentSN : Nat
  dropEkSentSN : Nat
  dropPbCt1EkSN : Nat
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocSN)
  dealloc_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN)
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq srcBs)
  auth_from_pb_ok :
    ∀ (outPtr pbPtr : BitVec 64) (dq : Dfrac) (a : ProtoAuthenticator) (pa sa : Nat),
      a.rootKey.length ≤ MAX_MALLOC_REQ →
      a.macKey.length ≤ MAX_MALLOC_REQ →
      AbiCallOk onExit (pl.atomAddr authFromPbAtom.id) ctx
        (authFromPbCallSpec m.Heap m.Block outPtr pbPtr dq a pa sa
          (authPhysNeed a) (authSlotsNeed a) authStackNeed)
  poly_enc_from_pb_ok :
    ∀ (outPtr pbPtr : BitVec 64) (epb : ProtoPolynomialEncoder)
      (res : Except PolynomialError PolyEncoder) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
        (polyEncoderFromPbCallSpec m.Heap m.Block outPtr pbPtr epb res pa sa
          (encPhysNeed epb) (encSlotsNeed epb) encStackNeed)
  poly_dec_from_pb_ok :
    ∀ (outPtr pbPtr : BitVec 64) (dpb : ProtoPolynomialDecoder)
      (res : Except PolynomialError PolyDecoder) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
        (polyDecoderFromPbCallSpec m.Heap m.Block outPtr pbPtr dpb res pa sa
          (decPhysNeed dpb) (decSlotsNeed dpb) decStackNeed)
  drop_poly16_polys_ok : ∀ (ptr : BitVec 64) (polys : List Poly) (pa sa : Nat),
    polys.length = 16 →
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180 (PolySliceOwn m.Block ptr .full polys) pa sa dropPoly16SN)
  drop_poly_enc_ok : ∀ (ptr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x190 (PolyEncoderOwn m.Block ptr .full enc) pa sa dropPolyEncSN)
  drop_proto_poly_enc_ok : ∀ (ptr : BitVec 64) (epb : ProtoPolynomialEncoder) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x38 (ProtoPolyEncoderOwn m.Block ptr .full epb) pa sa dropProtoEncSN)
  drop_ct1_sent_ok : ∀ (ptr : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGlueCt1SentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80 (UnchunkedCt1SentOwn m.Block ptr .full uc) pa sa dropCt1SentSN)
  drop_ek_sent_ok : ∀ (ptr : BitVec 64) (uc : EkSent (spqrAuthApi F)) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGlueEkSentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x50 (UnchunkedEkSentOwn m.Block ptr .full uc) pa sa dropEkSentSN)
  drop_pb_ct1_ek_ok :
    ∀ (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr dropGluePbCt1SentEkRecvAtom.id) ctx
        (dropGlueSpec m.Heap ptr 0x80
          (UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u) pa sa dropPbCt1EkSN)

/-! ## 3. Shared Deallocation, `SpqrErrorOwn`, & Relocation Helpers -/

/-- `free(ptr)` contract weakening `physAvail + freePhysRefund req` back to `physAvail`. -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    heap physAvail slotsAvail

#derive_abi_frames freeBlockNoRefundSpec

theorem dealloc_no_refund_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail deps.deallocSN) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deps.deallocSN)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (deps.dealloc_ok ptr req physAvail slotsAvail)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

@[simp]
theorem leBytes64_length (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

@[simp]
theorem leBytes128_pair64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have h128 := AtomSep.word128OfBytesLE_leBytes64_append_leBytes64 lo hi
  rw [← h128, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp)]
  simp [List.take_of_length_le (show (leBytes64 lo ++ leBytes64 hi).length ≤ 16 by simp)]

theorem ptsTo_leBytes64_pair (addr : BitVec 64) (dq : Dfrac) (w0 w1 : BitVec 64) :
    ptsTo addr dq (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU64 addr dq w0 ∗ ptsToU64 (addr + 8#64) dq w1) := by
  rw [ptsTo_append (by simp), leBytes64_length]; rfl

/-- Forget a 3-word (`24` B) `Vec` header into `ptsToUninit hdrPtr 24`. -/
theorem forget_vec_hdr24 (hdrPtr w0 w1 w2 : BitVec 64) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full w0 ∗ ptsToU64 (hdrPtr + 8#64) .full w1 ∗
      ptsToU64 (hdrPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit hdrPtr 24 := by
  have h16 : (hdrPtr + 8#64) + 8#64 = hdrPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hm1 : (ptsToU64 (hdrPtr + 8#64) .full w1 ∗ ptsToU64 (hdrPtr + 16#64) .full w2) =
      ptsTo (hdrPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    rw [ptsTo_leBytes64_pair, h16]
  have hm0 : ptsTo hdrPtr .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) =
      (ptsToU64 hdrPtr .full w0 ∗ ptsTo (hdrPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) := by
    rw [ptsTo_append (by simp), leBytes64_length]; rfl
  have hlen : (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 := by simp
  have _ := hbnd
  rw [hm1, ← hm0]
  simpa [hlen] using ptsTo_uninit_of_full hdrPtr (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2))

/-- Pack `ptsToU8 errPtr .full 0#8 ∗ ptsTo (errPtr + 1#64) .full bs23` (`bs23.length = 23`) into
`SpqrErrorOwn errPtr .full .stateDecode`. -/
theorem pack_stateDecode_err (errPtr : BitVec 64) (bs23 : List (BitVec 8))
    (hbnd : errPtr.toNat + 0x18 ≤ 2 ^ 64) (hlen : bs23.length = 23) :
    (ptsToU8 errPtr .full 0#8 ∗ ptsTo (errPtr + 1#64) .full bs23) ⊢
      SpqrErrorOwn errPtr .full .stateDecode := by
  have hm : (ptsToU8 errPtr .full 0#8 ∗ ptsTo (errPtr + 1#64) .full bs23) =
      ptsTo errPtr .full (0#8 :: bs23) := by
    change (ptsTo errPtr .full [0#8] ∗ ptsTo (errPtr + 1#64) .full bs23) =
      ptsTo errPtr .full ([0#8] ++ bs23)
    rw [ptsTo_append (by simp [hlen])]; rfl
  rw [hm]
  unfold SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ (0#8 :: bs23))
  dsimp only [SpqrErrorBytesMatch, spqrErrorTag]
  rw [sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbnd, by simp [hlen], rfl, trivial⟩ Entails.rfl

theorem auth_keys_le_max_of_phys {a : ProtoAuthenticator} {physAvail : Nat}
    (hcost : inlineAuthPhysCost a ≤ physAvail)
    (hmax : OptAuthMaxOk (some a) ∨ physAvail ≤ MAX_MALLOC_REQ) :
    a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
  rcases hmax with ⟨hr, hm⟩ | hpa
  · exact ⟨hr, hm⟩
  · unfold inlineAuthPhysCost optAllocPhysCost at hcost
    constructor
    · by_cases hr0 : a.rootKey.length = 0
      · omega
      · simp only [hr0, ↓reduceIte] at hcost
        exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)
    · by_cases hm0 : a.macKey.length = 0
      · omega
      · simp only [hm0, ↓reduceIte] at hcost
        exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)

theorem ofNat64_eq_iff_of_lt {n k : Nat} (hn : n < 2 ^ 63) (hk : k < 2 ^ 63) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at h1
    exact h1
  · rintro rfl; rfl

theorem ofNat64_eq_zero_iff_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n = 0#64 ↔ n = 0 :=
  ofNat64_eq_iff_of_lt hn (by decide)

theorem ofNat64_ne_nicheMinus1 {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
  intro h
  have h1 := congrArg BitVec.toNat h
  have hrhs : vecNoneNicheWord.toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega), hrhs] at h1
  omega

theorem add_ofNat_bound {ptr : BitVec 64} {off sz total : Nat}
    (hbnd : ptr.toNat + total ≤ 2 ^ 64) (hle : off + sz ≤ total) (hsz : 1 ≤ sz := by omega) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show ptr.toNat + off < 2 ^ 64 by omega)]
  omega

/-- Deallocation-ready `Vec<u8>` slot (`24` B header at `hdrPtr` + uninit buffer + `m.Block`
when `cap ≠ 0`). -/
@[expose] def DropVecSlot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr lenWord : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) .full lenWord ∗
    (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ m.Block bufPtr cap)

theorem spqrByteVecOwn_to_dropVecSlot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn m.Block hdrPtr .full bs ⊢ |==> DropVecSlot m hdrPtr := by
  unfold SpqrByteVecOwn DropVecSlot
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨h24, hle, hcap63, hne, hbnd⟩
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
    exact pure_sepConj_intro_left ⟨h24, hcap63, hne, hbnd⟩ Entails.rfl
  · simp only [hc0, ↓reduceIte]
    sep_rw [m.reclaim_vec_prefix (ptr := bufPtr) (bs := bs) (req := cap) hle (by omega)]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
    refine pure_sepConj_intro_left ⟨h24, hcap63, hne, hbnd⟩ ?_
    simp only [hc0, ↓reduceIte]; sep_perm

/-- Identity showing `UnchunkedCt1SentPBOwn` has the exact same layout as
`UnchunkedCt1SentEkReceivedPBOwn` (5 `Vec<u8>`s / niche `Option` + `u64` epoch = `0x80` B). -/
theorem unchunkedCt1SentPB_eq_ct1SentEkRecvPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent) :
    UnchunkedCt1SentPBOwn block ptr dq u =
      UnchunkedCt1SentEkReceivedPBOwn block ptr dq
        { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } :=
  rfl

/-- `PointSliceOwn` (`[Vec<GF16>; n]`) is definitionally identical to `PolySliceOwn`. -/
theorem pointSliceOwn_eq_polySliceOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (pts : List Point) :
    PointSliceOwn block ptr dq pts =
      PolySliceOwn block ptr dq (pts.map fun pt => { coefficients := pt.value }) := by
  induction pts generalizing ptr with
  | nil => rfl
  | cons pt rest ih => simp only [PointSliceOwn, PolySliceOwn, List.map_cons, PointOwn, PolyOwn, ih]

/-! ## 4. Fractional `Vec<u8>` Borrow & Shared Framing Combinators -/

abbrev dqHalf : Dfrac := .own Qp.full.div2

theorem dqHalf_ne_full : dqHalf ≠ .full := by
  intro h
  have hq : Qp.full.div2 = Qp.full := Dfrac.own.inj h
  have hv := congrArg Qp.val hq
  dsimp only [Qp.div2, Qp.full] at hv
  grind

theorem leBytes64_inj {w1 w2 : BitVec 64} (h : leBytes64 w1 = leBytes64 w2) : w1 = w2 := by
  have h1 := congrArg (fun bs => word64OfBytesLE bs 0) h
  simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1

theorem ptsToU64_halve (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w = (ptsToU64 addr dqHalf w ∗ ptsToU64 addr dqHalf w) :=
  ptsTo_halve addr Qp.full (leBytes64 w)

theorem ptsToU64_rejoin_half (addr : BitVec 64) (w1 w2 : BitVec 64) :
    (ptsToU64 addr dqHalf w1 ∗ ptsToU64 addr dqHalf w2) ⊢
      (⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2) := by
  have hag : (ptsToU64 addr dqHalf w1 ∗ ptsToU64 addr dqHalf w2) ⊢ ⌜w1 = w2⌝ :=
    Entails.trans (ptsTo_agree (by simp)) (pure_elim fun h => pure_intro (leBytes64_inj h))
  refine Entails.trans (assert_pure_left hag) ?_
  apply pure_sepConj_elim_left; intro rfl
  rw [← ptsToU64_halve]
  exact pure_sepConj_intro_left rfl Entails.rfl

/-- Retained half of an unpacked `SpqrByteVecOwn` across a read-only `dqHalf` borrow. -/
@[expose] def BorrowedVecHalf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ptsToU64 hdrPtr dqHalf (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) dqHalf bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) dqHalf (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr dqHalf bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
     m.Block bufPtr cap)

theorem split_byteVec_half {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (bufPtr : BitVec 64)
    (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         m.Block bufPtr cap)) ⊢
      (SpqrByteVecOwn m.Block hdrPtr dqHalf bs ∗ BorrowedVecHalf m hdrPtr bs cap bufPtr) := by
  unfold SpqrByteVecOwn BorrowedVecHalf
  rw [ptsToU64_halve hdrPtr, ptsToU64_halve (hdrPtr + 8#64), ptsToU64_halve (hdrPtr + 16#64)]
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte, sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [↓reduceIte, sepConj_assoc]
    refine pure_sepConj_intro_left ⟨h24, hle, hcap63, hne, hbnd⟩ ?_
    sep_perm
  · simp only [hc0, dqHalf_ne_full, ↓reduceIte, sepConj_emp, sepExists_sepConj_left]
    rw [ptsTo_halve bufPtr Qp.full bs]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [hc0, ↓reduceIte, sepConj_assoc]
    refine pure_sepConj_intro_left ⟨h24, hle, hcap63, hne, hbnd⟩ ?_
    sep_perm

theorem rejoin_byteVec_half_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (bufPtr : BitVec 64)
    (hle : bs.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (SpqrByteVecOwn m.Block hdrPtr dqHalf bs ∗ BorrowedVecHalf m hdrPtr bs cap bufPtr) ⊢
      |==> (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ m.Block bufPtr cap)) := by
  unfold SpqrByteVecOwn BorrowedVecHalf
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap2
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr2
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, _, hcap2_63, _, _⟩
  simp only [dqHalf_ne_full, ↓reduceIte, sepConj_emp]
  sep_rw [ptsToU64_rejoin_half hdrPtr (BitVec.ofNat 64 cap2) (BitVec.ofNat 64 cap)]
  apply pure_sepConj_elim_left; intro hcap_bv
  have hcap_eq : cap2 = cap := (ofNat64_eq_iff_of_lt hcap2_63 hcap63).mp hcap_bv
  subst hcap_eq
  sep_rw [ptsToU64_rejoin_half (hdrPtr + 8#64) bufPtr2 bufPtr]
  refine Entails.trans (show _ ⊢ (⌜bufPtr2 = bufPtr⌝ ∗
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dqHalf (BitVec.ofNat 64 bs.length) ∗
        (if cap2 = 0 then emp else ptsTo bufPtr2 dqHalf bs) ∗
        ptsToU64 (hdrPtr + 16#64) dqHalf (BitVec.ofNat 64 bs.length) ∗
        (if cap2 = 0 then emp
         else ptsTo bufPtr dqHalf bs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap2 - bs.length) ∗
           m.Block bufPtr cap2))) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro rfl
  have hlen_merge :
      (ptsToU64 (hdrPtr + 16#64) dqHalf (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (hdrPtr + 16#64) dqHalf (BitVec.ofNat 64 bs.length)) ⊢
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) :=
    Entails.of_eq (ptsToU64_halve (hdrPtr + 16#64) _).symm
  sep_rw [hlen_merge]
  by_cases hc0 : cap2 = 0
  · subst hc0; simp only [↓reduceIte, sepConj_emp]
    refine Entails.trans ?_ (bupd_intro _); sep_perm
  · simp only [hc0, ↓reduceIte]
    have hbuf_merge : (ptsTo bufPtr2 dqHalf bs ∗ ptsTo bufPtr2 dqHalf bs) ⊢ ptsTo bufPtr2 .full bs :=
      Entails.of_eq (ptsTo_halve bufPtr2 Qp.full bs).symm
    sep_rw [hbuf_merge]
    sep_rw [m.reclaim_vec_prefix (ptr := bufPtr2) (bs := bs) (req := cap2) hle (by omega)]
    refine Entails.trans ?_ (bupd_intro _); sep_perm

theorem bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest : SepProp} (Q_rest : SepProp)
    {post : BitVec 64 → SepProp}
    (hbupd : P_rest ⊢ |==> Q_rest)
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  Reaches.bupd_left
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hbupd))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))
    hreach

theorem cmn_minus1_iff (w : BitVec 64) :
    w + 1#64 = 0#64 ↔ w = vecNoneNicheWord := by
  constructor
  · intro h
    calc w = (w + 1#64) - 1#64 := (BitVec.add_sub_cancel w 1#64).symm
      _ = 0#64 - 1#64 := by rw [h]
      _ = vecNoneNicheWord := rfl
  · rintro rfl; rfl

theorem pack_byteVec_hdr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (bufPtr : BitVec 64)
    (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         m.Block bufPtr cap)) ⊢
      SpqrByteVecOwn m.Block hdrPtr .full bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨h24, hle, hcap63, hne, hbnd⟩ Entails.rfl

theorem pack_dropVecSlot_raw {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (bufPtr : BitVec 64)
    (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         m.Block bufPtr cap)) ⊢
      |==> DropVecSlot m hdrPtr :=
  Entails.trans (pack_byteVec_hdr m hdrPtr bs cap bufPtr h24 hle hcap63 hne hbnd)
    (spqrByteVecOwn_to_dropVecSlot m hdrPtr bs)

end LibsignalBinary.Proofs.Spqr.StatesFromPbBase
