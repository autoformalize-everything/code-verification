/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1
public import LibsignalBinary.Proofs.Protocol.RatchetKeys2
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
public import GeneratedLean.ProtocolAtoms
public import GeneratedLean.VDec.ProtoRootKeyCreateChainDecomp
import ProofLib.VDec.IR.Tactics
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
import BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

/-!
# `Natural/Bug19` Salt-Omitted `RootKey::create_chain` (`Bug19CreateChain`)

Proves a `0-sorry` `AbiCallOk` contract for the `Natural/Bug19` mutated
`RootKey::create_chain` (`452 B`), which passes `None` (`x1 = 0`) instead of
`Some(&self.key)` as the HKDF-SHA256 salt. Satisfies the exact unmodified
`rootKeyCreateChainSpec` with `bug19CreateChainEval F` while taking only
individual `CodeAtomLoaded`/`RODataAtomLoaded` and callee `AbiCallOk`
hypotheses (zero `Protocol*Ctx` dependencies).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain

open Arm64
open Arm64.Process (ProcessOutcome)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (bytesOfChunks)
open BugInjection.Proofs.Computational.Tier1a.VDecMutCommon
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails SepPersistent SepProp emp ptsTo ptsToU32
  ptsToU64 ptsToU128 ptsToUninit ptsTo_append pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right sepExists_intro
)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded RelocSite
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (bytesToKey32 hkdfExpand)
open CryptoGames.LibsignalSession (
  ChainKey PrivateKey PublicKey ShaCompress SignalProtocolError
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.Ratchet (whisperRatchetInfo)
open GeneratedLean.VDec.ProtoRootKeyCreateChainDecomp
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem hkdfExtractAtom hkdfExtractRawBytes hkdfExtractRawBytes_length
  hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt PrivateKeyAt PublicKeyAt RustBoxSliceOwn SignalProtocolErrorOwn
  SignalProtocolErrorValOwn SpeMatchesModel SpeRuntimeVal speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  CreateChainResultOwn hkdfExpand_length_64 keyToBytes32_bytesToKey32_of_len32
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (intro_ro_atom)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  split_dh_err_pad15 trunc32_and_ff_of_head3
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (
  ptsTo_split144_u128 rootKeyCreateChainSpec
)
open VDec.IR (IRFn IRReaches)
open VDec.Lift (
  FnHints FnMachBlock FnMachCFG abiCallSpec abiCallSpecSret abiCallOk_conseq_ctx
  calleeAbiEnv_ofList calleeEnvOfList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data checkFnDecompiled
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)

/-! ## 1. Mutated Pure Model (`salt = none`) -/

/-- `Natural/Bug19` `RootKey::create_chain` model: discards prior `rk` salt. -/
def bug19CreateChainEval (F : ShaCompress) (_rk : List (BitVec 8))
    (theirRk : PublicKey) (ourPriv : PrivateKey) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey) :=
  let dhBytes := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  if dhBytes == List.replicate 32 0#8 then
    .error .invalidKeyAgreement
  else
    let prk := hkdfExtractRawBytes F none dhBytes
    let okm := hkdfExpand F prk whisperRatchetInfo 64
    .ok (okm.take 32, ⟨bytesToKey32 ((okm.drop 32).take 32), 0#32⟩)

/-! ## 2. Canonical Mutant `CodeAtom` & VDec Certificate (`452 B`) -/

def bug19CreateChainCanonId : AtomId := ⟨"tier1a_canon", 190⟩

def bug19CreateChainBytes : List (BitVec 8) := bytesOfChunks [
  (16, 0xa9034ff4a90257f6a9015ffca9bc7bfd),
  (16, 0xaa0803f3aa0203e0d10803ff910003fd),
  (16, 0xf85603b4a97557a894000000d102c3a8),
  (16, 0x7100051f12001ea8540001c1f100051f),
  (16, 0x92401ea9d280010cd348feaa5400094c),
  (16, 0x9a8c01687100011ff2f0000cb2410feb),
  (16, 0x6f00e4001400004c9a9f01299a8a0134),
  (16, 0xaa1403e4aa1503e3aa1f03e1d102c3a0),
  (16, 0xad7e87a094000000ad0303e0ad0203e0),
  (16, 0x3cdc03a33cdf03a29100010890000008),
  (16, 0xad0907e0910303e0528001c9910303f6),
  (16, 0xd102c3a13cd703a23d8053e2ad7c07a0),
  (16, 0xad0687e03d8047e352800803910103e2),
  (16, 0xa93527a8910102d73d8033e2ad7d03a1),
  (16, 0xad3a83a06f00e40094000000ad0783e1),
  (16, 0x3cd703a23cd603a13cd503a0ad3b83a0),
  (16, 0x3d8037e13d803be23d803fe33cd803a3),
  (16, 0xb900027fad4207e0b900467f3d8033e0),
  (16, 0x3c804260ad040be3ad0507e0ad430be3),
  (16, 0xb40000b43c8342623c8242633c814261),
  (16, 0x9400000052800022aa1403e1aa1503e0),
  (16, 0xa9415ffca94257f6a9434ff4910803ff),
  (16, 0x540000c17100091fd65f03c0a8c47bfd),
  (16, 0xb2400108f2f000089278de89d2800108),
  (16, 0xaa1f03e9aa1f03f4d280010814000006),
  (16, 0xaa0a012992401e8ab27f0108f2f00008),
  (16, 0x910803ffb900026852800028a900a668),
  (16, 0xa8c47bfda9415ffca94257f6a9434ff4),
  (4, 0xd65f03c0) ]

def bug19CreateChainRelocs : List RelocSite := [
  { offset := 0x24, kind := .call26,
    target := .sym privateKeyCalculateAgreementSym false, addend := 0 },
  { offset := 0x88, kind := .call26,
    target := .atom hkdfExtractAtom.id 0, addend := 0 },
  { offset := 0x90, kind := .adrpHi21,
    target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id 0,
    addend := 0 },
  { offset := 0x94, kind := .addLo12,
    target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id 0,
    addend := 0 },
  { offset := 0xe4, kind := .call26,
    target := .atom hkdfExpandMultiInfoAtom.id 0, addend := 0 },
  { offset := 0x14c, kind := .call26,
    target := .sym rustDeallocSym false, addend := 0 } ]

def bug19CreateChainAtom : CodeAtom where
  id := bug19CreateChainCanonId
  align := 4
  bytes := bug19CreateChainBytes
  relocs := bug19CreateChainRelocs

def bug19_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts :=
      protoRootKeyCreateChain_blk_0.insts.take 6 ++
      [ { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 2#5) .LSL 0 },
        { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 8#5) .LSL 0 },
        { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 176#12 false } ] ++
      protoRootKeyCreateChain_blk_0.insts.drop 10,
    term := protoRootKeyCreateChain_blk_0.term }

def bug19_blk_1 : FnMachBlock :=
  { protoRootKeyCreateChain_blk_1 with
    startOff := 0x38, term := some { inst := .bCond .GT 0x128#64 } }

def bug19_blk_2 : FnMachBlock :=
  { protoRootKeyCreateChain_blk_2 with
    startOff := 0x44, term := some { inst := .b 0x130#64 } }

def bug19_blk_3 : FnMachBlock :=
  { startOff := 0x6c,
    insts :=
      protoRootKeyCreateChain_blk_3.insts.take 2 ++
      [ { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 } ] ++
      protoRootKeyCreateChain_blk_3.insts.drop 4,
    term := protoRootKeyCreateChain_blk_3.term }

def bug19CreateChainMachCFG : FnMachCFG :=
  { protoRootKeyCreateChainMachCFG with
    blocks := [
      bug19_blk_0, bug19_blk_1, bug19_blk_2, bug19_blk_3,
      { protoRootKeyCreateChain_blk_4 with startOff := 0x140 },
      { protoRootKeyCreateChain_blk_5 with startOff := 0x150 },
      { protoRootKeyCreateChain_blk_6 with startOff := 0x168 },
      { protoRootKeyCreateChain_blk_7 with startOff := 0x170 },
      { protoRootKeyCreateChain_blk_8 with startOff := 0x184 },
      { protoRootKeyCreateChain_blk_9 with startOff := 0x198 } ] }

def bug19CreateChainHints : FnHints :=
  let b3 := protoRootKeyCreateChainHints.blockIns[3]'(by decide)
  { protoRootKeyCreateChainHints with
    blockIns := protoRootKeyCreateChainHints.blockIns.set 3
      { b3 with ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)] } }

def bug19_ir_0 : VDec.IR.BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [], .pure .or64 [0, 1],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 6],
      .pure (.allocaAddr 0 272) [], .call 1 [0, 3, 6] 0,
      .pure (.allocaAddr 0 448) [],
      .pure (.const64 0xffffffffffffff50#64) [], .pure .add64 [1, 0],
      .loadPair64 0, .pure (.allocaAddr 0 448) [],
      .pure (.const64 0xffffffffffffff60#64) [], .pure .add64 [1, 0],
      .load .X64 false true 0, .pure (.const64 0x1#64) [],
      .pure .sub64 [6, 0], .pure .subFlags64 [7, 1] ],
    term := .condBr (.flags .NE 0) 3 [7, 3, 13] 1 [7, 3, 13] }

def bug19_ir_3 : VDec.IR.BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const128 0x0#128) [], .pure (.const64 0x0#64) [],
      .pure (.const64 0x0#64) [], .pure .or64 [1, 0],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 7],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 8],
      .pure (.allocaAddr 0 0) [], .storePairQ 0 8 8,
      .pure (.allocaAddr 0 32) [], .storePairQ 0 9 9,
      .pure (.allocaAddr 0 272) [], .undef64,
      .call 3 [1, 8, 0, 6, 4] 1 ] ++ protoRootKeyCreateChain_ir_3.ops.drop 15,
    term := protoRootKeyCreateChain_ir_3.term }

def bug19CreateChainIR : IRFn :=
  { protoRootKeyCreateChainIR with
    blocks := [
      bug19_ir_0, protoRootKeyCreateChain_ir_1, protoRootKeyCreateChain_ir_2,
      bug19_ir_3, protoRootKeyCreateChain_ir_4, protoRootKeyCreateChain_ir_5,
      protoRootKeyCreateChain_ir_6, protoRootKeyCreateChain_ir_7,
      protoRootKeyCreateChain_ir_8, protoRootKeyCreateChain_ir_9 ] }

theorem bug19CreateChain_decompiled :
    checkFnDecompiled bug19CreateChainAtom bug19CreateChainMachCFG
      bug19CreateChainHints bug19CreateChainIR = true := by
  decide +kernel

theorem bug19CreateChain_all64 :
    bug19CreateChainHints.allBlockIn64 = true := by
  decide +kernel

/-! ## 3. VDec `AbiCallOk` Contract (Zero `Protocol*Ctx` Dependencies) -/

private theorem pack_err_invalidKeyAgreement (block : BitVec 64 → Nat → SepProp)
    (sret : BitVec 64) (pad4 pad32 tail16 : List (BitVec 8))
    (hsret72 : sret.toNat + 72 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (hpad32 : pad32.length = 32) (htail16 : tail16.length = 16) :
    (ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full pad4 ∗
      ptsToU64 (sret + 8#64) .full 0x800000000000000a#64 ∗
      ptsToU64 (sret + 16#64) .full 0#64 ∗
      ptsTo (sret + 24#64) .full pad32 ∗
      ptsTo (sret + 56#64) .full tail16) ⊢
    CreateChainResultOwn block sret .full (.error .invalidKeyAgreement) := by
  dsimp only [CreateChainResultOwn, SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  refine pure_sepConj_intro_left ⟨hsret72, hpad4, htail16⟩ ?_
  have hval :
      (ptsToU64 (sret + 8#64) .full 0x800000000000000a#64 ∗
        ptsToU64 (sret + 16#64) .full 0#64 ∗
        ptsTo (sret + 24#64) .full pad32) ⊢
      ∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv .invalidKeyAgreement⌝ ∗
        SignalProtocolErrorValOwn block (sret + 8#64) .full rv := by
    refine Entails.trans ?_ (sepExists_intro _ (.copy 10 (leBytes64 0#64 ++ pad32)))
    refine pure_sepConj_intro_left
      (by unfold SpeMatchesModel; exact fun _ h => by cases h) ?_
    unfold SignalProtocolErrorValOwn
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by simp [hpad32]⟩ ?_
    rw [show speTagBaseWord + BitVec.ofNat 64 10 = 0x800000000000000a#64 from rfl,
      ptsTo_append (by simp [hpad32]), AtomSep.Pure.leBytes64_length,
      show (sret + 8#64) + 8#64 = sret + 16#64 by bv_omega,
      show (sret + 16#64) + 8#64 = sret + 24#64 by bv_omega]
    exact Entails.rfl
  sep_rw [hval]; sep_perm

attribute [local irreducible] hmacSha256Bytes hkdfExtractRawBytes hkdfExpand

theorem bug19_root_key_create_chain_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64)
    (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack :
      576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤
        stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug19CreateChainAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
      pl)
    (hnoVen : ∀ off, pl.veneerAt bug19CreateChainAtom.id off = none)
    (hdealloc : ∀ ptr,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr 32
          (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
          m.freeStackNeed))
    (hagree : ∀ dst,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m dst ourPrivPtr theirRkPtr
          dqPriv dqTrk ourPriv theirRk physAvail slotsAvail))
    (hextract : ∀ op dp,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F
          (m.Heap (physAvail - mallocPhysCost 32)
            (slotsAvail - mallocSlotsCost 32))
          op 0#64 dp .full .full none
          (x25519Ref ourPriv.bytes theirRk.bytes).toList))
    (hexpand : ∀ hp ip op,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F
          (m.Heap (physAvail - mallocPhysCost 32)
            (slotsAvail - mallocSlotsCost 32))
          hp ip
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id)
          op .full .full .discarded
          (hkdfExtractRawBytes F none
            (x25519Ref ourPriv.bytes theirRk.bytes).toList)
          whisperRatchetInfo 64)) :
    AbiCallOk onExit (pl.atomAddr bug19CreateChainAtom.id) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (bug19CreateChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let mcs := max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed)
  let baseSpec := rootKeyCreateChainSpec m.Heap m.Block (bug19CreateChainEval F)
    sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
    physAvail slotsAvail physNeed slotsNeed (576 + mcs)
  let roAddr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id
  let roMem : SepProp :=
    ⌜roAddr.toNat + 14 ≤ 2 ^ 64⌝ ∗ ptsTo roAddr .discarded whisperRatchetInfo
  let spec0 : AbiSpec :=
    { stackNeed := 576 + mcs, pre := fun rb => roMem ∗ baseSpec.pre rb,
      post := baseSpec.post }
  refine abiCallOk_conseq_ctx (spec := spec0) hstack
    (fun _ => sepConj_mono_left _ (Entails.trans (intro_ro_atom _ hro)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.pure_sepConj_elim_left fun ⟨_, hhi⟩ => by
          have hs : lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.size = 14 := rfl
          exact pure_sepConj_intro_left (by dsimp only [roAddr]; omega)
            (by rw [show lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.bytes =
              whisperRatchetInfo by decide]; exact Entails.rfl)))))
    (fun _ _ => Entails.rfl) ?_
  let dhBytes := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  have hdh32 : dhBytes.length = 32 := by simp [dhBytes]
  let pa1 := physAvail - mallocPhysCost 32
  let sa1 := slotsAvail - mallocSlotsCost 32
  let prk := hkdfExtractRawBytes F none dhBytes
  let okm := hkdfExpand F prk whisperRatchetInfo 64
  let callees := calleeEnvOfList pl bug19CreateChainMachCFG.symSigs
    [ fun spec => ∃ ptr, spec = abiCallSpec 3 0
        (freeBlockNoRefundSpec m.Heap m.Block ptr 32 pa1 sa1 m.freeStackNeed),
      fun spec => ∃ dst, spec = abiCallSpecSret 2 0
        (privateKeyCalculateAgreementSpec m dst ourPrivPtr theirRkPtr
          dqPriv dqTrk ourPriv theirRk physAvail slotsAvail),
      fun spec => ∃ hp ip op, spec = abiCallSpec 4 1
        (hkdfExpandMultiInfoSpec F (m.Heap pa1 sa1) hp ip roAddr op
          .full .full .discarded prk whisperRatchetInfo 64),
      fun spec => ∃ op dp, spec = abiCallSpec 5 1
        (hkdfExtractSpec F (m.Heap pa1 sa1) op 0#64 dp .full .full none dhBytes),
      fun _ => False ]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug19CreateChainAtom bug19CreateChainMachCFG bug19CreateChainHints
    bug19CreateChainIR callees spec0 3 0 mcs hcode
    bug19CreateChain_decompiled bug19CreateChain_all64 rfl rfl rfl
    (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ ⟨ptr, hs⟩ => ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, mcs]; omega, hdealloc ptr⟩
      | 1 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ ⟨dst, hs⟩ => ⟨_, hs, {}, by dsimp [privateKeyCalculateAgreementSpec, mcs]; omega, hagree dst⟩
      | 2 => by
        cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ ⟨hp, ip, op, hs⟩ => ⟨_, hs, {}, by dsimp [hkdfExpandMultiInfoSpec, mcs]; omega, hexpand hp ip op⟩
      | 3 => by
        cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ ⟨op, dp, hs⟩ => ⟨_, hs, {}, by dsimp [hkdfExtractSpec, mcs]; omega, hextract op dp⟩
      | 4 => by cases h; exact calleeEntryOk_data
      | _ + 5 => by cases h)
    ?_ (hnonnull :=
      VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
        (by dsimp [mcs]; omega))
  refine irFnOkWith_abiSret3 fun ab sret a0 a1 a2 hab => ?_
  rw [show bug19CreateChainIR.allocas = [448] from rfl]
  dsimp only [spec0, baseSpec, roMem, rootKeyCreateChainSpec, VDec.IR.allocasUninit]
  ir_pure_left hroBnd
  ir_pure_left ⟨hx8, hx0, hx1, hx2, hrk32, hrkBnd, hsretAl, hsret72, hpa, hsa⟩
  subst hx8 hx0 hx1 hx2
  have hpa32 : mallocPhysCost 32 ≤ physAvail := Nat.le_trans hphys hpa
  have hsa32 : mallocSlotsCost 32 ≤ slotsAvail := Nat.le_trans hslots hsa
  have hab0 := (hab.1 0 448 rfl).2
  have hab0_m16 : (ab 0).toNat % 16 = 0 := by
    have hm := hab.2 0 64 (by decide); omega
  dsimp only [Arm64.USER_VA_LIMIT] at hab0
  ir_alloca_split (ab 0), [64, 64, 144, 24, 152]
  ir_enter
  ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
      (ab 0 + 272#64) a2 a1 dqPriv dqTrk ourPriv theirRk physAvail slotsAvail))
  · dsimp only [CurveAgreementResultOwn]
    by_cases hdhZ : (dhBytes == List.replicate 32 0#8) = true
    · dsimp only [dhBytes] at hdhZ
      simp only [hdhZ, ↓reduceIte]
      ir_exists pad15; ir_pure_left ⟨_, hp15⟩
      have hsp := split_dh_err_pad15 (ab 0 + 248#64) pad15 hp15
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
      rw [show ab 0 + 272#64 + 8#64 = ab 0 + 280#64 by bv_omega]
      ir_sep_apply hsp
      ir_steps
      ir_branch hne; · exfalso; revert hne; decide
      ir_enter; rw [trunc32_and_ff_of_head3 (pad15.take 7) (by simp [hp15])]
      ir_branch hgt
      swap; · exfalso; revert hgt; decide
      ir_enter
      ir_branch hne2
      swap; · exfalso; revert hne2; decide
      ir_enter
      ir_alloca_reclaim (ab 0), 448
      ir_alloca_split sret, [4, 4, 16, 32, 16]
      ir_enter
      ir_materialize_uninit (sret + 4#64) pad4 hpad4
      ir_materialize_uninit (sret + 24#64) pad32 hpad32
      ir_materialize_uninit (sret + 56#64) tail16 htail16
      ir_steps
      simp only [VDec.Lift.abiCallPostSret]
      dsimp only [baseSpec, rootKeyCreateChainSpec, bug19CreateChainEval]
      rw [hdhZ]; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
      rw [show (8#64 &&& 281474976710655#64 ||| 9223372036854775808#64 |||
          2#64 : BitVec 64) = 0x800000000000000a#64 by decide,
        show (0#64 &&& 255#64 : BitVec 64) = 0#64 by decide]
      sep_rw [pack_err_invalidKeyAgreement m.Block sret pad4 pad32 tail16
        hsret72 hpad4 hpad32 htail16]
      sep_cancel
    · have hdhF : ((x25519Ref ourPriv.bytes theirRk.bytes).toList ==
          List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdhZ
      simp only [hdhF, Bool.false_eq_true, ↓reduceIte, RustBoxSliceOwn]
      ir_pure_left _; ir_exists boxPtr; ir_pure_left ⟨_, _, hboxNe, hbox32⟩
      simp only [show (x25519Ref ourPriv.bytes theirRk.bytes).toList.length = 32
          from hdh32, OfNat.ofNat_ne_zero, ↓reduceIte,
        show ab 0 + 272#64 + 8#64 = ab 0 + 280#64 by bv_omega,
        show ab 0 + 280#64 + 8#64 = ab 0 + 288#64 by bv_omega]
      ir_steps
      ir_branch hne; swap; · exfalso; revert hne; decide
      ir_enter
      ir_alloca_reclaim (ab 0 + 272#64), 176
      ir_steps; ir_undef _saltLen
      ir_sep_apply (show ptsToUninit (ab 0 + 272#64) 176 ⊢
          (ptsToUninit (ab 0 + 272#64) 176 ∗ HkdfSaltMem 0#64 .full none) by
        rw [show HkdfSaltMem 0#64 .full none = emp from rfl, AtomSep.sepConj_emp]
        exact Entails.rfl)
      ir_call (abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa1 sa1)
          (ab 0 + 272#64) 0#64 boxPtr .full .full none dhBytes)) with _hret1
      · dsimp only [HmacSha256Own, HmacSha256At, HkdfSaltMem]
        ir_exists bufPad; ir_pure_left ⟨_, _, hpad63⟩
        have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
          hmacSha256Bytes_length F prk [] bufPad hpad63
        rw [show ab 0 + 272#64 + 32#64 = ab 0 + 304#64 by bv_omega,
          ptsTo_split144_u128 (ab 0 + 304#64) (hmacSha256Bytes F prk [] bufPad) hhmac144]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_steps
        ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 272#64) prk]
        rw [hkdfExtractRawBytes_length]; ir_steps
        have hsym4 : callees.symAddr 4 = roAddr := by
          simp only [callees, roAddr, calleeEnvOfList, bug19CreateChainMachCFG,
            protoRootKeyCreateChainMachCFG, VDec.Lift.symAddrOfSigs,
            List.getElem?_cons_succ, List.getElem?_cons_zero,
            AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl
        simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd, hsym4,
          show BitVec.zeroExtend 64 14#32 =
            BitVec.ofNat 64 whisperRatchetInfo.length from rfl]
        have hhmac_dst : ptsTo (ab 0 + 128#64) .full (hmacSha256Bytes F prk [] bufPad) ⊢
            HmacSha256At F (ab 0 + 128#64) .full prk [] := by
          refine Entails.trans ?_ (sepExists_intro _ bufPad)
          exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, hpad63⟩ Entails.rfl
        have hre144 := (ptsTo_split144_u128 (ab 0 + 128#64) (hmacSha256Bytes F prk [] bufPad) hhmac144).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128] at hre144
        ir_sep_rw [Entails.of_eq hre144]; ir_sep_apply hhmac_dst
        ir_alloca_reclaim (ab 0), 64
        ir_sep_apply (show ptsToU64 (ab 0 + 280#64) .full
            (BitVec.ofNat 64 whisperRatchetInfo.length) ⊢
          ptsToU64 (ab 0 + 272#64 + 8#64) .full
            (BitVec.ofNat 64 whisperRatchetInfo.length) from by
          rw [show ab 0 + 272#64 + 8#64 = ab 0 + 280#64 by bv_omega]; exact Entails.rfl)
        ir_call (abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa1 sa1)
            (ab 0 + 128#64) (ab 0 + 272#64) roAddr (ab 0) .full .full
            .discarded prk whisperRatchetInfo 64)) with _hret2
        · dsimp only [HmacSha256At]
          ir_exists bufPad2; ir_pure_left ⟨_, _, hpad63'⟩
          have hhmac144' : (hmacSha256Bytes F prk [] bufPad2).length = 144 :=
            hmacSha256Bytes_length F prk [] bufPad2 hpad63'
          have hokm64 : okm.length = 64 := hkdfExpand_length_64 F prk whisperRatchetInfo
          have hokm_rk32 : (okm.take 32).length = 32 := by simp [hokm64]
          have hokm_ck32 : ((okm.drop 32).take 32).length = 32 := by simp [hokm64]
          have hokm_split := ptsTo_split_at (ab 0) .full okm 32 (by omega) (by omega)
          rw [show okm.drop 32 = (okm.drop 32).take 32 from (List.take_of_length_le (by simp [hokm64])).symm] at hokm_split
          ir_alloca_reclaim (ab 0 + 272#64), 176
          ir_alloca_split (ab 0 + 272#64), [24, 152]
          ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 128#64)
            (hmacSha256Bytes F prk [] bufPad2)]
          rw [hhmac144', hokm_split]
          ir_steps
          ir_branch hbox0; · exfalso; revert hbox0; decide
          · ir_enter
            ir_sep_rw [AtomSep.ptsTo_uninit_of_full boxPtr dhBytes]
            rw [hdh32]
            ir_call (abiCallSpec 3 0
              (freeBlockNoRefundSpec m.Heap m.Block boxPtr 32 pa1 sa1 m.freeStackNeed))
            · ir_steps
              ir_alloca_reclaim (ab 0), 448
              ir_enter
              simp only [VDec.Lift.abiCallPostSret]
              dsimp only [baseSpec, rootKeyCreateChainSpec, bug19CreateChainEval]
              rw [hdhF]
              simp only [Bool.false_eq_true, ↓reduceIte, CreateChainResultOwn, ChainKeyAt]
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa1))
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa1))
              refine Entails.trans ?_ (sepConj_mono_left _
                (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
              rw [keyToBytes32_bytesToKey32_of_len32 hokm_ck32]
              have hm1 := ptsTo_merge32_pairQ (sret + 4#64) (okm.take 32) hokm_rk32
              have hm2 := ptsTo_merge32_pairQ (sret + 36#64) ((okm.drop 32).take 32) hokm_ck32
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1 hm2
              sep_rw [hm1, hm2]
              have hpack :
                  (ptsToU32 sret .full 0#32 ∗ ptsTo (sret + 4#64) .full (okm.take 32) ∗
                    ptsTo (sret + 36#64) .full ((okm.drop 32).take 32) ∗
                    ptsToU32 (sret + 68#64) .full 0#32) ⊢
                  (⌜sret.toNat + 72 ≤ 2 ^ 64 ∧ (okm.take 32).length = 32⌝ ∗
                    ptsToU32 sret .full 0#32 ∗ ptsTo (sret + 4#64) .full (okm.take 32) ∗
                    (⌜(sret + 36#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
                      ptsTo (sret + 36#64) .full ((okm.drop 32).take 32) ∗
                      ptsToU32 (sret + 36#64 + 32#64) .full 0#32)) := by
                rw [show sret + 36#64 + 32#64 = sret + 68#64 by bv_omega]
                refine pure_sepConj_intro_left ⟨hsret72, hokm_rk32⟩ ?_
                refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
                  (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))
                sep_perm
              sep_rw [hpack]; sep_cancel
            · exact ⟨boxPtr, rfl⟩
        · exact ⟨ab 0 + 128#64, ab 0 + 272#64, ab 0, rfl⟩
        · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by bv_omega,
            by bv_omega, by bv_omega, hroBnd, by decide, by omega⟩
      · exact ⟨ab 0 + 272#64, boxPtr, rfl⟩
      · exact ⟨rfl, rfl, rfl, by simp [hdh32], by bv_omega, by bv_omega,
          by omega, by omega⟩
  · exact ⟨ab 0 + 272#64, rfl⟩
  · exact ⟨rfl, rfl, rfl, by bv_omega, hpa32, hsa32⟩

end BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain
