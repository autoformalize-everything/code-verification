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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4h5 -- proof-setup: allow-public-import

/-!
# Pooled `P035` (`SignalMessage::try_from`) Top-Level Symbol Contracts (`Protocol.PoolAlloc4h`)

Re-exports `SM_POOL_PHYS`, `SM_POOL_SLOTS`, `signalMessageTryFromFullCapSpec`, and
`signalMessageTryFromCapSpec`, and proves `signal_message_try_from_full_cap_pool_sym_ok`,
`signal_message_try_from_full_pool_sym_ok`, `signal_message_try_from_cap_pool_sym_ok`, and
`signal_message_try_from_pool_sym_ok` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4h

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_mono
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement mkMallocngIfaceGib2)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx
  ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (smTryFromStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (smTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 (
  signalMessageTryFromFullSpec signalMessageTryFromSpec signalMessageTryFromSym
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 (SM_POOL_PHYS SM_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h5 (
  signalMessageTryFromCapSpec signalMessageTryFromCapSpec_frameX16
  signalMessageTryFromCapSpec_frameX30 signalMessageTryFromFullCapSpec
  signalMessageTryFromFullCapSpec_frameX16 signalMessageTryFromFullCapSpec_frameX30
  signal_message_try_from_full_cap_pool_atom_ok
)

export LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 (SM_POOL_PHYS SM_POOL_SLOTS)
export LibsignalBinary.Proofs.Protocol.PoolAlloc4h5 (
  signalMessageTryFromFullCapSpec signalMessageTryFromFullCapSpec_frameX16
  signalMessageTryFromFullCapSpec_frameX30
  signalMessageTryFromCapSpec signalMessageTryFromCapSpec_frameX16
)
export LibsignalBinary.Proofs.Protocol.PoolAlloc4h5 (
  signalMessageTryFromCapSpec_frameX30 signal_message_try_from_full_cap_pool_atom_ok
)

set_option hygiene false in
local macro "gib2Raw" : term =>
  `(mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)

set_option hygiene false in
local macro "sm_pool_thm" name:ident extra:bracketedBinder* " : " spec:ident " := " body:term : command =>
  `(theorem $name {onExit : ProcessOutcome → Prop}
      {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
      (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
      (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
      (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
      (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) $extra*
      (hpn : SM_POOL_PHYS ≤ physNeed) (hsn : SM_POOL_SLOTS ≤ slotsNeed)
      (hst : smTryFromStackNeed gib2Raw ≤ stackNeed) (hpl : ProtocolPlacementCore pl)
      (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
      (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
      (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
      (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ (gib2Raw).Ctx)
      (hwire : ProtocolExtWire onExit pl ctx gib2Raw)
      (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
      (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
      (hshrink : RdlReallocShrinkOk ctx gib2Raw)
      (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
      (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide)
      (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
      (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
      let m := gib2Raw
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        ($spec m.Heap m.Block sretPtr slicePtr dqSlice bs
          physAvail slotsAvail physNeed slotsNeed stackNeed) := $body)

sm_pool_thm signal_message_try_from_full_cap_pool_sym_ok : signalMessageTryFromFullCapSpec := by
  intro m
  rw [show pl.symAddr signalMessageTryFromSym = pl.atomAddr smTryFromAtom.id from hpl.sym_53]
  exact signal_message_try_from_full_cap_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm hwire hwireMod hwireCtx
    hslowCode hshrink hslowSym hslowVen hlog_align hlog_bnd

sm_pool_thm signal_message_try_from_full_pool_sym_ok (hbs : bs.length ≤ FILE_CAP) :
    signalMessageTryFromFullSpec := by
  intro m
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromFullCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physNeed slotsNeed stackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (signal_message_try_from_full_cap_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
      hpn hsn hst hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm hwire hwireMod hwireCtx
      hslowCode hshrink hslowSym hslowVen hlog_align hlog_bnd)
  dsimp only [signalMessageTryFromFullSpec, signalMessageTryFromFullCapSpec]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, _, h5, h6, h7, hp, hs⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, hbs, h5, h6, h7, hp, hs⟩ Entails.rfl

sm_pool_thm signal_message_try_from_cap_pool_sym_ok
    (hno_addr : ∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none) :
    signalMessageTryFromCapSpec := by
  intro m
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromFullCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physNeed slotsNeed stackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (signal_message_try_from_full_cap_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
      hpn hsn hst hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm hwire hwireMod hwireCtx
      hslowCode hshrink hslowSym hslowVen hlog_align hlog_bnd)
  dsimp only [signalMessageTryFromFullCapSpec, signalMessageTryFromCapSpec]
  refine sepExists_mono fun pa => sepExists_mono fun sa => ?_
  cases htry : SignalMessage.tryFrom protoSignalCodec bs with
  | error _ => exact Entails.rfl
  | ok sm => dsimp only; rw [hno_addr sm htry]; exact Entails.rfl

sm_pool_thm signal_message_try_from_pool_sym_ok (hbs : bs.length ≤ FILE_CAP)
    (hno_addr : ∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none) :
    signalMessageTryFromSpec := by
  intro m
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physNeed slotsNeed stackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (signal_message_try_from_cap_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
      hno_addr hpn hsn hst hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm hwire hwireMod
      hwireCtx hslowCode hshrink hslowSym hslowVen hlog_align hlog_bnd)
  dsimp only [signalMessageTryFromSpec, signalMessageTryFromCapSpec]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, _, h5, h6, h7, hp, hs⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, hbs, h5, h6, h7, hp, hs⟩ Entails.rfl

end LibsignalBinary.Proofs.Protocol.PoolAlloc4h
