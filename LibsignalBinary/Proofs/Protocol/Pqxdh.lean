/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Protocol.Pqxdh1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4 -- proof-setup: allow-public-import

/-!
# PQXDH & Bob Session Initialization Barrel (`LibsignalBinary.Proofs.Protocol.Pqxdh`)

Re-exports the public PQXDH layouts, pure evaluators, model-refinement bridges, and machine
verification contracts across `Pqxdh1`..`Pqxdh4`, plus closed end-to-end
`initialize_bob_session` corollaries discharging `Pqxdh::accept` (`P122`, `P123`, `P124`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk Reaches MachineRegs StackBelow regsOwn ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolMergedRoCtx ProtocolSessionCoreCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolPqxdhAcceptCtx ProtocolInitBobSessionCtx
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_initBobSession
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn KeyPairAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)

export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  handshakeKeysDeriveSym pqxdhAcceptSym initializeBobSessionSym
  publicKeyIsCanonicalSym sessionStateWithSenderChainSym
)
export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt HandshakeKeysAt RecipientParamsOwn SessionStructureResultOwn pqxdhInfoBytes
)
export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhAcceptEval pqxdhBobEval pqxdhDeriveKeys_eq_modelPrims
)
export LibsignalBinary.Proofs.Protocol.Pqxdh1 (
  publicKeyIsCanonicalPure_eq_modelPrims pqxdhBob_sound_acceptInput
)
export LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  handshakeKeysDeriveAtom pqxdhAcceptAtom initializeBobSessionAtom
  handshakeKeysDeriveSpec PqxdhAcceptResultOwn
)
export LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptSpec handshake_keys_derive_atom_ok handshake_keys_derive_sym_ok
)
export LibsignalBinary.Proofs.Protocol.Pqxdh3 (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
  pqxdh_accept_atom_ok pqxdh_accept_sym_ok
)
export LibsignalBinary.Proofs.Protocol.Pqxdh3 (
  pqxdh_accept_atom_stuck pqxdh_accept_sym_stuck
)
export LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec
)
export LibsignalBinary.Proofs.Protocol.Pqxdh4 (
  initialize_bob_session_ok initialize_bob_session_sym_ok initialize_bob_session_stuck
)

/-- Closed end-to-end terminating `AbiCallOk` contract for `ratchet::initialize_bob_session`
(`P123`) from focused `ProtocolPqxdhAcceptCtx` and `ProtocolInitBobSessionCtx`. -/
theorem initialize_bob_session_pqxdh_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (rt : RuntimeSatisfiesModule pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hpn : pqxdhAcceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : pqxdhAcceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn :
      768 + Nat.max (4944 + pqxdhAcceptSubStack m) (initBobPostAcceptSubStack m) ≤ stackNeed := by
      omega)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop := fun _ _ _ _ _ _ _ => True) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
        (pqxdhBobEval F kyberDecaps spqrInitB2A)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed bobPre) :=
  Pqxdh4.initialize_bob_session_sym_of_ctx_ok F kyberDecaps spqrInitB2A m
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail physNeed slotsNeed stackNeed
    pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
    hpl rt hcore hsess hbob hdrop hrt hm hspqr
    (fun sretAccPtr =>
      Pqxdh3.pqxdh_accept_sym_of_ctx_ok F kyberDecaps m sretAccPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        hpl hplCanon hextCrypto hextSupp hacc hcore hcrypto hdrop hcanonCtx hro hrt hm hmemset hcanon)
    hpn hsln hsn bobPre

/-- Closed end-to-end terminating `AbiCallOk` contract for `ratchet::initialize_bob_session`
(`P123`) with `<Pqxdh as Handshake>::accept` (`P122`) discharged directly via
`Pqxdh3.pqxdh_accept_sym_ok`. -/
abbrev initialize_bob_session_pqxdh_sym_ok :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] {Rep} F kyberDecaps spqrInitB2A m
      sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp
      physAvail slotsAvail physNeed slotsNeed stackNeed
      hpl hplCanon rt hextCrypto hextSupp hcore hcrypto hsess
      (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) =>
    @initialize_bob_session_pqxdh_sym_of_ctx_ok onExit pl ctx _ Rep F kyberDecaps spqrInitB2A m
      sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp
      physAvail slotsAvail physNeed slotsNeed stackNeed
      hpl hplCanon rt hextCrypto hextSupp hcore hcrypto hsess
      (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)
      (Entails.trans hrat protocolRatchetPqxdhCtx_to_initBobSession)

/-- Closed end-to-end `SampleNttStuckPost` divergence contract for `ratchet::initialize_bob_session`
(`P123`) with `<Pqxdh as Handshake>::accept` (`P122`) discharged directly via
`Pqxdh3.pqxdh_accept_sym_stuck`. -/
theorem initialize_bob_session_pqxdh_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (callPhys callSlots callStack : Nat)
    (hpn : pqxdhAcceptPhysNeed ≤ callPhys := by omega)
    (hsln : pqxdhAcceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + (4944 + pqxdhAcceptSubStack m) ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) :=
  initialize_bob_session_stuck m hpl hrat
    pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
    callPhys callSlots callStack hpn hsln hsn rb
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail cap
    (fun rbAcc sretAccPtr capAcc hspAcc hcapAcc hx8Acc hx0Acc halAcc h104Acc hpreAcc hdivAcc hpaAcc hsaAcc =>
      pqxdh_accept_sym_stuck F kyberDecaps m rbAcc sretAccPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail capAcc hpl hplCanon hextCrypto hextSupp hrat hcore hdrop hcanonCtx hro hrt hm
        hcanon hspAcc hcapAcc hx8Acc hx0Acc halAcc h104Acc hpreAcc hdivAcc hpaAcc hsaAcc)
    hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

end LibsignalBinary.Proofs.Protocol.Pqxdh
