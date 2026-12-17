/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness -- proof-setup: allow-public-import
import BugInjection.Proofs.Computational.SynPqxdh.InitBobKit
import GeneratedLean.ProtocolAtoms

/-!
# Mutated-Accept `initialize_bob_session` Bridge for `Natural/Bug05` (`PrekeyReject.Bug05InitBob`)

Image-free VDec verification of byte-identical `libsignal_protocol::ratchet::initialize_bob_session`
(`Common.InitBobKit`) parameterized by `Natural/Bug05`'s mutated `Pqxdh::accept` contract
(`bug05PqxdhAcceptSpec`) under `bug05BobPre` (`ctBs.length = 1570`, `ourOpkKp = none`, valid
1,569-byte prefix).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug05InitBob

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolInitBobSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym RecipientParamsOwn pqxdhAcceptEval pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (PqxdhAcceptResultOwn)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec
)
open LibsignalBinary.Generated.Protocol (cst16_off470Atom)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness (
  bug05BobPreDecapsOk bug05BobPre
)
open BugInjection.Proofs.Computational.SynPqxdh.InitBobKit (
  initialize_bob_session_gen_ok initBobCtx_code initBobCtx_ro470 initBobCtx_ro490
  cst16_off470_eq_v1
)

/-! ## 1. Mutated `<Pqxdh as Handshake>::accept` Specification -/

/-- Happy-path `AbiSpec` for `Natural/Bug05`'s mutated `<Pqxdh as Handshake>::accept`:
reads the 1,570-byte `ctBs` box slice under `bug05BobPre` and decapsulates `ctBs.take 1569`. -/
@[expose] def bug05PqxdhAcceptSpec (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      (bug05BobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      bug05BobPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn block sretPtr .full
        (pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec
          (ctBs.take 1569) ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

#derive_abi_frames bug05PqxdhAcceptSpec

/-! ## 2. Happy-Path `initialize_bob_session` Contract for `Natural/Bug05` -/

/-- Terminating `AbiCallOk` contract for `libsignal_protocol::ratchet::initialize_bob_session`
wired against `Natural/Bug05`'s mutated `Pqxdh::accept` under `bug05BobPre`. -/
theorem bug05_initialize_bob_session_of_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (bug05PqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr
          dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block bug05BobPreDecapsOk
        (fun oIk oSk oSpk tIk tEk kPub kSec ct oOpk sS rKp =>
          pqxdhBobEval F kyberDecaps spqrInitB2A oIk oSk oSpk tIk tEk kPub kSec
            (ct.take 1569) oOpk sS rKp)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed bug05BobPre) :=
  initialize_bob_session_gen_ok bug05BobPreDecapsOk
    (fun oSk oSpk tIk tEk kSec ct oOpk =>
      pqxdhAcceptEval F kyberDecaps oSk oSpk tIk tEk kSec (ct.take 1569) oOpk)
    spqrInitB2A cst16_off470Atom.bytes 1#32 m
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail physNeed slotsNeed stackNeed
    acceptPhysNeed acceptSlotsNeed acceptStackNeed
    hpl rt hcore hsess hdrop
    (initBobCtx_code hbob) (initBobCtx_ro470 hbob) (initBobCtx_ro490 hbob)
    cst16_off470_eq_v1 hrt hm
    (fun pPtr aPtr srPtr dqP' dqK' unauth aKey pa sa =>
      hspqr.spqr_initial_state_b2a_ok pPtr aPtr srPtr dqP' dqK' unauth aKey pa sa)
    bug05BobPre haccept_ok hpn hsln hsn

end BugInjection.Proofs.Computational.PrekeyReject.Bug05InitBob
