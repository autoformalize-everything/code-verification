/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug09.PqxdhAccept
public import BugInjection.Proofs.Computational.SynPqxdh.InitBobKit -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# Parameterized `ratchet::initialize_bob_session` Wrapper for `Synthetic/Bug09` (`Bug09.InitBob`)

Thin specialization of `Common.InitBobKit.initialize_bob_session_gen_ok` for clean
`libsignal_protocol::ratchet::initialize_bob_session` parameterized by an arbitrary
`preDecapsOk` / `acceptEval` hook (instantiated in `Bug09` with `bug09BobPreDecapsOk` and
`bug09AcceptEval`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug09.InitBob

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolInitBobSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptSym initializeBobSessionSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec
)
open LibsignalBinary.Generated.Protocol (cst16_off470Atom)
open BugInjection.Proofs.Computational.Bug09.PqxdhAccept (pqxdhAcceptSpecWith)
open BugInjection.Proofs.Computational.SynPqxdh.InitBobKit (
  abiCallOk_pqxdhAccept_noPre_to_gen initialize_bob_session_gen_ok
  initBobCtx_code initBobCtx_ro470 initBobCtx_ro490 cst16_off470_eq_v1
)

/-- Pure `ratchet::initialize_bob_session` evaluator parameterized by `acceptEval`. -/
abbrev pqxdhBobEvalWith :=
  BugInjection.Proofs.Computational.SynPqxdh.InitBobKit.pqxdhBobEvalWith

/-- Parameterized terminating `AbiCallOk` contract for clean `ratchet::initialize_bob_session`
given an arbitrary `<Pqxdh as Handshake>::accept` contract (`preDecapsOk`, `acceptEval`). -/
theorem initialize_bob_session_with_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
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
        (pqxdhAcceptSpecWith preDecapsOk acceptEval m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr
          dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop := fun _ _ _ _ _ _ _ => True) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block preDecapsOk
        (pqxdhBobEvalWith spqrInitB2A acceptEval)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed bobPre) :=
  initialize_bob_session_gen_ok preDecapsOk acceptEval spqrInitB2A
    cst16_off470Atom.bytes 1#32 m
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
    bobPre (fun sretAccPtr => abiCallOk_pqxdhAccept_noPre_to_gen bobPre (haccept_ok sretAccPtr))
    hpn hsln hsn

end BugInjection.Proofs.Computational.Bug09.InitBob
