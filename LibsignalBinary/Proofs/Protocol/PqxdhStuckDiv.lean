/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
import LibsignalBinary.Proofs.Protocol.Pqxdh3
import LibsignalBinary.Proofs.Protocol.Pqxdh4

/-!
# Bob PQXDH Session Initialization `SampleNTT` Divergence (`Protocol.PqxdhStuckDiv`)

Lifts `ratchet::initialize_bob_session` (`P123`) through `<Pqxdh as Handshake>::accept` (`P122`) to
the genuine loop-diverging `SampleNttDivBase.SampleNttStuckPost pl` contract (matching
`Cli.ExtDepsProtocol.initialize_bob_session_stuck`) via `SampleNttDivKyber.kyber1024_decaps_stuck_ok`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac MachineRegs Reaches SepPersistent SepProp StackBelow ptsToUninit regsOwn
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (kyberDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttStuckPost sampleNttStuckPost_absorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber (kyber1024_decaps_stuck_ok)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolPqxdhAcceptCtx ProtocolInitBobSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn KeyPairAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym RecipientParamsOwn pqxdhBobPreDecapsOk
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (pqxdhAcceptAtom)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3 (pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx)
open LibsignalBinary.Proofs.Protocol.Pqxdh4 (initialize_bob_session_stuck_gen)

/-- Closed end-to-end `SampleNttDivBase.SampleNttStuckPost` divergence contract from focused
`ProtocolPqxdhAcceptCtx` and `ProtocolInitBobSessionCtx`. -/
theorem initialize_bob_session_stuck_div_of_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplK : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hkyber : ctx ⊢ Kyber1024LoadedCtx pl)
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
  initialize_bob_session_stuck_gen m hpl (SampleNttStuckPost pl)
    (fun Frame pc' => sampleNttStuckPost_absorb pl pc' Frame) hbob
    pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
    callPhys callSlots callStack hpn hsln hsn rb
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail cap
    (fun rbAcc sretAccPtr capAcc hspAcc hcapAcc hx8Acc hx0Acc halAcc h104Acc hpreAcc hdivAcc
        hpaAcc hsaAcc => by
      rw [show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51]
      exact pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx F kyberDecaps m rbAcc sretAccPtr paramsPtr
        ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp
        selfSess physAvail slotsAvail capAcc hpl hplCanon hextCrypto hextSupp hacc hcore hdrop
        hcanonCtx hro hrt hm hcanon
        (fun rbDec ctRest Frame hspD hkLen hctLen hdivD => by
          have hstk36 : StackBelow rbDec.sp (pqxdhAcceptSubStack m) ⊢ StackBelow rbDec.sp 36096 :=
            AtomSep.stackBelow_shrink (by unfold pqxdhAcceptSubStack; omega)
          rw [show pl.symAddr kyber1024DecapsulateSym = pl.symAddr kyberDecapsSym from rfl]
          refine Reaches.mono_pre ?_
            (kyber1024_decaps_stuck_ok (dqDk := .full) (dqCt := .full) (Frame := Frame)
              hplK hkeccak hkyber hspD (Nat.le_refl 36096) hkLen hctLen hdivD)
          sep_rw [hstk36]; sep_perm)
        hspAcc hcapAcc hx8Acc hx0Acc halAcc h104Acc hpreAcc hdivAcc hpaAcc hsaAcc)
    hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

end LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv
