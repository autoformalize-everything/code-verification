/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug05InitBob -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.Pqxdh2
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit
import BugInjection.Proofs.Computational.SynOpk.MdpCommon

/-!
# Straight-Line Mutant `<Pqxdh as Handshake>::accept` Proof for `Natural/Bug05`

Verifies `Natural/Bug05`'s mutated `<Pqxdh as Handshake>::accept` atom
(`bug05PqxdhAcceptAtom`) on the straight-line `bug05BobPre` happy path via
`PrekeyReject.Bug05Atoms`, then wires it into `Bug05InitBob`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug05Pqxdh

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 AtomSep
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memsetUninitSpec)
open VerifiedLibraries.RustStd (rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.SignalSession (realCrypto)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolPqxdhCanonPlacement
  ProtocolPqxdhCanonCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
  publicKeyIsCanonicalSpec_frameX16 publicKeyIsCanonicalSpec_frameX30
  kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30
  hkdfExpandMultiInfoAtom ProtocolExtSupplement)
open LibsignalBinary.Proofs.Protocol.CoreCurve (privateKeyCalculateAgreementSpec_frameX16
  privateKeyCalculateAgreementSpec_frameX30 private_key_calculate_agreement_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractAtom)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (publicKeyIsCanonicalSym pqxdhAcceptSym initializeBobSessionSym
  OptKeyPairAt RecipientParamsOwn pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhAcceptEval)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (PqxdhAcceptResultOwn dealloc_no_refund_ok
  leBytes128_pair_of_len32 simdCsEq_trans_csp reaches_split_uninit)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (initBobPostAcceptSubStack initializeBobSessionSpec)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (SimdCsEq simdCsEq_refl simdCsEq_v8_15
  reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.HandshakeBase (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded cliStartupPlacement_of_full
  cli_memset_uninit_of_nonProtocol nonProtocol_to_cryptoFull nonProtocol_to_protocolExtRo
  nonProtocol_to_runtime nonProtocol_to_wire)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs cli_decode_varint_slow_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cli_spqr_initial_state_b2a_bounded_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (cliProtocolExtCrypto_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliSpqrInitB2A)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl_atomAddr_self)
open BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (reaches_with_sub exit_sub liftSubSymOk)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness (bug05BobPreDecapsOk bug05BobEval bug05BobPre)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05InitBob (bug05PqxdhAcceptSpec
  bug05_initialize_bob_session_of_ctx_ok)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  publicKeyIsCanonicalSpec_frameX16 publicKeyIsCanonicalSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30

/-! ## 1. Internal Context Bundles & Pure Eval Lemma -/

private structure B05Env (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (F : ShaCompress) (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) where
  hpl : ProtocolPlacementCore pl
  hrtMod : RuntimeSatisfiesModule pl
  hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps
  hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps
  hcode : ctx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom pl
  hcore : ctx ⊢ ProtocolCoreCtx pl
  hcrypto : ctx ⊢ ProtocolCryptoCtx pl
  hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl
  hro : ctx ⊢ ProtocolMergedRoCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  haddr_extract : pl.atomAddr bug05HkdfExtractId = pl.atomAddr hkdfExtractAtom.id
  haddr_expand : pl.atomAddr bug05HkdfExpandId = pl.atomAddr hkdfExpandMultiInfoAtom.id
  haddr_info : pl.atomAddr bug05PqxdhInfoId =
    pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id

private structure B05In where
  rb0 : MachineRegs
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
  ctPtr : BitVec 64
  dqP : Dfrac
  dqCt : Dfrac
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  ourSpkKp : KeyPair
  theirIk : IdentityKey
  theirEk : PublicKey
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  tail64 : List (BitVec 8)
  pad6 : List (BitVec 8)
  c0 : BitVec 8
  cLast : BitVec 8
  cMid : List (BitVec 8)
  selfSess : Bool
  hsp0_lo : 4944 ≤ rb0.sp.toNat
  hsp0_al : rb0.sp.toNat % 16 = 0
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hp304 : paramsPtr.toNat + 304 ≤ 2 ^ 64
  hcmid : cMid.length = 1567
  hctBufBnd : ctPtr.toNat + 1570 ≤ 2 ^ 64
  hterm : Kyber1024DecapsTerminates kpkSec

private abbrev B05CtBytes (I : B05In) : SepProp :=
  ptsToU8 I.ctPtr I.dqCt 8#8 ∗ ptsToU8 (I.ctPtr + 1#64) I.dqCt I.c0 ∗
  ptsTo (I.ctPtr + 2#64) I.dqCt I.cMid ∗ ptsTo (I.ctPtr + 1569#64) I.dqCt [I.cLast]

private abbrev B05RestParams (block : BitVec 64 → Nat → SepProp) (I : B05In) : SepProp :=
  PqParamsKeysAt I.paramsPtr I.dqP I.ourIk I.ourIdSk I.ourSpkKp I.theirIk I.theirEk ∗
  ptsToU8 (I.paramsPtr + 0xe8#64) I.dqP 0#8 ∗
  ptsTo ((I.paramsPtr + 0xe8#64) + 1#64) I.dqP I.tail64 ∗
  PqParamsTailAt I.paramsPtr I.ctBoxPtr I.dqP I.selfSess I.pad6 ∗
  ptsToU64 I.ctBoxPtr I.dqCt I.ctPtr ∗ ptsToU64 (I.ctBoxPtr + 8#64) I.dqCt 1570#64 ∗
  (if I.dqCt = .full then block I.ctPtr 1570 else emp)

private abbrev B05AllParams (block : BitVec 64 → Nat → SepProp) (I : B05In) : SepProp :=
  B05RestParams block I ∗
  KemKeyPairOwn block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗ B05CtBytes I

private abbrev B05Sec160 (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (I : B05In) : List (BitVec 8) :=
  (List.replicate 32 0xff#8 ++
    (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList ++
    (x25519Ref I.ourIdSk.bytes I.theirEk.bytes).toList ++
    (x25519Ref I.ourSpkKp.privateKey.bytes I.theirEk.bytes).toList) ++
    kyberDecaps I.kpkSec (I.c0 :: I.cMid)

private abbrev B05StageRegs (I : B05In) (r : MachineRegs) (x21v : BitVec 64) : Prop :=
  r.sp = I.rb0.sp - 4944#64 ∧ r.x29 = I.rb0.sp - 80#64 ∧ r.x19 = I.sretPtr ∧
  r.x20 = I.paramsPtr ∧ r.x21 = x21v ∧ HighCsEq I.rb0 r

private theorem B05In.sp_al (I : B05In) : (I.rb0.sp - 4944#64).toNat % 16 = 0 := by
  have := I.rb0.sp.isLt; have := I.hsp0_lo; have := I.hsp0_al; bv_omega

private theorem B05In.sp_bnd (I : B05In) : (I.rb0.sp - 4944#64).toNat + 4944 ≤ 2 ^ 64 := by
  have := I.rb0.sp.isLt; have := I.hsp0_lo; bv_omega

private theorem pqxdhAcceptEval_post_none (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctRest : List (BitVec 8)) (hct1568 : ctRest.length = 1568)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk
      (8#8 :: ctRest) none = true) :
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec
      (8#8 :: ctRest) none =
    .ok (pqxdhDeriveKeys F
      (List.replicate 32 0xff#8 ++
        (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
        (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
        (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++
        kyberDecaps kpkSec ctRest)) := by
  simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at hpreOk
  obtain ⟨⟨⟨⟨⟨⟨hcOk, hd1Ne⟩, hd2Ne⟩, hd3Ne⟩, _⟩, _⟩, _⟩ := hpreOk
  unfold pqxdhAcceptEval; dsimp only; rw [hcOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    beq_false_of_ne hd1Ne, beq_false_of_ne hd2Ne, beq_false_of_ne hd3Ne,
    bne_self_eq_false, List.length_cons, hct1568, List.append_nil, List.append_assoc]

/-! ## 2. Stage 2 (`+0x039c`): `memcpy` -> `decapsulate` -> Shared Extract/Expand/`sret` -> `ret` -/

private theorem b05_extract_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom
      (pqxdhExtractExpandAtom bug05HkdfExtractId bug05HkdfExpandId bug05PqxdhInfoId)
      0x0458 = true := by rfl_kernel

private theorem b05_accept_stage2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (E : B05Env onExit pl ctx F Rep kyberDecaps m) (I : B05In)
    (r2 : MachineRegs) (secBuf : BitVec 64) (sec128 : List (BitVec 8))
    (pa2 sa2 rem : Nat) (Frame : SepProp)
    (hrem : pqxdhAcceptSubStack m ≤ rem) (hsecNe : secBuf ≠ 0#64)
    (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64) (hsec128 : sec128.length = 128)
    (hpa2 : mallocPhysCost 32 ≤ pa2) (hsa2 : mallocSlotsCost 32 ≤ sa2)
    (hregs : B05StageRegs I r2 I.ctPtr) :
    let sp := I.rb0.sp - 4944#64
    let ss := kyberDecaps I.kpkSec (I.c0 :: I.cMid)
    Reaches onExit (pl.atomAddr bug05PqxdhAcceptAtom.id + 0x039c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow sp rem ∗ PqVecHdr sp secBuf 128#64 ∗
        ptsToUninit (sp + 0x20#64) 3168 ∗ ptsToUninit (sp + 0xc80#64) 1568 ∗
        ptsToUninit (sp + 0x12a0#64) 96 ∗ PqSaved80Pairs sp I.rb0 ∗
        ptsToUninit I.sretPtr 104 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
        KemKeyPairOwn m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
        B05CtBytes I ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜AtomSep.CalleeSavedPreserved I.rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow I.rb0.sp (4944 + rem) ∗
        PqxdhAcceptResultOwn m.Block I.sretPtr .full (.ok (pqxdhDeriveKeys F (sec128 ++ ss))) ∗
        KemKeyPairOwn m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
        B05CtBytes I ∗ m.Heap (pa2 - mallocPhysCost 32) (sa2 - mallocSlotsCost 32) ∗ Frame) := by
  intro sp ss
  obtain ⟨hr2_sp, hr2_x29, hr2_x19, hr2_x20, hr2_x21, hr2_x25, hr2_x26, hr2_x27, hsimd⟩ := hregs
  have hsp_lt := I.rb0.sp.isLt
  have hsp_al : sp.toNat % 16 = 0 := I.sp_al
  have hsp_bnd : sp.toNat + 4944 ≤ 2 ^ 64 := I.sp_bnd
  have hr2_sp_al : r2.sp.toNat % 16 = 0 := by rw [hr2_sp]; exact hsp_al
  have hcmid := I.hcmid; have hctBnd := I.hctBufBnd; have hterm := I.hterm
  dsimp only [PqVecHdr, B05CtBytes]
  sym_open_inv [KemKeyPairOwn] as ⟨hkemBnd, hek1568, hdk3168⟩
  rw [show (I.paramsPtr + 0xc0#64) + 16#64 = I.paramsPtr + 0xd0#64 by bv_omega]
  refine Reaches.mono_pre
    (by sep_rw [unpack_rustBoxSlice_nz (block := m.Block) (I.paramsPtr + 0xd0#64) I.dqP I.kpkSec
          hdk3168 (by decide)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkPtr, hkpkHdrBnd, hkpkLt63, hkpkNe, hkpkBufBnd⟩
  obtain ⟨k0, kTail, hk_eq, hkTail3167⟩ := split_kpk3168 hdk3168
  have hk_split : ptsTo kpkPtr I.dqP I.kpkSec =
      (ptsToU8 kpkPtr I.dqP k0 ∗ ptsTo (kpkPtr + 1#64) I.dqP kTail) :=
    hk_eq ▸ split_bytes_hd kpkPtr I.dqP k0 kTail (by omega)
  rw [hk_split]
  refine reaches_split_uninit (sp + 0x20#64) 1 3167 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 1 1567 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x12a0#64) 32 64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win039cAtom 0x039c 0 E.hcode E.hpl.no_veneers
    b05Win039c_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win039cAtom.id 0x24
  have _ := hven b05Win039cAtom.id 0x40
  have _ := hven b05Win039cAtom.id 0x50
  have _ := hven b05Win039cAtom.id 0x54
  have _ := hven b05Win039cAtom.id 0x60
  have _ := hven b05Win039cAtom.id 0xa4
  have _ := hven b05Win039cAtom.id 0xd4
  have hmc_kpk := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c (E.hmemcpy I.dqP kTail)
  have hmc_ct := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c (E.hmemcpy I.dqCt I.cMid)
  have hdec := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
    (E.hextSupp.kyber_decaps_term_ok (sp + 0x20#64) (sp + 0xc80#64) (sp + 0x12a0#64)
      .full .full I.kpkSec (I.c0 :: I.cMid))
  have hshim := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) E.hpl.runtime E.hrt)
  have halloc := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
    (rust_alloc_in_runtime_ctx m pa2 sa2 E.hpl.runtime E.hrt E.hm)
  have hdealloc := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
      (dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm)
  rw [pq_regs_eq r2
    { r2 with sp := sp, x19 := I.sretPtr, x20 := I.paramsPtr, x21 := I.ctPtr,
              x25 := I.rb0.x25, x26 := I.rb0.x26, x27 := I.rb0.x27, x29 := I.rb0.sp - 80#64 }
    (h19 := hr2_x19) (h20 := hr2_x20) (h21 := hr2_x21)
    (h25 := hr2_x25) (h26 := hr2_x26) (h27 := hr2_x27) (h29 := hr2_x29) (hsp := hr2_sp)]
  sym_steps
  rw [orr_one_of_align16 (sp + 0x20#64) (by bv_omega),
      show (sp + 0x20#64) + 1#64 = sp + 33#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 3167#64) = 3167#64 from rfl]
  sym_call hmc_kpk
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  sym_steps
  rw [orr_one_of_align16 (sp + 0xc80#64) (by bv_omega),
      show (sp + 0xc80#64) + 1#64 = sp + 0xc81#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1567#64) = 1567#64 from rfl]
  sym_call hmc_ct
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 k0) = k0 by bv_omega,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 I.c0) = I.c0 by bv_omega]
  refine Reaches.mono_pre
    (by have hk := pq_join_byte_hd sp 0x20#64 k0 kTail (by omega)
        have hc := pq_join_byte_hd sp 0xc80#64 I.c0 I.cMid (by omega)
        rw [← hk_eq] at hk; dsimp only [ptsToU8] at hk hc
        simp only [BitVec.reduceAdd] at hk hc; sep_rw [hk, hc]; exact Entails.rfl) ?_
  sym_steps
  rw [show (I.rb0.sp - 80#64) - 0x60#64 = sp + 0x12a0#64 by dsimp only [sp]; bv_omega]
  have hsub_dec : 65536 ≤ rem := by dsimp only [pqxdhAcceptSubStack] at hrem; omega
  sym_call hdec
  have hs3 := simdCsEq_trans_csp hs2 ‹_›
  sym_call hshim
  have hs4 := simdCsEq_trans_csp hs3 ‹_›
  sym_steps
  have hsub_alloc : m.mallocStackNeed ≤ rem := by dsimp only [pqxdhAcceptSubStack] at hrem; omega
  sym_call halloc
  have hs5 := simdCsEq_trans_csp hs4 ‹_›
  sym_bind_regs rSs
  sym_open_inv as ⟨hssNe, _, _, hssBnd⟩
  have hss32 : ss.length = 32 := E.hextCrypto.decaps_len I.kpkSec (I.c0 :: I.cMid) hdk3168 (by simp [hcmid])
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl] at hssBnd ⊢
  rw [split_bytes32_qpair (sp + 0x12a0#64) ss hss32,
      show (sp + 0x12a0#64) + 16#64 = sp + 0x12b0#64 by bv_omega]
  refine reaches_split_uninit (secBuf + 128#64) 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hssNull; · exact False.elim (hssNe (by simpa using hssNull))
  sym_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo rSs.x0 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  have hsub_free : m.freeStackNeed ≤ rem := by dsimp only [pqxdhAcceptSubStack] at hrem; omega
  set pa' := pa2 - mallocPhysCost 32; set sa' := sa2 - mallocSlotsCost 32
  sym_call (hdealloc rSs.x0 32 pa' sa')
  have hs6 := simdCsEq_trans_csp hs5 ‹_›
  refine reaches_forget_ptsTo (sp + 0x20#64) 3168 (by sep_frame; exact Entails.rfl) hdk3168 ?_
  refine reaches_split_uninit (sp + 0x20#64) 176 2992 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0xc80#64) 1568 (by sep_frame; exact Entails.rfl) (by simp [hcmid]) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 144 1424 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (pq_forget_ss32_merge96 (sp + 0x12a0#64) (word128OfBytesLE ss 0) (word128OfBytesLE ss 16))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (by sep_rw [pq_append_qpair32 secBuf sec128 ss 128 hsec128 hss32 (by decide)]; exact Entails.rfl) ?_
  sym_steps 5
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x0458#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  have hrepack_kpkSec := pack_rustBoxSlice_nz (block := m.Block)
    (hdrPtr := I.paramsPtr + 0xd0#64) (bufPtr := kpkPtr) I.dqP hdk3168 (by decide)
    hkpkHdrBnd hkpkLt63 hkpkNe hkpkBufBnd
  have hrepack_kem := pack_kemKeyPair (block := m.Block) (ptr := I.paramsPtr + 0xc0#64) I.dqP
    hkemBnd hek1568 hdk3168
  rw [show (I.paramsPtr + 0xc0#64) + 16#64 = I.paramsPtr + 0xd0#64 by bv_omega] at hrepack_kem
  refine Reaches.mono_pre (by sep_rw [← hk_split, hrepack_kpkSec, hrepack_kem]; sep_perm) ?_
  sym_bind_regs rExt
  have hsec160_len : (sec128 ++ ss).length = 160 := by rw [List.length_append, hsec128, hss32]
  have hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl :=
    Entails.trans E.hder (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel)
  have hsub_ext : 5120 ≤ rem := by dsimp only [pqxdhAcceptSubStack] at hrem; omega
  refine Reaches.mono_pre (by dsimp only [B05CtBytes, PqSaved80Pairs]; sep_cancel)
    (pqxdh_extract_expand_sret_ok (block := m.Block) bug05PqxdhAcceptAtom 0x0458
      bug05HkdfExtractId bug05HkdfExpandId bug05PqxdhInfoId rExt I.sretPtr secBuf (sec128 ++ ss)
      rem (m.Heap pa' sa')
      (ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full 192#64 ∗ ptsToU64 (sp + 16#64) .full secBuf ∗
        ptsToU64 (sp + 24#64) .full 128#64 ∗ ptsToUninit (sp + 0xd0#64) 2992 ∗
        ptsToUninit (sp + 0xd10#64) 1424 ∗ PqSaved80Pairs sp I.rb0 ∗
        ptsToUninit (secBuf + 160#64) 32 ∗ m.Block secBuf 192 ∗
        KemKeyPairOwn m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
        B05CtBytes I ∗ Frame)
      E.hcode E.hpl.no_veneers b05_extract_sub E.hcrypto hinfoRo
      E.haddr_extract E.haddr_expand E.haddr_info
      (E.hextCrypto.sha256_compress_ok pa' sa') E.hmemcpy E.hmemset
      hsp_al hsp_bnd I.hsret104 (by omega) (by omega) hsub_ext
      rfl rfl rfl rfl (by rw [hsec160_len]) rfl rfl (by dsimp only [rExt, sp]; bv_omega)
      (hcont := fun rbE hspE hx19E hx20E hx21E _ hx25E hx26E hx27E _ hx29E hsimdE => ?_))
  have hs7 := simdCsEq_trans hs6 hsimdE
  refine reaches_forget_ptsTo secBuf 160 (by sep_frame; exact Entails.rfl) hsec160_len ?_
  refine reaches_merge_uninit secBuf 160 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub (pq_forget_frame4864 sp secBuf 128#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win0474Atom 0x0474 0x0110 E.hcode E.hpl.no_veneers
    b05Win0474_sub (by decide) (by sep_frame; exact Entails.rfl) fun _ _ => ?_
  rw [pq_regs_eq rbE
    { rbE with sp := sp, x19 := I.sretPtr, x20 := 192#64, x21 := secBuf,
               x25 := I.rb0.x25, x26 := I.rb0.x26, x27 := I.rb0.x27,
               x29 := I.rb0.sp - 80#64 }
    (h19 := hx19E) (h20 := hx20E) (h21 := hx21E) (h25 := hx25E) (h26 := hx26E) (h27 := hx27E)
    (h29 := by rw [hx29E]; dsimp only [rExt, sp]; bv_omega) (hsp := hspE)]
  sym_steps
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x05dc#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win05dcAtom 0x05dc 0 E.hcode E.hpl.no_veneers
    b05Win05dc_sub (by decide) (by sep_frame; exact Entails.rfl) fun _ hven => ?_
  have _ := hven b05Win05dcAtom.id 0x4
  have hdealloc := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win05dcAtom 0x05dc
    (dealloc_no_refund_ok m secBuf 192 pa' sa' E.hpl E.hrt E.hm)
  sym_steps
  sym_call hdealloc
  have hs8 := simdCsEq_trans_csp hs7 ‹_›
  sym_steps
  have hs9 := simdCsEq_v8_15 hs8
  refine reaches_bupd_sub (pq_forget_saved80_merge4944 sp I.rb0)
    (by dsimp only [PqSaved80Pairs]; sep_frame; exact Entails.rfl) ?_
  sym_stack_free
  rw [show sp + 4944#64 = I.rb0.sp by dsimp only [sp]; bv_omega]
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs9
  sym_ret

/-! ## 4. Stage 1b (`+0x011c`): DH2 + DH3 + `ct` Prefix Check -> Stage 2 -/

private theorem b05_accept_stage1b_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (E : B05Env onExit pl ctx F Rep kyberDecaps m) (I : B05In)
    (r1 : MachineRegs) (secBuf : BitVec 64) (pa2 sa2 : Nat)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hdh2_f : ((x25519Ref I.ourIdSk.bytes I.theirEk.bytes).toList == List.replicate 32 0#8) = false)
    (hdh3_f : ((x25519Ref I.ourSpkKp.privateKey.bytes I.theirEk.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hpa2 : 3 * mallocPhysCost 32 ≤ pa2) (hsa2 : 3 * mallocSlotsCost 32 ≤ sa2)
    (hregs : B05StageRegs I r1 secBuf) (hr1_x22 : r1.x22 = 64#64) :
    let sp := I.rb0.sp - 4944#64
    let dh1 := (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList
    Reaches onExit (pl.atomAddr bug05PqxdhAcceptAtom.id + 0x011c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow sp (pqxdhAcceptSubStack m) ∗
        ptsToUninit sp 8 ∗ ptsTo (sp + 8#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (sp + 24#64) .full 64#64 ∗
        ptsToUninit (sp + 0x20#64) 24 ∗ ptsToUninit (sp + 0x38#64) 712 ∗
        ptsToU64 (sp + 0x300#64) .full 0#64 ∗ ptsToUninit (sp + 0x308#64) 2424 ∗
        ptsToUninit (sp + 0xc80#64) 1568 ∗ ptsToUninit (sp + 0x12a0#64) 96 ∗
        PqSaved80Pairs sp I.rb0 ∗ ptsToUninit I.sretPtr 104 ∗
        ptsTo secBuf .full
          (leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
            leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsTo (secBuf + 32#64) .full dh1 ∗
        ptsToUninit (secBuf + 64#64) 32 ∗ ptsToUninit (secBuf + 96#64) 32 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
        B05AllParams m.Block I ∗ m.Heap pa2 sa2)
      (fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜AtomSep.CalleeSavedPreserved I.rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow I.rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
        PqxdhAcceptResultOwn m.Block I.sretPtr .full (.ok (pqxdhDeriveKeys F (B05Sec160 kyberDecaps I))) ∗
        B05AllParams m.Block I ∗ m.Heap (pa2 - 3 * mallocPhysCost 32) (sa2 - 3 * mallocSlotsCost 32)) := by
  intro sp dh1
  obtain ⟨hr1_sp, hr1_x29, hr1_x19, hr1_x20, hr1_x21, hr1_x25, hr1_x26, hr1_x27, hsimd⟩ := hregs
  set dh2 := (x25519Ref I.ourIdSk.bytes I.theirEk.bytes).toList
  set dh3 := (x25519Ref I.ourSpkKp.privateKey.bytes I.theirEk.bytes).toList
  have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
  have hdh2_len : dh2.length = 32 := (x25519Ref _ _).toList_length
  have hdh3_len : dh3.length = 32 := (x25519Ref _ _).toList_length
  have hsp_lt := I.rb0.sp.isLt
  have hsp_al : sp.toNat % 16 = 0 := I.sp_al
  have hsp_bnd : sp.toNat + 4944 ≤ 2 ^ 64 := I.sp_bnd
  have hr1_sp_al : r1.sp.toNat % 16 = 0 := by rw [hr1_sp]; exact hsp_al
  have hsub_def : pqxdhAcceptSubStack m =
      max 65536 (max (4256 + m.mallocStackNeed) (max (160 + m.reallocStackNeed) m.freeStackNeed)) :=
    rfl
  have hagr_ok := fun sretP skP pkP dqSk dqPk sk pk pa sa =>
    private_key_calculate_agreement_sym_ok (Rep := Rep) m sretP skP pkP dqSk dqPk sk pk pa sa
      E.hpl E.hrtMod E.hextCrypto E.hcore E.hro E.hrt E.hm E.hextSupp.subtle_black_box_dalek_ok
  dsimp only [PqSaved80Pairs, B05AllParams, B05RestParams, B05CtBytes, PqParamsKeysAt, PqParamsTailAt]
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win011cAtom 0x011c 0 E.hcode E.hpl.no_veneers
    b05Win011c_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win011cAtom.id 0xc
  have _ := hven b05Win011cAtom.id 0x40
  have _ := hven b05Win011cAtom.id 0x58
  have _ := hven b05Win011cAtom.id 0x70
  have hagr2 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c
    (hagr_ok (sp + 0x20#64) (I.paramsPtr + 0x20#64) (I.paramsPtr + 0xa0#64) I.dqP I.dqP
      I.ourIdSk I.theirEk pa2 sa2)
  have hmc2 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c (E.hmemcpy .full dh2)
  have hde2 := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c
      (dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm)
  set pa3 := pa2 - mallocPhysCost 32; set sa3 := sa2 - mallocSlotsCost 32
  have hagr3 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c
    (hagr_ok (sp + 0x20#64) (I.paramsPtr + 0x60#64) (I.paramsPtr + 0xa0#64) I.dqP I.dqP
      I.ourSpkKp.privateKey I.theirEk pa3 sa3)
  rw [pq_regs_eq r1
    { r1 with sp := sp, x19 := I.sretPtr, x20 := I.paramsPtr, x21 := secBuf, x22 := 64#64,
              x25 := I.rb0.x25, x26 := I.rb0.x26, x27 := I.rb0.x27,
              x29 := I.rb0.sp - 80#64 }
    (h19 := hr1_x19) (h20 := hr1_x20) (h21 := hr1_x21) (h22 := hr1_x22)
    (h25 := hr1_x25) (h26 := hr1_x26) (h27 := hr1_x27) (h29 := hr1_x29) (hsp := hr1_sp)]
  sym_steps
  sym_call hagr2
  have hs7 := simdCsEq_trans_csp hsimd ‹_›
  refine Reaches.mono_pre (by sep_rw [unpack_curveAgr_ok (sp + 0x20#64) I.ourIdSk I.theirEk hdh2_f]; exact Entails.rfl) ?_
  sym_open_inv as ⟨dh2Ptr, _, _, hdh2Ne, hdh2Bnd⟩
  sym_steps
  sym_call hmc2
  have hs8 := simdCsEq_trans_csp hs7 ‹_›
  sym_steps
  refine reaches_forget_ptsTo dh2Ptr 32 (by sep_frame; exact Entails.rfl) hdh2_len ?_
  sym_call (hde2 dh2Ptr 32 pa3 sa3)
  have hs9 := simdCsEq_trans_csp hs8 ‹_›
  refine reaches_bupd_sub (pq_forget_dh24_off sp 0x20#64 dh2Ptr) (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  sym_call hagr3
  have hs10 := simdCsEq_trans_csp hs9 ‹_›
  refine Reaches.mono_pre (by sep_rw [unpack_curveAgr_ok (sp + 0x20#64) I.ourSpkKp.privateKey I.theirEk hdh3_f]; exact Entails.rfl) ?_
  sym_open_inv as ⟨dh3Ptr, _, _, hdh3Ne, hdh3Bnd⟩
  sym_steps
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x0260#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win0260Atom 0x0260 0 E.hcode E.hpl.no_veneers
    b05Win0260_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win0260Atom.id 0x20
  have _ := hven b05Win0260Atom.id 0x38
  have hmc3 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0260Atom 0x0260 (E.hmemcpy .full dh3)
  have hde3 := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0260Atom 0x0260
      (dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm)
  set pa4 := pa3 - mallocPhysCost 32; set sa4 := sa3 - mallocSlotsCost 32
  sym_steps
  sym_call hmc3
  have hs11 := simdCsEq_trans_csp hs10 ‹_›
  sym_steps
  refine reaches_forget_ptsTo dh3Ptr 32 (by sep_frame; exact Entails.rfl) hdh3_len ?_
  sym_call (hde3 dh3Ptr 32 pa4 sa4)
  have hs12 := simdCsEq_trans_csp hs11 ‹_›
  sym_steps
  refine reaches_bupd_sub (pq_forget_dh24_off sp 0x20#64 dh3Ptr) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x300#64) 8 (by sep_frame; exact Entails.rfl)
    (AtomSep.Pure.leBytes64_length _) ?_
  have hm3168 := ptsToUninit_eq_segs (sp + 0x20#64) [24, 712, 8, 2424] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hm3168
  refine Reaches.mono_pre (by sep_rw [← hm3168]; exact Entails.rfl) ?_
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x031c#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win031cAtom 0x031c 0 E.hcode E.hpl.no_veneers
    b05Win031c_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  sym_steps
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x039c#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine Reaches.mono_pre
    (by sep_rw [merge_sec128 secBuf dh1 dh2 dh3 hdh1_len hdh2_len hdh3_len]; exact Entails.rfl) ?_
  sym_bind_regs r2
  rw [← pq_u64_pair_eq (sp + 8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpa_eq : pa4 - mallocPhysCost 32 = pa2 - 3 * mallocPhysCost 32 := by dsimp only [pa4, pa3]; omega
  have hsa_eq : sa4 - mallocSlotsCost 32 = sa2 - 3 * mallocSlotsCost 32 := by dsimp only [sa4, sa3]; omega
  refine Reaches.mono_pre (by
      dsimp only [PqVecHdr, PqSaved80Pairs, B05RestParams, B05CtBytes, PqParamsKeysAt, PqParamsTailAt]; sep_cancel)
    (pq_post_mono (fun _ => by
        rw [hpa_eq, hsa_eq]; dsimp only [B05AllParams, B05RestParams, B05CtBytes,
          PqParamsKeysAt, PqParamsTailAt, B05Sec160]; sep_cancel)
      (b05_accept_stage2_ok E I r2 secBuf (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
        pa4 sa4 (pqxdhAcceptSubStack m) (B05RestParams m.Block I)
        (Nat.le_refl _) hsecNe hsecBnd (by simp [hdh1_len, hdh2_len, hdh3_len])
        (by dsimp only [pa4, pa3]; omega) (by dsimp only [sa4, sa3]; omega)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs12⟩))

/-! ## 5. Top-Level Mutated `<Pqxdh as Handshake>::accept` & CLI Wrapper -/

private theorem bug05_pqxdh_accept_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hrtMod : RuntimeSatisfiesModule pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcode : ctx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (haddr_extract : pl.atomAddr bug05HkdfExtractId = pl.atomAddr hkdfExtractAtom.id)
    (haddr_expand : pl.atomAddr bug05HkdfExpandId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_info : pl.atomAddr bug05PqxdhInfoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) :
    AbiCallOk onExit (pl.atomAddr bug05PqxdhAcceptAtom.id) ctx
      (bug05PqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [bug05PqxdhAcceptSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hsretAl, hsret104, htermImp, hbobPre, hpa, hsa⟩ => ?_
  rcases hbobPre with ⟨hct1570, rfl, hpreOk⟩
  have hterm : Kyber1024DecapsTerminates kpkSec := by
    apply htermImp; unfold bug05BobPreDecapsOk; rw [hpreOk, hct1570]; rfl
  obtain ⟨b0, c0, cMid, cLast, hct_eq, hcmid, hct_take⟩ := split_ct1570 hct1570
  have hpreOk' := hct_take ▸ hpreOk
  have hpre_split := hpreOk'
  simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne, List.head?_cons] at hpre_split
  obtain ⟨⟨⟨⟨⟨⟨hcan_true, hdh1_ne⟩, hdh2_ne⟩, hdh3_ne⟩, _⟩, hb0_beq⟩, _⟩ := hpre_split
  have hb0_eq : b0 = 8#8 := eq_of_beq hb0_beq; subst hb0_eq
  sym_stack_alloc 4944
  sym_open_inv [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
    as ⟨pad6, hp304, hpad6, hidPairBnd, hspkPairBnd⟩
  dsimp only [OptKeyPairAt]; sym_open_inv as ⟨tail64, hopkBnd, htail64⟩
  refine Reaches.mono_pre
    (by sep_rw [unpack_rustBoxSlice_nz (block := m.Block) ctBoxPtr dqCt ctBs hct1570 (by decide)]
        exact Entails.rfl) ?_
  sym_open_inv as ⟨ctPtr, hctHdrBnd, hctLt63, hctNe, hctBufBnd⟩
  have hct_split : ptsTo ctPtr dqCt ctBs =
      (ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
        ptsTo (ctPtr + 2#64) dqCt cMid ∗ ptsTo (ctPtr + 1569#64) dqCt [cLast]) := by
    rw [hct_eq,
        split_bytes_hd ctPtr dqCt 8#8 (c0 :: (cMid ++ [cLast])) (by simp [hcmid]),
        split_bytes_hd (ctPtr + 1#64) dqCt c0 (cMid ++ [cLast]) (by simp [hcmid]),
        ptsTo_append (addr := (ctPtr + 1#64) + 1#64) (by simp [hcmid])]
    simp only [hcmid, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hct_split, Nat.add_sub_cancel_left,
      show (paramsPtr + 0x40#64) + 0x20#64 = paramsPtr + 0x60#64 by bv_omega]
  have hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs =>
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok (onExit := onExit) dq bs hpl.runtime.sym_memcpy)
  let E : B05Env onExit pl ctx F Rep kyberDecaps m :=
    ⟨hpl, hrtMod, hextCrypto, hextSupp, hcode, hcore, hcrypto, hder, hro, hrt, hm,
      hmemcpy, hmemset, haddr_extract, haddr_expand, haddr_info⟩
  let I : B05In :=
    ⟨rb0, sretPtr, paramsPtr, ctBoxPtr, ctPtr, dqP, dqCt, ourIk, ourIdSk, ourSpkKp,
      theirIk, theirEk, kpkPub, kpkSec, tail64, pad6, c0, cLast, cMid, selfSess,
      by omega, hsp0, hsret104, hp304, hcmid, hctBufBnd, hterm⟩
  have heval_eq :
      pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec
        (ctBs.take 1569) none = .ok (pqxdhDeriveKeys F (B05Sec160 kyberDecaps I)) := by
    rw [hct_take]
    simpa only [B05Sec160, I, List.append_assoc] using
      pqxdhAcceptEval_post_none F kyberDecaps ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkSec (c0 :: cMid) (by simp [hcmid]) hpreOk'
  let sp := rb0.sp - 4944#64
  set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
  have hsp_lt := rb0.sp.isLt
  have hsp_al : sp.toNat % 16 = 0 := I.sp_al
  have hsp_bnd : sp.toNat + 4944 ≤ 2 ^ 64 := I.sp_bnd
  have hsp_80 : sp + 4864#64 = rb0.sp - 80#64 := by dsimp only [sp]; bv_omega
  have hsp_probe : sp + 0x300#64 = (rb0.sp - 80#64) - 4096#64 := by dsimp only [sp]; bv_omega
  have hsp_segs := ptsToUninit_eq_segs sp [8, 16, 8, 24, 712, 8, 2424, 1568, 96, 80] (by decide)
  have hsv_segs := ptsToUninit_eq_segs (rb0.sp - 80#64) [16, 8, 8, 16, 16, 16] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp_segs hsv_segs
  rw [show rb0.sp - 4944#64 = sp from rfl, hsp_segs, hsp_80, hsp_probe, hsv_segs]
  have hneed_def : pqxdhAcceptPhysNeed = mallocPhysCost 192 + 5 * mallocPhysCost 32 ∧
      pqxdhAcceptSlotsNeed = mallocSlotsCost 192 + 5 * mallocSlotsCost 32 := ⟨rfl, rfl⟩
  have hsub_def : pqxdhAcceptSubStack m =
      max 65536 (max (4256 + m.mallocStackNeed) (max (160 + m.reallocStackNeed) m.freeStackNeed)) := rfl
  rw [← BitVec.add_zero (pl.atomAddr bug05PqxdhAcceptAtom.id)]
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win0000Atom 0x0000 0 hcode hpl.no_veneers
    b05Win0000_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win0000Atom.id 0x30
  have _ := hven b05Win0000Atom.id 0x38
  have _ := hven b05Win0000Atom.id 0x44
  have _ := hven b05Win0000Atom.id 0x74
  have _ := hven b05Win0000Atom.id 0xa4
  have _ := hven b05Win0000Atom.id 0xbc
  have hcan1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (hcanon (paramsPtr + 0xa0#64) dqP theirEk)
  have hshim1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
  have halloc1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
  set pa1 := physAvail - mallocPhysCost 192; set sa1 := slotsAvail - mallocSlotsCost 192
  have hagr1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (private_key_calculate_agreement_sym_ok (Rep := Rep) m (sp + 0x20#64)
      (paramsPtr + 0x60#64) (paramsPtr + 0x80#64) dqP dqP
      ourSpkKp.privateKey theirIk.publicKey pa1 sa1
      hpl hrtMod hextCrypto hcore hro hrt hm hextSupp.subtle_black_box_dalek_ok)
  have hmc1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000 (hmemcpy .full dh1)
  have hde1 := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
      (dealloc_no_refund_ok m ptr req pa sa hpl hrt hm)
  rw [pq_regs_eq rb0 { rb0 with x0 := paramsPtr, x8 := sretPtr } (h0 := hx0) (h8 := hx8)]
  sym_steps
  rw [show ((rb0.sp - 80#64) - 4096#64) - 768#64 = sp by dsimp only [sp]; bv_omega]
  have htheirEk_bnd : (paramsPtr + 0xa0#64).toNat ≤ 18446744073709551584 := by bv_omega
  sym_call hcan1
  have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹_›
  sym_open_inv as ⟨hcan_x0⟩
  sym_branch hcan_br
  · exfalso; rw [bit0_true_of_trunc32_eq_one hcan_x0] at hcan_br; cases hcan_br
  sym_call hshim1
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  sym_steps
  sym_call halloc1
  have hs3 := simdCsEq_trans_csp hs2 ‹_›
  sym_bind_regs rSec
  sym_open_inv as ⟨hsecNe, _, _, hsecBnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 from rfl] at hsecBnd ⊢
  have hsec_sp := ptsToUninit_eq_segs rSec.x0 [32, 32, 32, 32, 64] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsec_sp
  rw [hsec_sp]
  sym_branch hsecNull; · exact False.elim (hsecNe (by simpa using hsecNull))
  sym_steps
  sym_call hagr1
  have hs4 := simdCsEq_trans_csp hs3 ‹_›
  refine Reaches.mono_pre
    (by sep_rw [unpack_curveAgr_ok (sp + 0x20#64) ourSpkKp.privateKey theirIk.publicKey
          (beq_false_of_ne hdh1_ne)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨dh1Ptr, _, _, hdh1Ne, hdh1Bnd⟩
  sym_steps
  sym_call hmc1
  have hs5 := simdCsEq_trans_csp hs4 ‹_›
  sym_steps
  refine reaches_forget_ptsTo dh1Ptr 32 (by sep_frame; exact Entails.rfl) hdh1_len ?_
  set pa2 := pa1 - mallocPhysCost 32; set sa2 := sa1 - mallocSlotsCost 32
  sym_call (hde1 dh1Ptr 32 pa2 sa2)
  have hs6 := simdCsEq_trans_csp hs5 ‹_›
  sym_steps
  refine reaches_bupd_sub (pq_forget_dh24_off sp 0x20#64 dh1Ptr) (by sep_frame; exact Entails.rfl) ?_
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x011c#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  sym_bind_regs r1
  rw [← hsp_probe, ← hsp_80,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) = 192#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
  refine Reaches.mono_pre
    (by dsimp only [PqSaved80Pairs, B05AllParams, B05RestParams, B05CtBytes,
          PqParamsKeysAt, PqParamsTailAt, IdentityKeyAt, I, sp]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (pq_post_mono (fun _ => ?_)
      (b05_accept_stage1b_ok E I r1 rSec.x0 pa2 sa2 hsecNe hsecBnd
        (beq_false_of_ne hdh2_ne) (beq_false_of_ne hdh3_ne)
        (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs6⟩ rfl))
  refine pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_
  rw [heval_eq]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro _ (pa2 - 3 * mallocPhysCost 32))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro _ (sa2 - 3 * mallocSlotsCost 32))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by dsimp only [pa2, pa1]; omega, by dsimp only [sa2, sa1]; omega⟩
      Entails.rfl)))
  have hrepack_params := repack_recipientParams_none (block := m.Block)
    (ctBoxPtr := ctBoxPtr) (dqP := dqP) (ourIk := ourIk) (ourIdSk := ourIdSk)
    (ourSpkKp := ourSpkKp) (theirIk := theirIk) (theirEk := theirEk)
    (kpkPub := kpkPub) (kpkSec := kpkSec) (selfSess := selfSess) hp304 htail64 hpad6
  have hrepack_ct := pack_rustBoxSlice_nz (block := m.Block) (hdrPtr := ctBoxPtr) (bufPtr := ctPtr)
    dqCt hct1570 (by decide) hctHdrBnd hctLt63 hctNe hctBufBnd
  rw [hct_split] at hrepack_ct
  dsimp only [B05AllParams, B05RestParams, B05CtBytes, I]
  sep_rw [hrepack_params, hrepack_ct]; sep_cancel

/-- CLI-level `initialize_bob_session` discharge for `Natural/Bug05`, plugging
`bug05_pqxdh_accept_atom_ok` into `bug05_initialize_bob_session_of_ctx_ok`. -/
theorem cli_bug05_initialize_bob_session_ok
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {inp : CryptoVerification.SignalSession.Inputs}
    {Q0 : CryptoVerification.SignalSession.Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalBinary.Proofs.LinkBase.LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hplCanon : ProtocolPqxdhCanonPlacement pl) (hplTf : EdwardsTorsionFreePlacement pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hder : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hinit : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hacc_mut : LoadedCtx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug05PqxdhAcceptAtom.id)
    (haddr_extract : pl.atomAddr bug05HkdfExtractId = pl.atomAddr hkdfExtractAtom.id)
    (haddr_expand : pl.atomAddr bug05HkdfExpandId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_info : pl.atomAddr bug05PqxdhInfoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair)
    (tIk : IdentityKey) (tEk : PublicKey)
    (kPub kSec ctBs : List (BitVec 8)) (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair)
    (pa sa : Nat) :
    let hplStart := cliStartupPlacement_of_full hfull
    let onExit := fun out => ∃ o, Q0 o ∧
      CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
      tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
      (initializeBobSessionSpec m.Heap m.Block bug05BobPreDecapsOk bug05BobEval
        sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS
        rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
        bug05BobPre) := by
  intro hplStart onExit m mainCtx
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hcrypto := cliProtocolExtCrypto_of_nonProtocol hfull inp Q0 sp0 γ hstatic mainCtx_to_mCtx
  have cf := crypto_full_satisfies hplStart.full.cryptoFull
  have hcfull := nonProtocol_to_cryptoFull hstatic
  have hsupp : ProtocolExtSupplement onExit pl mainCtx CryptoGames.MLKEM.kyber1024Decaps :=
    { subtle_black_box_dalek_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.subtle_black_box_u8_ok (Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)))
      subtle_black_box_hpke_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hstatic))
      kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_decaps_term_ok (Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl))
            65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }
  have hcore : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
  have hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) mainCtx
        (publicKeyIsCanonicalSpec pkPtr dq pk) := fun pkPtr dq pk =>
    LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
      (Rep := Ed51Rep) pkPtr dq pk hfull.protocolFull.core hplCanon
      (mainCtx_to_loaded hcanonCtx) hcrypto.mont_to_ed_ok
      (fun ptPtr dqPt pt Pt => hcrypto.ed_torsion_free_ok ptPtr dqPt pt Pt hplTf
        (mainCtx_to_loaded htfCtx))
  have hspqr_proto : ProtocolExtSpqr onExit pl mainCtx m cliSpqrInitB2A :=
    ⟨cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot.core,
      fun pP aP sP dqP' dqK u aK pa' sa' =>
        cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt
          inp Q0 sp0 γ hstatic mainCtx_to_maxLogOff mainCtx_to_mCtx 1572864 384
          (by decide) (by decide) pP aP sP dqP' dqK u aK pa' sa'⟩
  have ⟨hm1, hm2, hm3⟩ :
      m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 ∧ m.freeStackNeed = 1680 :=
    ⟨rfl, rfl, rfl⟩
  exact bug05_initialize_bob_session_of_ctx_ok realCrypto.F CryptoGames.MLKEM.kyber1024Decaps
    cliSpqrInitB2A m sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
    kPub kSec ctBs oOpk selfS rKp pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
    hfull.protocolFull.core hrt hcore (mainCtx_to_loaded hprot.session)
    (mainCtx_to_loaded hinit) (mainCtx_to_loaded hprot.allocDrop)
    (nonProtocol_to_runtime hstatic) mainCtx_to_mCtx hspqr_proto
    (fun sretAccPtr =>
      hsym_acc ▸ bug05_pqxdh_accept_atom_ok (Rep := Ed51Rep)
        realCrypto.F CryptoGames.MLKEM.kyber1024Decaps m
        sretAccPtr pPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS pa sa
        hfull.protocolFull.core hrt hcrypto hsupp (mainCtx_to_loaded hacc_mut)
        hcore (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hder)
        (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hstatic))
        (nonProtocol_to_runtime hstatic) mainCtx_to_mCtx
        (cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstatic)
        hcanon haddr_extract haddr_expand haddr_info)
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
          sessionStateWithSenderChainStackNeed]; rw [hm1, hm2, hm3]; decide)

end BugInjection.Proofs.Computational.PrekeyReject.Bug05Pqxdh
